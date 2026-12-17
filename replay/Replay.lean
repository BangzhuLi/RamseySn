import Lean

/-!
Supplementary replay of the fixed export, using Lean 4.34.0.
Only use the output of the checked encoder. This is a narrow format reader.
Kernel declarations start from an empty environment at trust level zero.
-/
open Lean

structure Reader where
  data : ByteArray
  pos : IO.Ref Nat

def Reader.byte (r : Reader) : IO Nat := do
  let i ← r.pos.get
  if i >= r.data.size then throw (IO.userError "truncated byte")
  r.pos.set (i+1)
  return r.data[i]!.toNat

def Reader.word (r : Reader) : IO Nat := do
  let i ← r.pos.get
  if i+4 > r.data.size then throw (IO.userError "truncated word")
  r.pos.set (i+4)
  return r.data[i]!.toNat + 256*r.data[i+1]!.toNat +
    65536*r.data[i+2]!.toNat + 16777216*r.data[i+3]!.toNat

def Reader.string (r : Reader) : IO String := do
  let n ← r.word
  let i ← r.pos.get
  if i+n > r.data.size then throw (IO.userError "truncated string")
  r.pos.set (i+n)
  let some s := String.fromUTF8? (r.data.extract i (i+n)) | throw (IO.userError "UTF-8")
  return s

def Reader.item {α : Type} (r : Reader) (a : Array α) : IO α := do
  let i ← r.word
  if h : i < a.size then return a[i] else throw (IO.userError s!"bad index {i}/{a.size}")

def Reader.items {α : Type} (r : Reader) (a : Array α) : IO (List α) := do
  let k ← r.word
  let mut vals := []
  for _ in [:k] do vals := (← r.item a) :: vals
  return vals.reverse

def readDecl (r : Reader) (tag : Nat) (ns : Array Name) (es : Array Expr) :
    IO (Name × Declaration) := do
  if tag == 18 then return (`Quot, .quotDecl)
  let name ← r.item ns
  let type ← r.item es
  let ps ← r.items ns
  let cv : ConstantVal := ⟨name, ps, type⟩
  if tag == 17 then
    let n ← r.word
    let k ← r.word
    let mut cs : List Constructor := []
    for _ in [:k] do
      let cn ← r.item ns
      let ct ← r.item es
      cs := ⟨cn, ct⟩ :: cs
    return (name, .inductDecl ps n [⟨name, type, cs.reverse⟩] false)
  if tag == 19 then
    unless [`propext, `Classical.choice, `Quot.sound].contains name do
      throw (IO.userError s!"unexpected axiom {name}")
    IO.println s!"axiom {name}"
    return (name, .axiomDecl ⟨cv, false⟩)
  let v ← r.item es
  let all ← r.items ns
  match tag with
  | 20 =>
    let h ← r.word
    let hint ← match h with
      | 0 => pure ReducibilityHints.abbrev
      | 1 => pure ReducibilityHints.opaque
      | 2 => pure (ReducibilityHints.regular (← r.word).toUInt32)
      | _ => throw (IO.userError "bad reducibility")
    return (name, .defnDecl ⟨cv, v, hint, .safe, all⟩)
  | 21 => return (name, .thmDecl ⟨cv, v, all⟩)
  | 22 => return (name, .opaqueDecl ⟨cv, v, false, all⟩)
  | _ => throw (IO.userError s!"unknown tag {tag}")

def main (args : List String) : IO Unit := do
  let p :: rest := args | throw (IO.userError "expected encoded export path")
  unless rest.isEmpty || rest == ["--compare"] do throw (IO.userError "unknown option")
  let r : Reader := ⟨← IO.FS.readBinFile p, ← IO.mkRef 0⟩
  let mut ns := #[Name.anonymous]
  let mut ls := #[Level.zero]
  let mut es : Array Expr := Array.emptyWithCapacity 5203536
  let bs : Array BinderInfo := #[.default, .implicit, .strictImplicit, .instImplicit]
  let mut env := (← mkEmptyEnvironment 0).toKernelEnv
  let mut count := 0
  IO.println s!"Lean {Lean.versionString}, empty kernel environment, trust level 0"
  repeat
    let tag ← r.byte
    match tag with
    | 0 => break
    | 1 => ns := ns.push (.str (← r.item ns) (← r.string))
    | 2 => ns := ns.push (.num (← r.item ns) (← r.word))
    | 3 => ls := ls.push (.succ (← r.item ls))
    | 4 => ls := ls.push (.param (← r.item ns))
    | 5 => ls := ls.push (.max (← r.item ls) (← r.item ls))
    | 6 => ls := ls.push (.imax (← r.item ls) (← r.item ls))
    | 7 => es := es.push (.app (← r.item es) (← r.item es))
    | 8 => es := es.push (.lam (← r.item ns) (← r.item es) (← r.item es) (← r.item bs))
    | 9 => es := es.push (.forallE (← r.item ns) (← r.item es) (← r.item es) (← r.item bs))
    | 10 => es := es.push (.const (← r.item ns) (← r.items ls))
    | 11 => es := es.push (.letE (← r.item ns) (← r.item es) (← r.item es) (← r.item es)
                          ((← r.word) == 1))
    | 12 => es := es.push (.sort (← r.item ls))
    | 13 => es := es.push (.proj (← r.item ns) (← r.word) (← r.item es))
    | 14 => es := es.push (.bvar (← r.word))
    | 15 =>
      let some n := (← r.string).toNat? | throw (IO.userError "bad literal")
      es := es.push (mkRawNatLit n)
    | 16 => es := es.push (mkStrLit (← r.string))
    | _ =>
      let (name, d) ← readDecl r tag ns es
      match env.addDeclCore 0 0 d (cancelTk? := none) with
      | .ok next => env := next
      | .error err =>
        let msg ← err.toMessageData {} |>.toString
        throw (IO.userError s!"after {count} declarations at {name}: {msg}")
      count := count + 1
      if count % 5000 == 0 || [`BGT.theorem11Quasipoly, `Ramsey.alon_symmetric,
          `SymmetricRamseyTarget, `Ramsey.Gupta.linked_global_word_box].contains name then
        IO.println s!"{count} checked through {name}"
        (← IO.getStdout).flush
  unless (← r.pos.get) == r.data.size do throw (IO.userError "trailing data")
  let some (.thmInfo info) := env.find? `Ramsey.alon_symmetric | throw (IO.userError "missing theorem")
  unless info.levelParams.isEmpty && info.type == mkConst `SymmetricRamseyTarget do
    throw (IO.userError "unexpected theorem type")
  let some (.defnInfo target) := env.find? `SymmetricRamseyTarget | throw (IO.userError "target")
  unless target.type == mkSort .zero do throw (IO.userError "not Prop")
  IO.println s!"PASS {count} checked declarations, {es.size} expressions"
  IO.println "Ramsey.alon_symmetric : SymmetricRamseyTarget"
  if rest == ["--compare"] then
    -- Only after replay, read the independent 4.34 target in a separate environment.
    initSearchPath (← findSysroot)
    let reference ← importModules #[{module := `Target}] {}
    let some (.defnInfo other) := reference.find? `SymmetricRamseyTarget
      | throw (IO.userError "reference missing")
    for n in [`propext, `Classical.choice, `Quot.sound] do
      let some (.axiomInfo x) := env.find? n | throw (IO.userError s!"missing {n}")
      let some (.axiomInfo y) := reference.find? n | throw (IO.userError s!"missing reference {n}")
      unless x.type == y.type && x.levelParams == y.levelParams do
        throw (IO.userError s!"different axiom type {n}")
      IO.println s!"PASS axiom type {n}"
    if target.value == other.value then
      IO.println "PASS target body expression equality"
    else if Kernel.isDefEqGuarded reference {} target.value other.value then
      IO.println "PASS target body definitional equality in reference environment"
    else
      throw (IO.userError "target body comparison failed")
