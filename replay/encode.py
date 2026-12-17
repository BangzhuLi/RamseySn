"""Translate this Lean 4.36 JSONL export to a small stream for Replay.lean.
Use only as a supplementary cross-version check on the identified export.
The canonical audit uses Lean 4.36 leanchecker --from-export directly.
"""
import gzip
import hashlib
import json
from pathlib import Path
import struct
import sys
from collections import Counter

EXPECTED = "2d96b2d4f9baac1d557a81da5c02816525e1552eef004fa0601b307e378200fd"
TARGET = "Ramsey.alon_symmetric"
BI = ["default", "implicit", "strictImplicit", "instImplicit"]


def need(b, msg):
    if not b:
        raise ValueError(msg)


def encode(inp, out):
    digest = hashlib.sha256()
    counts = Counter()
    names = [""]
    axioms = []
    typed = set()
    expressions, levels = 0, 1
    found = False
    pack = struct.Struct("<I").pack
    pair = struct.Struct("<BII").pack

    def emit(tag, *numbers):
        out.write(bytes([tag]) + b"".join(map(pack, numbers)))

    def string(x):
        b = x.encode("utf-8")
        out.write(pack(len(b)) + b)

    def array(a):
        return [len(a), *a]

    for i, line in enumerate(inp, start=1):
        digest.update(line)
        r = json.loads(line)
        if "meta" in r:
            need(i == 1 and r["meta"]["format"]["version"] == "3.1.0", "format")
            print(r["meta"])
        elif "in" in r:
            need(r["in"] == len(names), "name index")
            p = r.get("str") or r["num"]
            if "str" in p:
                emit(1, p["pre"])
                string(p["str"])
                s = p["str"]
            else:
                emit(2, p["pre"], p["i"])
                s = str(p["i"])
            names.append((names[p["pre"]] + "." if p["pre"] else "") + s)
        elif "il" in r:
            need(r["il"] == levels, "level index")
            levels += 1
            if "succ" in r:
                emit(3, r["succ"])
            elif "param" in r:
                emit(4, r["param"])
            elif "max" in r:
                emit(5, *r["max"])
            else:
                emit(6, *r["imax"])
        elif "ie" in r:
            need(r["ie"] == expressions, "expression index")
            expressions += 1
            if "app" in r:
                p = r["app"]
                out.write(pair(7, p["fn"], p["arg"]))
            elif "lam" in r or "forallE" in r:
                p = r.get("lam") or r["forallE"]
                emit(8 if "lam" in r else 9, p["name"], p["type"], p["body"], BI.index(p["binderInfo"]))
            elif "const" in r:
                p = r["const"]
                emit(10, p["name"], *array(p["us"]))
                if names[p["name"]] == "SymmetricRamseyTarget" and not p["us"]:
                    typed.add(r["ie"])
            elif "letE" in r:
                p = r["letE"]
                emit(11, p["name"], p["type"], p["value"], p["body"], int(p["nondep"]))
            elif "sort" in r:
                emit(12, r["sort"])
            elif "proj" in r:
                p = r["proj"]
                emit(13, p["typeName"], p["idx"], p["struct"])
            elif "bvar" in r:
                emit(14, r["bvar"])
            elif "natVal" in r:
                emit(15)
                string(r["natVal"])
            else:
                emit(16)
                string(r["strVal"])
        else:
            ((k, v),) = r.items()
            counts[k] += 1
            need(not v.get("isUnsafe") and v.get("safety", "safe") == "safe", k)
            if k == "inductive":
                # This export has single inductives only. Let the kernel derive
                # constructors and recursors from the inductive declaration.
                t, = v["types"]
                need(not t["isUnsafe"], "inductive")
                need([c["name"] for c in v["ctors"]] == t["ctors"], "ctor order")
                need(all(not c["isUnsafe"] for c in v["ctors"]), "unsafe constructor")
                emit(17, t["name"], t["type"], *array(t["levelParams"]), t["numParams"],
                     len(v["ctors"]), *[x for c in v["ctors"] for x in (c["name"], c["type"])])
            elif k == "quot":
                if counts[k] == 1:
                    emit(18)
            else:
                header = [v["name"], v["type"], *array(v["levelParams"])]
                n = names[v["name"]]
                if k == "axiom":
                    axioms.append(n)
                    need(n in {"propext", "Classical.choice", "Quot.sound"}, n)
                    emit(19, *header)
                else:
                    body = [*header, v["value"], *array(v["all"])]
                    if k == "def":
                        h = v["hints"]
                        hint = [0] if h == "abbrev" else [1] if h == "opaque" else [2, h["regular"]]
                        emit(20, *body, *hint)
                    elif k == "thm":
                        emit(21, *body)
                        if n == TARGET:
                            need(not found and v["type"] in typed and not v["levelParams"], "target")
                            found = True
                            print(n, "type", v["type"], "proof", v["value"])
                    elif k == "opaque":
                        emit(22, *body)
                    else:
                        raise ValueError(k)
    print(i, "rows", expressions, "expressions", len(names), "names including anonymous", levels, "levels")
    print(counts, axioms)
    print("JSONL SHA-256", digest.hexdigest())
    need(found and len(axioms) == 3 and digest.hexdigest() == EXPECTED, "unexpected export")
    emit(0)


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:])
    with (gzip.open if src.suffix == ".gz" else open)(src, "rb") as inp, dst.open("xb") as out:
        encode(inp, out)
