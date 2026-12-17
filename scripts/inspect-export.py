#!/usr/bin/env python3
"""Structural audit only; not a kernel verifier. Read a plain JSONL leanexport file."""
import json, sys, collections, gzip
p=sys.argv[1]
opener=gzip.open if p.endswith(".gz") else open
names={0:""}
axioms=[]
counts=collections.Counter()
target_id=None
target_type=None
target_constant_exprs=set()
with opener(p,"rt",encoding="utf8") as f:
    for row in f:
        r=json.loads(row)
        if "meta" in r:
            print("metadata",r["meta"])
        elif "in" in r:
            elem=r.get("str") or r["num"]
            s=elem.get("str") if "str" in r else str(elem["i"])
            prefix=names[elem["pre"]]
            name=(prefix+"." if prefix else "")+s
            names[r["in"]]=name
            if name=="SymmetricRamseyTarget": target_id=r["in"]
        elif "ie" in r:
            c=r.get("const")
            if c and c["name"]==target_id and not c["us"]:
                target_constant_exprs.add(r["ie"])
        elif "il" not in r:
            for kind,val in r.items():
                counts[kind]+=1
                if kind=="axiom":
                    axioms.append(names[val["name"]])
                if kind=="thm" and names[val["name"]]=="Ramsey.alon_symmetric":
                    target_type=val["type"]
                    print("exported theorem body expression index",val["value"])
print("declaration counts",dict(counts))
print("axioms",axioms)
print("exact target constant type",target_type in target_constant_exprs)
assert set(axioms)=={"propext","Classical.choice","Quot.sound"} and target_type in target_constant_exprs
