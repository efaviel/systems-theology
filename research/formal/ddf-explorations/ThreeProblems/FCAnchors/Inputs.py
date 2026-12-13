"""Read a nine-point catalogue or reconstruct its original bytes from Lean data."""
import ast
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent.parent


def catalogue_bytes(k,from_lean=False):
    if k not in (13,14):
        raise ValueError("unsupported anchor size")
    source=ROOT/"FCExact"/".build"/("o9_14.txt" if k==14 else "o9newA.txt")
    if source.is_file() and not from_lean:
        return source.read_bytes()
    data=(ROOT/"FCNineCover"/f"Data{k}.lean").read_text(encoding="utf-8-sig")
    if k==14:
        body=data.split("def keep14 :",1)[1].split(":= #",1)[1].split("\n\nend ",1)[0]
        families=ast.literal_eval(body)
    else:
        pages={}
        for index,body in re.findall(r"private def page(\d+) : Array Nat := #\[(.*?)\]",data,re.S):
            pages[int(index)]=[int(x,16) for x in re.findall(r"0x[0-9a-fA-F]+",body)]
        order=data.split("def pages13 :",1)[1].split("#[",1)[1].split("]",1)[0]
        indices=[int(x) for x in re.findall(r"page(\d+)",order)]
        assert len(set(indices))==len(indices)==len(pages)
        families=[]
        for i in indices:
            for packed in pages[i]:
                assert packed>>(9*k)==0
                families.append([(packed>>(9*j))&511 for j in range(k)])
    assert len(families)==(3803 if k==13 else 243)
    assert all(len(f)==k and len(set(f))==k and all(x.bit_count()==4 and 0<x<512 for x in f) for f in families)
    return b"".join((" ".join(map(str,[k,*f]))+"\r\n").encode("ascii") for f in families)

