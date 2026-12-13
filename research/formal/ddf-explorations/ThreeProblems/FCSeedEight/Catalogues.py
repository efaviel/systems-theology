"""Recover the numeric catalogue inputs directly from the checked Lean declarations."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
catalogue = root.parent / "FCExact"

def read_array(text, name):
    header = re.search(rf"^def {name} : Array \(List Nat\) := #", text, re.MULTILINE)
    if header is None:
        raise ValueError(f"Missing catalogue array {name}")
    value, _ = json.JSONDecoder().raw_decode(text[header.end():])
    if not isinstance(value, list) or any(not isinstance(row, list) for row in value):
        raise ValueError(f"Expected rows of block masks in {name}")
    for row in value:
        if any(type(mask) is not int or mask < 0 or mask >= 256 or mask.bit_count() != 4 for mask in row):
            raise ValueError(f"Invalid four-set in {name}")
        if row != sorted(set(row)):
            raise ValueError(f"Noncanonical row in {name}")
    if value != sorted(value):
        raise ValueError(f"Unexpected catalogue order in {name}")
    return value

def read_tables():
    seven = (catalogue / "SevenData.lean").read_text(encoding="utf-8")
    eight = (catalogue / "EightData.lean").read_text(encoding="utf-8")
    bases = {k: read_array(seven, f"keep{k}") for k in range(5, 10)}
    positive7, positive8, keep9 = read_array(seven,"positive"),read_array(eight,"positive"),read_array(eight,"keep9")
    if [len(bases[k]) for k in range(5,10)] != [126,111,16,3,1] or [len(positive7),len(positive8),len(keep9)] != [344,939,52]:
        raise ValueError("The expected nine-block seed catalogue sizes changed")
    if any(len(row) != k or any(mask >= 128 for mask in row)
           for k, group in bases.items() for row in group):
        raise ValueError("A seven-point base has an incorrect size or contains a marked vertex")
    if any(mask >= 128 for row in positive7 for mask in row):
        raise ValueError("A seven-point positive row exceeds seven points")
    if any(len(row) != 9 for row in keep9) or sum(len(row) == 9 for row in positive8) != 308:
        raise ValueError("The nine-block boundary changed")
    return bases, positive7, positive8, keep9

def write(path, text):
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text,encoding="utf-8")

def prepare():
    bases, positive7, positive8, keep9 = read_tables()
    dst = root / ".build" / "inputs"
    dst.mkdir(parents=True,exist_ok=True)
    all_old = sorted(row for group in bases.values() for row in group)
    for name, rows in [("n7.txt",all_old),("n8.txt",keep9),("used7.txt",positive7),("used8.txt",positive8)]:
        write(dst/name,"".join(" ".join(map(str,[len(row),*row]))+"\n" for row in rows))
    packed_file = root / "Packed.lean"
    packed = packed_file.read_text(encoding="utf-8")
    for name,rows in [("positive7",positive7),("positive8",positive8),("retained8",keep9)]:
        board=sum(sum(1<<a for a in row)<<(256*i) for i,row in enumerate(rows))
        packed,count=re.subn(rf"(?m)^(private def {name} : Nat := )0x[0-9a-f]+$",lambda m:m[1]+hex(board),packed)
        if count!=1: raise ValueError(f"Missing packed Lean fixture {name}")
    write(packed_file,packed)
    code_file = root / "DegreeSeed.lean"
    code = code_file.read_text(encoding="utf-8")
    rows = ",".join(hex(sum(a<<(8*i) for i,a in enumerate(row))) for row in keep9)
    code,count=re.subn(r"(?m)^def codes9 : Packed.Pages := #\[#\[.*\]\]$",f"def codes9 : Packed.Pages := #[#[{rows}]]",code)
    if count!=1: raise ValueError("Missing nine-block packed-row fixture")
    write(code_file,code)

if __name__=="__main__":
    prepare()

