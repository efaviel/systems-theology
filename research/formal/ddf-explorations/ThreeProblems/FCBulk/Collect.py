"""Prepare the exact masks and collect independently replayable tree certificates.

The source tables are the frozen input of FCExact/verify.py. Each output is a
concise, gzip-compressed canonical JSON certificate. Integer path words use
the checked FCPositive.Packed decoder. One below-normal worker searches a
catalogue in the same order as the public FCExact arrays.
"""

import argparse
import ctypes
from hashlib import sha256
import gzip
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
WORK = HERE / ".build"
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE / "FCPositive"))
sys.path.insert(0, str(BASE / "FCDual"))
from GeneratePacked import path_word, permutation_code
from PackWeights import checkout_guard, get_prover, job_rows

def load_subjects():
    catalogues = []
    for label in ("foundation", "supplement"):
        for line in job_rows(label):
            n, m, *data = map(int, line.split())
            family, weights = data[:m], data[m:]
            if len(weights) != n or any(g.bit_count() != 4 for g in family):
                raise ValueError("invalid four-set family")
            catalogues.append((n, family, weights))
    if len(catalogues) != 2699:
        raise ValueError("expected 2699 subjects")
    return catalogues

def encode_flow(n, family, weights, raw):
    if raw["n"] != n or raw["family"] != sorted(family) or raw["weights"] != weights:
        raise ValueError("wrong flow subject")
    def words(path):
        # The decoder reserves one byte for the integral augmentation amount.
        amount, *arcs = path
        while amount > 0:
            part = min(255, amount)
            yield path_word(n, [part, *arcs])
            amount -= part
    encoded = [
        [token, [word for path in paths for word in words(path)]]
        for token, paths in raw["nodes"]
    ]
    return dict(n=n, family=family, weights=weights,
                group=[permutation_code(p) for p in raw["permutations"]], tree=encoded)

def generate(subjects, first, last, modes):
    exe = get_prover(HERE, None)
    store = WORK / "trees"
    store.mkdir(parents=True,exist_ok=True)
    runtime = WORK / "search"
    runtime.mkdir(exist_ok=True)
    for i in range(first, last+1):
        dest = store / f"{i:04d}.json.gz"
        if dest.is_file():
            continue
        n, family, w = subjects[i-1]
        data = " ".join(map(str,[n,len(family),*family,*w]))
        started = time.monotonic()
        raw = runtime / "trace.json"
        choices = []
        for mode in modes:
            tree = runtime / f"mode{mode}.tree"
            proc = subprocess.run([exe,"search",tree,"1000000",str(mode)], input=data,
                                  text=True, capture_output=True)
            if proc.returncode==0 and proc.stdout.startswith("PASS "):
                choices.append((len(tree.read_bytes().splitlines()),mode,tree))
        if not choices:
            raise RuntimeError(f"no certificate for row {i}")
        nodes, mode, tree = min(choices)
        subprocess.run([exe,"trace",tree,raw], input=data,text=True,check=True,capture_output=True)
        cert = encode_flow(n, family, w, json.loads(raw.read_bytes()))
        blob = json.dumps(cert,separators=(",",":")).encode("ascii")
        zipped = gzip.compress(blob,compresslevel=1,mtime=0)
        tmp = dest.with_suffix(".tmp")
        tmp.write_bytes(zipped)
        tmp.replace(dest)
        hops = sum((v&63)+2 for token,paths in cert["tree"] for v in paths)
        print(i,mode,nodes,hops,len(blob),len(zipped),round(time.monotonic()-started,3),
              sha256(blob).hexdigest(),flush=True)

def supplement_table(subjects, destination):
    table=subjects[1283:]
    if len(table)!=1416 or any(n!=8 for n,a,w in table):
        raise ValueError("unexpected supplement")
    intro="""import FCExact.Catalogue

/-! # Eight-block positive subjects in FCExact/Weights8.txt order -/

namespace ThreeProblems.FCBulk

set_option maxRecDepth 200000

def supplement : Array (List Nat) := #[
"""
    data=",\n".join("  ["+",".join(map(str,a))+"]" for n,a,w in table)
    destination.write_text(intro+data+"\n]\n\nend ThreeProblems.FCBulk\n",encoding="utf-8")

if __name__=="__main__":
    checkout_guard()
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first",type=int,default=1)
    parser.add_argument("--last",type=int,default=2699)
    parser.add_argument("--modes",nargs="+",type=int,default=[4])
    parser.add_argument("--table",action="store_true")
    args=parser.parse_args()
    rows=load_subjects()
    if args.table:
        supplement_table(rows,HERE/"Supplement.lean")
    else:
        generate(rows,args.first,args.last,args.modes)
