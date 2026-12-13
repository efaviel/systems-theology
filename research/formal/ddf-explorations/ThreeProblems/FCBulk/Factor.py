"""Factor feasible leaf transports into nonnegative implications on a shared tree.

Each transfer reduces every admissible cut's weighted share by a nonnegative
quantity. The leaves cancel the score of every vertex exactly. The solver and
this preparation program have no authority in the Lean checker.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
import gzip
import json
from pathlib import Path
import sys

if __package__ is None:
    sys.dont_write_bytecode = True
from Collect import BASE, HERE, WORK, encode_flow, load_subjects


@dataclass
class Branch:
    token: int
    moves: dict
    left: object = None
    right: object = None


def action(n, code):
    return [sum(((s >> ((code >> (4*i)) & 15)) & 1) << i for i in range(n))
            for s in range(1 << n)]


def decode(n, word):
    size = 1 << n
    amount = (word >> 6) & 255
    source = (word >> 16) & (size-1)
    steps = word & 63
    word >>= 16+n
    for _ in range(steps):
        g = word & (size-1)
        reverse = (word >> n) & 1
        word >>= n+1
        if reverse:
            a = word & (size-1)
            word >>= n
            if a | g != source:
                raise ValueError("invalid reverse implication")
            yield a, source, -amount
            source = a
        else:
            yield source, source | g, amount
            source |= g
    if word:
        raise ValueError("extra packed path data")


def match(residual, flows, yes, no):
    # A forced-absent source or forced-present destination always allows a move.
    positives = [i for i,v in enumerate(residual) if v > 0]
    positives.sort(key=lambda i: i not in yes)
    negatives = [i for i,v in enumerate(residual) if v < 0]
    negatives.sort(key=lambda i: i in no)
    j = 0
    for a in negatives:
        while residual[a]:
            b = positives[j]
            if a not in no and b not in yes:
                raise ValueError("stable cut has an uncovered negative contribution")
            value = min(-residual[a], residual[b])
            flows[a,b] = flows.get((a,b),0) + value
            residual[a] += value
            residual[b] -= value
            if not residual[b]:
                j += 1
    if j != len(positives):
        raise ValueError("terminal flows do not clear all scores")


def factor(cert):
    n = cert["n"]
    size = 1 << n
    family = set(cert["family"])
    w = cert["weights"]
    baseline = [sum(v if s >> i & 1 else -v for i,v in enumerate(w)) for s in range(size)]
    actions = [action(n,c) for c in cert["group"]]
    nodes = iter(cert["tree"])
    stats = Counter()

    def witness(a, b, yes, no):
        if a in no or b in yes:
            return b, 1
        for g in family:
            if a | g == b:
                return g, 0
        for g in yes:
            if a | g == b:
                return g, 0
        return None

    def visit(inherited, yes, no, group):
        token, paths = next(nodes)
        flows = inherited.copy()
        for word in paths:
            for a,b,v in decode(n,word):
                if a == b:
                    continue
                val = flows.get((a,b),0)+v
                if val < 0:
                    raise ValueError("negative internal transport")
                if val:
                    flows[a,b] = val
                else:
                    del flows[a,b]
        if not token:
            residual = baseline.copy()
            for (a,b), v in flows.items():
                residual[a] += v
                residual[b] -= v
            match(residual,flows,yes,no)
            stats["leaves"] += 1
            return Branch(0, flows), yes, no
        s = token-1
        o = frozenset(p[s] for p in group)
        left, ly, ln = visit(flows, yes | {s}, no, [p for p in group if p[s]==s])
        right, ry, rn = visit(flows, yes, no | o, [p for p in group if all(p[t] in o for t in o)])
        shared = {}
        for key,v in left.moves.items():
            amount = min(v,right.moves.get(key,0))
            if amount and witness(*key,yes,no) is not None:
                shared[key] = amount
        for child,cy,cn in [(left,ly,ln),(right,ry,rn)]:
            for key,v in shared.items():
                rem = child.moves[key]-v
                if rem:
                    child.moves[key] = rem
                else:
                    del child.moves[key]
            child.moves = pack(child.moves,cy,cn)
        return Branch(token,shared,left,right), yes,no

    def pack(moves, yes,no):
        result = []
        for (a,b),r in sorted(moves.items()):
            u,tag = witness(a,b,yes,no)
            result.append(a + size*u + size*size*(tag+2*r))
        stats["transfers"] += len(result)
        return result

    tree,yes,no = visit({},frozenset(),frozenset(),actions)
    if next(nodes,None) is not None:
        raise ValueError("trailing tree nodes")
    tree.moves = pack(tree.moves,yes,no)
    return tree, stats


def lean(tree,n,family,weights,group,namespace):
    def nums(data):
        return "["+",".join(hex(x) for x in data)+"]"
    blocks = []
    def go(node,depth):
        if node.token:
            term = f"(.split {node.token-1} {go(node.left,depth+1)} {go(node.right,depth+1)})"
        else:
            term = "(.leaf ())"
        if node.moves:
            term = f"(.update {nums(node.moves)} {term})"
        if depth%4==0 and depth>0 and node.token:
            name = f"part{len(blocks)}"
            blocks.append(f"private def {name} : TransferTree :=\n  {term}\n")
            return name
        return term
    treepart = go(tree,0)
    blocks.insert(0,f"""import FCBulk.Transfer

namespace {namespace}

open ThreeProblems.FCBulk

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def generators : List Nat := {nums(family)}
def weights : List Nat := {nums(weights)}
def group : List Nat := {nums(group)}
""")
    blocks.append(f"""def tree : TransferTree :=
  {treepart}

theorem positive :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily {n} generators) :=
  transfer_forces (w := weights) (group := group) (tr := tree) (by decide +kernel)

#print axioms positive

end {namespace}
""")
    return "\n".join(blocks)


def read_subject(path, family=None):
    blob = path.read_bytes()
    if blob.startswith(b"\x1f\x8b"):
        blob = gzip.decompress(blob)
    cert = json.loads(blob)
    if "nodes" in cert:
        cert = encode_flow(cert["n"],family or cert["family"],cert["weights"],cert)
    return cert


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row",type=int,nargs="+",default=[])
    parser.add_argument("--input",type=Path)
    parser.add_argument("--emit",action="store_true")
    parser.add_argument("--name")
    args=parser.parse_args()
    inputs=[]
    if args.input:
        inputs.append((args.input,args.name or args.input.stem))
    for row in args.row:
        path=WORK/"trees"/f"{row:04d}.json.gz"
        if row in (1,1284) and not path.exists():
            path=BASE/"FCDual"/".build"/f"WeightCase{row:04d}"/"flow.json"
        inputs.append((path,f"Subject{row:04d}"))
    for path,name in inputs:
        cert=read_subject(path)
        tree,stats=factor(cert)
        code=lean(tree,cert["n"],cert["family"],cert["weights"],cert["group"],"FCBulk."+name)
        if args.emit:
            (HERE/(name+".lean")).write_text(code,encoding="utf-8")
        print(name,dict(stats),"bytes",len(code),flush=True)
