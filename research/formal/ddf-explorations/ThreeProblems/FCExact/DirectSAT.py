"""Generate and trim SAT certificates for the direct twelve-block augmentation."""
from pathlib import Path
import argparse
import json
import subprocess

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"
CADICAL = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical.exe"


def records():
    numbers = iter(map(int, (WORK / "small12-bounded.txt").read_text().split()))
    for k in numbers:
        index, count = next(numbers), next(numbers)
        yield k, index, [(next(numbers), next(numbers)) for _ in range(count)]


def base_clauses(d, base):
    # Group zero counts all chosen triples. Each later group counts triples
    # containing one old point. Threshold fields fit in three bits.
    triples = [a for a in range(128) if a.bit_count()==3]
    result = []
    for group in range(8):
        lower = d if group==0 else max(0,d-sum(a>>(group-1)&1 for a in base))
        levels = lower + int(group==0)
        def atom(i,j):
            return 36 + 512*group + 8*i + j
        for j in range(1,levels+1):
            result.append([-atom(0,j)])
        for i in range(35):
            eligible = group==0 or triples[i]>>(group-1)&1
            for j in range(1,levels+1):
                result.append([-atom(i+1,j),atom(i,j)]+([i+1] if eligible else []))
                if j>1:
                    result.append([-atom(i+1,j),atom(i,j-1)])
                if group==0:
                    result.append([-atom(i,j),atom(i+1,j)])
                    result.append(([-atom(i,j-1)] if j>1 else [])+[-(i+1),atom(i+1,j)])
        if lower:
            result.append([atom(35,lower)])
        if group==0:
            result.append([-atom(35,levels)])
    return result


def key_clause(key):
    return [-(i+1) for i in range(35) if key >> i & 1]


def run_solver(path, clauses):
    cnf = path.with_suffix(".cnf")
    lr = path.with_suffix(".lrat")
    highest = max(abs(x) for c in clauses for x in c)
    cnf.write_text(f"p cnf {highest} {len(clauses)}\n" +
                   "".join(" ".join(map(str, c))+" 0\n" for c in clauses))
    p = subprocess.run([str(CADICAL), "--lrat", "--no-binary", "--no-elim",
                        "-q", str(cnf), str(lr)],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 20:
        raise ValueError((p.returncode, p.stdout))
    return lr


def core(lrat, originals):
    # Take the transitive dependencies of the final contradiction.
    needed = set()
    steps = []
    for line in lrat.read_text().splitlines():
        tokens = line.split()
        if len(tokens) < 2 or tokens[1] == "d":
            continue
        nums = list(map(int, tokens))
        split = nums.index(0, 1)
        clause, hints = nums[1:split], nums[split+1:-1]
        if any(h < 0 for h in hints):
            raise ValueError("The proof includes a RAT step")
        steps.append((nums[0], clause, hints))
        if not clause:
            needed.add(nums[0])
            break
    if not needed:
        raise ValueError("No empty clause")
    used_steps = []
    for cid, clause, hints in reversed(steps):
        if cid in needed:
            used_steps.append((cid, clause, hints))
            needed.update(hints)
    return {k-1 for k in needed if k<=originals}, used_steps[::-1]


def build(k, index, witnesses):
    d = 12-k
    old = sorted([list(map(int,line.split()[1:])) for line in (WORK/"n7.txt").read_text().splitlines()
                  if int(line.split()[0]) == k])
    pre = base_clauses(d,old[index])
    witnesses = [(u,w) for u,w in witnesses if w%4!=3]
    sub = list(range(len(witnesses)))
    key = f"{k}-{index:03d}"
    output = WORK / "direct12"
    output.mkdir(exist_ok=True)
    path = output / key
    # Re-solving on the previous core often removes additional generators.
    for _ in range(3):
        clauses = pre + [key_clause(witnesses[i][0]) for i in sub]
        source, steps = core(run_solver(path, clauses), len(clauses))
        new = [i for j, i in enumerate(sub) if len(pre)+j in source]
        if len(new) == len(sub):
            break
        sub = new
    # Ordinary LRAT IDs may skip removed lines. Reindex them densely.
    active = sub
    clauses = pre + [key_clause(witnesses[i][0]) for i in active]
    source, steps = core(run_solver(path, clauses), len(clauses))
    base_ids = sorted(i for i in source if i < len(pre))
    used = [j for j in range(len(active)) if len(pre)+j in source]
    required = base_ids + [len(pre)+j for j in used]
    remap = {i+1:j for j,i in enumerate(required,1)}
    reduced = []
    for _, (cid, c, hs) in enumerate(steps):
        remap[cid] = len(remap)+1
        reduced.append([c,[remap[h] for h in hs]])
    dest = output / (key+".json")
    dest.write_text(json.dumps(dict(d=d, base_ids=base_ids, witnesses=[witnesses[active[j]] for j in used], steps=reduced),
                               separators=(",",":")))
    print(key, len(witnesses), len(used), len(base_ids), len(reduced), sum(len(h) for c,h in reduced), flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--one",nargs=2,type=int)
    args=parser.parse_args()
    for k,i,ws in records():
        if args.one is None or args.one == [k,i]:
            build(k,i,ws)

