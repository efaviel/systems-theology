"""Generate the small nine-point boundary and the three triangle-elimination rounds.

The input is the independent FCSearch nine-point catalogue at twelve blocks.
Select degree at least five, degree at most eight, and codegree at most three.
Remove two explicitly positive nine-point families. Membership of deficient
nine-point rows in the extracted boundary is a separate hypothesis. The
Lean certificates check the colors and the complete triangle elimination.
"""
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUT = HERE.parent / "FCSearch" / ".build" / "o9_12.txt"
WEIGHTS = HERE.parent / "FCDual" / "Weights9.txt"


def boundary():
    rows = []
    with INPUT.open() as stream:
        for line in stream:
            size, *row = map(int, line.split())
            if size != 12 or len(row) != size:
                raise ValueError("Expected twelve blocks")
            cols = [sum(1 << k for k, b in enumerate(row) if b >> j & 1) for j in range(9)]
            if not all(5 <= c.bit_count() <= 8 for c in cols):
                continue
            if any((a & b).bit_count() > 3 for j,a in enumerate(cols) for b in cols[:j]):
                continue
            rows.append(tuple(row))
    if len(set(rows)) != len(rows) or len(rows) != 512:
        raise ValueError("Unexpected screened data")
    return rows


def signature_grid(row):
    cols = [sum(1 << k for k,b in enumerate(row) if b >> j & 1) for j in range(9)]
    def sig(u,v):
        bs = [c & ~cols[u] for c in cols]
        root = bs[v]
        return (root.bit_count() << 180) + sum(
            1 << (4*(4*c.bit_count()+(c & root).bit_count()))
            for k,c in enumerate(bs) if k not in (u,v))
    return [0 if u == v else sig(u,v) for u in range(9) for v in range(9)]


def table(lean, name, numbers, width, page_size):
    pages = [sum(x << (width*j) for j,x in enumerate(numbers[i:i+page_size]))
             for i in range(0,len(numbers),page_size)]
    if any(x >= 1 << width for x in numbers):
        raise ValueError("Packed field overflows", name)

    def tree(lo, hi):
        if hi == lo + 1:
            return hex(pages[lo])
        pivot = (lo+hi)//2
        return f"(if i < {pivot*page_size} then {tree(lo,pivot)} else {tree(pivot,hi)})"

    lean.write(f"def {name} (i : Nat) : Nat :=\n  " +
               f"({tree(0,len(pages))} >>> ({width}*(i%{page_size}))) % 2^{width}\n\n")


def dictionary(values):
    # Displace residue classes into disjoint slots. Correctness for every
    # actual rooted color is checked again when each row is replayed.
    n = 3203
    for b in [499,503,509,521,523,541,547,557,563,569,571,577,587,593,599]:
        groups = [[] for _ in range(b)]
        for i,value in enumerate(values):
            groups[value%b].append((value%n,i))
        if any(len(set(x for x,_ in g)) != len(g) for g in groups):
            continue
        offset = [0]*b
        slots = [None]*n
        for g in sorted(range(b),key=lambda g:-len(groups[g])):
            for shift in range(n):
                indexes = [(s+shift)%n for s,_ in groups[g]]
                if all(slots[s] is None for s in indexes):
                    offset[g] = shift
                    for s,(_,i) in zip(indexes,groups[g]):
                        slots[s] = i
                    break
            else:
                raise ValueError("No displacement")
        return b,n,offset,[v or 0 for v in slots]
    raise ValueError("No separating modulus")


def write(rows):
    pos = []
    for line in WEIGHTS.read_text(encoding="utf-8-sig").splitlines():
        data = list(map(int,line.split()))
        if data[10] == 12 and tuple(data[11:]) in rows:
            pos.append(tuple(data[11:]))
    if len(pos) != 2:
        raise ArithmeticError("Unexpected positive rows")
    keep = [r for r in rows if r not in pos]
    grids = [signature_grid(r) for r in keep]
    values = sorted({v for g in grids for v in g})
    ids = {a:i for i,a in enumerate(values)}
    grids = [[ids[a] for a in grid] for grid in grids]
    live = set(range(len(keep)))
    cuts = {}
    graphs = []
    while live:
        graph = [set() for _ in values]
        for k in live:
            grid = grids[k]
            for i,j in permutations(range(9),2):
                graph[grid[9*i+j]].add(grid[9*j+i])
        rejected = []
        for k in sorted(live):
            grid = grids[k]
            for i,j in permutations(range(9),2):
                if not (graph[grid[9*i+j]] & graph[grid[9*j+i]]):
                    cuts[k] = (len(graphs),i,j)
                    rejected.append(k)
                    break
        if not rejected:
            raise ArithmeticError("Uneliminated rows", sorted(live))
        print("Round",len(graphs)+1,"eliminates",len(rejected),"of",len(live))
        live.difference_update(rejected)
        graphs.append([sum(1 << v for v in vs) for vs in graph])
    if len(graphs) != 3:
        raise ArithmeticError("Unexpected number of rounds")
    path = HERE / "ThreeData.lean"
    with path.open("w",encoding="utf-8",newline="\n") as f:
        f.write("import FCRegular.Triangle\n\n/-! Nine-point chart data. Generated by BuildThree.py. -/\n\n")
        f.write("namespace ThreeProblems.FCRegular.Three\n\nopen ThreeProblems.FCRegular.Triangle\n\n")
        f.write("set_option maxRecDepth 65536\n\n")
        b,n,offset,slots = dictionary(values)
        table(f,"shift",offset,12,32)
        table(f,"index",slots,12,32)
        f.write(f"def encode (x : Nat) : Nat := index ((x%{n}+shift (x%{b}))%{n})\n\n")
        for k, graph in enumerate(graphs):
            table(f,f"graph{k}",graph,len(values),8)
        for v in range(0,len(keep),25):
            data=[]
            for i in range(v,min(v+25,len(keep))):
                level,u,w=cuts[i]
                pack=sum(a<<(11*j) for j,a in enumerate(grids[i]))
                data.append("\u27e8["+ ",".join(map(str,keep[i])) + f"],{pack},{level},{u},{w}\u27e9")
            f.write(f"def part{v//25} : List Row := [\n  "+",\n  ".join(data)+"]\n\n")
        f.write("def rows : List Row := "+ " ++ ".join(f"part{i}" for i in range((len(keep)+24)//25))+"\n\n")
        f.write("end ThreeProblems.FCRegular.Three\n")
    print(len(rows),"nine-point rows,",len(keep),"candidates and",len(values),"rooted colors")


if __name__ == "__main__":
    write(boundary())
