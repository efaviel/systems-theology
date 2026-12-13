"""Render packed marked-vertex certificates from SmallWitness's coverage rows."""
from collections import defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
from sys import argv

ROOT = Path(__file__).resolve().parent
WORK = ROOT/".build"
SWAPS = list(combinations(range(8), 2))

def action_word(raw):
    if raw % 4 == 3:
        return raw
    fields = raw >> 16
    src_to_target = [(fields >> (4*i)) & 15 for i in range(8)]
    dest = [src_to_target.index(i) for i in range(8)]
    current = list(range(8))
    buf = []
    for i in range(8):
        if current[i] != dest[i]:
            a,b = sorted((current[i],dest[i]))
            buf.append(1 + SWAPS.index((a,b)))
            current = [b if j == a else a if j == b else j for j in current]
    assert current == dest and len(buf) <= 7
    return (sum(a << (5*i) for i,a in enumerate(buf)) << 16) | (raw % 65536)

def vec(xs):
    return "#[" + ",".join(map(str,xs)) + "]"

def pack(values):
    if len(values) < 4:
        return "[" + ",".join(map(str,values)) + "]"
    assert all(0 <= w < 1 << 58 for w in values)
    blob = sum(w << (58*i) for i,w in enumerate(values))
    return f"words58 {len(values)} 0x{blob:x}"

def preamble(m):
    return f"""import FCExact.SmallCoverage
import FCExact.EightData{m}

namespace ThreeProblems.FCExact.Eight.S{m}
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0
"""

def render(m,k,b,entries,packets=None):
    base = f"((Seven.keep{k}[{b}]?).getD [])"
    proof = f"(b7 : Bad7) (b8 : Bad8) : Row {m} {m-k} Eight.codes{m} {base}"
    by = defaultdict(list)
    for u,w in entries:
        if packets is None:
            w = action_word(w)
        if not u:
            assert m == k
            return (f"private theorem empty{k}_{b} : SmallCoverage.accepts Eight.codes{m} {m} 0 {base} 0 {w} := by decide +kernel\n"
                    f"theorem row{k}_{b} {proof} :=\n  SmallCoverage.checked_empty b7 b8 empty{k}_{b}\n")
        j = u.bit_length()-1
        by[u^(1<<j)].append((j, w))
    keys = sorted(by)
    sz = max(2,3*len(keys)+1)
    while any(sz % j == 0 for j in range(2,isqrt(sz)+1)): sz += 1
    slots = [0]*sz
    fuel = 1
    for pos,u in enumerate(keys):
        at = u%sz
        probe = 1
        while slots[at]:
            at = (at+1)%sz
            probe += 1
        slots[at] = pos+1
        fuel = max(fuel,probe)
    cells = []
    for u in keys:
        es = sorted(by[u])
        mask = sum(1<<j for j,_ in es)
        cells.append((f"⟨{u},{mask},{pack([(w<<6)+j for j,w in es])}⟩",len(es)))
    pieces = [[]]
    size = 0
    for c,n in cells:
        if n+size > 192 and pieces[-1]:
            pieces.append([])
            size = 0
        pieces[-1].append(c)
        size += n
    cid = f"t{k}_{b}"
    check = f"(genericCheckCell (SmallCoverage.accepts Eight.codes{m} {m} {m-k} {base}))"
    if packets is not None:
        check=f"(genericCheckCell (SmallPackets.accepts {m} {m-k} Eight.codes{m} {base} {packets}))"
    out = []
    names = []
    for j,part in enumerate(pieces):
        nm = f"{cid}c{j}"
        names.append(nm)
        out.append(f"private def {nm} : Array Cell := {vec(part)}")
        out.append(f"private theorem {nm}_ok : {nm}.toList.all {check} := by decide +kernel")
    cells_term=names[-1]
    proof_term=names[-1]+"_ok"
    for name in reversed(names[:-1]):
        cells_term=f"{name} ++ ({cells_term})"
        proof_term=f"Bool.and_eq_true_iff.mpr ⟨{name}_ok, {proof_term}⟩"
    out.append(f"private def {cid} : Table := ⟨{cells_term},{vec(slots)},{fuel}⟩")
    checked=f"private theorem checks{k}_{b} : {cid}.cells.toList.all {check} :="
    if len(names)==1:
        out.append(checked+f" {proof_term}")
    else:
        out.append(checked+f" by\n  simp only [{cid},Array.toList_append,List.all_append]\n  exact {proof_term}")
    out.append(f"private theorem exhaust{k}_{b} : scan {cid} {m-k} 0 [0] :=\n  (scanStrict_eq 35 {cid} {m-k} 0 [0]).symm.trans (by decide +kernel)")
    call=f"SmallCoverage.checked_row {cid}" if packets is None else f"SmallPackets.row_checked {cid} {packets}"
    out.append(f"theorem row{k}_{b} {proof} :=\n  {call} b7 b8 checks{k}_{b} exhaust{k}_{b}\n")
    return "\n\n".join(out)

def render_batched(m,k,b,entries):
    from BulkGenerate import network
    if k==m:
        return render(m,k,b,entries)
    # Sorting similar permutations together also yields empty selector gates.
    cases=sorted(((w>>16,u,w) for u,w in entries if w%4!=3))
    locations={}
    out=[]
    group=[]
    label=f"p{k}_{b}"
    base=f"((Seven.keep{k}[{b}]?).getD [])"
    for start in range(0,len(cases),128):
        packet=cases[start:start+128]
        pid=f"{label}v{len(group)}"
        for i,(_,u,w) in enumerate(packet):
            locations[u]=(start+i)*4
        flags=network([w for _,_,w in packet])
        arr=vec([hex((u<<16)+(w&65535)) for _,u,w in packet])
        ctrl="["+",".join(hex(x) for x in flags)+"]"
        out.append(f"private def {pid} : BulkBits.Packet := ⟨{arr},{ctrl}⟩")
        out.append(f"private theorem {pid}_ok : {pid}.check {base} (SmallPackets.proposed {m} Eight.codes{m}) := by decide +kernel")
        out.append(f"private theorem {pid}_refs : {pid}.items.toList.all (fun e => SmallPackets.permitted {m} Eight.codes{m} (BulkBits.ref e)) := by decide +kernel")
        group.append(f"⟨{pid},{pid}_ok,{pid}_refs⟩")
    out.append(f"private def {label} : Array (SmallPackets.Checked {m} Eight.codes{m} {base}) := "+vec(group))
    recoded=[(u,w if w%4==3 else locations[u]) for u,w in entries]
    out.append(render(m,k,b,recoded,label))
    return "\n\n".join(out)

def source(m):
    items = {}
    with (WORK/f"small{m}-selected.txt").open() as f:
        for line in f:
            k,b,n = map(int,line.split())
            items[k,b] = [tuple(map(int,next(f).split())) for _ in range(n)]
    return items

def write(m,k,b,entries):
    path = ROOT/f"EightSmall{m}_{k}_{b:03}.lean"
    path.write_text(preamble(m)+"\n"+render(m,k,b,entries)+f"\nend ThreeProblems.FCExact.Eight.S{m}\n",encoding="utf-8")


def write_when_changed(path, text):
    if not path.is_file() or path.read_text(encoding="utf-8") != text:
        path.write_text(text, encoding="utf-8")

def generate_layer(m,k,records,batched=False):
    if k == m or (m == 8 and k == 7):
        batched = False
    items=list(records.items())
    assert [j for j,_ in items]==list(range(len(items)))
    chunks=[]
    group=[]
    size=0
    for b,es in items:
        if group and (size+len(es)>1150 or len(group)>=12):
            chunks.append(group)
            group=[];size=0
        group.append((b,es));size+=len(es)
    if group:chunks.append(group)
    units=[]
    for c,chunk in enumerate(chunks):
        name=f"Eight{'Packet' if batched else 'Batch'}{m}_{k}_{c:03}"
        units.append(name)
        header=preamble(m)
        if batched:header=header.replace("import FCExact.SmallCoverage","import FCExact.BulkSmall")
        make=render_batched if batched else render
        content=[header,*(make(m,k,b,es) for b,es in chunk),f"end ThreeProblems.FCExact.Eight.S{m}"]
        write_when_changed(ROOT/f"{name}.lean","\n\n".join(content)+"\n")
    top=f"EightGroup{m}_{k}"
    common="namespace ThreeProblems.FCExact.Eight.S"+str(m)+"\nopen ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight\nset_option maxRecDepth 131072\nset_option maxHeartbeats 0"
    head=[*(f"import FCExact.{u}" for u in units),common]
    subjects=",\n  ".join(f"⟨((Seven.keep{k}[{b}]?).getD []),row{k}_{b}⟩" for b,_ in items)
    head.append(f"private def subjects : List (BaseResult {m} {m-k} Eight.codes{m}) := [{subjects}]")
    head.append(f"theorem complete{k} (b7 : Bad7) (b8 : Bad8) : Good {m} {k} Eight.codes{m} Seven.keep{k} :=\n  complete_layer Seven.keep{k} subjects (by decide +kernel) (by decide +kernel) b7 b8")
    head.append(f"end ThreeProblems.FCExact.Eight.S{m}")
    write_when_changed(ROOT/f"{top}.lean","\n\n".join(head)+"\n")
    return [*units,top]

def generate_all(m,batched=False):
    grouped=defaultdict(dict)
    for (k,b),es in source(m).items():grouped[k][b]=es
    units=[]
    for k,rows in sorted(grouped.items()): units.extend(generate_layer(m,k,rows,batched))
    ks=list(sorted(grouped))
    part=f"EightCover{m}"
    lines=["import FCExact.SmallReduction", "import FCExact.Seven",*(f"import FCExact.EightGroup{m}_{k}" for k in ks)]
    lines+=["namespace ThreeProblems.FCExact.Eight",
           "open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSeedEight"]
    first=" ".join(f"(Seven.covers{k} b7)" for k in ks)
    second=" ".join(f"(S{m}.complete{k} b7 b8)" for k in ks)
    lines.append(f"theorem coversSmall{m} (b7 : Bad7) (b8 : Bad8) : Covers 8 {m} keep{m}.toList :=\n  reduce_small{m} {first}\n    {second}")
    lines+= [f"#print axioms coversSmall{m}","end ThreeProblems.FCExact.Eight"]
    write_when_changed(ROOT/f"{part}.lean","\n\n".join(lines)+"\n")
    units.append(part)
    (WORK/f"small{m}-modules.txt").write_text("\n".join(units)+"\n",encoding="utf-8")

def prepare_inputs():
    import sys
    sys.dont_write_bytecode=True
    from verify import build,run,prepare
    prepare()
    build("foundation")
    run("foundation")
    build("augment")
    build("SmallWitness")
    build("SmallReduce")
    for m in (7,8):
        run("augment",8,m)
        run("SmallWitness",m)
        run("SmallReduce",f"small{m}-bounded.txt",f"small{m}-selected.txt",m)

if __name__ == "__main__":
    if len(argv)==5 and argv[1]=="--batch":
        m,k,b=map(int,argv[2:])
        hdr=preamble(m).replace("import FCExact.SmallCoverage","import FCExact.BulkSmall")
        text=hdr+"\n"+render_batched(m,k,b,source(m)[k,b])+f"\nend ThreeProblems.FCExact.Eight.S{m}\n"
        (ROOT/f"EightBulk{m}_{k}_{b:03}.lean").write_text(text,encoding="utf-8")
    elif argv[1:]==["--prepare"]:
        prepare_inputs()
    elif len(argv)==3 and argv[1] in ("--all","--bulk-all") and argv[2] in ("7","8"):
        generate_all(int(argv[2]),argv[1]=="--bulk-all")
    elif len(argv)==4:
        m,k,b=map(int,argv[1:])
        write(m,k,b,source(m)[k,b])
    else:
        raise SystemExit("Use --prepare, --all 7, --all 8, or target baseLength baseIndex")
