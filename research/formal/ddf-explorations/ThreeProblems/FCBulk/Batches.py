"""Build vector packets and emit compact Lean certificates for exact catalogue rows."""

from collections import Counter, defaultdict
import argparse
import ctypes
import gzip
import json
import sys
import time
from pathlib import Path

sys.dont_write_bytecode=True
from Factor import BASE, HERE, WORK, action, factor, read_subject
from FastMetadata import declarations, root_value


def quantity(n, vals, root=None, family_word=None):
    if not vals:
        return "0"
    ordered=sorted(vals.items())
    if min(vals)<0 or max(vals)>=1<<n or any(not (0<v<65536) for _,v in ordered):
        raise ValueError("quantity outside checked range")
    packed=sum((i+(v<<n))<<((n+16)*j) for j,(i,v) in enumerate(ordered))
    if root is not None:
        width,rows=root
        if family_word is not None:
            return f"(rootWitness% {width} {rows} {family_word:#x} {n} {len(ordered)} {packed:#x})"
        return f"(rowAmounts% {width} {rows} {n} {len(ordered)} {packed:#x})"
    return f"(amounts% {n} {len(ordered)} {packed:#x})"


def numbers(xs):
    return "["+",".join(map(str,xs))+"]"


def words(ws):
    width=max(w.bit_length() for w in ws)
    value=sum(w<<(width*i) for i,w in enumerate(ws))
    return f"(transfers% {width} {len(ws)} {value:#x})"

def signed_row(size,value):
    if not value:
        return "0"
    vals=[]
    base=1<<40
    work=value
    for i in range(size):
        lane=work&(base-1)
        if lane>=base//2:
            lane-=base
        vals.append(2*lane if lane>=0 else -2*lane-1)
        work=(work-lane)>>40
    if work:
        raise ValueError("snapshot does not fit the ground set")
    width=max(v.bit_length() for v in vals)
    packet=sum(v<<(width*i) for i,v in enumerate(vals))
    return f"(signedRow% {size} {width} {packet:#x})"


def produce(cert,namespace,cutoff=3,matrix=False,piece_budget=0,checkpoint=False,cache_roots=False):
    if cache_roots and not (matrix and piece_budget and checkpoint):
        raise ValueError("cached roots require bounded checkpointed matrix proofs")
    n=cert["n"]
    N=1<<n
    tree,_=factor(cert)
    family=cert["family"]
    family_word=sum(g<<(n*q) for q,g in enumerate(family))
    groups=[action(n,x) for x in cert["group"]]
    defs=[]
    counts=Counter()
    frames={}
    perm_index={id(p):j for j,p in enumerate(groups)}
    prices=[1<<(40*i) for i in range(N)]
    seed=root_value(n,cert["weights"])
    cap=1<<(16+n)
    def go(nd,yes,no,group,depth,value,bound):
        incoming=(sum(1<<i for i in yes),sum(1<<i for i in no),[perm_index[id(p)] for p in group],value,bound)
        for wd in nd.moves:
            a=wd%N;u=wd//N%N;k=wd//N//N;b=u if k%2 else a|u
            licensed=(a in no or b in yes) if k%2 else (u in yes or u in family)
            if not licensed:
                raise ValueError("unlicensed move in factored transport")
            value+=(k//2)*(prices[a]-prices[b])
        buckets=defaultdict(list)
        fix={False:[],True:[]}
        for wd in nd.moves:
            a=wd%N; u=wd//N%N; k=wd//N//N; tag=k%2; r=k//2
            if tag:
                present=a not in no
                if present and u not in yes:
                    raise ValueError("unlicensed fixed transfer")
                fix[present].append((a,u,r,wd))
            else:
                buckets[u].append((a,r,wd))
        packets=[]
        root_packet=None
        root_witness=None
        scalar=[]
        if matrix:
            roots={g:idx for idx,g in enumerate(family)}
            combined=Counter()
            for g,rows in buckets.items():
                if g in roots:
                    for a,r,_ in rows:
                        combined[roots[g]*N+a]+=r
            if len(combined)>=cutoff and max(combined.values())<65536:
                for g in family:
                    buckets.pop(g,None)
                address_bits=n+(len(family)-1).bit_length()
                if cache_roots:
                    root_witness=quantity(address_bits,combined,(n,len(family)),family_word)
                    root_packet="cached"
                else:
                    root_packet=f"(.roots {quantity(address_bits,combined,(n,len(family)))})"
                bound+=len(family)*cap
                counts["matrices"]+=1
        for g,rows in sorted(buckets.items()):
            f=Counter()
            for a,r,wd in rows:
                f[a]+=r
            if len(rows)>=cutoff and max(f.values())<65536:
                packets.append(f"(.join {g} {quantity(n,f)})")
                counts["joins"]+=1
            else:
                scalar.extend(wd for _,_,wd in rows)
        for present,rows in fix.items():
            f=Counter()
            h=Counter()
            for a,b,r,wd in rows:
                f[a]+=r
                h[b]+=r
            if len(rows)>=cutoff and max([0,*f.values(),*h.values()])<65536:
                keys=sorted(h if present else f)
                packets.append(f"(.fixed {str(present).lower()} {numbers(keys)} {quantity(n,f)} {quantity(n,h)})")
                counts["fixed"]+=1
            else:
                scalar.extend(wd for _,_,_,wd in rows)
        bound+=len(packets)*cap + sum(wd//(2*N*N) for wd in scalar)
        if scalar:
            packets.append(f"(.scalar {words(scalar)})")
            counts["scalar"]+=len(scalar)
        if nd.token:
            s=nd.token-1
            orbit={p[s] for p in group}
            incl=go(nd.left,yes|{s},no,[p for p in group if p[s]==s],depth+1,value,bound)
            excl=go(nd.right,yes,no|orbit,[p for p in group if all(p[t] in orbit for t in orbit)],depth+1,value,bound)
            term=f"(.split {s} {incl} {excl})"
        else:
            if value or bound >= 1<<40:
                raise ValueError("factored leaf did not close within its radix bound")
            term="(.leaf ())"
        if packets:
            wordseq="["+",".join(packets)+"]"
            term="(.update "+("(.moves "+wordseq+")" if matrix else wordseq)+" "+term+")"
        if root_packet:
            term=f"(.update {root_packet} {term})"
        if piece_budget:
            updates=[]
            if root_packet:
                updates.append(root_packet)
            if packets:
                updates.append("(.moves ["+",".join(packets)+"])")
            work=2+len(scalar)+2*len(packets)+(len(family) if root_packet else 0)
            frames[id(nd)]=(incoming,updates,work,value,bound,root_witness,packets)
            return ""
        if depth and not depth%3 and nd.token:
            nm=f"part{len(defs)}"
            defs.append(f"private def {nm} : {'MatrixTree' if matrix else 'PacketTree'} :=\n  {term}\n")
            return nm
        return term
    term=go(tree,set(),set(),groups,0,seed,sum(cert["weights"]))
    header=f"""import FCBulk.{'CachedRoots' if cache_roots else 'CheckedNodes' if checkpoint else ('MatrixPieces' if piece_budget else ('MatrixPackets' if matrix else 'PacketData'))}

namespace {namespace}

open ThreeProblems.FCBulk
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def generators : List Nat := {numbers(family)}
private def weights : List Nat := {numbers(cert["weights"])}
private def group : List Nat := {numbers(cert["group"])}

{declarations(n,cert["weights"],cert["group"])}
"""
    matrix_defs=""
    if matrix:
        matrix_defs=f"""private def basis : Array Nat := #{numbers(family)}
private def basisGen (i : Nat) : Nat := basis[i]?.getD 0
private def masks : Array Nat := generatorMasks% {n} {len(family)} {family_word:#x}
private def config : RootMatrix := ⟨{n}, {len(family)}, basisGen, fun i => masks[i]?.getD 0⟩
"""
    if piece_budget:
        if not matrix:
            raise ValueError("bounded packets require the combined checker")
        machine_name="cachedMachine" if cache_roots else "checkpointMachine" if checkpoint else "matrixMachine"
        matrix_defs+=f"private abbrev machine := {machine_name} config generators permutationWord\n"
        cuts=set()
        def separate(nd):
            own=frames[id(nd)][2]
            if not nd.token:
                return own
            lengths=[(separate(ch),ch) for ch in (nd.left,nd.right)]
            size=own+sum(z for z,_ in lengths)
            for z,ch in sorted(lengths,key=lambda e:-e[0]):
                if size>piece_budget:
                    cuts.add(id(ch))
                    size-=z-1
            return size
        separate(tree)
        pieces=[]
        def write(nd):
            state,updates,_,outval,outbound,witness,extra=frames[id(nd)]
            if nd.token:
                body=f"(.split {nd.token-1} {write(nd.left)} {write(nd.right)})"
            else:
                body="(.leaf ())"
            if cache_roots:
                if updates:
                    roots=f"(some {witness})" if witness else "none"
                    body=f"(.update ⟨{roots},["+ ",".join(extra)+f"],⟨{signed_row(N,outval)},{outbound}⟩⟩ {body})"
            elif checkpoint:
                if updates:
                    body="(.update ⟨["+",".join(updates)+f"], ⟨{signed_row(N,outval)},{outbound}⟩⟩ {body})"
            else:
                for change in reversed(updates):
                    body=f"(.update {change} {body})"
            if nd is tree or id(nd) in cuts:
                i=len(pieces)
                yes,no,grp,val,bd=state
                valtext=hex(val) if val>=0 else "(-"+hex(-val)+")"
                pieces.append(f"""private def c{i} : ThreeProblems.FCDual.Residual.Decisions := ⟨{hex(yes)},{hex(no)}⟩
private def g{i} : List Nat := {numbers(grp)}
private def b{i} : Balance := ⟨{valtext},{bd}⟩
private def p{i} : FCPositive.Piece machine := {body}
private theorem h{i} : machine.accept p{i}.full c{i} g{i} b{i} = true :=
  FCPositive.Piece.sound _ (by decide +kernel)
""")
                return f"(.boundary p{i}.full c{i} g{i} b{i} h{i})"
            return body
        write(tree)
        i=len(pieces)-1
        finish=f"""theorem positive :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily {n} generators) :=
  {'cached_forces' if cache_roots else 'checkpoint_forces' if checkpoint else 'matrixOfPieces'} (c := config) (w := weights) (group := indices) (codes := permutationCode)
    (tables := permutationWord) (seed := b{i}) (by decide +kernel) h{i}

#print axioms positive
end {namespace}
"""
        counts["pieces"]=len(pieces)
        return "\n".join([header,matrix_defs,*pieces,finish]),counts
    forcing=(
        "matrix_forces (c := config) (w := weights) (group := indices) (codes := permutationCode)\n"
        "    (tables := permutationWord) (root := rootBalance) (tr := certificate) (by decide +kernel) (by decide +kernel)"
        if matrix else
        "packet_forces (w := weights) (group := indices) (codes := permutationCode)\n"
        "    (tables := permutationWord) (root := rootBalance) (tr := certificate) (by decide +kernel)")
    tail=f"""{matrix_defs}
private def certificate : {'MatrixTree' if matrix else 'PacketTree'} :=
  {term}

theorem positive :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily {n} generators) :=
  {forcing}

#print axioms positive

end {namespace}
"""
    return "\n".join([header,*defs,tail]), counts


if __name__=="__main__":
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row",type=int,nargs="*",default=[])
    parser.add_argument("--first",type=int)
    parser.add_argument("--last",type=int)
    parser.add_argument("--cutoff",type=int,default=3)
    parser.add_argument("--emit",action="store_true")
    parser.add_argument("--matrix",action="store_true")
    parser.add_argument("--pieces",type=int,default=0)
    parser.add_argument("--checkpoints",action="store_true")
    parser.add_argument("--cached-roots",action="store_true")
    args=parser.parse_args()
    ids=args.row
    if args.first is not None:
        ids+=list(range(args.first,args.last+1))
    for i in ids:
        if i in (1,1284):
            continue
        name=f"{'Matrix' if args.matrix else 'Batch'}{i:04d}"
        start=time.monotonic()
        code,counts=produce(read_subject(WORK/"trees"/f"{i:04d}.json.gz"),"FCBulk."+name,args.cutoff,args.matrix,args.pieces,args.checkpoints or args.cached_roots,args.cached_roots)
        if args.emit:
            (HERE/(name+".lean")).write_text(code,encoding="utf-8")
        else:
            dest=WORK/"batches"/(name+".lean.gz")
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(gzip.compress(code.encode("utf-8"),compresslevel=1,mtime=0))
        print(i,*[counts[k] for k in ("matrices","joins","fixed","scalar")],len(code),round(time.monotonic()-start,3),flush=True)
