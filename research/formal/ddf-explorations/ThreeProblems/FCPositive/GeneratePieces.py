"""Emit bounded checked fragments for signed flow transfer trees."""
from __future__ import annotations
from argparse import ArgumentParser
from dataclasses import dataclass
import json
from pathlib import Path

BASE=Path(__file__).resolve().parent
BUILD=BASE/".build"
RADIX=40

def ls(xs):
    return "["+",".join(hex(x) for x in xs)+"]"

def lit(x):
    return hex(x) if x>=0 else "(-"+hex(-x)+")"

def permcode(p):
    return sum(p.index(i) << (4*i) for i in range(len(p)))

@dataclass
class Node:
    token: int
    moves: list[int]
    children: list["Node"]
    cut: bool = False
    index: int = -1
    incoming: tuple | None = None

def unpack(it, limit):
    token,moves = next(it)
    children = [unpack(it,limit),unpack(it,limit)] if token else []
    # Split unusually long updates, including the root, into bounded pieces.
    if len(moves)>limit:
        leaf=Node(token,[],children)
        for offset in range(((len(moves)-1)//limit)*limit,-1,-limit):
            block=moves[offset:offset+limit]
            if not leaf.moves:
                leaf.moves=block
            else:
                leaf=Node(-1,block,[leaf])
        return leaf
    return Node(token,moves,children)

def cut(node,limit):
    own=2+len(node.moves)
    child_sizes=[cut(ch,limit) for ch in node.children]
    budget=own+sum(child_sizes)
    for j in sorted(range(len(child_sizes)),key=child_sizes.__getitem__,reverse=True):
        if budget<=limit: break
        node.children[j].cut=True
        budget-=child_sizes[j]-1
    return budget

def analyze(d,limit):
    n=d["n"]; N=2**n;w=d["weights"]
    perm=[[sum(1<<j for i,j in enumerate(p) if s>>i&1) for s in range(N)]
          for p in d["permutations"]]
    prices=[1<<(RADIX*s) for s in range(N)]
    q=[sum(x if s>>j&1 else -x for j,x in enumerate(w)) for s in range(N)]
    start=sum(a*b for a,b in zip(prices,q)),sum(map(abs,q))
    it=iter(d["nodes"])
    root=unpack(it,limit)
    assert next(it,None) is None
    cut(root,limit)
    parts=[]
    gens=set(d["family"])
    def go(nd,yes,no,grp,value,bound):
        if nd.cut or nd is root:
            nd.incoming=(yes,no,grp,value,bound)
        for x in nd.moves:
            k,r=divmod(x,N)
            h,u=divmod(k,N)
            amount,tag=divmod(h,2)
            b=u if tag else r|u
            assert 0<amount and 0<=r<N and 0<=b<N
            assert (no>>r&1 or yes>>b&1) if tag else (u in gens or yes>>u&1)
            value+=amount*(prices[r]-prices[b])
            bound+=amount
        if nd.token<0:
            go(nd.children[0],yes,no,grp,value,bound)
        elif nd.token==0:
            assert value==0 and bound<1<<RADIX
        else:
            s=nd.token-1
            o={perm[p][s] for p in grp}
            go(nd.children[0],yes|1<<s,no,[p for p in grp if perm[p][s]==s],value,bound)
            go(nd.children[1],yes,no|sum(1<<t for t in o),
               [p for p in grp if all(perm[p][t] in o for t in o)],value,bound)
        if nd.cut or nd is root:
            nd.index=len(parts)
            parts.append(nd)
    go(root,0,0,list(range(len(perm))),*start)
    return parts

def code_moves(moves):
    # Disclose length explicitly; the verifier checks true decoded transfers.
    if not moves: return ""
    width=max(x.bit_length() for x in moves)
    val=sum(x<<(width*i) for i,x in enumerate(moves))
    return f"(words {width} {len(moves)} {hex(val)})"

def generate(i,limit):
    data=BUILD/f"transfer{i:02d}.json"
    if not data.is_file():
        from Monotone import prepare
        prepare(i)
    d=json.loads(data.read_bytes())
    parts=analyze(d,limit)
    codes=[permcode(p) for p in d["permutations"]]
    n=d["n"]
    tables=[sum(sum(1<<j for i,j in enumerate(p) if s>>i&1) << (n*s)
                for s in range(2**n)) for p in d["permutations"]]
    ns=f"Transfer{i:02d}"
    L=[f"""import FCPositive.SignedCore
import FCPositive.Subjects

/-! Generated signed flow certificate for the nine-point pattern numbered {i}. -/

namespace FCPositive.{ns}

open ThreeProblems.FCBulk
open ThreeProblems.FCDual
open ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators := ninePatterns ({i} : Fin 13)
abbrev weights : List Nat := {ls(d["weights"])}
private def codeData : Array Nat := #{ls(codes)}
private def tableData : Array Nat := #{ls(tables)}
abbrev group : List Nat := List.range {len(codes)}
def code (i : Nat) := codeData[i]?.getD 0
def table (i : Nat) := tableData[i]?.getD 0
private abbrev m := signedTableMachine {d["n"]} generators table
"""]
    def body(nd,top):
        if nd is not top and nd.cut:
            j=nd.index
            return f"(.boundary piece{j}.full c{j} g{j} b{j} ok{j})"
        if nd.token<0:
            out=body(nd.children[0],top)
        elif nd.token==0:
            out="(.leaf ())"
        else:
            out=f"(.split {nd.token-1} {body(nd.children[0],top)} {body(nd.children[1],top)})"
        if nd.moves:
            out=f"(.update {code_moves(nd.moves)} {out})"
        return out
    for j,nd in enumerate(parts):
        yes,no,grp,val,bound=nd.incoming
        L.append(f"""private def c{j} : Decisions := ⟨{hex(yes)}, {hex(no)}⟩
private def g{j} : List Nat := {ls(grp)}
private def b{j} : Balance := ⟨{lit(val)}, {bound}⟩
private def piece{j} : Piece m :=
  {body(nd,nd)}
private theorem ok{j} : m.accept piece{j}.full c{j} g{j} b{j} = true :=
  Piece.sound _ (by decide +kernel)
""")
    j=len(parts)-1
    L.append(f"""def seed := b{j}
def certificate := piece{j}.full

theorem replayed : (signedTableMachine 9 generators table).accept certificate {{}} group seed = true :=
  ok{j}

end FCPositive.{ns}
""")
    dest=BASE/f"Fragment{i:02d}.lean"
    fragment="\n".join(L)
    statement=f"""import FCPositive.Signed
import FCPositive.Fragment{i:02d}

namespace FCPositive.{ns}

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem positive : ¬ HasDeficientExtension (maskFamily {n} generators) :=
  transferPositive (w := weights) (group := group) (codes := code) (tables := table) (seed := seed)
    (by decide +kernel) replayed

#print axioms positive

end FCPositive.{ns}
"""
    if i not in (4,9):
        # Join the signed proof with its data to avoid a separate instance
        # of the large shared environment for a single metadata obligation.
        claim=statement[statement.index("theorem positive"):statement.index("#print axioms positive")]
        fragment=fragment.replace("import FCPositive.SignedCore","import FCPositive.Signed")
        fragment=fragment.replace(f"end FCPositive.{ns}",claim+"#print axioms positive\n\n"+f"end FCPositive.{ns}")
        statement=None
    dest.write_text(fragment,encoding="utf-8")
    if statement is not None:
        (BASE/f"{ns}.lean").write_text(statement,encoding="utf-8")
    print(i,len(parts),dest.stat().st_size,flush=True)

if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--row",type=int,nargs="+",default=list(range(2,13)))
    p.add_argument("--budget",type=int,default=2500)
    args=p.parse_args()
    for i in args.row: generate(i,args.budget)

