"""Emit independently checked, bounded pieces for a collection of catalogue rows."""

import argparse
import sys

sys.dont_write_bytecode=True
from Factor import HERE,BASE,WORK,action,factor,read_subject,load_subjects
from GeneratePieces import analyze, code_moves, lit, ls
from FastMetadata import image_table


def export_row(i,limit):
    cert=read_subject(WORK/"trees"/f"{i:04d}.json.gz")
    n=cert["n"]
    tree,counts=factor(cert)
    nodes=[]
    def flat(nd):
        nodes.append([nd.token,nd.moves])
        if nd.token:
            flat(nd.left)
            flat(nd.right)
    flat(tree)
    perms=[]
    for c in cert["group"]:
        inv=[(c>>(4*k))&15 for k in range(n)]
        perms.append([inv.index(k) for k in range(n)])
    d=dict(n=n,weights=cert["weights"],family=cert["family"],permutations=perms,nodes=nodes)
    parts=analyze(d,limit)
    group=cert["group"]
    namespace=f"FCBulk.Checked{i:04d}"
    source=[f"""namespace {namespace}

open FCPositive ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def generators : List Nat := {ls(d["family"])}
private def weights : List Nat := {ls(d["weights"])}
private def codes : Array Nat := #{ls(group)}
private def tabs : Array Nat := #{ls(image_table(n,p) for p in group)}
private def code (i : Nat) := codes[i]?.getD 0
private def table (i : Nat) := tabs[i]?.getD 0
private abbrev machine := signedTableMachine {n} generators table
"""]
    def body(nd,top):
        if nd is not top and nd.cut:
            j=nd.index
            return f"(.boundary p{j}.full c{j} g{j} b{j} h{j})"
        if nd.token<0:
            term=body(nd.children[0],top)
        elif nd.token:
            term=f"(.split {nd.token-1} {body(nd.children[0],top)} {body(nd.children[1],top)})"
        else:
            term="(.leaf ())"
        if nd.moves:
            term=f"(.update {code_moves(nd.moves)} {term})"
        return term
    for j,nd in enumerate(parts):
        yes,no,gr,v,bd=nd.incoming
        source.append(f"""private def c{j} : Decisions := ⟨{hex(yes)}, {hex(no)}⟩
private def g{j} : List Nat := {ls(gr)}
private def b{j} : Balance := ⟨{lit(v)}, {bd}⟩
private def p{j} : Piece machine := {body(nd,nd)}
private theorem h{j} : machine.accept p{j}.full c{j} g{j} b{j} = true :=
  Piece.sound _ (by decide +kernel)
""")
    j=len(parts)-1
    source.append(f"""theorem positive : ¬HasDeficientExtension (maskFamily {n} generators) :=
  transferPositive (w := weights) (group := List.range {len(group)}) (codes := code) (tables := table)
    (seed := b{j}) (by decide +kernel) h{j}

#print axioms positive
end {namespace}
""")
    return "\n".join(source)


def export(name,ids,budget):
    code="""import FCPositive.Signed

set_option maxRecDepth 200000
set_option maxHeartbeats 0

"""+ "\n".join(export_row(i,budget) for i in ids)
    dest=HERE/(name+".lean")
    dest.write_text(code,encoding="utf-8")
    print(name,ids,dest.stat().st_size,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--name",required=True)
    parser.add_argument("--row",type=int,nargs="+",required=True)
    parser.add_argument("--budget",type=int,default=2200)
    opts=parser.parse_args()
    export(opts.name,opts.row,opts.budget)
