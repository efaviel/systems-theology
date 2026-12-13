"""Encode the common-core orbit tables and their pointwise replay."""

from pathlib import Path

from Emit import balance
from Generate import HERE,list_nat


def records(name):
    return [list(map(int,l.split())) for l in (HERE/".build"/"double"/name).read_text().splitlines()]


def array(rows):
    return "#["+ ",\n  ".join(rows)+"]"


def data():
    raw=records("orbits.txt"); os=[]
    for row in raw:
        it=iter(row);items=[]
        for _ in range(next(it)):
            n=next(it);items.append(tuple(next(it) for _ in range(n)))
        assert next(it,None) is None
        os.append(items)
    actions=records("actions.txt");tr=records("transports.txt")
    vals=lambda records,bits:[sum(v<<(bits*j) for j,v in enumerate(r[1:])) for r in records]
    fixed=[sorted({(v-1)//8192 for v in r[1:] if v and (v-1)//8192!=0x6543210}) for r in tr]
    s="""import FCNineCover.OrbitCheck
import FCNineCover.Ranges

/-! # Seven-point orbit data for the common core of two deletions -/

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

"""
    for h,items in enumerate(os):
        s+=f"private def orbit{h} : Array (List Nat) := "+array([list_nat(r) for r in items])+"\n"
    s+="\nprivate def orbitTable : Array (Array (List Nat)) := #["+ ",".join(f"orbit{i}" for i in range(len(os)))+"]\n"
    s+="\nprivate def imageData : Array Nat := "+array(list(map(hex,vals(actions,9))))+"\n"
    s+="\nprivate def transportData : Array Nat := "+array(list(map(hex,vals(tr,40))))+"\n"
    s+="\nprivate def fixedData : Array (Array Nat) := "+array(["#"+list_nat(g) for g in fixed])+"\n"
    s+="""
def orbitAt (core : Nat) : Array (List Nat) := orbitTable[core]?.getD #[]
def fixedAt (i : Nat) : Array Nat := fixedData[i]?.getD #[]
def markAt (i : Nat) : Mark := marks[i]?.getD default
def groupAt (core : Nat) : Array Nat := groups[core]?.getD #[]
def imageDataAt (i : Nat) : Nat := imageData[i]?.getD 0
def transportWord (i j : Nat) : Nat := ((transportData[i]?.getD 0) >>> (40*j)) % 2^40

def markOK (i : Nat) : Bool :=
  let m:=markAt i
  let C:=m.blocks cores
  decide (m.core<cores.size) && (masksOK C && (masksOK m.marked &&
    (checkStabilizer C m.marked (fixedAt i) &&
      (decide (16<C.length+2*m.marked.length) ||
       checkImages m.marked (orbitAt m.core) (groupAt m.core) (imageDataAt i)))))

def transportsOK (i : Nat) : Bool :=
  let m:=markAt i
  let C:=m.blocks cores
  let os:=orbitAt m.core
  (List.range os.size).all fun j =>
    let X:=os[j]?.getD []
    masksOK X && (decide (m.marked.length<X.length ∨ 16<C.length+m.marked.length+X.length) ||
      checkTransport i X (fixedAt i) (transportWord i j))

theorem mark_length : marks.size=350 := by decide +kernel

end ThreeProblems.FCNineCover.Double
"""
    (HERE/"OrbitData.lean").write_text(s,encoding="utf-8",newline="\n")
    sizes=[r[0] + sum(v!=0 for v in t[1:]) for r,t in zip(actions,tr)]
    work=[[]];weight=0
    for i,n in enumerate(sizes):
        if work[-1] and weight+n>2000:
            work.append([]);weight=0
        work[-1].append(i);weight+=n
    return work


def chunks(work):
    fragments = {}
    for k,group in enumerate(work):
        s="""import FCNineCover.OrbitData

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

"""
        for name,func in [('mark','markOK'),('move','transportsOK')]:
            names=[]
            for j in range(0,len(group),2):
                a=group[j];n=min(2,len(group)-j)
                nm=f'{name}Check{a}';names.append(nm)
                s+=f'private theorem {nm} : NumRange (fun i => {func} i = true) {a} {n} :=\n  range_of_check (by decide +kernel)\n'
            pr=balance(names,lambda l,r:f'({l}.join {r})')
            s+=f'\ntheorem {name}Part{k} : NumRange (fun i => {func} i=true) {group[0]} {len(group)} :=\n  {pr}\n\n'
        fragments[k] = s+'end ThreeProblems.FCNineCover.Double\n'
        if k in (0,12):
            (HERE/f'OrbitPart{k}.lean').write_text(s+'end ThreeProblems.FCNineCover.Double\n',encoding='utf-8',newline='\n')
    s="\n".join(f'import FCNineCover.OrbitPart{k}' for k in range(len(work)))+'\n\nnamespace ThreeProblems.FCNineCover.Double\n'
    for name,func in [('mark','markOK'),('move','transportsOK')]:
        pr=balance([f'{name}Part{k}' for k in range(len(work))],lambda l,r:f'({l}.join {r})')
        s+=f'\ntheorem {name}Complete : NumRange (fun i => {func} i=true) 0 350 :=\n  {pr}\n'
    (HERE/'OrbitComplete.lean').write_text(s+'\nend ThreeProblems.FCNineCover.Double\n',encoding='utf-8',newline='\n')
    groups=[[1,2,3,4],[5,6,7,8],[9,10,11]]
    raw={k:fragments[k] for part in groups for k in part}
    for b,part in enumerate(groups,1):
        header='import FCNineCover.OrbitData\n'
        if b>1:header+=f'import FCNineCover.OrbitPart{b-1}\n'
        code=header+'\n'+'\n'.join(raw[k][raw[k].index('namespace ThreeProblems.FCNineCover.Double'):] for k in part)
        (HERE/f'OrbitPart{b}.lean').write_text(code,encoding='utf-8',newline='\n')
    p=HERE/'OrbitComplete.lean'
    s=p.read_text(encoding='utf-8')
    s='\n'.join(f'import FCNineCover.OrbitPart{k}' for k in (0,3,12))+s[s.index('\n\nnamespace'):]
    p.write_text(s,encoding='utf-8',newline='\n')
    print('units',len(work),'marks per unit',[len(g) for g in work])


if __name__=='__main__':
    chunks(data())
