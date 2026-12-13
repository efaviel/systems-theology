"""Generate bounded, separately replayable kernel checks for deletion witnesses."""

from pathlib import Path

from Emit import balance
from Generate import HERE, list_nat


def emit():
    rows=[list(map(int,line.split())) for line in (HERE/'.build'/'double'/'cuts.txt').read_text().splitlines()]
    active=[j for j,r in enumerate(rows) if r[0]]
    s="""import FCNineCover.CutData
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

"""
    s+="private def activeCodes : Array Nat := #"+list_nat([16*i for i in active])+"\n"
    s+="""
def activeIndices : List Nat := activeCodes.toList.map (fun z => z/16)

private def accounted (i : Nat) : Bool :=
  (cutWords i).isEmpty || (findCut activeCodes i 16 0 activeCodes.size).isSome
"""
    names=[]
    for j in range(0,len(rows),128):
        n=min(128,len(rows)-j)
        nm=f'page{j//128}';names.append(nm)
        s+=f'\nprivate theorem {nm} : NumRange (fun i => accounted i=true) {j} {n} := range_of_check (by decide +kernel)\n'
    s+='\nprivate theorem allAccounted : NumRange (fun i => accounted i=true) 0 7955 :=\n  '+balance(names,lambda a,b:f'({a}.join {b})')+'\n'
    s+="""
theorem active_of_word {i w : Nat} (bound : i<7955) (hw : w∈cutWords i) : i∈activeIndices := by
  have h := allAccounted i (by omega) bound
  have ne : (cutWords i).isEmpty=false := Array.isEmpty_eq_false_iff_exists_mem.mpr ⟨w,hw⟩
  simp only [accounted,ne,Bool.false_or] at h
  cases hn : findCut activeCodes i 16 0 activeCodes.size with
  | none => simp [hn] at h
  | some v =>
    obtain ⟨hv,eq⟩ := findCut_mem hn
    exact List.mem_map.mpr ⟨v,by simpa using hv,eq⟩

end ThreeProblems.FCNineCover.Double
"""
    (HERE/'LeafIndex.lean').write_text(s,encoding='utf-8',newline='\n')
    parts=[[]];score=0
    for i in active:
        n=rows[i][0]
        if parts[-1] and score+n>1000:
            parts.append([]);score=0
        parts[-1].append(i);score+=n
    fragments = {}
    for k,l in enumerate(parts):
        s="""import FCNineCover.DoubleCutsCore
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000
"""
        fast=k not in (0,1,8)
        if fast:s=s.replace("import FCNineCover.DoubleCutsCore","import FCNineCover.FastLeaf")
        proofs=[]
        for i in l:
            n=rows[i][0];names=[]
            for z in range(0,n,24):
                length=min(24,n-z)
                nm=f'words{i}_{z}';names.append(nm)
                proof="words_of_fast (by decide +kernel)" if fast else "by decide +kernel"
                s+=f'\nprivate theorem {nm} : ((cutWords {i}).toList.drop {z} |>.take {length}).all (wordCheck {i}) := {proof}\n' 
            s+=f'\nprivate theorem checked{i} : ValidWords {i} :=\n  '+balance(names,lambda a,b:f'(all_join {a} {b})')+'\n'
            proofs.append(f'(AllOn.one checked{i})')
        s+=f'\ntheorem cutPart{k} : AllOn ValidWords {list_nat(l)} :=\n  '+balance(proofs,lambda a,b:f'({a}.join {b})')+'\n'
        fragments[k] = s+'\nend ThreeProblems.FCNineCover.Double\n'
        if k in (0,1,8):
            (HERE/f'CutPart{k}.lean').write_text(s+'\nend ThreeProblems.FCNineCover.Double\n',encoding='utf-8',newline='\n')
    s='import FCNineCover.LeafIndex\n'+'\n'.join(f'import FCNineCover.CutPart{k}' for k in range(len(parts)))
    s+="""

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDeficit ThreeProblems.FCDeletePair

set_option maxRecDepth 131072

private theorem allActive : AllOn ValidWords activeIndices :=
  """+balance([f'cutPart{k}' for k in range(len(parts))],lambda a,b:f'({a}.join {b})')+"""

private theorem allChecked (i : Nat) (bound : i<7955) : ValidWords i := by
  by_cases h : (cutWords i).isEmpty
  · simp [ValidWords,Array.empty_of_isEmpty h]
  · obtain ⟨w,hw⟩ := Array.isEmpty_eq_false_iff_exists_mem.mp (Bool.eq_false_iff.mpr h)
    exact allActive i (active_of_word bound hw)

theorem cut_mem_sound (cov : ∀ k, 9≤k → k≤11 → Covers 8 k (baseRows k).toList)
    {i j : Nat} {X : List Nat} {m : Mark} (range : i<7955)
    (hi : pairAt i=some (j,X)) (hm : marks[j]?=some m) (u : Nat) (h : cut i u) :
    ¬HasDeficientExtension (pairFamily (unpack 7 (m.blocks cores)) (unpack 7 m.marked)
      (unpack 7 X) (chosen u)) :=
  cut_mem_sound_of_checks allChecked cov range hi hm u h

#print axioms cut_mem_sound

end ThreeProblems.FCNineCover.Double
"""
    (HERE/'DoubleCuts.lean').write_text(s,encoding='utf-8',newline='\n')
    batches=[[2,3,4,5],[6,7],[9,10],[11,12,13]]
    for b,units in enumerate(batches):
        texts=[fragments[k] for k in units]
        head='import FCNineCover.FastLeaf\nimport FCNineCover.Ranges\n\n'
        content=head+'\n'.join(t[t.index('namespace ThreeProblems.FCNineCover.Double'):] for t in texts)
        (HERE/f'CutBatch{b}.lean').write_text(content,encoding='utf-8',newline='\n')
    p=HERE/'DoubleCuts.lean'
    s=p.read_text(encoding='utf-8')
    start=s.index('import FCNineCover.CutPart0')
    stop=s.index('\n\nnamespace',start)
    inputs=[f'CutPart{k}' for k in (0,1,8)]+[f'CutBatch{b}' for b in range(len(batches))]
    s=s[:start]+'\n'.join('import FCNineCover.'+f for f in inputs)+s[stop:]
    p.write_text(s,encoding='utf-8',newline='\n')
    print('cut units',len(parts),'sizes',[sum(rows[i][0] for i in b) for b in parts])

if __name__=='__main__':emit()

