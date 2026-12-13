import FCRegular.CoreBoundary

/-! Local checks for completing a nine-block pair core to ten blocks. -/

namespace ThreeProblems.FCRegular.Ten

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

set_option maxHeartbeats 2200000

def score (H : Blocks 8) := ∑ i : Fin 8,∑ j : Fin 8,2^codegree H i j

theorem score_rename (e : Equiv.Perm (Fin 8)) (H : Blocks 8) : score (rename e H)=score H := by
  symm
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  rw [codegree_rename]

structure SeedRow where
  blocks : List ℕ
  counts : ℕ
  cuts : ℕ

def cell (r : SeedRow) (i j : Fin 8) := (r.counts >>> (4*(8*i.val+j.val)))%16

def inc (a : ℕ) (i j : Fin 8) : ℕ := if a.testBit i && a.testBit j then 1 else 0

def mark (r : SeedRow) (a : ℕ) := (r.cuts >>> (9*a))%512
def left (w : ℕ) : Fin 8 := ⟨(w/8)%8,Nat.mod_lt _ (by decide)⟩
def right (w : ℕ) : Fin 8 := ⟨w%8,Nat.mod_lt _ (by decide)⟩

def swapScore (r : SeedRow) (a b : ℕ) : ℕ :=
  ∑ i : Fin 8,∑ j : Fin 8,2^(cell r i j+inc a i j-inc b i j)

def check (palette : ℕ) (r : SeedRow) (a : ℕ) : Bool :=
  if a∈r.blocks then true
  else let w:=mark r a
       if w<64 then
         let i:=left w
         let j:=right w
         decide ((if i=j then 8 else 7)<cell r i j+inc a i j)
       else let b:=w-64
            decide (b∈r.blocks) && !palette.testBit (swapScore r a b)

def closed (palette : ℕ) (r : SeedRow) : Bool :=
  decide (∀ i j,cell r i j=codegree (unpack 8 r.blocks) i j) &&
    palette.testBit (score (unpack 8 r.blocks)) && FCExact.Eight.blocks.all (check palette r)

private theorem pair_insert (H : Blocks 8) (a : ℕ) (fresh : maskSet 8 a ∉ H) (i j : Fin 8) :
    codegree (insert (maskSet 8 a) H) i j = codegree H i j+inc a i j := by
  simp only [codegree,Finset.filter_filter,Finset.card_filter,Finset.sum_insert fresh]
  simp only [inc,mem_maskSet,Bool.and_eq_true]
  omega

private theorem pair_erase (H : Blocks 8) (b : ℕ) (hb : maskSet 8 b ∈ H) (i j : Fin 8) :
    codegree (H.erase (maskSet 8 b)) i j = codegree H i j-inc b i j := by
  have eq := pair_insert (H.erase (maskSet 8 b)) b (Finset.notMem_erase _ _) i j
  rw [Finset.insert_erase hb] at eq
  omega

private theorem score_swap (r : SeedRow) (a b : ℕ)
    (raw : ∀ i j,cell r i j=codegree (unpack 8 r.blocks) i j)
    (fresh : maskSet 8 a ∉ unpack 8 r.blocks) (hb : b ∈ r.blocks) :
    score ((insert (maskSet 8 a) (unpack 8 r.blocks)).erase (maskSet 8 b)) = swapScore r a b := by
  have inside : maskSet 8 b ∈ insert (maskSet 8 a) (unpack 8 r.blocks) :=
    Finset.mem_insert_of_mem (mem_maskFamily.mpr ⟨b,hb,rfl⟩)
  simp only [score,swapScore,pair_erase _ _ inside,pair_insert _ _ fresh,raw]

theorem rejects {palette : ℕ} {r : SeedRow} (ok : closed palette r = true) {a : ℕ}
    (ha : a ∈ FCExact.Eight.blocks) (fresh : maskSet 8 a ∉ unpack 8 r.blocks) :
    (let H := insert (maskSet 8 a) (unpack 8 r.blocks)
     ∀ i j,codegree H i j ≤ if i=j then 8 else 7) →
    (let H := insert (maskSet 8 a) (unpack 8 r.blocks)
     ∀ b ∈ H,palette.testBit (score (H.erase b))=true) → False := by
  intro limits family
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have num : a ∉ r.blocks := fun h => fresh (mem_maskFamily.mpr ⟨a,h,rfl⟩)
  have test := ok.2 a ha
  rw [check,ite_eq_right num] at test
  dsimp only at test
  split at test
  · have more := of_decide_eq_true test
    have lim := limits (left (mark r a)) (right (mark r a))
    rw [pair_insert _ _ fresh,←ok.1.1] at lim
    omega
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
    have hm : maskSet 8 (mark r a-64) ∈ insert (maskSet 8 a) (unpack 8 r.blocks) :=
      Finset.mem_insert_of_mem (mem_maskFamily.mpr ⟨_,test.1,rfl⟩)
    have h := family _ hm
    rw [score_swap r a _ ok.1.1 fresh test.1] at h
    rw [test.2] at h
    contradiction

#print axioms rejects

end ThreeProblems.FCRegular.Ten
