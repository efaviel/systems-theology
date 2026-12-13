import FCDeletePair.Restore

/-! Seven old vertices remain after deleting the two marked vertices.
The two-mark blocks correspond to the 21 ordinary edges on these vertices. -/

namespace ThreeProblems.FCDeficit

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDual ThreeProblems.FCDeletePair Finset

/-- Every admissible two-mark completion of the given three pieces is FC. -/
def Safe (C Y X : Family (Fin 7)) : Prop :=
  ∀ W : Family (Fin 7), (∀ w ∈ W, w.card=2) →
    C.card + Y.card + X.card + W.card = 16 →
    (∀ i : Fin 7, 16-(C.card+X.card) ≤ vertexDegree (pairFamily C Y X W) i.castSucc.castSucc) →
    ¬HasDeficientExtension (pairFamily C Y X W)

def edges : Array Nat := #[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

def edgeMask (j : Fin 21) : Nat := edges[j.val]?.getD 0

abbrev edgeSet (j : Fin 21) : Finset (Fin 7) := maskSet 7 (edgeMask j)

def indices (u : Nat) : Finset (Fin 21) := univ.filter fun j => u.testBit j.val

def edgeList (u : Nat) : List Nat :=
  ((List.finRange 21).filter (fun j => u.testBit j.val)).map edgeMask

abbrev chosen (u : Nat) : Family (Fin 7) := unpack 7 (edgeList u)

theorem chosen_eq (u : Nat) : chosen u = (indices u).image edgeSet := by
  ext p
  simp [chosen,unpack,mem_maskFamily,edgeList,indices,edgeSet]

theorem indices_zero : indices 0 = ∅ := by ext j; simp [indices]

theorem indices_insert (u : Nat) (j : Fin 21) :
    indices (u ||| 2^j.val) = insert j (indices u) := by
  ext k
  simp only [indices,mem_filter,mem_univ,true_and,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_two_pow,decide_eq_true_eq,mem_insert]
  constructor
  · rintro (h|h)
    · exact Or.inr h
    · exact Or.inl (Fin.ext (by omega))
  · rintro (rfl|h)
    · exact Or.inr rfl
    · exact Or.inl h

theorem edge_injective : Function.Injective edgeSet := by
  have h : ∀ j k : Fin 21, edgeSet j = edgeSet k → j=k := by decide +kernel
  exact fun _ _ => h _ _

theorem all_edges : ∀ p : Finset (Fin 7), p.card=2 → ∃ j : Fin 21, edgeSet j=p := by
  decide +kernel

theorem represent (W : Family (Fin 7)) (two : ∀ p ∈ W, p.card=2) :
    ∃ S : Finset (Fin 21), S.image edgeSet = W ∧ S.card = W.card := by
  let S : Finset (Fin 21) := univ.filter fun j => edgeSet j ∈ W
  have eq : S.image edgeSet = W := by
    ext p
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro hp
      obtain ⟨j,e⟩ := all_edges p (two p hp)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,e ▸ hp⟩,e⟩
  exact ⟨S,eq,eq ▸ (card_image_of_injective S edge_injective).symm⟩

def hit (j : Fin 21) (i : Fin 7) : Nat := if (edgeMask j).testBit i.val then 1 else 0

def count (S : Finset (Fin 21)) (i : Fin 7) : Nat := ∑ j ∈ S, hit j i

theorem count_le (S : Finset (Fin 21)) (i : Fin 7) : count S i ≤ S.card := by
  calc
    _ ≤ ∑ _j ∈ S, 1 := sum_le_sum fun j _ => by unfold hit; split <;> decide
    _ = _ := by simp

theorem count_total (S : Finset (Fin 21)) : (∑ i, count S i) = 2*S.card := by
  have two : ∀ j : Fin 21, ∑ i : Fin 7, hit j i = 2 := by decide +kernel
  simp only [count]
  rw [sum_comm]
  simp [two,Nat.mul_comm]

theorem count_erase {S : Finset (Fin 21)} {j : Fin 21} (hj : j ∈ S) (i : Fin 7) :
    hit j i + count (S.erase j) i = count S i :=
  add_sum_erase S (fun k => hit k i) hj

theorem degree_edges (S : Finset (Fin 21)) (i : Fin 7) :
    vertexDegree (S.image edgeSet) i = count S i := by
  unfold vertexDegree
  rw [card_filter,sum_image (fun _ _ _ _ e => edge_injective e)]
  simp only [count,hit,edgeSet,mem_maskSet]

private theorem filter_restore {n : Nat} (B T : Family (Fin n)) (i : Fin n) :
    (restore B T).filter (fun b => i.castSucc ∈ b) =
      restore (B.filter (fun b => i ∈ b)) (T.filter (fun b => i ∈ b)) := by
  unfold restore
  rw [filter_union,filter_image,filter_image]
  congr 2
  · ext s
    simp [oldBlock]
  · ext s
    simp [markedBlock,oldBlock,Fin.castSucc_ne_last]

theorem degree_restore {n : Nat} (B T : Family (Fin n)) (i : Fin n) :
    vertexDegree (restore B T) i.castSucc = vertexDegree B i + vertexDegree T i := by
  change ((restore B T).filter _).card = _
  rw [filter_restore,restore_card]
  rfl

theorem degree_pair (C Y X W : Family (Fin 7)) (i : Fin 7) :
    vertexDegree (pairFamily C Y X W) i.castSucc.castSucc =
      vertexDegree C i + vertexDegree Y i + vertexDegree X i + vertexDegree W i := by
  simp only [pairFamily,degree_restore]
  omega

def listOk (R : List Nat) : Bool := decide R.Nodup && R.all (fun a => decide (a<128))

def column (R : List Nat) (i : Fin 7) := (R.filter (fun a => a.testBit i.val)).length

private theorem small_mask_inj {a b : Nat} (ha : a<128) (hb : b<128) (eq : maskSet 7 a=maskSet 7 b) : a=b := by
  have e : (⟨a,ha⟩ : Fin (2^7)) = ⟨b,hb⟩ := (maskSet_bijective 7).injective eq
  exact congrArg Fin.val e

theorem list_card {R : List Nat} (ok : listOk R) : (unpack 7 R).card = R.length := by
  obtain ⟨nd,bd⟩ := Bool.and_eq_true_iff.mp ok
  have small (b : Nat) (hb : b ∈ R) : b<128 := of_decide_eq_true (List.all_eq_true.mp bd b hb)
  change (R.toFinset.image (maskSet 7)).card = _
  rw [card_image_of_injOn (fun a ha b hb eq => small_mask_inj (small _ (List.mem_toFinset.mp ha))
    (small _ (List.mem_toFinset.mp hb)) eq)]
  exact List.toFinset_card_of_nodup (of_decide_eq_true nd)

theorem list_degree {R : List Nat} (ok : listOk R) (i : Fin 7) :
    vertexDegree (unpack 7 R) i = column R i := by
  let A := R.filter fun a => a.testBit i.val
  have hA : (unpack 7 R).filter (fun p => i ∈ p) = unpack 7 A := by
    ext p
    simp only [mem_filter,unpack,mem_maskFamily,A,List.mem_filter]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hh⟩
      exact ⟨b,⟨hb,mem_maskSet.mp hh⟩,rfl⟩
    · rintro ⟨b,⟨hb,hh⟩,rfl⟩
      exact ⟨⟨b,hb,rfl⟩,mem_maskSet.mpr hh⟩
  have hcheck : listOk A := by
    obtain ⟨nd,bd⟩ := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ((of_decide_eq_true nd : R.Nodup).filter _),?_⟩
    exact List.all_eq_true.mpr fun b hb => List.all_eq_true.mp bd _ (List.mem_filter.mp hb).1
  unfold vertexDegree
  rw [hA]
  exact list_card hcheck

#print axioms degree_pair
#print axioms list_degree
#print axioms represent

end ThreeProblems.FCDeficit

