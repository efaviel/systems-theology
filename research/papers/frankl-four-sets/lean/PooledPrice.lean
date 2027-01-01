import CommonPrice

namespace PaperSeven.Common
open Finset

structure Pool where
  d : Table
  W : Nat
  core : List Nat
  bad : List (List Nat)
  loss : Nat
  donor : Nat
  fallback : Nat
  donors : Nat

def first : Pool := ⟨FM1,42,[1],[[1,2,3],[1,2,4],[1,3,4]],84,252,462,1⟩
def second : Pool := ⟨FM2,56,[1,2],[[1,2,3],[1,2,4],[1,2,5]],112,126,483,3⟩
def third : Pool := ⟨FM3,154,[1],[[1,3,4]],308,1218,1435,1⟩

def incl (L M : List Nat) : Prop := ∀ v ∈ L, v ∈ M

instance (L M : List Nat) : Decidable (incl L M) := by
  unfold incl
  infer_instance

def Pool.pointCheck (p : Pool) (L : List Nat) : Bool :=
  let a := 5 * p.W * quoteSum p.d.ts (fun v => decide (v ∈ L))
  let b := 21 * p.d.ts.length * (L.map p.d.w).sum
  decide ((∀ t ∈ p.d.ts, t.i ∈ L → t.j ∈ L → t.k ∈ L → L.length ≤ 3) →
    (a ≤ b ∨ ∃ B ∈ p.bad, incl B L ∧ incl L B) ∧ a ≤ b + p.loss ∧
    (0 < L.length → ¬incl p.core L → a + p.fallback ≤ b) ∧
    (incl p.core L → incl L p.core → a + p.donor ≤ b))

def Pool.checks (p : Pool) : Bool :=
  decide (0 < p.W ∧ p.loss < 5 * p.W ∧
    p.bad.length * p.loss ≤ p.fallback ∧
    p.bad.length * p.loss ≤ p.donors * p.donor ∧
    p.d.labels.Nodup ∧ (∀ t ∈ p.d.ts, t.weight p.d.w ≤ p.W)) &&
  p.d.labels.sublists.all p.pointCheck

def Pool.guarantee (p : Pool) : Prop :=
  0 < p.W ∧ p.loss < 5 * p.W ∧ p.bad.length * p.loss ≤ p.fallback ∧
  p.bad.length * p.loss ≤ p.donors * p.donor ∧
  (∀ t ∈ p.d.ts, (∑ j ∈ t.points, p.d.w j) ≤ p.W) ∧
  ∀ S : Finset Nat, (∀ v ∈ S, v ∈ p.d.labels) → feasible p.d.ts S →
    let a := 5 * p.W * score p.d.ts S
    let b := 21 * p.d.ts.length * ∑ j ∈ S, p.d.w j
    (a ≤ b ∨ ∃ B ∈ p.bad, B.toFinset = S) ∧ a ≤ b + p.loss ∧
    (S.Nonempty → ¬p.core.toFinset ⊆ S → a + p.fallback ≤ b) ∧
    (S = p.core.toFinset → a + p.donor ≤ b)

theorem incl_iff {A B : List Nat} : incl A B ↔ A.toFinset ⊆ B.toFinset := by
  simp [incl,Finset.subset_iff]

theorem Pool.sound {p : Pool} {lo hi cap : Nat} (h : p.d.certified lo hi cap)
    (ok : p.checks = true) : p.guarantee := by
  unfold checks at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨numbers,hall⟩ := ok
  obtain ⟨hw,hl,hf,hd,hn,ht⟩ := of_decide_eq_true numbers
  refine ⟨hw,hl,hf,hd,fun t hm => ?_,?_⟩
  · rw [← Triangle.weight_eq (h.2.2.2.1 t hm)]
    exact ht t hm
  intro S hs ha
  let L := p.d.labels.filter (fun v => decide (v ∈ S))
  have sub : L.Sublist p.d.labels := List.filter_sublist
  have nd := sub.nodup hn
  have eq : L.toFinset = S := by
    ext v
    simp [L]
    exact fun hv => hs v hv
  have hold := List.all_eq_true.mp hall L (List.mem_sublists.mpr sub)
  unfold pointCheck at hold
  have hL := of_decide_eq_true hold
  have hem : ∀ t ∈ p.d.ts, t.i ∈ L → t.j ∈ L → t.k ∈ L → L.length ≤ 3 := by
    intro t hm i j k
    have hts : t.points ⊆ S := by
      rw [← eq]
      intro v hv
      simp only [Triangle.points,mem_insert,mem_singleton] at hv
      apply List.mem_toFinset.mpr
      rcases hv with rfl | rfl | rfl <;> assumption
    have steq : S = t.points :=
      Finset.Subset.antisymm (by_contra fun hn' => ha t hm ⟨hts,hn'⟩) hts
    obtain ⟨hij,hjk,_⟩ := h.2.2.2.1 t hm
    rw [← List.toFinset_card_of_nodup nd, eq, steq]
    simp [Triangle.points,ne_of_lt hij,ne_of_lt hjk,ne_of_lt (lt_trans hij hjk)]
  have mask : view S = (fun v => decide (v ∈ L)) := by
    funext v
    simp [← eq,view]
  dsimp only
  rw [exact_score h,mask,← eq,List.sum_toFinset _ nd]
  obtain ⟨cases',loss',fall',donor'⟩ := hL hem
  refine ⟨?_,loss',?_,?_⟩
  · rcases cases' with yes | ⟨B,hb,h₁,h₂⟩
    · exact Or.inl yes
    · exact Or.inr ⟨B,hb,Subset.antisymm (incl_iff.mp h₁) (incl_iff.mp h₂)⟩
  · intro ne hmiss
    have hpos := Finset.card_pos.mpr ne
    rw [List.toFinset_card_of_nodup nd] at hpos
    exact fall' hpos (fun q => hmiss (incl_iff.mp q))
  · intro same
    exact donor' (incl_iff.mpr (le_of_eq same.symm)) (incl_iff.mpr (le_of_eq same))

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem m1 : first.guarantee := Pool.sound FM1_full (by decide +kernel)
theorem m2 : second.guarantee := Pool.sound FM2_full (by decide +kernel)
theorem m3 : third.guarantee := Pool.sound FM3_full (by decide +kernel)
theorem allPooled : first.guarantee ∧ second.guarantee ∧ third.guarantee := ⟨m1,m2,m3⟩

#print axioms allPooled
end PaperSeven.Common
