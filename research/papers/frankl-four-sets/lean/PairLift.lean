import PairSeed
import OrderedSize

open Paper7Threshold.Ordered

namespace Paper7Threshold.Pairs

noncomputable section
variable {n m : ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- First remove X through the two anchors, then remove A through B and Y.
    The tail is arbitrary subject to its own certificate. -/
theorem lift (p : Prefix n) {G : Blocks (n-4)} (proof : Certificate G) :
    Certificate (make p G) := by
  obtain ⟨a,b,ab,anchorsEq⟩ := Finset.card_eq_two.mp (anchorCard p)
  obtain ⟨x,y,xy,tipsEq⟩ := Finset.card_eq_two.mp (tipCard p)
  have inA : a ∈ anchors p := by rw [anchorsEq]; simp
  have inX : x ∈ tips p := by rw [tipsEq]; simp
  have inY : y ∈ tips p := by rw [tipsEq]; simp
  have xa := away p inX
  have ya := away p inY
  let K := (make p G).filter fun s => x ∉ s
  refine Certificate.step (H := K) (x := x) (T := insert x (anchors p))
    (Finset.mem_insert_self ..) ?_ ?_ ?_ ?_
  · rw [Finset.card_insert_of_notMem xa,anchorCard]
  · intro s hs hx
    have top := onPrefix hs (fun d => Finset.disjoint_left.mp d hx (Finset.mem_union_right _ inX))
    exact Finset.insert_subset hx top.2.1
  · exact fun _ hs no => Finset.mem_filter.mpr ⟨hs,no⟩
  have tail : Certificate (G.map (tailSet p)) := mapped proof (tailLabel p)
  refine Certificate.step (x := a) (T := insert y (anchors p)) (Finset.mem_insert_of_mem inA)
    ?_ ?_ ?_ tail
  · rw [Finset.card_insert_of_notMem ya,anchorCard]
  · intro s hs ha
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hs
    have top := onPrefix mem (fun d => Finset.disjoint_left.mp d ha (Finset.mem_union_left _ inA))
    obtain ⟨t,ht,h⟩ := top.2.2
    rw [tipsEq] at ht
    obtain rfl|rfl := Finset.mem_insert.mp ht |>.imp_right Finset.mem_singleton.mp
    · exact (miss h).elim
    · exact Finset.insert_subset h top.2.1
  · intro s hs no
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hs).1 with hf|ht
    · exact (no ((frontMem.mp hf).2.1 inA)).elim
    · exact ht

/-- Exceptional seed 5678, i578, i678 for i in 1234, plus 1234 and 2346.
    Lean labels and the bits of each mask start at zero. -/
def eight : Blocks 8 :=
  PaperSeven.Lifting.blocks 8 [240,209,210,212,216,225,226,228,232,15,46]

theorem exceptional : Certificate eight := by
  let H := eight.filter fun s => 4 ∉ s
  let K := H.filter fun s => 6 ∉ s
  refine Certificate.step (x := 4) (T := {4,6,7}) (H := H) (by decide) (by decide)
    (by decide +kernel) (fun _ h m => Finset.mem_filter.mpr ⟨h,m⟩) ?_
  refine Certificate.step (x := 6) (T := {5,6,7}) (H := K) (by decide) (by decide)
    ?_ (fun _ h m => Finset.mem_filter.mpr ⟨h,m⟩) ?_
  · unfold H
    decide +kernel
  · refine Certificate.base {0,1,2,3,5,7} (by decide) ?_
    unfold K H
    decide +kernel

/-- A class strictly wider than the stated seed lists. An injection may
    relabel any intermediate family or add isolated labels. -/
inductive Built : {n : ℕ} → Blocks n → Prop
  | low {n : ℕ} (small : n ≤ 6) (G : Blocks n) : Built G
  | fixed {n : ℕ} {G : Blocks n} {a b : Fin n} (ne : a ≠ b)
      (contain : ∀ s ∈ G, a ∈ s ∧ b ∈ s) : Built G
  | special : Built eight
  | embed {m n : ℕ} {G : Blocks n} (e : Fin n ↪ Fin m) (old : Built G) :
      Built (G.map (send e))
  | ordered {n : ℕ} (p : Prefix n) {G : Blocks (n-4)} (old : Built G) :
      Built (make p G)

theorem cert {G : Blocks n} (h : Built G) : Certificate G := by
  induction h with
  | low small G =>
    exact Certificate.base Finset.univ (by rw [Finset.card_univ,Fintype.card_fin]; exact small)
      (fun _ _ => Finset.subset_univ _)
  | fixed ne contain => exact Certificate.fixed ne contain
  | special => exact exceptional
  | embed e _ ih => exact mapped ih e
  | ordered p _ ih => exact lift p ih

theorem weighted {G : Blocks n} (h : Built G) {w v : Weight n}
    (hw : Valid w) (hv : Valid v) (sub : Inside w G) (same : Same w v) : w = v :=
  recover (cert h) _ _ hw hv sub same

theorem subfamily {G A B : Blocks n} (h : Built G) (sub : A ⊆ G)
    (ua : ∀ s ∈ A, s.card = 4) (ub : ∀ s ∈ B, s.card = 4)
    (eq : ∀ x y, x ≠ y → pairCount A x y = pairCount B x y) : A = B :=
  simple (cert h) sub ua ub eq

#print axioms lift
#print axioms exceptional
#print axioms weighted
#print axioms subfamily

end
end Paper7Threshold.Pairs
