import DeckFork.ForkArmTables
import DeckFork.ForkTwoPoint

/-! A point observed strictly above the first branch but outside the future
of the second can replace one marker witness. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

local instance (priority := 1100) : DecidableEq ForkRoot := fun a b => Classical.propDecidable (a=b)

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

private def shapeProbe : Probe ForkRoot := fun E A =>
  if A 0 1 && A 0 2 && !E 1 2 && !A 1 2 && !A 2 1 then 1 else 0

def rightMark : Probe (ForkRoot ⊕ (Unit ⊕ Unit)) :=
  gate shapeProbe (glue (lowerDegree 0 0) (upperDegree 2 1))

def requireExclusive (V : Probe (ForkRoot ⊕ Fin 2)) : Probe (ForkRoot ⊕ Fin 2) := fun E A =>
  if A (Sum.inl 1) (Sum.inr 0) && !A (Sum.inl 2) (Sum.inr 0) then V E A else 0

private def factor (P : BoundedCausalSet (Fin (m+1))) [DecidableRel P.before] (z : ForkRoot → Fin m) : ℤ :=
  (outDeg (trimRel P) (z 1) : ℤ) - 1

private theorem factorization (z : ForkRoot → Fin m) :
    factor P z * rooted (trimRel P) rightMark z = rooted (trimRel P) trimMarker z := by
  unfold trimMarker rightMark
  rw [rooted_gate,rooted_gate,rooted_glue,rooted_glue,rooted_glue,rooted_lowerDegree,
    rooted_upperDegree,rooted_upperDegree]
  change _ = evalProbe (trimRel P) shapeProbe z * _
  unfold factor
  ring

private theorem shape_of_nonzero {z : ForkRoot → Fin m} (ne : rooted (trimRel P) rightMark z ≠ 0) :
    ForkShapeAt P.before (skip P ∘ z) := by
  have shape : evalProbe (trimRel P) shapeProbe z ≠ 0 := by
    intro h
    apply ne
    rw [rightMark,rooted_gate,h,zero_mul]
  have yes : ForkShapeAt (trimRel P) z := by
    by_contra bad
    exact shape (by simpa [evalProbe,shapeProbe,ForkShapeAt,and_assoc] using bad)
  simpa [ForkShapeAt,trimRel] using yes

private theorem guard_zero (V : Probe (ForkRoot ⊕ Fin 2)) {z : ForkRoot → Fin m}
    (shape : ForkShapeAt P.before (skip P ∘ z)) (low : factor P z = 0) :
    rooted (trimRel P) (requireExclusive V) z = 0 := by
  have small : outDeg P.before (skip P (z 1)) = 1 := by
    unfold factor at low
    rw [trim_out] at low
    omega
  obtain ⟨_,_,ne,lr,rl⟩ := shape
  have rtop : skip P (z 2) ≠ P.top := by
    intro e
    have diff : skip P (z 1) ≠ P.top := fun h => ne (h.trans e.symm)
    apply lr
    change P.before (skip P (z 1)) (skip P (z 2))
    rw [e]
    exact P.before_top _ diff
  apply Finset.sum_eq_zero
  intro f _
  have rule : ¬(trimRel P (z 1) (f 0) ∧ ¬trimRel P (z 2) (f 0)) := by
    rintro ⟨edge,miss⟩
    change ¬P.before (skip P (z 2)) (skip P (f 0)) at miss
    have xnt : skip P (f 0) ≠ P.top := fun h => miss (h ▸ P.before_top _ rtop)
    have lnt : skip P (z 1) ≠ P.top := by
      intro h
      exact P.asymm (P.before_top _ xnt) (h ▸ edge)
    have sub : {skip P (f 0),P.top} ⊆ univ.filter (P.before (skip P (z 1))) := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨mem_univ _,edge⟩
      · obtain rfl := mem_singleton.mp ha
        exact mem_filter.mpr ⟨mem_univ _,P.before_top _ lnt⟩
    have cnt := Finset.card_le_card sub
    change _ ≤ outDeg P.before (skip P (z 1)) at cnt
    simp only [small,card_insert_of_notMem (notMem_singleton.mpr xnt),card_singleton] at cnt
    omega
  change (if decide (trimRel P (z 1) (f 0)) && !decide (trimRel P (z 2) (f 0)) then _ else 0) = 0
  apply ite_eq_right
  simpa using rule

private theorem mark_scale (F : MiddleFork P)
    (same : outDeg P.before F.left = outDeg P.before F.right) (V : Probe (ForkRoot ⊕ Fin 2))
    (z : ForkRoot → Fin m) :
    ((outDeg P.before F.left : ℤ)-1) *
        (rooted (trimRel P) rightMark z * rooted (trimRel P) (requireExclusive V) z) =
      rooted (trimRel P) trimMarker z * rooted (trimRel P) (requireExclusive V) z := by
  rw [← factorization]
  by_cases inactive : rooted (trimRel P) rightMark z = 0
  · simp [inactive]
  by_cases low : factor P z = 0
  · rw [guard_zero V (shape_of_nonzero inactive) low]
    simp
  have nonzero : rooted (trimRel P) trimMarker z ≠ 0 := by
    rw [← factorization]
    exact mul_ne_zero low inactive
  have orient : z = F.trimOrder false ∨ z = F.trimOrder true := by
    by_contra! neither
    apply nonzero
    rw [F.trim_marker,ite_eq_right neither.1,ite_eq_right neither.2,add_zero]
  have matchFactor : factor P z = (outDeg P.before F.left : ℤ)-1 := by
    rcases orient with rfl | rfl
    · rw [factor,trim_out,F.skip_trimOrder]
      rfl
    · rw [factor,trim_out,F.skip_trimOrder]
      change (outDeg P.before F.right : ℤ)-1 = _
      rw [same]
  rw [matchFactor,mul_assoc]

private theorem observed_out (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} (e : Equiv.Perm (Fin (m+1)))
    (tags : ∀ x, attachTag Q.before (G.order b) (e x) = attachTag P.before (F.order false) x)
    (i : ForkRoot) : outDeg P.before (F.order false i) = outDeg Q.before (G.order b i) := by
  let D := e.subtypeEquiv (p := fun x => P.before (F.order false i) x)
    (q := fun y => Q.before (G.order b i) y) (fun x => ((tag_condition (tags x) i).2.2).symm)
  simpa only [outDeg,Fintype.card_subtype] using Fintype.card_congr D

theorem branch_out_matching (F : MiddleFork P) (G : MiddleFork Q)
    (same : outDeg P.before F.left = outDeg P.before F.right)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) :
    outDeg Q.before G.left = outDeg Q.before G.right ∧ outDeg P.before F.left = outDeg Q.before G.left := by
  obtain ⟨b,e,tags⟩ := align_tags P Q F G deck hkn hk
  have l := observed_out F G e tags 1
  have r := observed_out F G e tags 2
  cases b
  · change outDeg P.before F.left = outDeg Q.before G.left at l
    change outDeg P.before F.right = outDeg Q.before G.right at r
    exact ⟨l.symm.trans (same.trans r),l⟩
  · change outDeg P.before F.left = outDeg Q.before G.right at l
    change outDeg P.before F.right = outDeg Q.before G.left at r
    exact ⟨r.symm.trans (same.symm.trans l),same.trans r⟩

/-- Mixed products with a two-point test guarded by a proper successor of
the first branch cost nine slots, including the three labeled core vertices. -/
theorem guarded_cross (F : MiddleFork P) (G : MiddleFork Q)
    (same : outDeg P.before F.left = outDeg P.before F.right)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k)
    (V W : Probe (ForkRoot ⊕ Fin 2)) :
    rooted (trimRel P) (requireExclusive V) (F.trimOrder false) * rooted (trimRel P) W (F.trimOrder false) +
      rooted (trimRel P) (requireExclusive V) (F.trimOrder true) * rooted (trimRel P) W (F.trimOrder true) =
    rooted (trimRel Q) (requireExclusive V) (G.trimOrder false) * rooted (trimRel Q) W (G.trimOrder false) +
      rooted (trimRel Q) (requireExclusive V) (G.trimOrder true) * rooted (trimRel Q) W (G.trimOrder true) := by
  obtain ⟨other,scale⟩ := branch_out_matching F G same deck (by omega) hk
  have h := trim_deck P Q deck (by omega)
  let K := glue (glue rightMark (requireExclusive V)) W
  have cage := observes_of_sameDeck h hkm _ K (by simpa [K,ForkRoot] using hk)
  have normalize (B : BoundedCausalSet (Fin (m+1))) [DecidableRel B.before] (H : MiddleFork B)
      (balance : outDeg B.before H.left = outDeg B.before H.right) :
      ((outDeg B.before H.left : ℤ)-1) * total (trimRel B) K =
      trimWeight H * (rooted (trimRel B) (requireExclusive V) (H.trimOrder false) *
        rooted (trimRel B) W (H.trimOrder false) + rooted (trimRel B) (requireExclusive V) (H.trimOrder true) *
        rooted (trimRel B) W (H.trimOrder true)) := by
    rw [total_rooted,Finset.mul_sum]
    simp only [K,rooted_glue]
    calc
      _ = ∑ z, rooted (trimRel B) trimMarker z *
        (rooted (trimRel B) (requireExclusive V) z * rooted (trimRel B) W z) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← mul_assoc,mark_scale H balance V z,mul_assoc]
      _ = _ := H.trim_marker.weighted _
  have mass := observes_of_sameDeck h hkm _ trimMarker (by simp [ForkRoot,TrimWitness]; omega)
  rw [total_rooted,total_rooted,F.trim_marker.mass,G.trim_marker.mass] at mass
  have weights : trimWeight F = trimWeight G := by omega
  apply mul_left_cancel₀ F.trim_weight_pos.ne'
  calc
    _ = _ := (normalize P F same).symm
    _ = _ := by rw [scale,cage]
    _ = _ := (normalize Q G other).trans (by rw [weights])

#print axioms guarded_cross
end
end DeckFork
