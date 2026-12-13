import DDF.UnifiedReality.HingesAndCalibration.RelativeEvidence
import DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace

/-!
# Sharp intervention counts for three response mechanisms

A trial selects the three menu bits independently. Its recorded action is
0 or 1 plus a single unknown panel offset and an error in [-ε, ε].
Up to f trials may instead give arbitrary readings. Menus can repeat, but
this budget counts trials, so copies subject to common failure require
the grouped model in RelativeEvidence.
-/

namespace DDF.UnifiedReality.InterventionCodes

open DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace
open DDF.UnifiedReality.RelativeEvidence
open Mechanism Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def bit (x : Mechanism) (s : Menu) : ℝ := if action x s then 1 else 0
def gap (x y : Mechanism) (s : Menu) := bit x s - bit y s

def panel (p : I → Menu) (ε : ℝ) (he : 0 ≤ ε) : Experiment Mechanism I :=
  ⟨fun x i => bit x (p i), fun _ _ => ε, fun _ _ => he⟩

def Works (p : I → Menu) (ε : ℝ) (he : 0 ≤ ε) (f : ℕ) :=
  Decodes ((panel p ε he).Reports id f) (id : Mechanism → Mechanism)

local instance : Nonempty Mechanism := ⟨internal⟩

omit [Fintype I] in
theorem works_iff (p : I → Menu) (ε : ℝ) (he : 0 ≤ ε) (f : ℕ) :
    Works p ε he f ↔ ∀ x y : Mechanism, x ≠ y → ∀ D : Finset I, D.card ≤ 2*f →
      ∃ i j, 4*ε < gap x y (p i) - gap x y (p j) ∧ i ∉ D ∧ j ∉ D := by
  have eq (x y : Mechanism) (i j : I) : (panel p ε he).Conflict x y i j ↔
      4*ε < gap x y (p i) - gap x y (p j) := by
    simp only [Experiment.Conflict, Experiment.lower, Experiment.upper, panel, gap]
    constructor <;> intro h <;> linarith
  simp only [Works, Experiment.recovery_iff, eq, id_eq]

theorem range_gap (x y : Mechanism) (s : Menu) :
    gap x y s = -1 ∨ gap x y s = 0 ∨ gap x y s = 1 := by
  unfold gap bit
  split <;> split <;> norm_num

variable {ε : ℝ} {he : 0 ≤ ε} {p : I → Menu} {f : ℕ}

omit [Fintype I] in
/-- At a quarter unit a single sign no longer separates from zero.
At half a unit even opposite signs touch. -/
theorem impossible (large : 1 ≤ 2*ε) : ¬ Works p ε he f := by
  intro h
  obtain ⟨i, j, lt, _, _⟩ := (works_iff p ε he f).mp h internal proxy (by decide) ∅ (by simp)
  rcases range_gap internal proxy (p i) with a|a|a <;>
    rcases range_gap internal proxy (p j) with b|b|b <;> linarith

def changes (p : I → Menu) (x y : Mechanism) :=
  univ.filter fun i => gap x y (p i) ≠ 0

def positive (p : I → Menu) (x y : Mechanism) :=
  univ.filter fun i => gap x y (p i) = 1

theorem changes_required (h : Works p ε he f) (x y : Mechanism) (ne : x ≠ y) :
    2*f < (changes p x y).card := by
  by_contra! small
  obtain ⟨i,j,lt,hi,hj⟩ := (works_iff p ε he f).mp h x y ne _ small
  simp [changes] at hi hj
  linarith

theorem positive_required (h : Works p ε he f) (mid : 1 ≤ 4*ε)
    (x y : Mechanism) (ne : x ≠ y) : 2*f < (positive p x y).card := by
  by_contra! small
  obtain ⟨i,j,lt,hi,_⟩ := (works_iff p ε he f).mp h x y ne _ small
  simp [positive] at hi
  rcases range_gap x y (p i) with a|a|a <;>
    rcases range_gap x y (p j) with b|b|b <;> first | exact hi a | linarith

theorem both_signs (h : Works p ε he f) (mid : 1 ≤ 4*ε)
    (x y : Mechanism) (ne : x ≠ y) : 4*f+2 ≤ (changes p x y).card := by
  have dx := positive_required h mid x y ne
  have dy := positive_required h mid y x ne.symm
  have dis : Disjoint (positive p x y) (positive p y x) := by
    rw [disjoint_left]
    intro i a b
    have u : bit x (p i) - bit y (p i) = 1 := (mem_filter.mp a).2
    have v : bit y (p i) - bit x (p i) = 1 := (mem_filter.mp b).2
    linarith
  have sub : positive p x y ∪ positive p y x ⊆ changes p x y := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩
    intro z
    unfold gap at z
    rcases mem_union.mp hi with a|a
    · have u : bit x (p i) - bit y (p i) = 1 := (mem_filter.mp a).2
      linarith
    · have u : bit y (p i) - bit x (p i) = 1 := (mem_filter.mp a).2
      linarith
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  omega

omit [DecidableEq I] in
/-- A binary row can separate at most two of the three unordered pairs. -/
theorem row_budget (p : I → Menu) :
    (changes p internal clamp).card + (changes p clamp proxy).card +
      (changes p proxy internal).card ≤ 2*Fintype.card I := by
  have row (s : Menu) :
      (if gap internal clamp s ≠ 0 then 1 else 0 : ℕ) +
      (if gap clamp proxy s ≠ 0 then 1 else 0 : ℕ) +
      (if gap proxy internal s ≠ 0 then 1 else 0 : ℕ) ≤ 2 := by
    rcases s with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> norm_num [gap, bit, action]
  have bound := sum_le_sum (s := univ) fun i _ => row (p i)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, card_univ] at bound
  simpa only [changes, Nat.mul_comm] using bound

/-- Realize three specified multiplicities, with the remainder assigned
to the third class. -/
private theorem color (I : Type) [Fintype I] [DecidableEq I] (m : ℕ)
    (hm : 2*m ≤ Fintype.card I) :
    ∃ c : I → Mechanism, ∀ x, (univ.filter fun i => c i = x).card =
      if x = proxy then Fintype.card I - 2*m else m := by
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset I).card by rw [card_univ]; omega)
  obtain ⟨B, sub, hb⟩ := exists_subset_card_eq
    (show m ≤ (univ \ A).card by rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega)
  have dis : Disjoint A B := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (sub b)).2 a
  let c : I → Mechanism := fun i => if i ∈ A then internal else if i ∈ B then clamp else proxy
  refine ⟨c, ?_⟩
  intro x
  cases x with
  | internal =>
    have eq : (univ.filter fun i => c i = internal) = A := by
      ext i
      by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [c,a,b]
    simp [eq,ha]
  | clamp =>
    have eq : (univ.filter fun i => c i = clamp) = B := by
      ext i
      by_cases b : i ∈ B
      · simp [c,b, (mem_sdiff.mp (sub b)).2]
      · by_cases a : i ∈ A <;> simp [c,a,b]
    simp [eq,hb]
  | proxy =>
    have eq : (univ.filter fun i => c i = proxy) = univ \ (A ∪ B) := by
      ext i
      by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [c,a,b]
    rw [eq, card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint dis, ha, hb]
    simp [two_mul]

def single (x : Mechanism) : Menu :=
  ⟨decide (x = internal), decide (x = clamp), decide (x = proxy)⟩

private theorem distinct_rows (x y a b : Mechanism) (xy : x ≠ y) (ab : a ≠ b) :
    1 ≤ gap x y (single a) - gap x y (single b) ∨
    1 ≤ gap x y (single b) - gap x y (single a) := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    first | contradiction | norm_num [gap, bit, single, action]

/-- Exact minimum in the small-error regime. Two large color classes and
one smaller class ensure at least two colors survive any two budgets. -/
theorem low_iff (n f : ℕ) (he : 0 ≤ ε) (low : 4*ε < 1) :
    (∃ p : Fin n → Menu, Works p ε he f) ↔ 3*f+2 ≤ n := by
  constructor
  · rintro ⟨p,h⟩
    have h₁ := changes_required h internal clamp (by decide)
    have h₂ := changes_required h clamp proxy (by decide)
    have h₃ := changes_required h proxy internal (by decide)
    have sum := row_budget p
    rw [Fintype.card_fin] at sum
    omega
  · intro hn
    obtain ⟨c,hc⟩ := color (Fin n) (f+1) (by rw [Fintype.card_fin]; omega)
    refine ⟨fun i => single (c i), (works_iff _ _ _ _).mpr ?_⟩
    intro x y xy D hd
    have size : (univ \ D).card = n - D.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ \ D).card by omega)
    have ns : ¬ (univ \ D) ⊆ univ.filter fun j => c j = c i := by
      intro sub
      have bound := card_le_card sub
      rw [hc, Fintype.card_fin] at bound
      split at bound <;> omega
    obtain ⟨j,hj,ne⟩ := not_subset.mp ns
    simp only [mem_filter, mem_univ, true_and] at ne
    have a := (mem_sdiff.mp hi).2
    have b := (mem_sdiff.mp hj).2
    rcases distinct_rows x y _ _ xy ne with h|h
    · exact ⟨j,i,low.trans_le h,b,a⟩
    · exact ⟨i,j,low.trans_le h,a,b⟩

/-- Both directions of each pair must now survive. Balanced singleton
menus attain the doubled directed-distance counting bound. -/
theorem middle_iff (n f : ℕ) (he : 0 ≤ ε) (mid : 1 ≤ 4*ε) (small : 2*ε < 1) :
    (∃ p : Fin n → Menu, Works p ε he f) ↔ 6*f+3 ≤ n := by
  constructor
  · rintro ⟨p,h⟩
    have h₁ := both_signs h mid internal clamp (by decide)
    have h₂ := both_signs h mid clamp proxy (by decide)
    have h₃ := both_signs h mid proxy internal (by decide)
    have sum := row_budget p
    rw [Fintype.card_fin] at sum
    omega
  · intro hn
    obtain ⟨c,hc⟩ := color (Fin n) (2*f+1) (by rw [Fintype.card_fin]; omega)
    refine ⟨fun i => single (c i), (works_iff _ _ _ _).mpr ?_⟩
    intro x y xy D hd
    have kept (z : Mechanism) : ∃ i, c i = z ∧ i ∉ D := by
      have ns : ¬ (univ.filter fun i => c i = z) ⊆ D := by
        intro sub
        have bound := card_le_card sub
        rw [hc, Fintype.card_fin] at bound
        split at bound <;> omega
      obtain ⟨i,mem,out⟩ := not_subset.mp ns
      exact ⟨i,(mem_filter.mp mem).2,out⟩
    obtain ⟨i,a,u⟩ := kept x
    obtain ⟨j,b,v⟩ := kept y
    refine ⟨i,j,?_,u,v⟩
    rw [a,b]
    have two : gap x y (single x) - gap x y (single y) = 2 := by
      cases x <;> cases y <;> first | contradiction | norm_num [gap,bit,single,action]
    linarith

end
end DDF.UnifiedReality.InterventionCodes
