import DDF.Foundations.ModalAndOntology
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Can a shared past be certified in time?

A link between studies 3, 8, 12, 14, 16 and 18. Suppose a question about the
past has an answer in each candidate history. If the complete record settles
it despite unreliable witnesses, when can a finite selection of readings
settle it by a deadline and withstand some nonzero error?

Each x is a complete candidate explanation, including which witnesses are
reliable on that occasion. No such status is disclosed to the decoder. Each
i can be a different witness, view, time or channel of that same encounter.
The record of a reliable witness may have any error within a common bound.
Other entries are unrestricted. We require that all entries can be collected
together. Results for incompatible experimental settings cannot be pooled
by applying this theorem. It describes inference within one experiment.

A reading time is a fixed upper bound for that entry. Timing itself can be
encoded as a reading. No existence, uniqueness or physics of a spiritual
bearer is assumed in the proof. The choice of possible histories, their
topology and the assignment of the question to each must be justified
independently. Existence of a decoder gives no algorithm for learning it.

The key result is timely_iff. Assume a compact set of explanations,
continuous real readings and open reliability conditions. Exact recovery
from the complete archive then implies recovery from a finite selection
with a nonzero error tolerance exactly when each answer class is open.
For an infinite range of answers that stability is impossible here. Still,
arbitrary_resolution guarantees a finite test for each positive resolution
of a continuous real feature. The test can become harder as the requested
resolution improves.

A concrete distinction for testimony follows in two_agree and
three_against_two. If one original source can be wrong, two independent
origins can certify a particular agreement. Guaranteed resolution of every
possible disagreement requires more. Repetition of the same two reports
cannot supply the third independent origin. This model does not purport
to derive the rule or promise in Matthew 18. A common failure can invalidate
many apparent witnesses together. The family of admissible failures is an
empirical or interpretive input, never a count inferred from a crowd.
-/

namespace DDF.Explorations.SharedEvidence

open DDF.Foundations.ModalAndOntology

variable {X I L : Type*} [Nonempty L]
variable (read : I → X → ℝ) (good : I → X → Prop) (answer : X → L)

/-- The receiver sees the readings in the selected set, with no trust flags. -/
def Fits (s : Set I) (ε : ℝ) (x : X) (r : s → ℝ) : Prop :=
  ∀ i : s, good i x → |read i x - r i| ≤ ε

def Decodes (s : Set I) (ε : ℝ) : Prop :=
  ∃ d : (s → ℝ) → L, ∀ x r, Fits read good s ε x r → d r = answer x

/-- Competing explanations may disagree on who can be trusted. In that case
even a reliable entry in one of them may fail to discriminate the two. -/
theorem common_iff (s : Set I) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    (∃ r, Fits read good s ε x r ∧ Fits read good s ε y r) ↔
      ∀ i ∈ s, good i x → good i y → |read i x - read i y| ≤ 2 * ε := by
  classical
  constructor
  · rintro ⟨r, hx, hy⟩ i hi gx gy
    have ax : |read i x - r ⟨i,hi⟩| ≤ ε := hx ⟨i,hi⟩ gx
    have ay : |read i y - r ⟨i,hi⟩| ≤ ε := hy ⟨i,hi⟩ gy
    rw [abs_le] at ax ay ⊢
    constructor <;> linarith
  · intro bound
    let r : s → ℝ := fun i =>
      if good i x then
        if good i y then (read i x + read i y) / 2 else read i x
      else read i y
    refine ⟨r, ?_, ?_⟩
    · intro i gx
      by_cases gy : good i y
      · have b := abs_le.mp (bound i i.property gx gy)
        simp only [r, ite_eq_left gx, ite_eq_left gy]
        rw [abs_le]
        constructor <;> linarith
      · simpa only [r, ite_eq_left gx, ite_eq_right gy, sub_self, abs_zero] using hε
    · intro i gy
      by_cases gx : good i x
      · have b := abs_le.mp (bound i i.property gx gy)
        simp only [r, ite_eq_left gx, ite_eq_left gy]
        rw [abs_le]
        constructor <;> linarith
      · simpa only [r, ite_eq_right gx, sub_self, abs_zero] using hε

/-- Apply the DDF factorization theorem to valid explanation and record
pairs. At the equality threshold a shared midpoint record still exists. -/
theorem decodes_iff (s : Set I) {ε : ℝ} (hε : 0 ≤ ε) :
    Decodes read good answer s ε ↔
      ∀ x y, answer x ≠ answer y →
        ∃ i ∈ s, good i x ∧ good i y ∧ 2 * ε < |read i x - read i y| := by
  classical
  constructor
  · rintro ⟨d, hd⟩ x y hxy
    by_contra! h
    obtain ⟨r, hr, hs⟩ := (common_iff read good s hε x y).mpr h
    exact hxy ((hd x r hr).symm.trans (hd y r hs))
  · intro sep
    let S := {p : X × (s → ℝ) // Fits read good s ε p.1 p.2}
    have stable : ∀ a b : S, a.val.2 = b.val.2 → answer a.val.1 = answer b.val.1 := by
      rintro ⟨⟨x,r⟩,hr⟩ ⟨⟨y,t⟩,ht⟩ (same : r = t)
      subst t
      by_contra ne
      obtain ⟨i,hi,gx,gy,gap⟩ := sep x y ne
      exact gap.not_ge ((common_iff read good s hε x y).mp ⟨r,hr,ht⟩ i hi gx gy)
    obtain ⟨d,hd⟩ := (factors_through_fun_iff (fun a : S => a.val.2)
      (fun a => answer a.val.1)).mpr stable
    exact ⟨d, fun x r hr => hd ⟨⟨x,r⟩,hr⟩⟩

/-- One fixed menu, one deadline, one positive error allowance for all
admissible histories. There is no bound on how late the deadline may be. -/
def Timely (arrival : I → ℕ) : Prop :=
  ∃ (s : Finset I) (d : ℕ) (ε : ℝ), (∀ i ∈ s, arrival i ≤ d) ∧ 0 < ε ∧
    Decodes read good answer (s : Set I) ε

variable [TopologicalSpace X]

theorem stable_answer (hc : ∀ i, Continuous (read i)) (arrival : I → ℕ)
    (h : Timely read good answer arrival) :
    ∀ l, IsOpen {x | answer x = l} := by
  obtain ⟨s, _, ε, _, he, dec⟩ := h
  intro l
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  let V : I → Set X := fun i => {y | |read i x - read i y| < ε}
  have ho : ∀ i, IsOpen (V i) := fun i =>
    isOpen_lt (continuous_const.sub (hc i)).abs continuous_const
  refine ⟨⋂ i ∈ s, V i, ?_, isOpen_biInter_finset (fun i _ => ho i), ?_⟩
  · intro y hy
    change answer y = l
    have hl : answer x = l := hx
    by_contra hne
    obtain ⟨i, hi, _, _, gap⟩ := (decodes_iff read good answer _ he.le).mp dec x y
      (fun eq => hne (eq.symm.trans hl))
    have hv : |read i x - read i y| < ε := Set.mem_iInter₂.mp hy i hi
    linarith
  · exact Set.mem_iInter₂.mpr fun i _ => by simpa [V] using he

private theorem common_margin {A : Type*} (s : Finset A) (r : A → ℝ)
    (pos : ∀ a, 0 < r a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, δ ≤ r a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨δ, hd, small⟩ := ih
    refine ⟨min (r a) δ, lt_min (pos _) hd, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (small i h)

/-- Even an infinite complete archive can only give a finite menu a
positive robustness margin for questions with finitely many answers
on a compact space. The space of answers itself can be infinite. -/
theorem finite_answers [CompactSpace X] (hc : ∀ i, Continuous (read i)) (arrival : I → ℕ)
    (h : Timely read good answer arrival) : (Set.range answer).Finite := by
  let U : L → Set X := fun l => {x | answer x = l}
  have cover : (Set.univ : Set X) ⊆ ⋃ l, U l :=
    fun x _ => Set.mem_iUnion.mpr ⟨answer x, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (stable_answer read good answer hc arrival h) cover
  refine s.finite_toSet.subset ?_
  rintro l ⟨x,rfl⟩
  obtain ⟨l, hl, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact (show answer x = l from hx).symm ▸ hl

/-- A single finite menu separates every pair in any compact family of
conflicts. This also applies to questions with a prescribed resolution. -/
theorem compact_menu (hc : ∀ i, Continuous (read i))
    (hg : ∀ i, IsOpen {x | good i x}) (arrival : I → ℕ)
    (full : Decodes read good answer Set.univ 0) (rivals : Set (X × X))
    (compact : IsCompact rivals) (diff : ∀ x y, (x,y) ∈ rivals → answer x ≠ answer y) :
    ∃ (s : Finset I) (d : ℕ) (ε : ℝ), (∀ i ∈ s, arrival i ≤ d) ∧ 0 < ε ∧
      ∀ x y, (x,y) ∈ rivals →
        ∃ i ∈ s, good i x ∧ good i y ∧ 2 * ε < |read i x - read i y| := by
  classical
  let A := I × Set.Ioi (0 : ℝ)
  let key : A → ℝ := fun a => a.2.val
  let U : A → Set (X × X) := fun a =>
    ({x | good a.1 x} ×ˢ {x | good a.1 x}) ∩
    {p | 2 * key a < |read a.1 p.1 - read a.1 p.2|}
  have op : ∀ a, IsOpen (U a) := by
    intro a
    refine ((hg a.1).prod (hg a.1)).inter (isOpen_lt continuous_const ?_)
    exact (((hc a.1).comp continuous_fst).sub ((hc a.1).comp continuous_snd)).abs
  have cover : rivals ⊆ ⋃ a, U a := by
    rintro ⟨x,y⟩ ne
    obtain ⟨i, _, gx, gy, gap⟩ := (decodes_iff read good answer _ le_rfl).mp full x y (diff x y ne)
    let r := |read i x - read i y| / 4
    have pos : 0 < r := by unfold r; linarith
    refine Set.mem_iUnion.mpr ⟨(i, ⟨r,pos⟩), ⟨gx,gy⟩, ?_⟩
    change 2 * r < |read i x - read i y|
    unfold r
    linarith
  obtain ⟨menu, enough⟩ := compact.elim_finite_subcover U op cover
  obtain ⟨δ, positive, small⟩ := common_margin menu key (fun a => a.2.property)
  let s : Finset I := menu.image Prod.fst
  refine ⟨s, s.sup arrival, δ, fun _ hi => Finset.le_sup (f := arrival) hi, positive,
    ?_⟩
  intro x y ne
  obtain ⟨a, ha, ⟨gx,gy⟩, gap⟩ := Set.mem_iUnion₂.mp (enough (show (x,y) ∈ rivals from ne))
  refine ⟨a.1, Finset.mem_image.mpr ⟨a, ha, rfl⟩, gx, gy, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (small a ha) (by norm_num)) gap

/-- In the compact case two obstructions are exhaustive. The full record
can fail to identify the answer, or the answer can change under arbitrarily
small changes of the underlying history. The reliability sets must be open.
A finite set of discrete patterns of witness failure suffices for this when
the pattern is an explicit coordinate of the candidate history. -/
theorem timely_iff [CompactSpace X] (hc : ∀ i, Continuous (read i))
    (hg : ∀ i, IsOpen {x | good i x}) (arrival : I → ℕ) :
    Timely read good answer arrival ↔
      Decodes read good answer Set.univ 0 ∧ ∀ l, IsOpen {x | answer x = l} := by
  classical
  constructor
  · intro h
    refine ⟨?_, stable_answer read good answer hc arrival h⟩
    obtain ⟨s, _, ε, _, he, dec⟩ := h
    refine (decodes_iff read good answer _ le_rfl).mpr ?_
    intro x y ne
    obtain ⟨i, _, gx, gy, gap⟩ := (decodes_iff read good answer _ he.le).mp dec x y ne
    exact ⟨i, Set.mem_univ _, gx, gy, by linarith⟩
  · rintro ⟨full, stable⟩
    let rivals : Set (X × X) := {p | answer p.1 ≠ answer p.2}
    have compact : IsCompact rivals := by
      have equal : IsOpen {p : X × X | answer p.1 = answer p.2} := by
        refine isOpen_iff_forall_mem_open.mpr ?_
        rintro ⟨x,y⟩ (same : answer x = answer y)
        refine ⟨{a | answer a = answer x} ×ˢ {b | answer b = answer x}, ?_,
          (stable _).prod (stable _), rfl, same.symm⟩
        exact fun _ h => h.1.trans h.2.symm
      exact equal.isClosed_compl.isCompact
    obtain ⟨s, d, ε, byTime, pos, sep⟩ := compact_menu read good answer hc hg arrival full
      rivals compact (fun _ _ h => h)
    exact ⟨s, d, ε, byTime, pos, (decodes_iff read good answer _ pos.le).mpr sep⟩

/-- Even when exact identity is too demanding, every continuous real feature
identified by the complete record is recoverable to any specified positive
resolution. The selected readings and tolerances may depend on resolution. -/
theorem arbitrary_resolution [CompactSpace X] (hc : ∀ i, Continuous (read i))
    (hg : ∀ i, IsOpen {x | good i x}) (arrival : I → ℕ)
    (value : X → ℝ) (hv : Continuous value)
    (full : Decodes read good value Set.univ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (s : Finset I) (d : ℕ) (ε : ℝ), (∀ i ∈ s, arrival i ≤ d) ∧ 0 < ε ∧
      ∀ x y r, Fits read good (s : Set I) ε x r → Fits read good (s : Set I) ε y r →
        |value x - value y| < ρ := by
  let rivals : Set (X × X) := {p | ρ ≤ |value p.1 - value p.2|}
  have compact : IsCompact rivals :=
    (isClosed_le continuous_const
      ((hv.comp continuous_fst).sub (hv.comp continuous_snd)).abs).isCompact
  have diff : ∀ x y, (x,y) ∈ rivals → value x ≠ value y := by
    intro x y h eq
    have bad : ρ ≤ |value x - value y| := h
    simp [eq, hρ.not_ge] at bad
  obtain ⟨s, d, ε, byTime, pos, sep⟩ :=
    compact_menu read good value hc hg arrival full rivals compact diff
  refine ⟨s, d, ε, byTime, pos, ?_⟩
  intro x y r hx hy
  by_contra! bad
  obtain ⟨i, hi, gx, gy, gap⟩ := sep x y bad
  exact gap.not_ge ((common_iff read good _ pos.le x y).mp ⟨r,hx,hy⟩ i hi gx gy)

section Examples

/-- In a simple binary testimony test the second coordinate specifies
a pattern of unreliable sources. Every reliable signal has unit contrast. -/
noncomputable def mark {K : Type*} (_ : I) (w : Bool × K) : ℝ := if w.1 then 1 else 0

/-- All admissible reliability patterns are tested, including *different*
ones in the two explanations. Thus it matters whether two allowed groups
of failed sources can together cover the entire menu. -/
theorem panel_iff {K : Type*} [Nonempty K] (ok : I → K → Prop)
    (s : Set I) {ε : ℝ} (hε : 0 ≤ ε) :
    Decodes mark (fun i (w : Bool × K) => ok i w.2) Prod.fst s ε ↔
      ε < 1 / 2 ∧ ∀ a b, ∃ i ∈ s, ok i a ∧ ok i b := by
  rw [decodes_iff _ _ _ _ hε]
  constructor
  · intro sep
    obtain ⟨a⟩ := ‹Nonempty K›
    constructor
    · obtain ⟨i, _, _, _, gap⟩ := sep (true,a) (false,a) (by simp)
      norm_num [mark] at gap
      linarith
    · intro k m
      obtain ⟨i, hi, hk, hm, _⟩ := sep (true,k) (false,m) (by simp)
      exact ⟨i, hi, hk, hm⟩
  · rintro ⟨below, avail⟩ ⟨a,i⟩ ⟨b,j⟩ ne
    obtain ⟨k, km, ki, kj⟩ := avail i j
    refine ⟨k, km, ki, kj, ?_⟩
    cases a <;> cases b <;> first | exact (ne rfl).elim | (norm_num [mark]; linarith)

/-- One unmarked source may be arbitrarily wrong. Three distinct originals
suffice below half the contrast. Even infinitely many faithful copies of two
originals cannot suffice for all reports, including a disagreement. -/
theorem three_against_two (source : I → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    (Decodes mark (fun (i : Fin 3) (w : Bool × Fin 3) => i ≠ w.2)
      Prod.fst Set.univ ε ↔ ε < 1 / 2) ∧
    ¬ Decodes mark (fun i (w : Bool × Bool) => source i ≠ w.2)
      Prod.fst Set.univ 0 := by
  constructor
  · rw [panel_iff (fun i k : Fin 3 => i ≠ k) _ hε]
    exact and_iff_left (by decide)
  · intro dec
    obtain ⟨i, _, hn, hp⟩ :=
      ((panel_iff (fun i k => source i ≠ k) _ le_rfl).mp dec).2 false true
    cases e : source i
    · exact hn e
    · exact hp e

/-- Unanimity has a different guarantee. Two agreeing readings from distinct
originals can settle a particular case even though some reports are ambiguous.
The result also works with a private third source that is never consulted. -/
theorem two_agree {J : Type*} (source : I → J) (s : Set I) (a b : s)
    (different : source a ≠ source b) (r : s → ℝ)
    (agree : r a < 1 / 2 ∧ r b < 1 / 2) (ε : ℝ) (small : ε < 1 / 2)
    (w : Bool × J) (can : Fits mark (fun i (p : Bool × J) => source i ≠ p.2) s ε w r) :
    w.1 = false := by
  have reliable : ∃ i : s, source i ≠ w.2 ∧ r i < 1 / 2 := by
    by_cases h : source a = w.2
    · exact ⟨b, fun e => different (h.trans e.symm), agree.2⟩
    exact ⟨a, h, agree.1⟩
  obtain ⟨i, hi, low⟩ := reliable
  have near := (abs_le.mp (can i hi)).2
  apply Bool.eq_false_iff.mpr
  intro yes
  simp [mark, yes] at near
  linarith

/-- A single exact reading of a value on the closed unit interval suffices
to decide whether it is zero. Every positive error allowance fails. -/
theorem exact_but_fragile :
    let W := Set.Icc (0 : ℝ) 1
    let signal := fun (_ : Unit) (x : W) => (x : ℝ)
    let reliable := fun (_ : Unit) (_ : W) => True
    let zero := fun x : W => (x : ℝ) = 0
    Decodes signal reliable zero Set.univ 0 ∧
      ¬ Timely signal reliable zero (fun _ => 0) := by
  intro W signal reliable zero
  constructor
  · refine ⟨fun r => r ⟨(),Set.mem_univ _⟩ = 0, ?_⟩
    intro x r hr
    have heq : (x : ℝ) = r ⟨(),Set.mem_univ _⟩ :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (hr ⟨(),Set.mem_univ _⟩ trivial))
    exact congrArg (fun z : ℝ => z = 0) heq.symm
  · rintro ⟨s, _, ε, _, pos, dec⟩
    let x : W := ⟨0,le_rfl,zero_le_one⟩
    let y : W := ⟨min 1 ε, le_min zero_le_one pos.le, min_le_left _ _⟩
    have hy : 0 < min (1 : ℝ) ε := lt_min zero_lt_one pos
    have ne : zero x ≠ zero y := fun eq => hy.ne' (Eq.mp eq rfl)
    obtain ⟨i, _, _, _, gap⟩ := (decodes_iff _ _ _ _ pos.le).mp dec x y ne
    change 2 * ε < |0 - min 1 ε| at gap
    rw [zero_sub, abs_neg, abs_of_pos hy] at gap
    linarith [min_le_right (1 : ℝ) ε]

end Examples

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (n, _) in (← Lean.getEnv).constants.map₂.toList do
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "{n} relies on {ax}"

end DDF.Explorations.SharedEvidence
