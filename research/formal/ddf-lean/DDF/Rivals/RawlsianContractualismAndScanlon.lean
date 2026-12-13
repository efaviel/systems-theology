import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Justice as fairness and justification to each person

Social positions carry an interpersonally comparable real index of primary goods.
The veil conceals the assignment of persons to positions. Security of the worst
position is a decision criterion supplied to the parties. Anonymity alone does
not determine their attitude to risk. Feasible institutions are compared holding
fair equality of opportunity fixed and requiring a specified adequate liberty scheme.

Two tie conventions are distinguished. Ordinary leximin consults each successive
rank. A strict-benefit reading gives an equal distribution priority when its
minimum ties that of an unequal distribution. Both maximize the minimum.

The bilateral complaint test uses comparable strengths of personal reasons.
Its constituency can include represented interests. Bargaining power, standing
to object, and receipt on an accrued claim are modeled independently.
-/

namespace DDF.Rivals.RawlsianContractualismAndScanlon

open DDF.Foundations.ResourceAllocationAndFairness (FloorOn Pipeline)
open DDF.Reality.InstitutionsPowerAndAccountability (ProvisionPipeline)
open scoped BigOperators

noncomputable section

variable {P Q A L V : Type*}

section Veil

/-- Each permutation is a possible assignment behind the veil, with no prior on assignments. -/
def VeiledGuarantee (seat : P) (u : P → ℝ) (level : ℝ) : Prop :=
  ∀ assignment : Equiv.Perm P, level ≤ u (assignment seat)

theorem veiledGuarantee_iff_floor [Fintype P] (seat : P) (u : P → ℝ) (level : ℝ) :
    VeiledGuarantee seat u level ↔ FloorOn Finset.univ level u := by
  classical
  constructor
  · intro h i _
    simpa using h (Equiv.swap seat i)
  · intro h assignment
    exact h _ (Finset.mem_univ _)

/-- Sorting the multiset retains one entry for every position, including all ties. -/
def ranked [Fintype P] (u : P → ℝ) : List ℝ :=
  (Finset.univ.val.map u).sort (· ≤ ·)

theorem ranked_relabel [Fintype P] [Fintype Q] (e : Q ≃ P) (u : P → ℝ) :
    ranked (u ∘ e) = ranked u := by
  unfold ranked
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

variable [Fintype P] [Nonempty P]

def worst (u : P → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty u

theorem veiledGuarantee_iff_le_worst (seat : P) (u : P → ℝ) (level : ℝ) :
    VeiledGuarantee seat u level ↔ level ≤ worst u := by
  rw [veiledGuarantee_iff_floor]
  exact (Finset.le_inf'_iff ..).symm

theorem ranked_starts_at_worst (u : P → ℝ) : ∃ rest, ranked u = worst u :: rest := by
  have occurs (x : ℝ) : x ∈ ranked u ↔ ∃ i, u i = x := by
    simp [ranked, Multiset.mem_map]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  have hit := (occurs _).2 ⟨i, hi.symm⟩
  have sorted : (ranked u).Pairwise (· ≤ ·) := Multiset.pairwise_sort ..
  cases hr : ranked u with
  | nil => simp [hr] at hit
  | cons x xs =>
    rw [hr] at sorted hit
    have hx := (occurs x).1 (by simp [hr])
    obtain ⟨j, rfl⟩ := hx
    have lower : u j ≤ worst u := by
      rcases List.mem_cons.mp hit with eq | mem
      · exact eq.ge
      · exact (List.pairwise_cons.mp sorted).1 _ mem
    have equal := lower.antisymm (Finset.inf'_le u (Finset.mem_univ j))
    exact ⟨xs, by rw [equal]⟩

/-- Leximin compares the sorted profiles from the least advantaged upward. -/
def LeximinPrefers (u v : P → ℝ) : Prop := ranked u < ranked v

theorem leximin_of_better_minimum {u v : P → ℝ} (better : worst u < worst v) :
    LeximinPrefers u v := by
  obtain ⟨us, hu⟩ := ranked_starts_at_worst u
  obtain ⟨vs, hv⟩ := ranked_starts_at_worst v
  unfold LeximinPrefers
  rw [hu, hv]
  exact List.Lex.rel better

/-- On a finite nonempty menu, a leximin optimum exists and maximizes the
guaranteed minimum even when several distributions attain that minimum. -/
theorem leximin_maximizer_exists {menu : Finset A} (live : menu.Nonempty) (goods : A → P → ℝ) :
    ∃ a ∈ menu, (∀ b ∈ menu, ¬ LeximinPrefers (goods a) (goods b)) ∧
      ∀ b ∈ menu, worst (goods b) ≤ worst (goods a) := by
  obtain ⟨a, ha, best⟩ := menu.exists_max_image (fun b => ranked (goods b)) live
  refine ⟨a, ha, fun b hb => (best b hb).not_gt, fun b hb => ?_⟩
  exact le_of_not_gt fun better => (best b hb).not_gt (leximin_of_better_minimum better)

/-- Rankings can differ at the second position even under identical worst-case guarantees. -/
theorem leximin_can_reward_only_the_better_off :
    let equal : Fin 2 → ℝ := ![0, 0]
    let unequal : Fin 2 → ℝ := ![0, 1]
    worst equal = worst unequal ∧ LeximinPrefers equal unequal := by
  dsimp only
  have ranks (x : ℝ) (hx : 0 ≤ x) : ranked (![0, x] : Fin 2 → ℝ) = [0, x] := by
    rw [ranked, Fin.univ_val_map]
    change (List.mergeSort [0, x] _) = [0, x]
    apply List.mergeSort_eq_self
    simpa using hx
  obtain ⟨xs, h₀⟩ := ranked_starts_at_worst (![0, 0] : Fin 2 → ℝ)
  obtain ⟨ys, h₁⟩ := ranked_starts_at_worst (![0, 1] : Fin 2 → ℝ)
  rw [ranks _ le_rfl] at h₀
  rw [ranks _ zero_le_one] at h₁
  refine ⟨(List.cons.inj h₀).1.symm.trans (List.cons.inj h₁).1, ?_⟩
  unfold LeximinPrefers
  rw [ranks _ le_rfl, ranks _ zero_le_one]
  exact List.Lex.cons (List.Lex.rel zero_lt_one)

end Veil

section BasicStructure

structure BasicStructure (P L : Type*) where
  liberties : P → Set L
  goods : P → ℝ

def EqualLiberties (scheme : Set L) (p : BasicStructure P L) : Prop :=
  ∀ i, p.liberties i = scheme

def Uniform (u : P → ℝ) : Prop := ∀ i j, u i = u j

/-- At the same minimum, equality takes priority, followed by the remaining ranks. -/
def justiceScore [Fintype P] [Nonempty P] (u : P → ℝ) : ℝ ×ₗ ℕ ×ₗ List ℝ := by
  classical
  exact toLex (worst u, toLex (if Uniform u then 1 else 0, ranked u))

variable [Fintype P] [Nonempty P]

theorem justiceScore_relabel [Fintype Q] [Nonempty Q] (e : Q ≃ P) (u : P → ℝ) :
    justiceScore (u ∘ e) = justiceScore u := by
  have floors : worst (u ∘ e) = worst u := by
    apply le_antisymm
    · apply Finset.le_inf'
      intro i _
      calc
        worst (u ∘ e) ≤ (u ∘ e) (e.symm i) := Finset.inf'_le _ (Finset.mem_univ _)
        _ = u i := by simp
    · exact Finset.le_inf' _ _ fun i _ => Finset.inf'_le u (Finset.mem_univ (e i))
  have uniform : Uniform (u ∘ e) ↔ Uniform u := by
    constructor
    · intro h i j
      simpa using h (e.symm i) (e.symm j)
    · exact fun h i j => h (e i) (e j)
  by_cases h : Uniform u
  · simp [justiceScore, floors, ranked_relabel, h, uniform.mpr h]
  · simp [justiceScore, floors, ranked_relabel, h, mt uniform.mp h]

/-- A feasible choice respects the common liberties and maximizes the public criterion
among the feasible institutions that respect them. -/
def OriginalPositionChoice (menu : Finset A) (policy : A → BasicStructure P L)
    (scheme : Set L) (a : A) : Prop :=
  a ∈ menu ∧ EqualLiberties scheme (policy a) ∧
    ∀ b ∈ menu, EqualLiberties scheme (policy b) →
      justiceScore (policy b).goods ≤ justiceScore (policy a).goods

theorem originalPositionChoice_exists {menu : Finset A} {policy : A → BasicStructure P L}
    {scheme : Set L} (feasible : ∃ b ∈ menu, EqualLiberties scheme (policy b)) :
    ∃ a, OriginalPositionChoice menu policy scheme a := by
  classical
  let eligible := menu.filter fun b => EqualLiberties scheme (policy b)
  obtain ⟨b, hb, rights⟩ := feasible
  have live : eligible.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, rights⟩⟩
  obtain ⟨a, ha, best⟩ := eligible.exists_max_image (fun i => justiceScore (policy i).goods) live
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2,
    fun i hi hr => best i (Finset.mem_filter.mpr ⟨hi, hr⟩)⟩

/-- Whichever seat a party occupies, the selected institution guarantees every
level secured by any feasible alternative with the common basic liberties. -/
theorem chosen_preserves_veiled_guarantees {menu : Finset A} {policy : A → BasicStructure P L}
    {scheme : Set L} {a b : A} (chosen : OriginalPositionChoice menu policy scheme a)
    (hb : b ∈ menu) (rights : EqualLiberties scheme (policy b)) (seat : P) (level : ℝ)
    (secured : VeiledGuarantee seat (policy b).goods level) :
    EqualLiberties scheme (policy a) ∧ VeiledGuarantee seat (policy a).goods level := by
  rw [veiledGuarantee_iff_le_worst] at secured ⊢
  have floors : worst (policy b).goods ≤ worst (policy a).goods :=
    Prod.Lex.monotone_fst _ _ (chosen.2.2 b hb rights)
  exact ⟨chosen.2.1, secured.trans floors⟩

/-- Against every feasible equal allocation with the same liberties, selected
inequality strictly improves the welfare of the least advantaged position. -/
theorem chosen_inequality_strictly_benefits_least {menu : Finset A}
    {policy : A → BasicStructure P L} {scheme : Set L} {a b : A}
    (chosen : OriginalPositionChoice menu policy scheme a) (hb : b ∈ menu)
    (rights : EqualLiberties scheme (policy b)) (equal : Uniform (policy b).goods)
    (unequal : ¬ Uniform (policy a).goods) :
    worst (policy b).goods < worst (policy a).goods := by
  have cmp := chosen.2.2 b hb rights
  rcases Prod.Lex.toLex_le_toLex.mp cmp with better | ⟨_, tie⟩
  · exact better
  · change toLex (_, _) ≤ toLex (_, _) at tie
    rcases Prod.Lex.toLex_le_toLex.mp tie with impossible | ⟨impossible, _⟩ <;>
      simp [equal, unequal] at impossible

/-- An actual menu includes a productive inequality and a much richer option
that removes a citizen's liberty. Only the productive, liberty-preserving option wins. -/
theorem productive_inequality_with_liberty_priority :
    let policy : Fin 3 → BasicStructure (Fin 2) Unit :=
      ![⟨fun _ => Set.univ, ![1, 1]⟩, ⟨fun _ => Set.univ, ![2, 4]⟩,
        ⟨fun i => if i = 0 then ∅ else Set.univ, ![100, 100]⟩]
    ∀ a, OriginalPositionChoice Finset.univ policy Set.univ a ↔ a = 1 := by
  intro policy
  have minimum (x y : ℝ) (h : x ≤ y) : worst (![x, y] : Fin 2 → ℝ) = x := by
    apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2)))
    apply Finset.le_inf'
    intro i _
    fin_cases i <;> simp [h]
  have better : justiceScore (policy 0).goods < justiceScore (policy 1).goods := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    change worst (![1, 1] : Fin 2 → ℝ) < worst (![2, 4] : Fin 2 → ℝ)
    rw [minimum _ _ le_rfl, minimum _ _ (by norm_num)]
    norm_num
  have barred : ¬ EqualLiberties Set.univ (policy 2) := by
    intro h
    have atZero := h (0 : Fin 2)
    have member : () ∈ (policy 2).liberties 0 := atZero.symm ▸ Set.mem_univ ()
    exact member
  have selected : OriginalPositionChoice Finset.univ policy Set.univ 1 := by
    refine ⟨Finset.mem_univ _, fun _ => rfl, ?_⟩
    intro b _ hr
    fin_cases b
    · exact better.le
    · exact le_rfl
    · exact (barred hr).elim
  intro a
  constructor
  · intro ha
    fin_cases a
    · exact (better.not_ge (ha.2.2 1 selected.1 selected.2.1)).elim
    · rfl
    · exact (barred ha.2.1).elim
  · rintro rfl
    exact selected

end BasicStructure

section Complaints

/-- A positive personal reason to switch requires an equally strong personal reason
to retain the proposal. Equal opposing reasons answer each other. The real scores
can represent burdens or liberties as well as material interests. -/
def NoReasonableComplaint (standing : Set P) (keep alternative : P → ℝ) : Prop :=
  ∀ i ∈ standing, 0 < alternative i - keep i →
    ∃ j ∈ standing, alternative i - keep i ≤ keep j - alternative j

/-- The strongest positive individual reason on a nonempty finite constituency. -/
def strongest (s : Finset P) (live : s.Nonempty) (keep alt : P → ℝ) : ℝ :=
  s.sup' live fun i => max (alt i - keep i) 0

theorem noReasonableComplaint_iff_strongest {s : Finset P} (live : s.Nonempty)
    (u v : P → ℝ) :
    NoReasonableComplaint (s : Set P) u v ↔ strongest s live u v ≤ strongest s live v u := by
  have bound (a b : P → ℝ) {i : P} (hi : i ∈ s) :
      max (b i - a i) 0 ≤ strongest s live a b :=
    Finset.le_sup' (fun j => max (b j - a j) 0) hi
  have nonneg := (le_max_right (u live.choose - v live.choose) 0).trans (bound v u live.choose_spec)
  constructor
  · intro answer
    apply Finset.sup'_le
    intro i hi
    by_cases positive : 0 < v i - u i
    · obtain ⟨j, hj, heavier⟩ := answer i hi positive
      exact max_le (heavier.trans ((le_max_left ..).trans (bound v u hj))) nonneg
    · exact max_le ((le_of_not_gt positive).trans nonneg) nonneg
  · intro peaks i hi positive
    obtain ⟨j, hj, attains⟩ := Finset.exists_mem_eq_sup' live (fun j => max (u j - v j) 0)
    have h := ((le_max_left ..).trans (bound u v hi)).trans peaks
    change v i - u i ≤ s.sup' live _ at h
    rw [attains] at h
    rcases le_max_iff.mp h with opposes | zero
    · exact ⟨j, hj, opposes⟩
    · exact (positive.not_ge zero).elim

/-- Replicating any represented position any positive number of times leaves bilateral
justification invariant. Surjectivity prevents a position from disappearing. -/
theorem complaint_invariant_under_replication (f : Q → P) (covers : Function.Surjective f)
    (standing : Set P) (u v : P → ℝ) :
    NoReasonableComplaint (f ⁻¹' standing) (u ∘ f) (v ∘ f) ↔
      NoReasonableComplaint standing u v := by
  constructor
  · intro h i hi gain
    obtain ⟨x, rfl⟩ := covers i
    obtain ⟨y, hy, answer⟩ := h x hi gain
    exact ⟨f y, hy, answer⟩
  · intro h x hx gain
    obtain ⟨j, hj, answer⟩ := h (f x) hx gain
    obtain ⟨y, rfl⟩ := covers j
    exact ⟨y, hj, answer⟩

/-- Equal strongest reasons permit reciprocal justification in both directions.
Strict inequality settles the bilateral contest in exactly one direction. -/
theorem mutually_justifiable_iff_tied {s : Finset P} (live : s.Nonempty) (u v : P → ℝ) :
    (NoReasonableComplaint (s : Set P) u v ∧ NoReasonableComplaint (s : Set P) v u) ↔
      strongest s live u v = strongest s live v u := by
  rw [noReasonableComplaint_iff_strongest, noReasonableComplaint_iff_strongest, le_antisymm_iff]

/-- A uniform upper bound on changes in personal reasons bounds the change
in the strongest objection, even if the person with that objection changes. -/
theorem strongest_le_of_error {s : Finset P} (live : s.Nonempty) {u v u' v' : P → ℝ}
    {ε : ℝ} (error_nonneg : 0 ≤ ε) (drift : ∀ i ∈ s, v' i - u' i ≤ v i - u i + ε) :
    strongest s live u' v' ≤ strongest s live u v + ε := by
  apply Finset.sup'_le
  intro i hi
  have peak : max (v i - u i) 0 ≤ strongest s live u v :=
    Finset.le_sup' (fun j => max (v j - u j) 0) hi
  exact max_le ((drift i hi).trans (add_le_add ((le_max_left ..).trans peak) le_rfl))
    (add_nonneg ((le_max_right ..).trans peak) error_nonneg)

/-- A margin greater than twice the possible upward error in the case for switching
preserves strict justification to every represented person under the revised scores. -/
theorem strict_reciprocity_stable {s : Finset P} (live : s.Nonempty) {u v u' v' : P → ℝ}
    {ε : ℝ} (error_nonneg : 0 ≤ ε) (drift : ∀ i ∈ s, v' i - u' i ≤ v i - u i + ε)
    (margin : strongest s live u v + 2 * ε < strongest s live v u) :
    NoReasonableComplaint (s : Set P) u' v' ∧ ¬ NoReasonableComplaint (s : Set P) v' u' := by
  have against := strongest_le_of_error live error_nonneg drift
  have inFavor : strongest s live v u ≤ strongest s live v' u' + ε := by
    apply strongest_le_of_error live error_nonneg
    intro i hi
    linarith [drift i hi]
  have strict : strongest s live u' v' < strongest s live v' u' := by linarith
  exact ⟨(noReasonableComplaint_iff_strongest ..).2 strict.le,
    fun h => strict.not_ge ((noReasonableComplaint_iff_strongest ..).1 h)⟩

/-- Relative to a common baseline, one person loses and every other person gains. -/
def sacrifice {B : Type*} (gain loss : ℝ) : Option B → ℝ
  | none => -loss
  | some _ => gain

/-- When the smaller gains sum to more than the loss, total welfare favors the
sacrifice. The protected alternative wins on both the floor and personal reasons. -/
theorem sacrifice_separation (n : ℕ) {gain loss : ℝ} (positive : 0 < gain)
    (smaller : gain < loss) (numerous : loss < n * gain) :
    let safe : Option (Fin n) → ℝ := fun _ => 0
    let offer : Option (Fin n) → ℝ := sacrifice gain loss
    (∑ i, safe i) < (∑ i, offer i) ∧ LeximinPrefers offer safe ∧
      justiceScore offer < justiceScore safe ∧ NoReasonableComplaint Set.univ safe offer ∧
      ¬ NoReasonableComplaint Set.univ offer safe := by
  dsimp only
  have loss_pos := positive.trans smaller
  have bottom : worst (sacrifice (B := Fin n) gain loss) < worst (fun _ : Option (Fin n) => 0) := by
    rw [show worst (fun _ : Option (Fin n) => (0 : ℝ)) = 0 from Finset.inf'_const ..]
    exact (Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin n)))).trans_lt (neg_lt_zero.mpr loss_pos)
  refine ⟨?_, leximin_of_better_minimum bottom, Prod.Lex.toLex_lt_toLex.mpr (.inl bottom), ?_, ?_⟩
  · simp [Fintype.sum_option, sacrifice]
    linarith
  · intro i _ wants
    cases i with
    | none => simp [sacrifice, loss_pos.not_gt] at wants
    | some i => exact ⟨none, Set.mem_univ _, by simpa [sacrifice] using smaller.le⟩
  · intro accepts
    obtain ⟨j, _, answer⟩ := accepts none (Set.mem_univ _) (by simpa [sacrifice] using loss_pos)
    cases j with
    | none => simp [sacrifice] at answer; linarith
    | some j => simp [sacrifice] at answer; linarith

/-- With unit gains and a two-unit loss, the premium in total welfare can exceed
any prescribed bound while the worst-off position and bilateral justification
both strictly favor keeping the common baseline. -/
theorem unbounded_aggregate_premium (target : ℝ) :
    ∃ n : ℕ, let offer := sacrifice (B := Fin n) 1 2
      let safe : Option (Fin n) → ℝ := fun _ => 0
      target < ∑ i, offer i ∧ justiceScore offer < justiceScore safe ∧
        NoReasonableComplaint Set.univ safe offer ∧ ¬ NoReasonableComplaint Set.univ offer safe := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max target 0 + 2)
  have enough : (2 : ℝ) < n * 1 := by linarith [le_max_right target 0]
  obtain ⟨_, _, scores, keep, reject⟩ := sacrifice_separation n zero_lt_one (by norm_num) enough
  refine ⟨n, ?_, scores, keep, reject⟩
  simp [Fintype.sum_option, sacrifice]
  linarith [le_max_left target 0]

end Complaints

section Standing

/-- Participation requires each bargainer's reservation level. The constituency
records whose cooperation the agreement needs. -/
def MutualAdvantage (bargainers : Set P) (reservation offer : P → ℝ) : Prop :=
  ∀ i ∈ bargainers, reservation i ≤ offer i

/-- A floor for represented interests, independent of the ability to reciprocate. -/
def StandingFloor (bearers : Set P) (floor offer : P → ℝ) : Prop :=
  ∀ i ∈ bearers, floor i ≤ offer i

/-- Exact guarantee for unrestricted offers. Overlapping protections give a person
the stronger floor. Outside both constituencies no finite guarantee follows. -/
theorem enforceable_floor_iff (bargainers bearers : Set P) (reserve floor : P → ℝ)
    (i : P) (level : ℝ) :
    (∀ offer, MutualAdvantage bargainers reserve offer → StandingFloor bearers floor offer →
      level ≤ offer i) ↔
      (i ∈ bargainers ∧ level ≤ reserve i) ∨ (i ∈ bearers ∧ level ≤ floor i) := by
  classical
  constructor
  · intro guaranteed
    by_contra insufficient
    let offer (j : P) := max (if j ∈ bargainers then reserve j else level - 1)
      (if j ∈ bearers then floor j else level - 1)
    have meetsReserve : MutualAdvantage bargainers reserve offer := by
      intro j hj
      simp [offer, hj]
    have meetsFloor : StandingFloor bearers floor offer := by
      intro j hj
      simp [offer, hj]
    have below : offer i < level := by
      apply max_lt
      · split_ifs with hi
        · exact lt_of_not_ge fun hl => insufficient (.inl ⟨hi, hl⟩)
        · linarith
      · split_ifs with hi
        · exact lt_of_not_ge fun hl => insufficient (.inr ⟨hi, hl⟩)
        · linarith
    exact below.not_ge (guaranteed offer meetsReserve meetsFloor)
  · rintro (⟨hi, bound⟩ | ⟨hi, bound⟩) offer accepts protects
    · exact bound.trans (accepts i hi)
    · exact bound.trans (protects i hi)

theorem pure_bargaining_guarantee_iff (bargainers : Set P) (reserve : P → ℝ) (i : P) (r : ℝ) :
    (∀ offer, MutualAdvantage bargainers reserve offer → r ≤ offer i) ↔
      i ∈ bargainers ∧ r ≤ reserve i := by
  have empty (offer : P → ℝ) : StandingFloor ∅ reserve offer := fun _ h => h.elim
  simpa [empty] using enforceable_floor_iff bargainers ∅ reserve reserve i r

/-- Illustrative roles in an agreement that needs only the contributor's cooperation.
The partition describes bargaining power within this particular agreement. -/
inductive BargainingRole
  | contributor | infant | adultWithSevereCognitiveDisability | nonhumanAnimal
  deriving DecidableEq

/-- All participants strictly gain over their reservation level, yet each excluded
role can receive an arbitrarily deep loss. Universal representation supplies a floor. -/
theorem excluded_interests_countermodel (depth : ℝ) (positive : 0 < depth) :
    ∃ offer : BargainingRole → ℝ,
      MutualAdvantage {.contributor} (fun _ => 0) offer ∧ 0 < offer .contributor ∧
      (∀ i, i ≠ .contributor → offer i = -depth) ∧
      ¬ StandingFloor Set.univ (fun _ => 0) offer ∧
      ∃ repaired : BargainingRole → ℝ, repaired .contributor = offer .contributor ∧
        StandingFloor Set.univ (fun _ => 0) repaired := by
  let offer (i : BargainingRole) : ℝ := if i = .contributor then 1 else -depth
  refine ⟨offer, ?_, by simp [offer], fun i hi => by simp [offer, hi], ?_,
    fun _ => 1, by simp [offer], fun _ _ => zero_le_one⟩
  · intro i hi
    obtain rfl : i = .contributor := Set.mem_singleton_iff.mp hi
    simp [offer]
  · intro h
    have infant := h .infant (Set.mem_univ _)
    simp [offer, positive.not_ge] at infant

end Standing

section HistoricalRedress

/-- Time zero is the close of an episode of injustice. The opening ledger records
accrued individual entitlements and amounts already received. Credits below are
subsequent receipts on those claims, which may be administered by representatives. -/
def openingDebt (ledger : ProvisionPipeline V) (v : V) : ℝ :=
  (ledger.atBearer v).totalGap

structure Continuation (A V : Type*) where
  institution : ℕ → A
  credit : ℕ → V → ℝ
  credit_nonneg : ∀ t v, 0 ≤ credit t v

def ForwardFair [Fintype P] [Nonempty P] (menu : Finset A) (policy : A → BasicStructure P L)
    (scheme : Set L) (path : Continuation A V) : Prop :=
  ∀ t, OriginalPositionChoice menu policy scheme (path.institution t)

/-- The nonnegative outstanding balance after the first `n` settlement periods. -/
def remaining (ledger : ProvisionPipeline V) (path : Continuation A V) (n : ℕ) (v : V) : ℝ :=
  max (openingDebt ledger v - ∑ t ∈ Finset.range n, path.credit t v) 0

/-- Extra receipts past full settlement cannot make the outstanding balance negative. -/
theorem remaining_succ (ledger : ProvisionPipeline V) (path : Continuation A V) (n : ℕ) (v : V) :
    remaining ledger path (n + 1) v = max (remaining ledger path n v - path.credit n v) 0 := by
  unfold remaining
  rw [Finset.sum_range_succ]
  have paid := path.credit_nonneg n v
  by_cases h : 0 ≤ openingDebt ledger v - ∑ t ∈ Finset.range n, path.credit t v
  · rw [max_eq_left h, ← sub_sub]
  · rw [max_eq_right (le_of_not_ge h), zero_sub, max_eq_right (neg_nonpos.mpr paid)]
    exact max_eq_right (by linarith)

/-- Exact temporal hinge. A historical award is settled by a horizon precisely
when actual cumulative receipts by that horizon cover its opening shortfall. -/
theorem settled_iff_received (ledger : ProvisionPipeline V) (path : Continuation A V)
    (n : ℕ) (v : V) :
    remaining ledger path n v = 0 ↔ openingDebt ledger v ≤ ∑ t ∈ Finset.range n, path.credit t v := by
  change max _ 0 = 0 ↔ _
  rw [max_eq_right_iff, sub_nonpos]

/-- For a positive opening debt, retaining the entire balance at every horizon
is equivalent to receiving zero in every later period. -/
theorem full_debt_persists_iff_no_credit (ledger : ProvisionPipeline V) (path : Continuation A V)
    (v : V) (positive : 0 < openingDebt ledger v) :
    (∀ n, remaining ledger path n v = openingDebt ledger v) ↔ ∀ t, path.credit t v = 0 := by
  constructor
  · intro persists t
    apply (path.credit_nonneg t v).antisymm'
    by_contra! received
    have next := persists (t + 1)
    rw [remaining_succ, persists t] at next
    exact (max_lt (sub_lt_self _ received) positive).ne next
  · intro unpaid n
    simp [remaining, unpaid, positive.le]

/-- Feasibility of fully delivering the unpaid portion on a finite cohort has
an exact budget threshold, including for a ledger with partially paid claims. -/
theorem settlement_budget_iff (ledger : ProvisionPipeline V) (victims : Finset V) (budget : ℝ) :
    (∃ payments : ProvisionPipeline V, payments.entitled = openingDebt ledger ∧
      payments.WithinBudget victims budget ∧ ∀ v ∈ victims, payments.FullyReached v) ↔
      ∑ v ∈ victims, openingDebt ledger v ≤ budget :=
  ProvisionPipeline.full_delivery_feasible_iff _ (fun v =>
    sub_nonneg.mpr (ledger.atBearer v).delivered_le_entitled) victims budget

/-- Even identical fair institutions at every future date leave two possibilities:
every opening shortfall persists, or every shortfall is cleared in the first period.
Both histories share the entire opening ledger and the same feasible fair choice. -/
theorem fair_continuations_separate_redress [Fintype P] [Nonempty P]
    {menu : Finset A} {policy : A → BasicStructure P L} {scheme : Set L}
    (feasible : ∃ a ∈ menu, EqualLiberties scheme (policy a)) (ledger : ProvisionPipeline V) :
    ∃ ignored repaired : Continuation A V,
      ignored.institution = repaired.institution ∧ ForwardFair menu policy scheme ignored ∧
      ForwardFair menu policy scheme repaired ∧
      (∀ n v, remaining ledger ignored n v = openingDebt ledger v) ∧
      (∀ n v, remaining ledger repaired (n + 1) v = 0) := by
  obtain ⟨a, chosen⟩ := originalPositionChoice_exists feasible
  have nonneg (v : V) : 0 ≤ openingDebt ledger v :=
    sub_nonneg.mpr (ledger.atBearer v).delivered_le_entitled
  let ignored : Continuation A V := ⟨fun _ => a, fun _ _ => 0, fun _ _ => le_rfl⟩
  let repaired : Continuation A V :=
    ⟨fun _ => a, fun t v => if t = 0 then openingDebt ledger v else 0,
      fun t v => by split_ifs <;> first | exact nonneg v | exact le_rfl⟩
  refine ⟨ignored, repaired, rfl, fun _ => chosen, fun _ => chosen, ?_, ?_⟩
  · intro n v
    simp [remaining, ignored, nonneg v]
  · intro n v
    apply (settled_iff_received ..).mpr
    simp [repaired]

/-- A positive award already funded in full can still be wholly undelivered.
The same fair future for living positions is compatible with permanent arrears
on this award and with its complete settlement. -/
theorem funded_victim_countermodel (amount : ℝ) (positive : 0 < amount) :
    let policy : Bool → BasicStructure (Fin 2) Unit :=
      fun reform => ⟨fun _ => Set.univ, fun _ => if reform then 1 else 0⟩
    ∃ (ledger : ProvisionPipeline Unit) (ignored repaired : Continuation Bool Unit),
      ledger.entitled () = amount ∧ ledger.allocated () = amount ∧ ledger.delivered () = 0 ∧
      ignored.institution = repaired.institution ∧ ForwardFair Finset.univ policy Set.univ ignored ∧
      ForwardFair Finset.univ policy Set.univ repaired ∧
      (∀ n, remaining ledger ignored n () = amount ∧ 0 < remaining ledger ignored n ()) ∧
      (∀ n, remaining ledger repaired (n + 1) () = 0) := by
  intro policy
  let ledger : ProvisionPipeline Unit := ⟨fun _ => ⟨amount, amount, 0, le_rfl, positive.le, le_rfl⟩⟩
  have feasible : ∃ a ∈ Finset.univ, EqualLiberties Set.univ (policy a) :=
    ⟨true, Finset.mem_univ _, fun _ => rfl⟩
  obtain ⟨ignored, repaired, same, hi, hr, unpaid, paid⟩ :=
    fair_continuations_separate_redress feasible ledger
  have debt : openingDebt ledger () = amount := sub_zero _
  exact ⟨ledger, ignored, repaired, rfl, rfl, rfl, same, hi, hr,
    fun n => ⟨(unpaid n ()).trans debt, by rwa [unpaid, debt]⟩, fun n => paid n ()⟩

end HistoricalRedress

end

end DDF.Rivals.RawlsianContractualismAndScanlon
