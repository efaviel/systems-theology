import DDF.Foundations.CoalitionRigidity
import DDF.Foundations.OrderAndLattices
import DDF.FrontierDiscovery.MultiObjectiveSocialChoiceImpossibilityBoundary
import DDF.Interop.BenzmuellerModalUltrafilter

/-!
# Arrow's theorem by finite ultrafilter contraction

A smaller ballot rank means a strict preference. Every profile of linear
orders is admissible. The social order decides each pair by its supporting
coalition, and the decisive coalitions form an ultrafilter before any
finiteness assumption is imposed on the electorate.
-/

namespace DDF.FrontierDiscovery.SocialChoiceArrowUltrafilterTheorem

open DDF.Foundations.CoalitionRigidity
  (DecisiveFamily coalition_ultrafilter_dictator no_anonymous_decisiveFamily)
open DDF.Foundations.OrderAndLattices (byRankWellOrder byRankWellOrder_lt_iff_of_ne)
open DDF.Interop.BenzmuellerModalUltrafilter (PositivityFilter)

variable {I A : Type*}

abbrev Profile (I A : Type*) := I → LinearOrder A

/-- Unrestricted domain and a strict linear social ranking at every profile. -/
abbrev SocialWelfareFunction (I A : Type*) := Profile I A → LinearOrder A

abbrev WeakPareto (F : SocialWelfareFunction I A) : Prop :=
  MultiObjectiveSocialChoiceImpossibilityBoundary.WeakPareto (fun P => (F P).lt)

/-- The voters who rank the first alternative ahead of the second. -/
def supporters (P : Profile I A) (a b : A) : Set I := {i | (P i).lt a b}

/-- Agreement of every voter's comparison of a pair fixes its social comparison. -/
def IIA (F : SocialWelfareFunction I A) : Prop :=
  ∀ P Q a b, supporters P a b = supporters Q a b → ((F P).lt a b ↔ (F Q).lt a b)

/-- One observed social victory with precisely this set of supporters. -/
def WinsOn (F : SocialWelfareFunction I A) (S : Set I) (a b : A) : Prop :=
  ∃ P, supporters P a b = S ∧ (F P).lt a b

/-- A coalition can force every distinct pair regardless of the remaining votes. -/
def Decisive (F : SocialWelfareFunction I A) (S : Set I) : Prop :=
  ∀ P a b, a ≠ b → S ⊆ supporters P a b → (F P).lt a b

def IsDictator (F : SocialWelfareFunction I A) (d : I) : Prop :=
  ∀ P a b, (F P).lt a b ↔ (P d).lt a b

private theorem reverse_lt (L : LinearOrder A) {a b : A} (hab : a ≠ b) :
    L.lt b a ↔ ¬ L.lt a b := by
  let _ := L
  exact ⟨fun h => lt_asymm h, fun h => (lt_or_gt_of_ne hab).resolve_left h⟩

private theorem supporters_reverse (P : Profile I A) {a b : A} (hab : a ≠ b) :
    supporters P b a = (supporters P a b)ᶜ :=
  Set.ext fun i => reverse_lt (P i) hab

/-- Prescribe all three pairwise supporter sets. The two inclusions exclude
exactly the two cyclic ballots. Each designated alternative is ranked by the
number of the other two ahead of it, with a fixed tie breaker elsewhere. -/
theorem realize_three {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (S T R : Set I) (lower : S ∩ T ⊆ R) (upper : R ⊆ S ∪ T) :
    ∃ P : Profile I A, supporters P a b = S ∧ supporters P b c = T ∧ supporters P a c = R := by
  classical
  let rank (i : I) (x : A) : ℕ :=
    if x = a then (if i ∈ S then 0 else 1) + (if i ∈ R then 0 else 1)
    else if x = b then (if i ∈ S then 1 else 0) + (if i ∈ T then 0 else 1)
    else (if i ∈ R then 1 else 0) + (if i ∈ T then 1 else 0)
  refine ⟨fun i => byRankWellOrder (rank i), ?_, ?_, ?_⟩
  all_goals
    ext i
    change (byRankWellOrder (rank i)).lt _ _ ↔ _
    by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> by_cases r : i ∈ R <;> first
      | exact False.elim (r (lower ⟨s, t⟩))
      | exact False.elim ((upper r).elim s t)
      | rw [byRankWellOrder_lt_iff_of_ne (r := rank i)
          (by simp [rank, hab.symm, hbc.symm, hac.symm, s, t, r])]
        simp [rank, hab.symm, hbc.symm, hac.symm, s, t, r]

private theorem third [Fintype A] (size : 3 ≤ Fintype.card A) (x y : A) :
    ∃ z : A, z ≠ x ∧ z ≠ y := by
  classical
  have room : ({x, y} : Finset A).card < (Finset.univ : Finset A).card := calc
    _ ≤ 2 := Finset.card_le_two
    _ < _ := by rw [Finset.card_univ]; omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  exact ⟨z, by simpa [not_or] using hz⟩

private theorem realize_pair {a b : A}
    (hab : a ≠ b) (S : Set I) : ∃ P : Profile I A, supporters P a b = S := by
  classical
  let rank (i : I) (x : A) : ℕ := if x = a then (if i ∈ S then 0 else 2) else 1
  refine ⟨fun i => byRankWellOrder (rank i), ?_⟩
  ext i
  change (byRankWellOrder (rank i)).lt a b ↔ i ∈ S
  by_cases h : i ∈ S <;>
    rw [byRankWellOrder_lt_iff_of_ne (r := rank i) (x := a) (y := b)
      (by simp [rank, hab.symm, h])] <;>
    simp [rank, hab.symm, h]

variable {F : SocialWelfareFunction I A}

private theorem wins_at_profile (indep : IIA F) {S : Set I} {a b : A}
    (win : WinsOn F S a b) {P : Profile I A} (split : supporters P a b = S) :
    (F P).lt a b := by
  obtain ⟨Q, hQ, won⟩ := win
  exact (indep Q P a b (hQ.trans split.symm)).mp won

/-- Social transitivity transports victories along two comparisons whenever
the three prescribed splits can occur in one profile. -/
private theorem compose_wins (indep : IIA F) {a b c : A}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {S T R : Set I}
    (first : WinsOn F S a b) (second : WinsOn F T b c)
    (lower : S ∩ T ⊆ R) (upper : R ⊆ S ∪ T) : WinsOn F R a c := by
  obtain ⟨P, hs, ht, hr⟩ := realize_three hab hbc hac S T R lower upper
  let _ := F P
  exact ⟨P, hr, lt_trans (wins_at_profile indep first hs) (wins_at_profile indep second ht)⟩

private theorem unanimous_wins (pareto : WeakPareto F)
    {a b : A} (hab : a ≠ b) : WinsOn F Set.univ a b := by
  obtain ⟨P, h⟩ := realize_pair (I := I) hab Set.univ
  exact ⟨P, h, pareto P a b (fun i => show i ∈ supporters P a b from h ▸ Set.mem_univ i)⟩

theorem decisive_univ (pareto : WeakPareto F) : Decisive F Set.univ :=
  fun P a b _ sub => pareto P a b (fun i => sub (Set.mem_univ i))

theorem decisive_mono {S T : Set I} (hS : Decisive F S) (sub : S ⊆ T) : Decisive F T :=
  fun P a b hab hT => hS P a b hab (sub.trans hT)

theorem empty_not_decisive [Nontrivial A] (F : SocialWelfareFunction I A) : ¬ Decisive F ∅ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let P : Profile I A := fun _ => IsWellOrder.linearOrder (WellOrderingRel : A → A → Prop)
  let _ := F P
  exact fun h => lt_asymm (h P a b hab (Set.empty_subset _)) (h P b a hab.symm (Set.empty_subset _))

variable [Fintype A]

/-- Field expansion. A single victory on a polarized pair gives the coalition
power over every distinct ordered pair, even if additional voters join it. -/
theorem field_expansion (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F)
    {S : Set I} {a b : A} (hab : a ≠ b) (win : WinsOn F S a b) : Decisive F S := by
  have row {u v w : A} (huv : u ≠ v) (huw : u ≠ w) (won : WinsOn F S u v) :
      WinsOn F S u w := by
    by_cases e : v = w
    · exact e ▸ won
    · exact compose_wins indep huv e huw won (unanimous_wins pareto e)
        Set.inter_subset_left Set.subset_union_left
  have col {u v w : A} (huv : u ≠ v) (hwv : w ≠ v) (won : WinsOn F S u v) :
      WinsOn F S w v := by
    by_cases e : u = w
    · exact e ▸ won
    · exact compose_wins indep (Ne.symm e) huv hwv (unanimous_wins pareto (Ne.symm e)) won
        Set.inter_subset_right Set.subset_union_right
  have everywhere {x y : A} (hxy : x ≠ y) : WinsOn F S x y := by
    obtain ⟨z, hza, hzx⟩ := third size a x
    exact row hzx.symm hxy (col hza.symm hzx.symm (row hab hza.symm win))
  intro P x y hxy sub
  obtain ⟨z, hzx, hzy⟩ := third size x y
  apply wins_at_profile indep (P := P) _ rfl
  exact compose_wins indep hzx.symm hzy hxy (everywhere hzx.symm)
    (unanimous_wins pareto hzy) (Set.inter_subset_left.trans sub) (by simp)

/-- At an arbitrary profile, the observed supporters are decisive exactly
when the social order ranks their alternative first in this pair. -/
theorem decisive_iff_social (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F)
    (P : Profile I A) {a b : A} (hab : a ≠ b) :
    Decisive F (supporters P a b) ↔ (F P).lt a b :=
  ⟨fun h => h P a b hab Set.Subset.rfl, fun h => field_expansion size pareto indep hab ⟨P, rfl, h⟩⟩

theorem decisive_inter (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F)
    {S T : Set I} (hS : Decisive F S) (hT : Decisive F T) : Decisive F (S ∩ T) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp size
  obtain ⟨P, hs, ht, hr⟩ := realize_three hab hbc hac S T (S ∩ T)
    Set.Subset.rfl (Set.inter_subset_left.trans Set.subset_union_left)
  apply field_expansion size pareto indep hac
  let _ := F P
  exact ⟨P, hr, lt_trans (hS P a b hab hs.ge) (hT P b c hbc ht.ge)⟩

theorem decisive_compl_iff (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F)
    (S : Set I) : Decisive F Sᶜ ↔ ¬ Decisive F S := by
  obtain ⟨a, b, _, hab, _, _⟩ := Fintype.two_lt_card_iff.mp size
  obtain ⟨P, hs⟩ := realize_pair hab S
  rw [← hs, ← supporters_reverse P hab, decisive_iff_social size pareto indep P hab.symm,
    decisive_iff_social size pareto indep P hab]
  exact reverse_lt (F P) hab

/-- The decisive coalitions of a Pareto, IIA social welfare function form a
`CoalitionRigidity.DecisiveFamily`. -/
def decisiveFamily (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F) :
    DecisiveFamily I where
  sets := {S | Decisive F S}
  empty_not_mem :=
    letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    empty_not_decisive F
  univ_mem := decisive_univ pareto
  upward := decisive_mono
  inter_mem := decisive_inter size pareto indep
  compl_or s := (Classical.em (Decisive F s)).imp_right (decisive_compl_iff size pareto indep s).mpr

/-- Its member sets are the decisive coalitions themselves. -/
def decisiveUltrafilter (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F) :
    Ultrafilter I :=
  (decisiveFamily size pareto indep).toUltrafilter

/-- An individual determines every comparison precisely when that individual's
point ultrafilter is the decisive ultrafilter. Split profiles test every set. -/
theorem dictator_iff_pure (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F)
    (d : I) : IsDictator F d ↔ decisiveUltrafilter size pareto indep = pure d := by
  rw [decisiveUltrafilter, (decisiveFamily size pareto indep).toUltrafilter_eq_pure_iff d]
  constructor
  · intro hd S
    obtain ⟨a, b, _, hab, _, _⟩ := Fintype.two_lt_card_iff.mp size
    obtain ⟨P, hs⟩ := realize_pair hab S
    change Decisive F S ↔ d ∈ S
    rw [← hs, decisive_iff_social size pareto indep P hab]
    exact hd P a b
  · intro h P a b
    by_cases hab : a = b
    · subst b
      simp
    · rw [← decisive_iff_social size pareto indep P hab]
      exact h (supporters P a b)

/-- Arrow's impossibility theorem for strict rankings. Finiteness enters only
at contraction, where the decisive coalition family fixes a unique voter via
`CoalitionRigidity.coalition_ultrafilter_dictator`. -/
theorem arrow_impossibility_dictator [Finite I] (size : 3 ≤ Fintype.card A)
    (pareto : WeakPareto F) (indep : IIA F) : ∃! d : I, IsDictator F d := by
  have hiff (d : I) :
      IsDictator F d ↔ ∀ s : Set I, s ∈ (decisiveFamily size pareto indep).sets ↔ d ∈ s :=
    (dictator_iff_pure size pareto indep d).trans
      ((decisiveFamily size pareto indep).toUltrafilter_eq_pure_iff d)
  obtain ⟨d, hd, huniq⟩ := coalition_ultrafilter_dictator (decisiveFamily size pareto indep)
  exact ⟨d, (hiff d).mpr hd, fun e he => huniq e ((hiff e).mp he)⟩

/-- No Pareto, IIA social welfare function on a finite nontrivial electorate with
at least three alternatives can be invariant under all voter permutations. -/
theorem no_anonymous_social_welfare_function [Finite I] [Nontrivial I]
    (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F)
    (hanon : ∀ (e : Equiv.Perm I) (P : Profile I A), F (P ∘ e) = F P) :
    False := by
  apply no_anonymous_decisiveFamily (decisiveFamily size pareto indep)
  intro e S hS P a b hab hsub
  change Decisive F S at hS
  have hperm : S ⊆ supporters (P ∘ e) a b := fun i hi => hsub ⟨i, hi, rfl⟩
  have hwin : (F (P ∘ e)).lt a b := hS (P ∘ e) a b hab hperm
  rwa [hanon e P] at hwin

/-- Interpret a property of voters as positive at a single world when its
extension is a decisive coalition. -/
def decisivePositivity (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F) :
    PositivityFilter Unit I :=
  ⟨fun _ => (decisiveUltrafilter size pareto indep).toFilter⟩

/-- The modal and social characterizations pick out exactly the same individuals
on this fiber. Both `PositivityFilter.existsUnique_godlike_of_finite` and
`arrow_impossibility_dictator` contract with `Ultrafilter.eq_pure_of_finite`. -/
theorem dictator_iff_godlike (size : 3 ≤ Fintype.card A) (pareto : WeakPareto F) (indep : IIA F)
    (d : I) : IsDictator F d ↔ (decisivePositivity size pareto indep).Godlike () d := by
  let M := decisivePositivity size pareto indep
  have modal : M.IsModalUltrafilter := fun _ => (decisiveUltrafilter size pareto indep).isAtom
  change IsDictator F d ↔ M.Godlike () d
  rw [M.godlike_iff_generatesAt modal, M.generatesAt_iff_fiber_eq_pure,
    dictator_iff_pure size pareto indep]
  exact Ultrafilter.coe_injective.eq_iff.symm

end DDF.FrontierDiscovery.SocialChoiceArrowUltrafilterTheorem
