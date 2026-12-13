import DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

/-!
# What the ordinary poset deck already determines

The full joint degree profile and the open interval histogram are the two
parts of the reduction in Ordinary.tex that require recovery of boundary
terms. Each deletion is matched by a bijection on the surviving vertices,
extended to the whole carrier by matching the two deleted vertices.
-/

namespace DDF.Explorations.ThreeProblems.DeckAll.Ordinary

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open Finset

set_option maxHeartbeats 1000000

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Equal ordinary vertex-deletion decks, retaining multiplicities. -/
def SameDeletionDeck (P Q : CausalSet α) : Prop :=
  ∃ d : α ≃ α, ∀ z : α, ∃ e : α ≃ α, e z = d z ∧
    ∀ x y, x ≠ z → y ≠ z → (P.before x y ↔ Q.before (e x) (e y))

private def past (P : CausalSet α) [DecidableRel P.before] (x : α) :=
  univ.filter fun y => P.before y x

private def future (P : CausalSet α) [DecidableRel P.before] (x : α) :=
  univ.filter fun y => P.before x y

private def incoming (P : CausalSet α) [DecidableRel P.before] (a : ℕ) :=
  (univ.filter fun x => (past P x).card = a).card

private def joint (P : CausalSet α) [DecidableRel P.before] (a b : ℕ) :=
  (univ.filter fun x => (past P x).card = a ∧ (future P x).card = b).card

omit [Fintype α] [DecidableEq α] in
private lemma sum_ite_const_nat (s : Finset α) (p : α → Prop) [DecidablePred p] (k : ℕ) :
    (∑ x ∈ s, if p x then k else 0) = k * (s.filter p).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

omit [Fintype α] in
private lemma local_erase (S A B : Finset α) (hA : A ⊆ S) (hB : B ⊆ S)
    (h : Disjoint A B) (a b : ℕ) :
    (∑ d ∈ S, if (A.erase d).card = a ∧ (B.erase d).card = b then 1 else 0) =
    (if A.card = a ∧ B.card = b then S.card - a - b else 0) +
    (if A.card = a + 1 ∧ B.card = b then a + 1 else 0) +
    (if A.card = a ∧ B.card = b + 1 then b + 1 else 0) := by
  let f := fun d => if (A.erase d).card = a ∧ (B.erase d).card = b then 1 else 0
  have hs : A ∪ B ⊆ S := union_subset hA hB
  have hn : ∑ d ∈ S \ (A ∪ B), f d =
      (if A.card = a ∧ B.card = b then S.card - a - b else 0) := by
    rw [sum_const_nat (m := if A.card = a ∧ B.card = b then 1 else 0) (by
      intro d hd
      have hn := (mem_sdiff.mp hd).2
      rw [mem_union, not_or] at hn
      simp only [f, erase_eq_of_notMem hn.1, erase_eq_of_notMem hn.2])]
    rw [card_sdiff_of_subset hs, card_union_of_disjoint h]
    split_ifs with he
    · rw [he.1, he.2, mul_one, Nat.sub_sub]
    · rw [mul_zero]
  have h1 : ∑ d ∈ A, f d =
      (if A.card = a + 1 ∧ B.card = b then a + 1 else 0) := by
    rw [sum_const_nat (m := if A.card = a + 1 ∧ B.card = b then 1 else 0) (by
      intro d hd
      have hd' : d ∉ B := disjoint_left.mp h hd
      have he : (A.erase d).card = a ↔ A.card = a+1 := by
        have := card_erase_add_one hd
        omega
      simp only [f, erase_eq_of_notMem hd', he])]
    split_ifs with he
    · rw [he.1, mul_one]
    · rw [mul_zero]
  have h2 : ∑ d ∈ B, f d =
      (if A.card = a ∧ B.card = b + 1 then b + 1 else 0) := by
    rw [sum_const_nat (m := if A.card = a ∧ B.card = b + 1 then 1 else 0) (by
      intro d hd
      have hd' : d ∉ A := disjoint_left.mp h.symm hd
      have he : (B.erase d).card = b ↔ B.card = b+1 := by
        have := card_erase_add_one hd
        omega
      simp only [f, erase_eq_of_notMem hd', he])]
    split_ifs with he
    · rw [he.2, mul_one]
    · rw [mul_zero]
  change (∑ d ∈ S, f d) = _
  rw [← sum_sdiff hs, sum_union h, hn, h1, h2, add_assoc]

omit [Fintype α] in
private lemma local_erase_one (S A : Finset α) (hA : A ⊆ S) (a : ℕ) :
    (∑ d ∈ S, if (A.erase d).card = a then 1 else 0) =
    (if A.card = a then S.card - a else 0) +
    (if A.card = a + 1 then a + 1 else 0) := by
  simpa using local_erase S A ∅ hA (empty_subset S) (disjoint_empty_right A) a 0

/-! ## Recovering indegrees from the matched cards -/

variable (P Q : CausalSet α) [DecidableRel P.before] [DecidableRel Q.before]

omit [DecidableEq α] in
@[simp] private lemma mem_past (x y : α) : y ∈ past P x ↔ P.before y x := by
  simp [past]

omit [DecidableEq α] in
@[simp] private lemma mem_future (x y : α) : y ∈ future P x ↔ P.before x y := by
  simp [future]

private lemma past_sub (x : α) : past P x ⊆ univ.erase x := by
  intro y hy
  exact mem_erase.mpr ⟨by rintro rfl; exact P.irrefl _ ((mem_past P _ _).mp hy), mem_univ _⟩

private lemma future_sub (x : α) : future P x ⊆ univ.erase x := by
  intro y hy
  exact mem_erase.mpr ⟨by rintro rfl; exact P.irrefl _ ((mem_future P _ _).mp hy), mem_univ _⟩

omit [DecidableEq α] in
private lemma separated (x : α) : Disjoint (past P x) (future P x) := by
  exact disjoint_left.mpr fun y hy h => P.asymm ((mem_past P _ _).mp hy) ((mem_future P _ _).mp h)

omit [DecidableEq α] in
private lemma past_lt {x y : α} (h : P.before x y) : (past P x).card < (past P y).card := by
  apply card_lt_card
  refine ⟨fun z hz => (mem_past _ _ _).mpr (P.trans ((mem_past _ _ _).mp hz) h), ?_⟩
  intro hs
  exact P.irrefl x ((mem_past _ _ _).mp (hs ((mem_past _ _ _).mpr h)))

private lemma incoming_bound (a : ℕ) :
    incoming P a ≤ Fintype.card α - a := by
  let t := univ.filter fun x => (past P x).card = a
  change t.card ≤ _
  by_cases ht : t.Nonempty
  · obtain ⟨x, hx⟩ := ht
    have he := (mem_filter.mp hx).2
    have hd : Disjoint t (past P x) := by
      apply disjoint_left.mpr
      intro y hy hxy
      have hl := past_lt P ((mem_past _ _ _).mp hxy)
      exact hl.ne ((mem_filter.mp hy).2.trans he.symm)
    have hb := card_le_univ (t ∪ past P x)
    rw [card_union_of_disjoint hd, he] at hb
    omega
  · simp [not_nonempty_iff_eq_empty.mp ht]

omit [Fintype α] in
private lemma erase_card_via (A B : Finset α) (e : α ≃ α) (d : α)
    (h : ∀ x, x ≠ d → (x ∈ A ↔ e x ∈ B)) :
    (A.erase d).card = (B.erase (e d)).card := by
  refine card_bij (fun x _ => e x) ?_ (fun _ _ _ _ he => e.injective he) ?_
  · intro x hx
    obtain ⟨hn, hm⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨e.injective.ne hn, (h x hn).mp hm⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨hn, hm⟩ := mem_erase.mp hy
    have hn' := e.injective.ne_iff.mp hn
    exact ⟨x, mem_erase.mpr ⟨hn', (h x hn').mpr hm⟩, rfl⟩

private lemma erased_degrees (e : α ≃ α) (d : α)
    (he : ∀ x y, x ≠ d → y ≠ d → (P.before x y ↔ Q.before (e x) (e y)))
    (x : α) (hx : x ≠ d) :
    ((past P x).erase d).card = ((past Q (e x)).erase (e d)).card ∧
    ((future P x).erase d).card = ((future Q (e x)).erase (e d)).card := by
  constructor
  · exact erase_card_via _ _ e d fun y hy => by simpa using he y x hy hx
  · exact erase_card_via _ _ e d fun y hy => by simpa using he x y hx hy

omit [DecidableEq α] in
private lemma restrict_sum (S : Finset α) (f : α → ℕ) [DecidablePred (· ∈ S)] :
    (∑ d : α, if d ∈ S then f d else 0) = ∑ d ∈ S, f d := by
  rw [← sum_filter]
  congr 1
  ext
  simp

private def cardIncoming (a : ℕ) (d : α) :=
  ∑ x : α, if d ∈ univ.erase x then
    (if ((past P x).erase d).card = a then 1 else 0) else 0

private lemma incoming_rec (a : ℕ) :
    (∑ d, cardIncoming P a d) = (Fintype.card α - 1 - a) * incoming P a +
      (a+1) * incoming P (a+1) := by
  unfold cardIncoming
  rw [sum_comm]
  simp_rw [restrict_sum, local_erase_one _ _ (past_sub P _), card_erase_of_mem (mem_univ _),
    card_univ, sum_add_distrib, sum_ite_const_nat]
  rfl

private lemma incoming_card_eq (h : SameDeletionDeck P Q) (a : ℕ) :
    (Fintype.card α - 1 - a) * incoming P a + (a+1) * incoming P (a+1) =
    (Fintype.card α - 1 - a) * incoming Q a + (a+1) * incoming Q (a+1) := by
  rw [← incoming_rec, ← incoming_rec]
  obtain ⟨d, hd⟩ := h
  apply Fintype.sum_equiv d
  intro z
  obtain ⟨e, he, hrel⟩ := hd z
  rw [← he]
  unfold cardIncoming
  apply Fintype.sum_equiv e
  intro x
  by_cases hx : x = z
  · subst x; simp
  · simp [Ne.symm hx, (erased_degrees P Q e z hrel x hx).1]

private lemma incoming_eq (h : SameDeletionDeck P Q) (hm : 4 ≤ Fintype.card α)
    (a : ℕ) (ha : a ≤ Fintype.card α - 1) : incoming P a = incoming Q a := by
  let m := Fintype.card α
  have hP : incoming P (m-2) < m-1 := by
    have := incoming_bound P (m-2)
    omega
  have hQ : incoming Q (m-2) < m-1 := by
    have := incoming_bound Q (m-2)
    omega
  have ht : incoming P (m-1) = incoming Q (m-1) := by
    have he := incoming_card_eq P Q h (m-2)
    change (m - 1 - (m-2)) * _ + _ = (m - 1 - (m-2)) * _ + _ at he
    rw [show m-1-(m-2) = 1 by omega, show m-2+1 = m-1 by omega, one_mul, one_mul] at he
    have hv := congrArg (fun z => z / (m-1)) he
    simpa only [Nat.add_mul_div_left _ _ (by omega : 0 < m-1), Nat.div_eq_of_lt hP,
      Nat.div_eq_of_lt hQ, zero_add] using hv
  induction ha using Nat.decreasingInduction with
  | self => exact ht
  | of_succ a ha ih =>
    have he := incoming_card_eq P Q h a
    rw [ih] at he
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel he)

/-! ## The boundary of the joint degree table -/

omit [DecidableEq α] in
private lemma low_eq_sum (a : ℕ) :
    (univ.filter fun x => (past P x).card < a).card = ∑ i ∈ range a, incoming P i := by
  unfold incoming
  simp only [Finset.card_filter]
  rw [sum_comm (s := range a)]
  apply sum_congr rfl
  intro x _
  simp

private lemma neighbors_le (x : α) :
    (past P x).card + (future P x).card ≤ Fintype.card α - 1 := by
  have ht := card_le_card (union_subset (past_sub P x) (future_sub P x))
  rwa [card_union_of_disjoint (separated P x), card_erase_of_mem (mem_univ _), card_univ] at ht

private lemma boundary_iff (a b : ℕ) (hab : a + b = Fintype.card α - 1) :
    0 < joint P a b ↔
      (univ.filter fun x => (past P x).card < a).card = a ∧ incoming P a = 1 := by
  let less := univ.filter fun x => (past P x).card < a
  let equal := univ.filter fun x => (past P x).card = a
  unfold joint
  rw [card_pos]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨ha, hb⟩ := (mem_filter.mp hx).2
    have hcov : past P x ∪ future P x = univ.erase x := by
      apply eq_of_subset_of_card_le (union_subset (past_sub P x) (future_sub P x))
      rw [card_union_of_disjoint (separated P x), card_erase_of_mem (mem_univ _),
        card_univ, ha, hb, hab]
    have hcmp (z : α) (hz : z ≠ x) : P.before z x ∨ P.before x z := by
      have hm : z ∈ past P x ∪ future P x := by rw [hcov]; simp [hz]
      simpa using hm
    have hless : less = past P x := by
      ext z
      simp only [less, mem_filter, mem_univ, true_and, mem_past]
      constructor
      · intro hlt
        have hz : z ≠ x := by rintro rfl; omega
        exact (hcmp z hz).resolve_right fun h' => by have := past_lt P h'; omega
      · intro h'
        have := past_lt P h'
        omega
    have hequal : equal = {x} := by
      ext z
      simp only [equal, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro he
        by_contra hz
        rcases hcmp z hz with hl | hr
        · exact (past_lt P hl).ne (he.trans ha.symm)
        · exact (past_lt P hr).ne (ha.trans he.symm)
      · rintro rfl; exact ha
    change less.card = a ∧ equal.card = 1
    rw [hless, hequal, card_singleton, ha]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hlow, hinc⟩
    obtain ⟨x, hx, hu⟩ := card_eq_one_iff_existsUnique.mp (show equal.card = 1 from hinc)
    have ha := (mem_filter.mp hx).2
    have heq : past P x = less := by
      apply eq_of_subset_of_card_le
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _, (past_lt P ((mem_past _ _ _).mp hy)).trans_eq ha⟩
      · exact le_of_eq (hlow.trans ha.symm)
    have hcmp (z : α) (hz : z ≠ x) : P.before z x ∨ P.before x z := by
      by_contra hbad
      let S := univ.filter fun y => y ≠ x ∧ ¬ (P.before y x ∨ P.before x y)
      have hn : S.Nonempty := ⟨z, mem_filter.mpr ⟨mem_univ _, hz, hbad⟩⟩
      obtain ⟨y, hy, hmin⟩ := exists_min_image S (fun w => (past P w).card) hn
      obtain ⟨hyx, hno⟩ := (mem_filter.mp hy).2
      have hsub : past P y ⊆ past P x := by
        intro w hw
        have hwy := (mem_past _ _ _).mp hw
        rw [mem_past]
        by_contra hwx
        have hne : w ≠ x := by rintro rfl; exact hno (Or.inr hwy)
        have hxw : ¬ P.before x w := fun h' => hno (Or.inr (P.trans h' hwy))
        have hwS : w ∈ S := mem_filter.mpr ⟨mem_univ _, hne, not_or.mpr ⟨hwx, hxw⟩⟩
        exact (past_lt P hwy).not_ge (hmin w hwS)
      rcases (card_le_card hsub).trans_eq ha |>.eq_or_lt with he | hl
      · exact hyx (hu y (mem_filter.mpr ⟨mem_univ _, he⟩))
      · have hym : y ∈ less := mem_filter.mpr ⟨mem_univ _, hl⟩
        rw [← heq, mem_past] at hym
        exact hno (Or.inl hym)
    have hcov : past P x ∪ future P x = univ.erase x := by
      apply Subset.antisymm (union_subset (past_sub P x) (future_sub P x))
      intro z hz
      simpa using hcmp z (mem_erase.mp hz).1
    have hb := congrArg Finset.card hcov
    rw [card_union_of_disjoint (separated P x), card_erase_of_mem (mem_univ _),
      card_univ, ha, ← hab] at hb
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, ha, Nat.add_left_cancel hb⟩⟩

private lemma boundary_eq (h : SameDeletionDeck P Q) (hm : 4 ≤ Fintype.card α)
    (a b : ℕ) (hab : a + b = Fintype.card α - 1) :
    joint P a b = joint Q a b := by
  have hinc := incoming_eq P Q h hm a (by omega)
  have hlow : (univ.filter fun x => (past P x).card < a).card =
      (univ.filter fun x => (past Q x).card < a).card := by
    rw [low_eq_sum, low_eq_sum]
    exact sum_congr rfl fun i hi => incoming_eq P Q h hm i
      (by have := mem_range.mp hi; omega)
  have hpos : 0 < joint P a b ↔ 0 < joint Q a b := by
    rw [boundary_iff P a b hab, boundary_iff Q a b hab, hinc, hlow]
  have hle (R : CausalSet α) [DecidableRel R.before] : joint R a b ≤ incoming R a :=
    card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
  by_cases hp : 0 < joint P a b
  · have he := ((boundary_iff P a b hab).mp hp).2
    have hv := hpos.mp hp
    have h1 := hle P
    have h2 := hle Q
    omega
  · omega

/-! ## The full joint table and the production degree profile -/

private def cardJoint (a b : ℕ) (d : α) :=
  ∑ x : α, if d ∈ univ.erase x then
    (if ((past P x).erase d).card = a ∧ ((future P x).erase d).card = b then 1 else 0)
    else 0

private lemma joint_rec (a b : ℕ) :
    (∑ d, cardJoint P a b d) =
    (Fintype.card α - 1 - a - b) * joint P a b +
    (a+1) * joint P (a+1) b + (b+1) * joint P a (b+1) := by
  unfold cardJoint
  rw [sum_comm]
  simp_rw [restrict_sum, local_erase _ _ _ (past_sub P _) (future_sub P _) (separated P _),
    card_erase_of_mem (mem_univ _), card_univ, sum_add_distrib, sum_ite_const_nat]
  rfl

private lemma joint_card_eq (h : SameDeletionDeck P Q) (a b : ℕ) :
    (Fintype.card α - 1 - a - b) * joint P a b +
    (a+1) * joint P (a+1) b + (b+1) * joint P a (b+1) =
    (Fintype.card α - 1 - a - b) * joint Q a b +
    (a+1) * joint Q (a+1) b + (b+1) * joint Q a (b+1) := by
  rw [← joint_rec, ← joint_rec]
  obtain ⟨d, hd⟩ := h
  apply Fintype.sum_equiv d
  intro z
  obtain ⟨e, he, hrel⟩ := hd z
  rw [← he]
  unfold cardJoint
  apply Fintype.sum_equiv e
  intro x
  by_cases hx : x = z
  · subst x; simp
  · obtain ⟨hin, hout⟩ := erased_degrees P Q e z hrel x hx
    simp [Ne.symm hx, hin, hout]

private lemma joint_eq (h : SameDeletionDeck P Q) (hm : 4 ≤ Fintype.card α) (a b : ℕ) :
    joint P a b = joint Q a b := by
  by_cases hb : a + b ≤ Fintype.card α - 1
  · suffices hs : ∀ t ≤ Fintype.card α - 1, ∀ u v, u + v = t → joint P u v = joint Q u v
      from hs (a+b) hb a b rfl
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self => exact boundary_eq P Q h hm
    | of_succ t ht ih =>
      intro u v huv
      have he := joint_card_eq P Q h u v
      rw [ih (u+1) v (by omega), ih u (v+1) (by omega)] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel (Nat.add_right_cancel he))
  · have hn (R : CausalSet α) [DecidableRel R.before] : joint R a b = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      rintro x _ ⟨ha, he⟩
      have := neighbors_le R x
      omega
    rw [hn P, hn Q]

omit [DecidableEq α] in
private lemma profile_count (a b : ℕ) :
    (degreeProfile P.before).count (b, a) = joint P a b := by
  rw [degreeProfile, Multiset.count, Multiset.countP_map,
    ← Finset.filter_val, Finset.card_val]
  unfold joint
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  simp [past, future, inDeg, outDeg, and_comm, eq_comm]

/-- The ordinary vertex-deletion deck recovers the multiset of ordered
outdegree and indegree pairs on any finite strict order of size at least four. -/
theorem degreeProfile_of_deletion (h : SameDeletionDeck P Q) (hm : 4 ≤ Fintype.card α) :
    degreeProfile P.before = degreeProfile Q.before := by
  apply Multiset.ext.mpr
  rintro ⟨b, a⟩
  rw [profile_count, profile_count, joint_eq P Q h hm]

#print axioms degreeProfile_of_deletion

/-! ## The full open-interval histogram -/

private def other (x y : α) := (univ.erase x).erase y

private lemma inside_other (x y : α) : intervalPoints P.before x y ⊆ other x y := by
  intro z hz
  obtain ⟨h1,h2⟩ := (mem_filter.mp hz).2
  exact mem_erase.mpr ⟨by rintro rfl; exact P.irrefl _ h2,
    mem_erase.mpr ⟨by rintro rfl; exact P.irrefl _ h1, mem_univ _⟩⟩

private lemma other_card (x y : α) (hne : x ≠ y) :
    (other x y).card = Fintype.card α - 2 := by
  rw [other, card_erase_of_mem (by simp [hne.symm]), card_erase_of_mem (mem_univ _),
    card_univ, Nat.sub_sub]

private lemma interval_top_iff (hm : 4 ≤ Fintype.card α) (x y : α) :
    (P.before x y ∧ (intervalPoints P.before x y).card = Fintype.card α - 2) ↔
    ((past P x).card = 0 ∧ (future P x).card = Fintype.card α - 1) ∧
    ((past P y).card = Fintype.card α - 1 ∧ (future P y).card = 0) := by
  have hu := neighbors_le P x
  have hv := neighbors_le P y
  constructor
  · rintro ⟨hxy, hsize⟩
    have hne : x ≠ y := by rintro rfl; exact P.irrefl _ hxy
    have hbig : intervalPoints P.before x y = other x y :=
      eq_of_subset_of_card_le (inside_other P x y) (by rw [other_card x y hne, hsize])
    have h1 : univ.erase x ⊆ future P x := by
      intro z hz
      by_cases he : z = y
      · subst z; exact (mem_future _ _ _).mpr hxy
      · have hz' : z ∈ other x y := mem_erase.mpr ⟨he, hz⟩
        rw [← hbig] at hz'
        exact (mem_future _ _ _).mpr (mem_filter.mp hz').2.1
    have h2 : univ.erase y ⊆ past P y := by
      intro z hz
      by_cases he : z = x
      · subst z; exact (mem_past _ _ _).mpr hxy
      · have hz' : z ∈ other x y := mem_erase.mpr ⟨(mem_erase.mp hz).1,
          mem_erase.mpr ⟨he, mem_univ _⟩⟩
        rw [← hbig] at hz'
        exact (mem_past _ _ _).mpr (mem_filter.mp hz').2.2
    have h3 := card_le_card h1
    have h4 := card_le_card h2
    rw [card_erase_of_mem (mem_univ _), card_univ] at h3 h4
    omega
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    have hne : x ≠ y := by rintro rfl; omega
    have hF : future P x = univ.erase x :=
      eq_of_subset_of_card_le (future_sub P x)
        (by rw [card_erase_of_mem (mem_univ _), card_univ, h1])
    have hP : past P y = univ.erase y :=
      eq_of_subset_of_card_le (past_sub P y)
        (by rw [card_erase_of_mem (mem_univ _), card_univ, h2])
    have hxy : P.before x y := (mem_future _ _ _).mp (by rw [hF]; simp [hne.symm])
    have he : intervalPoints P.before x y = other x y := by
      apply Subset.antisymm (inside_other P x y)
      intro z hz
      obtain ⟨hzy, hzx⟩ := mem_erase.mp hz
      exact mem_filter.mpr ⟨mem_univ _, (mem_future P x z).mp (hF.symm ▸ hzx),
        (mem_past P y z).mp (by rw [hP]; simp [hzy])⟩
    exact ⟨hxy, he ▸ other_card x y hne⟩

private lemma interval_top (hm : 4 ≤ Fintype.card α) :
    intervalAbundance P.before (Fintype.card α - 2) =
      joint P 0 (Fintype.card α - 1) * joint P (Fintype.card α - 1) 0 := by
  unfold intervalAbundance joint
  rw [← Finset.card_product]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, Finset.mem_product, interval_top_iff P hm]

private def cardInterval (t : ℕ) (d : α) :=
  ∑ p : α × α, if P.before p.1 p.2 then
    (if d ∈ other p.1 p.2 then
      (if ((intervalPoints P.before p.1 p.2).erase d).card = t then 1 else 0)
      else 0)
    else 0

private lemma interval_rec (t : ℕ) :
    (∑ d, cardInterval P t d) =
      (Fintype.card α - 2 - t) * intervalAbundance P.before t +
      (t+1) * intervalAbundance P.before (t+1) := by
  unfold cardInterval intervalAbundance
  rw [sum_comm, ← sum_ite_const_nat, ← sum_ite_const_nat, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x, y⟩ _
  by_cases hxy : P.before x y
  · have hne : x ≠ y := by rintro rfl; exact P.irrefl _ hxy
    simp only [hxy, ite_true, true_and, restrict_sum, local_erase_one _ _ (inside_other P x y),
      other_card x y hne]
  · simp [hxy]

private lemma interval_card_eq (h : SameDeletionDeck P Q) (t : ℕ) :
    (Fintype.card α - 2 - t) * intervalAbundance P.before t +
      (t+1) * intervalAbundance P.before (t+1) =
    (Fintype.card α - 2 - t) * intervalAbundance Q.before t +
      (t+1) * intervalAbundance Q.before (t+1) := by
  rw [← interval_rec, ← interval_rec]
  obtain ⟨d, hd⟩ := h
  apply Fintype.sum_equiv d
  intro z
  obtain ⟨e, he, hrel⟩ := hd z
  rw [← he]
  unfold cardInterval
  apply Fintype.sum_equiv (Equiv.prodCongr e e)
  rintro ⟨x, y⟩
  by_cases hx : x = z
  · subst x; simp [other]
  by_cases hy : y = z
  · subst y; simp [other]
  have hi : ((intervalPoints P.before x y).erase z).card =
      ((intervalPoints Q.before (e x) (e y)).erase (e z)).card := by
    refine erase_card_via _ _ e z ?_
    intro w hw
    simp [intervalPoints, hrel x w hx hw, hrel w y hw hy]
  simp [other, Ne.symm hx, Ne.symm hy, hrel x y hx hy, hi]

private lemma interval_above (t : ℕ) (ht : Fintype.card α - 2 < t) :
    intervalAbundance P.before t = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro ⟨x,y⟩ _ ⟨hxy, heq⟩
  have hne : x ≠ y := by rintro rfl; exact P.irrefl _ hxy
  have hb := card_le_card (inside_other P x y)
  rw [other_card x y hne] at hb
  exact ht.not_ge (heq ▸ hb)

/-- The ordinary deck determines every open-interval abundance bin. -/
theorem intervalAbundance_of_deletion (h : SameDeletionDeck P Q) (hm : 4 ≤ Fintype.card α)
    (t : ℕ) : intervalAbundance P.before t = intervalAbundance Q.before t := by
  rcases le_or_gt t (Fintype.card α - 2) with ht | ht
  · induction ht using Nat.decreasingInduction with
    | self =>
      rw [interval_top P hm, interval_top Q hm, joint_eq P Q h hm, joint_eq P Q h hm]
    | of_succ t ht ih =>
      have he := interval_card_eq P Q h t
      rw [ih] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel he)
  · rw [interval_above P t ht, interval_above Q t ht]

#print axioms intervalAbundance_of_deletion

end DDF.Explorations.ThreeProblems.DeckAll.Ordinary
