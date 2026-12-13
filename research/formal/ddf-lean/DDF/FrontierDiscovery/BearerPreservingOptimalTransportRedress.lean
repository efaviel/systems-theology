import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality

/-!
# Bearer-preserving transport of dated units

Each multiset occurrence has its own index among the copies of its label and date.
A settlement matches those indices bijectively. A pair pays one unit for each
interior date cut it crosses. Matching equal ranks within each bearer makes all
crossings at a fixed cut point in the same direction.
-/

namespace DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress

open Finset
open scoped BigOperators
open DDF.Foundations.NonFungibleMatchingAndPhase
  (imageMultiset imageMultiset_count card_fiber_eq_imageMultiset_count
   exists_equiv_of_imageMultiset_eq exists_monovary_equiv
   leftCutIndicator unitLeftCut cut_telescoping_natCast
   abs_sum_eq_sum_abs_of_nonneg abs_sum_eq_sum_abs_of_nonpos)

noncomputable section

variable {Bearer : Type*} [DecidableEq Bearer] {n : ℕ}

abbrev DatedUnits (Bearer : Type*) (n : ℕ) := Multiset (Bearer × Fin n)

def bearerCount (m : DatedUnits Bearer n) (b : Bearer) : ℕ :=
  m.countP (fun p => p.1 = b)

/-- Unnormalized inclusive cumulative count for a single bearer. -/
def cdf (m : DatedUnits Bearer n) (b : Bearer) (k : ℕ) : ℕ :=
  m.countP (fun p => p.1 = b ∧ p.2.val ≤ k)

/-- Only bearers in the finite support can contribute to the cost. -/
def bearers (c r : DatedUnits Bearer n) : Finset Bearer :=
  ((c + r).map Prod.fst).toFinset

abbrev Fiber (m : DatedUnits Bearer n) (b : Bearer) := {x : m // x.1.1 = b}

structure Settlement (c r : DatedUnits Bearer n) where
  matching : c ≃ r
  preserves : ∀ x : c, (matching x).1.1 = x.1.1

variable {c r : DatedUnits Bearer n}

/-- The cost is charged to each matched occurrence separately. -/
def totalDelay (s : Settlement c r) : ℤ :=
  ∑ x : c, |(x.1.2.val : ℤ) - (s.matching x).1.2.val|

def Settlement.fiberEquiv (s : Settlement c r) (b : Bearer) : Fiber c b ≃ Fiber r b :=
  s.matching.subtypeEquiv (fun x => by
    change x.1.1 = b ↔ (s.matching x).1.1 = b
    rw [s.preserves])

private def assemble (e : ∀ b, Fiber c b ≃ Fiber r b) : Settlement c r :=
  ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem assemble_apply (e : ∀ b, Fiber c b ≃ Fiber r b) {b} (x : Fiber c b) :
    (assemble e).matching x.val = (e b x).val := by
  rcases x with ⟨x, rfl⟩
  rfl

private theorem count_occurrences (m : DatedUnits Bearer n)
    (p : Bearer × Fin n → Prop) [DecidablePred p] :
    (univ.filter (fun x : m => p x.1)).card = m.countP p := by
  calc
    _ = ((univ : Finset m).val.map (fun x : m => x.1)).countP p :=
      (Multiset.countP_map _ _ _).symm
    _ = _ := by rw [Multiset.map_univ_coe]

private theorem imageMultiset_bearer_count (m : DatedUnits Bearer n) (b : Bearer) :
    (imageMultiset (fun x : m => x.1.1)).count b = bearerCount m b := by
  rw [imageMultiset_count]
  exact count_occurrences m (fun p => p.1 = b)

private theorem fiber_card (m : DatedUnits Bearer n) (b : Bearer) :
    Fintype.card (Fiber m b) = bearerCount m b :=
  (card_fiber_eq_imageMultiset_count (fun x : m => x.1.1) b).trans
    (imageMultiset_bearer_count m b)

theorem bearer_settlement_exists_iff (c r : DatedUnits Bearer n) :
    Nonempty (Settlement c r) ↔ ∀ b, bearerCount c b = bearerCount r b :=
  calc
    Nonempty (Settlement c r)
        ↔ ∃ e : c ≃ r, ∀ x : c, (e x).1.1 = x.1.1 :=
          ⟨fun ⟨s⟩ => ⟨s.matching, s.preserves⟩, fun ⟨e, he⟩ => ⟨⟨e, he⟩⟩⟩
    _ ↔ imageMultiset (fun x : c => x.1.1) = imageMultiset (fun y : r => y.1.1) :=
          (exists_equiv_of_imageMultiset_eq (fun x : c => x.1.1) (fun y : r => y.1.1)).symm
    _ ↔ ∀ b, (imageMultiset (fun x : c => x.1.1)).count b =
          (imageMultiset (fun y : r => y.1.1)).count b := Multiset.ext
    _ ↔ ∀ b, bearerCount c b = bearerCount r b :=
          forall_congr' fun b => by
            rw [imageMultiset_bearer_count, imageMultiset_bearer_count]

/-- Strictly earlier claims cannot receive strictly later dates than later claims
of the same bearer. Equal dates and repeated units may be ordered arbitrarily. -/
def Settlement.Ordered (s : Settlement c r) : Prop :=
  ∀ b, Monovary (fun x : Fiber c b => (s.matching x.val).1.2) (fun x => x.val.1.2)

theorem sorted_settlement_exists (balance : ∀ b, bearerCount c b = bearerCount r b) :
    ∃ s : Settlement c r, s.Ordered := by
  have fiberMatch (b : Bearer) := exists_monovary_equiv
    (fun x : Fiber c b => x.val.1.2) (fun y : Fiber r b => y.val.1.2)
    (by simpa only [fiber_card] using balance b)
  choose e he using fiberMatch
  refine ⟨assemble e, fun b => ?_⟩
  simpa only [assemble_apply, Function.comp_def] using he b

private def leftOfCut (k : ℕ) (i : Fin n) : ℤ := unitLeftCut (G := ℤ) k i.val

private theorem date_distance (i j : Fin n) :
    |(i.val : ℤ) - j.val| = ∑ k ∈ range (n - 1), |leftOfCut k i - leftOfCut k j| :=
  cut_telescoping_natCast (G := ℤ) (by omega) i j

private theorem fiber_sum {M : Type*} [AddCommMonoid M] (m : DatedUnits Bearer n)
    (b : Bearer) (f : m → M) :
    ∑ x : Fiber m b, f x.val = ∑ x : m with x.1.1 = b, f x :=
  (sum_subtype _ (fun _ => by simp) f).symm

private theorem sum_left (m : DatedUnits Bearer n) (b : Bearer) (k : ℕ) :
    ∑ x : Fiber m b, leftOfCut k x.val.1.2 = (cdf m b k : ℤ) := by
  rw [fiber_sum m b (fun x => leftOfCut k x.1.2), sum_filter]
  simp only [leftOfCut, unitLeftCut, leftCutIndicator, ← ite_and, sum_boole]
  exact_mod_cast count_occurrences m (fun p => p.1 = b ∧ p.2.val ≤ k)

/-- Signed crossing of a cut, positive for a claim on the left paid on the right. -/
private def crossing (s : Settlement c r) (k : ℕ) (x : c) : ℤ :=
  leftOfCut k x.1.2 - leftOfCut k (s.matching x).1.2

private theorem net_crossings (s : Settlement c r) (b : Bearer) (k : ℕ) :
    ∑ x : Fiber c b, crossing s k x.val = (cdf c b k : ℤ) - cdf r b k := by
  have reindex := (s.fiberEquiv b).sum_comp (fun y : Fiber r b => leftOfCut k y.val.1.2)
  unfold crossing
  rw [sum_sub_distrib, sum_left]
  change _ - (∑ x : Fiber c b, leftOfCut k ((s.fiberEquiv b) x).val.1.2) = _
  rw [reindex, sum_left]

private theorem total_crossings (s : Settlement c r) :
    totalDelay s = ∑ b ∈ bearers c r, ∑ k ∈ range (n - 1),
      ∑ x : Fiber c b, |crossing s k x.val| := by
  have cover (x : c) (_ : x ∈ (univ : Finset c)) : x.1.1 ∈ bearers c r := by
    apply Multiset.mem_toFinset.mpr
    exact Multiset.mem_map.mpr ⟨x.1, Multiset.mem_add.mpr (Or.inl Multiset.coe_mem), rfl⟩
  unfold totalDelay
  simp_rw [date_distance]
  rw [← sum_fiberwise_of_maps_to cover]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact (fiber_sum c b (fun x => |crossing s k x|)).symm

/-- The sum runs through cuts after dates zero through n minus two. -/
def cutDiscrepancy (c r : DatedUnits Bearer n) : ℤ :=
  ∑ b ∈ bearers c r, ∑ k ∈ range (n - 1), |(cdf c b k : ℤ) - cdf r b k|

theorem cutDiscrepancy_le_totalDelay (s : Settlement c r) :
    cutDiscrepancy c r ≤ totalDelay s := by
  rw [total_crossings]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro k _
  rw [← net_crossings s b k]
  exact abs_sum_le_sum_abs _ _

private theorem ordered_cut_tight (s : Settlement c r) (h : s.Ordered) (b : Bearer) (k : ℕ) :
    |∑ x : Fiber c b, crossing s k x.val| = ∑ x : Fiber c b, |crossing s k x.val| := by
  by_cases forward : ∀ x : Fiber c b, 0 ≤ crossing s k x.val
  · exact abs_sum_eq_sum_abs_of_nonneg fun x _ => forward x
  · push Not at forward
    obtain ⟨i, hi⟩ := forward
    have backward (j : Fiber c b) : crossing s k j.val ≤ 0 := by
      by_contra! hj
      have hi' : k < i.val.1.2.val ∧ (s.matching i.val).1.2.val ≤ k := by
        unfold crossing leftOfCut unitLeftCut leftCutIndicator at hi
        split_ifs at hi <;> omega
      have hj' : j.val.1.2.val ≤ k ∧ k < (s.matching j.val).1.2.val := by
        unfold crossing leftOfCut unitLeftCut leftCutIndicator at hj
        split_ifs at hj <;> omega
      have earlier : j.val.1.2.val < i.val.1.2.val := lt_of_le_of_lt hj'.1 hi'.1
      have orderedDates := h b (i := j) (j := i) (Fin.lt_def.mpr earlier)
      exact (not_le_of_gt (lt_of_le_of_lt hi'.2 hj'.2)) (Fin.le_def.mp orderedDates)
    exact abs_sum_eq_sum_abs_of_nonpos fun x _ => backward x

theorem ordered_totalDelay (s : Settlement c r) (h : s.Ordered) :
    totalDelay s = cutDiscrepancy c r := by
  rw [total_crossings]
  unfold cutDiscrepancy
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro k _
  rw [← net_crossings s b k, ordered_cut_tight s h]

/-- The cumulative discrepancy is an attained minimum over all occurrence bijections
that preserve the bearer. No finiteness assumption on the bearer type is needed. -/
theorem least_bearer_preserving_delay_cost (c r : DatedUnits Bearer n)
    (balance : ∀ b, bearerCount c b = bearerCount r b) :
    IsLeast (Set.range (totalDelay (c := c) (r := r))) (cutDiscrepancy c r) := by
  obtain ⟨s, hs⟩ := sorted_settlement_exists balance
  exact ⟨⟨s, ordered_totalDelay s hs⟩, fun _ ⟨t, ht⟩ => ht ▸ cutDiscrepancy_le_totalDelay t⟩

section Swapped

open OptimalTransportKantorovichWassersteinDuality
attribute [local instance] lineMetric

/-- Project away bearer identity and give each occurrence equal probability. -/
def dateLaw (m : DatedUnits Bearer n) (hm : 0 < m.card) : Probability (Fin n) where
  mass d := ((m.map Prod.snd).count d : ℝ) / m.card
  nonneg d := by positivity
  total := by
    rw [← sum_div, ← Nat.cast_sum, Multiset.sum_count_eq_card (by simp), Multiset.card_map]
    exact div_self (by exact_mod_cast hm.ne')

/-- The first bearer is due at zero and the second at one. -/
def swappedClaims : DatedUnits Bool 2 := {(false, 0), (true, 1)}

/-- The first bearer is paid at one and the second at zero. -/
def swappedReceipts : DatedUnits Bool 2 := {(false, 1), (true, 0)}

theorem swapped_delivery_separation :
    wasserstein1 (dateLaw swappedClaims (by decide)) (dateLaw swappedReceipts (by decide)) = 0 ∧
    IsLeast (Set.range (totalDelay (c := swappedClaims) (r := swappedReceipts))) 2 := by
  constructor
  · apply (wasserstein1_eq_zero_iff _ _).mpr
    apply Probability.ext
    funext d
    fin_cases d <;> norm_num [dateLaw, swappedClaims, swappedReceipts, Multiset.count_cons]
  · have balance (b : Bool) : bearerCount swappedClaims b = bearerCount swappedReceipts b := by
      cases b <;> decide
    have value : cutDiscrepancy swappedClaims swappedReceipts = 2 := by decide
    exact value ▸ least_bearer_preserving_delay_cost _ _ balance

end Swapped

end

end DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
