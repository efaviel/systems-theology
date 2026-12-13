import DDF.Foundations.ResourceAllocationAndFairness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Monetary stability, inflation and Cantillon effects

One trading period has a finite ledger and a positive quantity of one composite good.
All balances bid for that good at a single clearing price. Purchasing power is the
quantity a balance commands at that price. A late receiver is observed after prices
adjust and before its nominal balance changes.

Two comparisons use different units. Household neutrality concerns the goods bought
by an entire balance. Stability of the monetary standard concerns the goods bought
by a fixed face amount. Both comparisons are exact over any linearly ordered field.
-/

namespace DDF.Economics.MonetaryStabilityInflationAndCantillonEffects

open scoped BigOperators
open DDF.Foundations.ResourceAllocationAndFairness (FloorOn)

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The aggregate balance and physical quantity are strictly positive in every state. -/
structure Economy (ι K : Type*) [Fintype ι] [Field K] [LinearOrder K] where
  balance : ι → K
  goods : K
  balance_nonneg : FloorOn Finset.univ 0 balance
  money_pos : 0 < ∑ i, balance i
  goods_pos : 0 < goods

/-- Newly issued balances, recorded at their first recipients. -/
structure Issue (ι K : Type*) [Fintype ι] [Field K] [LinearOrder K] where
  credit : ι → K
  credit_nonneg : FloorOn Finset.univ 0 credit
  total_pos : 0 < ∑ i, credit i

abbrev Issue.total (d : Issue ι K) : K := ∑ i, d.credit i

/-- All credits outside the designated recipient group vanish. -/
def Issue.OnlyTo (d : Issue ι K) (insiders : Finset ι) : Prop :=
  ∀ i, i ∉ insiders → d.credit i = 0

namespace Economy

variable (E : Economy ι K)

abbrev supply : K := ∑ i, E.balance i

def priceLevel : K := E.supply / E.goods

def purchasingPower (i : ι) : K := E.balance i / E.priceLevel

theorem priceLevel_pos : 0 < E.priceLevel := div_pos E.money_pos E.goods_pos

omit [IsStrictOrderedRing K] in
/-- Each household commands its initial money share of the available goods. -/
theorem purchasingPower_eq (i : ι) :
    E.purchasingPower i = E.balance i * E.goods / E.supply := by
  rw [purchasingPower, priceLevel, div_div_eq_mul_div]

omit [IsStrictOrderedRing K] in
/-- All household claims together buy exactly the physical quantity offered. -/
theorem sum_purchasingPower : ∑ i, E.purchasingPower i = E.goods := by
  simp only [purchasingPower, ← Finset.sum_div]
  change E.supply / (E.supply / E.goods) = E.goods
  rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ E.money_pos.ne']

/-- A common multiplier on balances with the same physical stock. -/
def scale (k : K) (hk : 0 < k) : Economy ι K where
  balance i := k * E.balance i
  goods := E.goods
  balance_nonneg i hi := mul_nonneg hk.le (E.balance_nonneg i hi)
  money_pos := by rw [← Finset.mul_sum]; exact mul_pos hk E.money_pos
  goods_pos := E.goods_pos

theorem scale_priceLevel (k : K) (hk : 0 < k) :
    (E.scale k hk).priceLevel = k * E.priceLevel := by
  simp only [priceLevel, supply, scale, ← Finset.mul_sum, mul_div_assoc]

/-- The same cancellation covers expansions, contractions and a change of denomination. -/
theorem scale_purchasingPower (k : K) (hk : 0 < k) (i : ι) :
    (E.scale k hk).purchasingPower i = E.purchasingPower i := by
  rw [purchasingPower, scale_priceLevel, purchasingPower]
  exact mul_div_mul_left _ _ hk.ne'

/-- Uniform expansion strictly raises the clearing price while preserving every allocation. -/
theorem proportional_expansion {k : K} (hk : 1 < k) :
    let after := E.scale k (zero_lt_one.trans hk)
    E.priceLevel < after.priceLevel ∧ ∀ i, after.purchasingPower i = E.purchasingPower i := by
  refine ⟨?_, E.scale_purchasingPower k _⟩
  rw [scale_priceLevel]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hk E.priceLevel_pos

variable (d : Issue ι K)

/-- Settle the first round of credits against the existing stock of goods. -/
def inject : Economy ι K where
  balance i := E.balance i + d.credit i
  goods := E.goods
  balance_nonneg i hi := add_nonneg (E.balance_nonneg i hi) (d.credit_nonneg i hi)
  money_pos := by rw [Finset.sum_add_distrib]; exact add_pos E.money_pos d.total_pos
  goods_pos := E.goods_pos

theorem inject_supply : (E.inject d).supply = E.supply + d.total := by
  exact Finset.sum_add_distrib

/-- The price increment per unit of goods is independent of who receives the issue. -/
theorem inject_priceLevel : (E.inject d).priceLevel = E.priceLevel + d.total / E.goods := by
  change (E.inject d).supply / E.goods = E.supply / E.goods + d.total / E.goods
  rw [inject_supply, add_div]

theorem priceLevel_lt_inject : E.priceLevel < (E.inject d).priceLevel := by
  rw [inject_priceLevel]
  exact lt_add_of_pos_right _ (div_pos d.total_pos E.goods_pos)

/-- The positive multiplier converts a household's excess credit into a change in goods. -/
theorem purchasingPower_change (i : ι) :
    (E.inject d).purchasingPower i - E.purchasingPower i =
      E.goods / (E.supply * (E.supply + d.total)) *
        (E.supply * d.credit i - d.total * E.balance i) := by
  simp only [purchasingPower_eq, inject_supply]
  dsimp only [inject]
  have hm : E.supply ≠ 0 := E.money_pos.ne'
  have hn : E.supply + d.total ≠ 0 := (add_pos E.money_pos d.total_pos).ne'
  field_simp [hm, hn]
  ring

private theorem incidence_factor_pos :
    0 < E.goods / (E.supply * (E.supply + d.total)) :=
  div_pos E.goods_pos (mul_pos E.money_pos (add_pos E.money_pos d.total_pos))

/-- A household gains precisely when its credit exceeds its proportional allotment.
The cross products also cover households whose initial balance is zero. -/
theorem gain_iff (i : ι) :
    E.purchasingPower i < (E.inject d).purchasingPower i ↔
      d.total * E.balance i < E.supply * d.credit i := by
  rw [← sub_pos, purchasingPower_change, mul_pos_iff_of_pos_left (E.incidence_factor_pos d),
    sub_pos]

theorem loss_iff (i : ι) :
    (E.inject d).purchasingPower i < E.purchasingPower i ↔
      E.supply * d.credit i < d.total * E.balance i := by
  rw [← sub_neg, purchasingPower_change, ← mul_zero (E.goods / (E.supply * (E.supply + d.total))),
    mul_lt_mul_iff_right₀ (E.incidence_factor_pos d), sub_neg]

/-- Proportional issuance is the unique rule preserving everyone's real allocation. -/
theorem neutral_iff_pro_rata :
    (∀ i, (E.inject d).purchasingPower i = E.purchasingPower i) ↔
      ∀ i, d.credit i = d.total * E.balance i / E.supply := by
  apply forall_congr'
  intro i
  rw [← sub_eq_zero, purchasingPower_change, mul_eq_zero, sub_eq_zero,
    or_iff_right (E.incidence_factor_pos d).ne', eq_div_iff E.money_pos.ne', mul_comm (d.credit i)]

/-- Every departure from proportional issuance creates both a strict winner and a strict loser. -/
theorem nonproportional_redistribution
    (deviation : ∃ i, d.credit i ≠ d.total * E.balance i / E.supply) :
    (∃ i, E.purchasingPower i < (E.inject d).purchasingPower i) ∧
      ∃ j, (E.inject d).purchasingPower j < E.purchasingPower j := by
  obtain ⟨j, hj⟩ := deviation
  have changed (neutral : ∀ i, (E.inject d).purchasingPower i = E.purchasingPower i) : False :=
    hj ((E.neutral_iff_pro_rata d).1 neutral j)
  have totals : (∑ i, (E.inject d).purchasingPower i) = ∑ i, E.purchasingPower i :=
    (E.inject d).sum_purchasingPower.trans E.sum_purchasingPower.symm
  constructor
  · by_contra! hle
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) ↦ hle i)).1 totals
    exact changed fun i ↦ eqs i (Finset.mem_univ i)
  · by_contra! hle
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) ↦ hle i)).1 totals.symm
    exact changed fun i ↦ (eqs i (Finset.mem_univ i)).symm

/-- A late receiver loses exactly the newly issued fraction of its previous real balance. -/
theorem late_receiver_loss (i : ι) (hi : d.credit i = 0) :
    E.purchasingPower i - (E.inject d).purchasingPower i =
      E.purchasingPower i * (d.total / (E.supply + d.total)) := by
  simp only [purchasingPower_eq, inject_supply]
  simp only [inject, hi, add_zero]
  have hm : E.supply ≠ 0 := E.money_pos.ne'
  have hn : E.supply + d.total ≠ 0 := (add_pos E.money_pos d.total_pos).ne'
  field_simp [hm, hn]
  ring

/-- An uncredited household experiences strict erosion exactly when it holds money. -/
theorem outsider_loss_iff {insiders : Finset ι} (h : d.OnlyTo insiders)
    {i : ι} (hi : i ∉ insiders) :
    (E.inject d).purchasingPower i < E.purchasingPower i ↔ 0 < E.balance i := by
  rw [loss_iff, h i hi, mul_zero, mul_pos_iff_of_pos_left d.total_pos]

/-- Conservation identifies the insiders' net gain with the outsiders' total loss. -/
theorem group_transfer [DecidableEq ι] (insiders : Finset ι) :
    (∑ i ∈ insiders, ((E.inject d).purchasingPower i - E.purchasingPower i)) =
      ∑ i ∈ insidersᶜ, (E.purchasingPower i - (E.inject d).purchasingPower i) := by
  have partition (F : Economy ι K) :
      (∑ i ∈ insiders, F.purchasingPower i) + (∑ i ∈ insidersᶜ, F.purchasingPower i) =
        F.goods := (Finset.sum_add_sum_compl insiders F.purchasingPower).trans F.sum_purchasingPower
  have oldSum := partition E
  have newSum := partition (E.inject d)
  change _ + _ = E.goods at newSum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-- One positive outside balance suffices for strictly positive net transfer to the insiders.
Individual insiders can receive credits below their proportional allotments. -/
theorem insider_net_gain [DecidableEq ι] {insiders : Finset ι} (h : d.OnlyTo insiders)
    (outside : ∃ i ∉ insiders, 0 < E.balance i) :
    0 < ∑ i ∈ insiders, ((E.inject d).purchasingPower i - E.purchasingPower i) := by
  rw [group_transfer]
  have loss (i : ι) (hi : i ∈ insidersᶜ) := E.late_receiver_loss d i (h i (Finset.mem_compl.mp hi))
  have fraction := div_pos d.total_pos (add_pos E.money_pos d.total_pos)
  apply (Finset.sum_pos_iff_of_nonneg (fun i hi ↦ ?_)).2
  · obtain ⟨i, hi, hp⟩ := outside
    exact ⟨i, Finset.mem_compl.mpr hi, sub_pos.mpr ((E.outsider_loss_iff d h hi).2 hp)⟩
  · rw [loss i hi]
    exact mul_nonneg (div_nonneg (E.balance_nonneg i (Finset.mem_univ _)) E.priceLevel_pos.le)
      fraction.le

section Standard

/-- Goods represented by one monetary unit. -/
def unitContent : K := E.goods / E.supply

/-- Signed loss of physical content on an unchanged unit of account. -/
def hiddenDilution (F : Economy ι K) : K := E.unitContent - F.unitContent

/-- The stock of goods covers every outstanding unit at the stated physical weight. -/
def KeepsStandard (weight : K) : Prop := E.goods = E.supply * weight

omit [IsStrictOrderedRing K] in
theorem keepsStandard_iff (weight : K) : E.KeepsStandard weight ↔ E.unitContent = weight := by
  rw [KeepsStandard, unitContent, div_eq_iff E.money_pos.ne', mul_comm weight]

omit [IsStrictOrderedRing K] in
/-- A fixed face amount buys its face amount times the physical content of one unit. -/
theorem face_value_in_goods (face : K) : face / E.priceLevel = face * E.unitContent := by
  rw [priceLevel, unitContent, div_div_eq_mul_div, mul_div_assoc]

omit [IsStrictOrderedRing K] in
/-- Unit content is constant exactly when goods and money grow by the same factor. -/
theorem zero_hiddenDilution_iff (F : Economy ι K) :
    E.hiddenDilution F = 0 ↔ F.goods / E.goods = F.supply / E.supply := by
  rw [hiddenDilution, sub_eq_zero, unitContent, unitContent,
    div_eq_div_iff E.money_pos.ne' F.money_pos.ne',
    div_eq_div_iff E.goods_pos.ne' E.money_pos.ne']
  rw [mul_comm F.supply E.goods, eq_comm]

/-- Physical content falls precisely when the gross growth factor of money exceeds that of goods. -/
theorem hiddenDilution_pos_iff (F : Economy ι K) :
    0 < E.hiddenDilution F ↔ F.goods / E.goods < F.supply / E.supply := by
  rw [hiddenDilution, sub_pos, unitContent, unitContent,
    div_lt_div_iff₀ F.money_pos E.money_pos, div_lt_div_iff₀ E.goods_pos E.money_pos,
    mul_comm F.supply E.goods]

/-- An increase in outstanding money against fixed goods dilutes each unchanged unit. -/
theorem inject_hiddenDilution_pos : 0 < E.hiddenDilution (E.inject d) := by
  rw [hiddenDilution, sub_pos, unitContent, unitContent, inject_supply]
  change E.goods / (E.supply + d.total) < E.goods / E.supply
  exact (div_lt_div_iff_of_pos_left E.goods_pos (add_pos E.money_pos d.total_pos)
    E.money_pos).2 (lt_add_of_pos_right _ d.total_pos)

omit [IsStrictOrderedRing K] in
/-- Two ledgers audited against the same physical standard have zero hidden dilution
and honor every fixed nominal claim at exactly the same purchasing power. -/
theorem honest_weights_invariance (F : Economy ι K) {weight : K}
    (old : E.KeepsStandard weight) (new : F.KeepsStandard weight) :
    E.hiddenDilution F = 0 ∧ ∀ face : K, face / F.priceLevel = face / E.priceLevel := by
  have he := (E.keepsStandard_iff weight).1 old
  have hf := (F.keepsStandard_iff weight).1 new
  exact ⟨by rw [hiddenDilution, he, hf, sub_self],
    fun face ↦ by rw [F.face_value_in_goods, E.face_value_in_goods, he, hf]⟩

/-- A constructive way to maintain the old weight under any positive issue. -/
def backedIssue : Economy ι K := { E.inject d with
  goods := (E.supply + d.total) * E.unitContent
  goods_pos := mul_pos (add_pos E.money_pos d.total_pos) (div_pos E.goods_pos E.money_pos) }

/-- The exact extra goods needed to honor the old standard equal the face value issued
times its old unit content. All pre-existing fixed face claims retain their value. -/
theorem backedIssue_accounting :
    (E.backedIssue d).goods - E.goods = d.total * E.unitContent ∧
      E.hiddenDilution (E.backedIssue d) = 0 ∧
      ∀ face : K, face / (E.backedIssue d).priceLevel = face / E.priceLevel := by
  have old : E.KeepsStandard E.unitContent := (E.keepsStandard_iff _).2 rfl
  have new : (E.backedIssue d).KeepsStandard E.unitContent := by
    change (E.supply + d.total) * E.unitContent = (E.inject d).supply * E.unitContent
    rw [inject_supply]
  refine ⟨?_, E.honest_weights_invariance _ old new⟩
  change (E.supply + d.total) * E.unitContent - E.goods = _
  rw [add_mul, ← old, add_sub_cancel_left]

end Standard
end Economy

section Witnesses

/-- Six units are held by the first household and two by the second, against eight goods. -/
private def twoHouseholds : Economy (Fin 2) ℚ where
  balance := ![6, 2]
  goods := 8
  balance_nonneg := by intro i _; fin_cases i <;> norm_num [Fin.isValue]
  money_pos := by norm_num [Fin.sum_univ_succ]
  goods_pos := by norm_num

private def firstRecipient : Issue (Fin 2) ℚ where
  credit := ![4, 0]
  credit_nonneg := by intro i _; fin_cases i <;> norm_num [Fin.isValue]
  total_pos := by norm_num [Fin.sum_univ_succ]

/-- With the same new price and supply, concentrating the issue moves two thirds
of a good from the second household to the first. -/
theorem equal_expansion_countermodel :
    ∃ (E : Economy (Fin 2) ℚ) (d : Issue (Fin 2) ℚ),
      let uniform := E.scale (3 / 2) (by norm_num)
      let targeted := E.inject d
      d.OnlyTo {0} ∧ uniform.supply = targeted.supply ∧
        uniform.priceLevel = 3 / 2 ∧ targeted.priceLevel = 3 / 2 ∧
        (∀ i, uniform.purchasingPower i = E.purchasingPower i) ∧
        targeted.purchasingPower 0 - E.purchasingPower 0 = 2 / 3 ∧
        E.purchasingPower 1 - targeted.purchasingPower 1 = 2 / 3 := by
  refine ⟨twoHouseholds, firstRecipient, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, twoHouseholds.scale_purchasingPower _ _, ?_, ?_⟩
  · intro i hi
    fin_cases i <;> simp_all [firstRecipient, Fin.isValue]
  all_goals norm_num [Economy.purchasingPower, Economy.priceLevel, Economy.supply,
    Economy.inject, Economy.scale, twoHouseholds, firstRecipient, Fin.sum_univ_succ]

/-- A positive credit can still leave its recipient poorer. The outside household
with no initial money experiences zero loss even though the price strictly rises. -/
theorem small_credit_countermodel :
    ∃ (E : Economy (Fin 3) ℚ) (d : Issue (Fin 3) ℚ),
      d.OnlyTo {0, 1} ∧ 0 < d.credit 1 ∧ (E.inject d).purchasingPower 1 < E.purchasingPower 1 ∧
        E.priceLevel < (E.inject d).priceLevel ∧ E.balance 2 = 0 ∧
        (E.inject d).purchasingPower 2 = E.purchasingPower 2 := by
  let E : Economy (Fin 3) ℚ := {
    balance := ![2, 6, 0]
    goods := 8
    balance_nonneg := by intro i _; fin_cases i <;> norm_num [Fin.isValue]
    money_pos := by norm_num [Fin.sum_univ_succ]
    goods_pos := by norm_num }
  let d : Issue (Fin 3) ℚ := {
    credit := ![3, 1, 0]
    credit_nonneg := by intro i _; fin_cases i <;> norm_num [Fin.isValue]
    total_pos := by norm_num [Fin.sum_univ_succ] }
  refine ⟨E, d, ?_, by norm_num [d], ?_, E.priceLevel_lt_inject d, rfl, ?_⟩
  · intro i hi
    fin_cases i <;> simp_all [d, Fin.isValue]
  · norm_num [E.loss_iff, Economy.supply, Issue.total, E, d, Fin.sum_univ_succ]
  · norm_num [Economy.purchasingPower, Economy.inject, E, d]

end Witnesses

open Lean in
run_cmd do
  let root := `DDF.Economics.MonetaryStabilityInflationAndCantillonEffects
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let owned := (← getEnv).constants.map₂.toList.filter fun (name, _) ↦
    root.isPrefixOf (privateToUserName name)
  unless owned.any (fun (name, _) ↦ name == ``equal_expansion_countermodel) do
    throwError "Expected the monetary countermodel in the dependency check"
  for (name, _) in owned do
    let extra := (← collectAxioms name).filter fun dep ↦ !allowed.contains dep
    unless extra.isEmpty do throwError "{name} depends on {extra}"

end DDF.Economics.MonetaryStabilityInflationAndCantillonEffects
