/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
import DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
import DDF.Groundings.FoundationModalProvabilityBridge
import DDF.Economics.DebtUsuryAndJubileeResetDynamics
import DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Debt Cycles, Self-Issued Assurance, Restart Periods, and Fast Relaxation

This module belongs to **systems theology**.

## For Mathematical & Formal-Methods Researchers

- **Discrete Hodge Splitting vs. Non-Fungible Linear Debt:** Models one list of unit claims in
  two formally distinct semantics: as directed monetary edge weights `DebtGraph V` admitting
  discrete Hodge decomposition into a net-balance gradient plus an orthogonal circulation
  remainder (where clearing cancels only cyclic flows and removes nothing on acyclic paths),
  and as bearer-indexed obligations in the ordered substructural linear ledger (where
  canceling monetary loops never erases an unanswered moral injury to a named bearer).
- **Kripke Self-Examination Frames & Extra-Nos Verdict:** Formalizes self-examination as walks
  on an accessibility frame and contrasts self-issued certificates with an external (*extra
  nos*) verdict followed by silence on the rational scrupulosity recurrence, proving when
  internal loops fail to settle assurance.
- **Restart Periods & Strong Mpemba Relaxation:** Characterizes finitely supported waiting-time
  laws, deterministic restart periods, and an exact strong Mpemba effect on a symmetric
  three-state chain (rates `1 / 2` and `1 / 4`) where a state starting four times farther in
  `L^1` distance with zero slow-mode loading overtakes and relaxes strictly faster than a
  closer state. Certified with 6 direct-pruned `ConstraintTransfer` entries, a monomorphic
  master theorem, and `#ddf_audit_frontier_module`.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Enforces Rules 1, 4, and 8 of systems theology: financial
  clearing is valuable for releasing redundant liquidity loops, yet a net deficit debtor or an
  injured named bearer cannot be cleared away by purely internal rearrangements; likewise,
  anxious self-auditing loops cannot manufacture objective assurance without an anchored
  external verdict (*extra nos*).
- **Scriptural Resonances (Structural & Theological):** Framed strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, the distinction between
  periodic debt-cycle reset, concrete bearer restoration, and anchored external assurance
  resonates with Leviticus 25 (Jubilee release resetting unpayable debt-accumulation cycles),
  Exodus 22:1-15 and Luke 19:8 (non-fungible named restitution), and Luke 16:10-12 (honest
  accounting in concrete ledgers).
- **Epistemic Boundary:** The kernel proves exact graph-clearing, linear-ledger, accessibility,
  and Markov-relaxation theorems on declared finite structures; theological applications to
  assurance and pastoral economics remain explicit bridge interpretations rather than bare
  deductions from graph theory.

## Overview

One list of unit claims is read in two ways. As money, a claim from `u` to `v`
adds one unit to the weight of the edge `u → v`, and a nonnegative flow with zero
net balance at every node can be subtracted without changing what any party is
owed on net. As a wrong, the same claim is a linear debt indexed by its bearer,
and the ordered integer model of the linear ledger counts every such debt until
it is either still listed as due or answered by a payment to that bearer.

On the money side the edge fields split in the discrete Hodge way: a gradient
that carries every net balance, and a remainder with zero net balance at every
node that is orthogonal to all gradients. Clearing removes only part of that
remainder, and on a path with no cycle it can remove nothing.

The court of self-examination is an accessibility frame, and self-examination is
a walk along its accessibility relation. The reassurance model is the rational
recurrence of the scrupulosity module, with one verdict from outside followed by
silence as the alternative to self-issued certificates. Waiting times have finite
support, restart periods are deterministic unless a mixture is stated, and the
three-state chain is symmetric, so its stationary law is uniform.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.JubileeHodgeAndExtraNos

open Finset Filter
open scoped BigOperators Topology
open DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
open DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
open DDF.Groundings.FoundationModalProvabilityBridge
open DDF.Economics.DebtUsuryAndJubileeResetDynamics
open DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
open DDF.Reality.TypedBridgeConstitution
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Foundations.DiscreteAffineDynamics (pow_eventually_lt)

noncomputable section

/-! ## Section 1. Clearing debt cycles and the bearer-indexed ledger -/

section DebtNetwork

variable {V : Type} [Fintype V]

/-- What node `v` is owed minus what it owes. The weight `w u v` is owed by `u` to `v`. -/
def netBalance (w : V → V → ℚ) (v : V) : ℚ := (∑ u, w u v) - ∑ u, w v u

/-- Everything node `v` owes, before netting against what it is owed. -/
def owed (w : V → V → ℚ) (v : V) : ℚ := ∑ u, w v u

/-- The sum of all outstanding edge weights. -/
def grossDebt (w : V → V → ℚ) : ℚ := ∑ u, ∑ v, w u v

/-- A nonnegative flow that leaves every node with zero net balance. -/
def IsCirculation (c : V → V → ℚ) : Prop :=
  (∀ v, netBalance c v = 0) ∧ ∀ u v, 0 ≤ c u v

/-- The total of the positive net balances, which is what net creditors are owed. -/
def imbalanceFloor (w : V → V → ℚ) : ℚ := ∑ v, max 0 (netBalance w v)

/-- A finite directed debt network with nonnegative weights. -/
structure DebtGraph (V : Type) [Fintype V] where
  w : V → V → ℚ
  nonneg : ∀ u v, 0 ≤ w u v

/-- A circulation that never cancels more than an edge carries. -/
structure Clearing (G : DebtGraph V) where
  flow : V → V → ℚ
  circulation : IsCirculation flow
  feasible : ∀ u v, flow u v ≤ G.w u v

/-- The network left after the circulation is cancelled edge by edge. -/
def DebtGraph.clear (G : DebtGraph V) (K : Clearing G) : DebtGraph V where
  w := G.w - K.flow
  nonneg u v := sub_nonneg.mpr (K.feasible u v)

private theorem netBalance_sub (w c : V → V → ℚ) (v : V) :
    netBalance (w - c) v = netBalance w v - netBalance c v := by
  simp only [netBalance, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

private theorem grossDebt_sub (w c : V → V → ℚ) :
    grossDebt (w - c) = grossDebt w - grossDebt c := by
  simp only [grossDebt, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Cancelling a feasible circulation leaves every net balance where it was and
lowers gross debt by exactly the amount cancelled. -/
theorem financial_circulation_jubilee_preserves_all_net_balances (G : DebtGraph V)
    (K : Clearing G) :
    (∀ v, netBalance (G.clear K).w v = netBalance G.w v) ∧
    grossDebt (G.clear K).w = grossDebt G.w - grossDebt K.flow ∧
    (0 < grossDebt K.flow → grossDebt (G.clear K).w < grossDebt G.w) := by
  have gross : grossDebt (G.clear K).w = grossDebt G.w - grossDebt K.flow := grossDebt_sub _ _
  refine ⟨fun v => ?_, gross, fun pos => by rw [gross]; exact sub_lt_self _ pos⟩
  change netBalance (G.w - K.flow) v = _
  rw [netBalance_sub, K.circulation.1 v, sub_zero]

/-- Gross debt can never fall below what the net creditors are owed. -/
theorem imbalance_floor_le_grossDebt (G : DebtGraph V) : imbalanceFloor G.w ≤ grossDebt G.w := by
  have inflow : grossDebt G.w = ∑ v, ∑ u, G.w u v := Finset.sum_comm
  rw [inflow]
  apply Finset.sum_le_sum
  intro v _
  have out : 0 ≤ ∑ u, G.w v u := Finset.sum_nonneg fun u _ => G.nonneg v u
  have inn : 0 ≤ ∑ u, G.w u v := Finset.sum_nonneg fun u _ => G.nonneg u v
  exact max_le inn (by unfold netBalance; linarith)

/-- No clearing, however chosen, pushes gross debt below the original net claims. -/
theorem clearing_never_breaks_imbalance_floor (G : DebtGraph V) (K : Clearing G) :
    imbalanceFloor G.w ≤ grossDebt (G.clear K).w := by
  have same : imbalanceFloor (G.clear K).w = imbalanceFloor G.w := by
    unfold imbalanceFloor
    exact Finset.sum_congr rfl fun v _ => by
      rw [(financial_circulation_jubilee_preserves_all_net_balances G K).1 v]
  exact same ▸ imbalance_floor_le_grossDebt (G.clear K)

/-- A network can be cleared to nothing exactly when nobody is a net creditor or
net debtor. Any net imbalance survives every circulation clearing. -/
theorem full_clearing_iff_balanced (G : DebtGraph V) :
    (∃ K : Clearing G, grossDebt (G.clear K).w = 0) ↔ ∀ v, netBalance G.w v = 0 := by
  constructor
  · rintro ⟨K, zero⟩ v
    have rows := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
      Finset.sum_nonneg fun x _ => (G.clear K).nonneg u x).1 zero
    have entry (u x : V) : (G.clear K).w u x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => (G.clear K).nonneg u y).1
        (rows u (Finset.mem_univ u)) x (Finset.mem_univ x)
    rw [← (financial_circulation_jubilee_preserves_all_net_balances G K).1 v]
    simp [netBalance, entry]
  · intro balanced
    refine ⟨⟨G.w, ⟨balanced, G.nonneg⟩, fun _ _ => le_rfl⟩, ?_⟩
    simp [grossDebt, DebtGraph.clear]

/-- What a node still owes after clearing is at least its original net debt. -/
theorem owed_after_clearing_ge_net_debt (G : DebtGraph V) (K : Clearing G) (v : V) :
    -netBalance G.w v ≤ owed (G.clear K).w v := by
  rw [← (financial_circulation_jubilee_preserves_all_net_balances G K).1 v]
  have inn : 0 ≤ ∑ u, (G.clear K).w u v := Finset.sum_nonneg fun u _ => (G.clear K).nonneg u v
  unfold netBalance owed
  linarith

/-- Every edge keeps a weight between zero and what it carried before. -/
theorem clearing_keeps_every_edge_within_its_weight (G : DebtGraph V) (K : Clearing G) (u v : V) :
    0 ≤ (G.clear K).w u v ∧ (G.clear K).w u v ≤ G.w u v :=
  ⟨sub_nonneg.mpr (K.feasible u v), sub_le_self _ (K.circulation.2 u v)⟩

/-- Clearing never increases what a node owes. -/
theorem owed_after_clearing_le (G : DebtGraph V) (K : Clearing G) (v : V) :
    owed (G.clear K).w v ≤ owed G.w v :=
  Finset.sum_le_sum fun u _ => sub_le_self _ (K.circulation.2 v u)

/-! ### Gradients, circulations and the discrete Hodge splitting -/

/-- The edge field of a potential: what `v` holds above `u`. -/
def grad (φ : V → ℚ) (u v : V) : ℚ := φ v - φ u

/-- The inner product of two edge fields, summed over every ordered pair. -/
def edgeInner (f g : V → V → ℚ) : ℚ := ∑ u, ∑ v, f u v * g u v

/-- The potential whose gradient carries all the net balances of `f`. -/
def hodgePotential (f : V → V → ℚ) (v : V) : ℚ := netBalance f v / (2 * Fintype.card V)

/-- Pairing an edge field with a gradient reads off its net balances. -/
theorem edgeInner_grad_eq_potential_weighted_balance (c : V → V → ℚ) (φ : V → ℚ) :
    edgeInner c (grad φ) = ∑ v, φ v * netBalance c v := by
  have split : edgeInner c (grad φ) = (∑ v, ∑ u, c u v * φ v) - ∑ u, ∑ v, c u v * φ u := by
    simp only [edgeInner, grad, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [split, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [netBalance, mul_sub, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- Exact discrete Hodge orthogonality. A field with zero net balance at every
node is orthogonal to the gradient of every potential. No sign condition on the
field is needed. -/
theorem circulation_orthogonal_to_every_gradient (c : V → V → ℚ)
    (balanced : ∀ v, netBalance c v = 0) (φ : V → ℚ) : edgeInner c (grad φ) = 0 := by
  rw [edgeInner_grad_eq_potential_weighted_balance]
  exact Finset.sum_eq_zero fun v _ => by rw [balanced v, mul_zero]

private theorem netBalance_total (f : V → V → ℚ) : ∑ v, netBalance f v = 0 := by
  simp only [netBalance, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

private theorem netBalance_grad (φ : V → ℚ) (v : V) :
    netBalance (grad φ) v = 2 * (Fintype.card V * φ v - ∑ u, φ u) := by
  simp only [netBalance, grad, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

private theorem edgeInner_add_self (g c : V → V → ℚ) :
    edgeInner (g + c) (g + c) = edgeInner g g + 2 * edgeInner c g + edgeInner c c := by
  simp only [edgeInner, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

private theorem netBalance_grad_hodgePotential [Nonempty V] (f : V → V → ℚ) (v : V) :
    netBalance (grad (hodgePotential f)) v = netBalance f v := by
  have card : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mean : ∑ u, hodgePotential f u = 0 := by
    simp only [hodgePotential, ← Finset.sum_div, netBalance_total, zero_div]
  rw [netBalance_grad, mean, hodgePotential]
  field_simp
  ring

/-- Discrete Hodge decomposition on the complete directed graph of any finite
nonempty set of parties. Every edge field is the gradient of `hodgePotential`
plus a remainder with zero net balance at every node. The two parts are
orthogonal, their squared norms add, and the splitting is unique: any other
gradient plus balanced remainder has the same gradient and the same remainder. -/
theorem discrete_hodge_decomposition [Nonempty V] (f : V → V → ℚ) :
    (∀ v, netBalance (f - grad (hodgePotential f)) v = 0) ∧
    edgeInner (f - grad (hodgePotential f)) (grad (hodgePotential f)) = 0 ∧
    edgeInner f f = edgeInner (grad (hodgePotential f)) (grad (hodgePotential f)) +
      edgeInner (f - grad (hodgePotential f)) (f - grad (hodgePotential f)) ∧
    ∀ (ψ : V → ℚ) (d : V → V → ℚ), f = grad ψ + d → (∀ v, netBalance d v = 0) →
      grad ψ = grad (hodgePotential f) ∧ d = f - grad (hodgePotential f) := by
  have balanced (v : V) : netBalance (f - grad (hodgePotential f)) v = 0 := by
    rw [netBalance_sub, netBalance_grad_hodgePotential, sub_self]
  have orth := circulation_orthogonal_to_every_gradient _ balanced (hodgePotential f)
  refine ⟨balanced, orth, ?_, fun ψ d split dBalanced => ?_⟩
  · have whole := edgeInner_add_self (grad (hodgePotential f)) (f - grad (hodgePotential f))
    rw [add_sub_cancel, orth] at whole
    linarith
  · have same : grad (fun v => ψ v - hodgePotential f v) =
        (f - grad (hodgePotential f)) - d := by
      funext u v
      have at_edge := congrFun (congrFun split u) v
      simp only [Pi.add_apply, Pi.sub_apply, grad] at at_edge ⊢
      linarith
    have restBalanced (v : V) : netBalance ((f - grad (hodgePotential f)) - d) v = 0 := by
      rw [netBalance_sub, balanced, dBalanced, sub_self]
    have null := circulation_orthogonal_to_every_gradient _ restBalanced
      (fun v => ψ v - hodgePotential f v)
    rw [← same] at null
    have rows := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => mul_self_nonneg _).1 null
    have entry (u v : V) : grad (fun v => ψ v - hodgePotential f v) u v = 0 :=
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_self_nonneg _).1
        (rows u (Finset.mem_univ u)) v (Finset.mem_univ v))
    have gradSame : grad ψ = grad (hodgePotential f) := by
      funext u v
      have h := entry u v
      simp only [grad] at h ⊢
      linarith
    refine ⟨gradSame, ?_⟩
    funext u v
    have whole := congrFun (congrFun split u) v
    have part := congrFun (congrFun gradSame u) v
    simp only [Pi.add_apply, Pi.sub_apply] at whole ⊢
    linarith

/-- Clearing removes only a balanced field, so it is invisible to every potential:
the cancelled flow is orthogonal to every gradient and the cleared network keeps
the gradient part of the original one. -/
theorem clearing_leaves_gradient_component_untouched (G : DebtGraph V) (K : Clearing G) :
    (∀ φ : V → ℚ, edgeInner K.flow (grad φ) = 0) ∧
    (∀ φ : V → ℚ, edgeInner (G.clear K).w (grad φ) = edgeInner G.w (grad φ)) ∧
    hodgePotential (G.clear K).w = hodgePotential G.w := by
  have kept := (financial_circulation_jubilee_preserves_all_net_balances G K).1
  refine ⟨circulation_orthogonal_to_every_gradient _ K.circulation.1, fun φ => ?_, ?_⟩
  · rw [edgeInner_grad_eq_potential_weighted_balance,
      edgeInner_grad_eq_potential_weighted_balance]
    exact Finset.sum_congr rfl fun v _ => by rw [kept v]
  · funext v
    rw [hodgePotential, hodgePotential, kept v]

/-! ### One list of claims, read as money and as wrongs -/

variable [DecidableEq V]

/-- Each listed pair `(u, v)` is one unit owed by `u` to `v`. -/
def weightOf (claims : List (V × V)) : V → V → ℚ := fun u v => (claims.count (u, v) : ℚ)

def DebtGraph.ofClaims (claims : List (V × V)) : DebtGraph V :=
  ⟨weightOf claims, fun _ _ => Nat.cast_nonneg _⟩

/-- The wronged party of each claim, with multiplicity. -/
def bearers (claims : List (V × V)) : Multiset V := (claims.map Prod.snd : List V)

/-- Gross financial debt at issue equals the number of claims. -/
theorem grossDebt_weightOf (claims : List (V × V)) :
    grossDebt (weightOf claims) = claims.length := by
  have h := Multiset.sum_count_eq_card (s := (Finset.univ : Finset (V × V)))
    (m := (claims : Multiset (V × V))) (fun a _ => Finset.mem_univ a)
  simp only [Multiset.coe_count, Multiset.coe_card] at h
  unfold grossDebt weightOf
  rw [← Fintype.sum_prod_type', ← Nat.cast_sum, h]

end DebtNetwork

/-! ### The linear ledger counts every claim -/

section MoralLedger

variable {V T : Type}

/-- Price every outstanding debt at minus one and everything else at zero. -/
def duePrice : Entry V T → ℤ
  | .due _ => -1
  | _ => 0

/-- The number of debts a plan still lists as due. -/
def outstanding (plan : List (Entry V T)) : ℕ :=
  plan.countP fun e => match e with
    | .due _ => true
    | _ => false

private theorem weight_duePrice (plan : List (Entry V T)) :
    weight duePrice (plan : Multiset (Entry V T)) = -(outstanding plan : ℤ) := by
  induction plan with
  | nil => rfl
  | cons a rest ih =>
    have step : weight duePrice ((a :: rest : List (Entry V T)) : Multiset (Entry V T)) =
        duePrice a + weight duePrice (rest : Multiset (Entry V T)) := by
      simp [weight]
    rw [step, ih]
    cases a <;> simp [duePrice, outstanding]

private theorem duePrice_free_on_publications (publications : Multiset T) :
    ∀ s ∈ publications.map (Sum.inr : T → Source V T), duePrice (issue s) ≤ 0 := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := Multiset.mem_map.1 hs
  exact le_rfl

/-- Read the budget inequality at the due price as a count of claims. -/
private theorem count_of_due_budget (wronged pays : Multiset V) (plan : List (Entry V T))
    (h : weight duePrice (plan : Multiset (Entry V T)) ≤
      weight (fun s : Source V T => duePrice (issue s)) (wronged.map Sum.inl) +
        weight (paymentWeight (duePrice (V := V) (T := T))) pays) :
    wronged.card ≤ outstanding plan + pays.card := by
  have stock : weight (fun s : Source V T => duePrice (issue s)) (wronged.map Sum.inl) =
      -(wronged.card : ℤ) := by
    simp [weight, Multiset.map_map, issue, duePrice]
  have unit : paymentWeight (duePrice (V := V) (T := T)) = fun _ => 1 := by
    funext v
    simp [paymentWeight, duePrice]
  have paid : weight (paymentWeight (duePrice (V := V) (T := T))) pays = (pays.card : ℤ) := by
    simp [weight, unit]
  rw [weight_duePrice, stock, paid] at h
  omega

/-- A claim leaves the ledger only as a debt still due or through a payment to its
own bearer. Statements the debtor publishes, however often, retire nothing. -/
theorem moral_claims_conserved_under_valid_ledger (wronged : Multiset V)
    (publications : Multiset T) (pays : Multiset V) (plan : List (Entry V T))
    (valid : Ledger (wronged.map Sum.inl) (publications.map Sum.inr) pays plan) :
    wronged.card ≤ outstanding plan + pays.card :=
  count_of_due_budget wronged pays plan
    (budget ((ledger_iff_integerValid _ _ _ _).1 valid) duePrice (duePrice_free_on_publications _))

private theorem demand_count_le (plan : List (Entry V T)) [DecidableEq V] [DecidableEq T]
    (v : V) : (demand plan).count (Sum.inl v) ≤ (deliveries plan).count v + outstanding plan := by
  induction plan with
  | nil => simp [demand, deliveries, outstanding]
  | cons a rest ih =>
    have head : demand (a :: rest) = need a ::ₘ demand rest := by
      simp [demand, ← Multiset.cons_coe]
    rw [head, Multiset.count_cons]
    cases a with
    | due b =>
      have more : outstanding (Entry.due b :: rest) = outstanding rest + 1 := by
        simp [outstanding]
      have same : deliveries (Entry.due (T := T) b :: rest) = deliveries rest := rfl
      rw [more, same]
      split_ifs <;> omega
    | receipt b =>
      have more : outstanding (Entry.receipt b :: rest) = outstanding rest := by
        simp [outstanding]
      have grows : deliveries (Entry.receipt (T := T) b :: rest) = b ::ₘ deliveries rest := rfl
      rw [more, grows, Multiset.count_cons]
      have agree : (Sum.inl v = need (Entry.receipt (T := T) b)) ↔ v = b := by
        simp [need]
      by_cases hv : v = b
      · rw [ite_eq_left (agree.2 hv), ite_eq_left hv]
        omega
      · rw [ite_eq_right (fun h => hv (agree.1 h)), ite_eq_right hv]
        omega
    | truth t =>
      have more : outstanding (Entry.truth t :: rest) = outstanding rest := by
        simp [outstanding]
      have same : deliveries (Entry.truth (V := V) t :: rest) = deliveries rest := rfl
      have other : ¬ (Sum.inl v = need (Entry.truth (V := V) t)) := by simp [need]
      rw [more, same, ite_eq_right other]
      omega

/-- Conservation holds bearer by bearer and not only in total. In any valid ledger
each wronged party appears among the payments and the debts still due at least as
often as it was wronged. A plan with nothing left due therefore pays every bearer
in full, however many statements are published. -/
theorem settlement_without_dues_pays_every_bearer [DecidableEq V] [DecidableEq T]
    (wronged : Multiset V) (publications : Multiset T) (pays : Multiset V)
    (plan : List (Entry V T))
    (valid : Ledger (wronged.map Sum.inl) (publications.map Sum.inr) pays plan) :
    (∀ v, wronged.count v ≤ pays.count v + outstanding plan) ∧
    (outstanding plan = 0 → wronged ≤ pays) := by
  obtain ⟨paid, covered, -⟩ := (ledger_iff _ _ _ _).1 valid
  have each (v : V) : wronged.count v ≤ pays.count v + outstanding plan := by
    have stock : (wronged.map (Sum.inl : V → Source V T)).count (Sum.inl v) = wronged.count v :=
      Multiset.count_map_eq_count' _ _ Sum.inl_injective v
    have le := Multiset.le_iff_count.1 covered (Sum.inl v)
    rw [stock] at le
    rw [paid]
    exact le.trans (demand_count_le plan v)
  refine ⟨each, fun settled => Multiset.le_iff_count.2 fun v => ?_⟩
  have h := each v
  rwa [settled, add_zero] at h

/-- With debts outstanding, no ledger closes on an empty plan, whatever is published
and whatever is paid. -/
theorem moral_debts_never_vanish_on_empty_plan (wronged : Multiset V)
    (publications : Multiset T) (pays : Multiset V) (owing : wronged ≠ 0) :
    ¬ Ledger (wronged.map Sum.inl) (publications.map Sum.inr) pays ([] : List (Entry V T)) := by
  intro h
  have empty := ((zero_delivery_iff _ _ _).1 h).1
  exact owing (Multiset.map_eq_zero.1 empty)

end MoralLedger

/-! ### The three-party cycle with a surplus claim -/

/-- The cycle `0 → 1 → 2 → 0` with `s` further unit claims from `0` to `1`. -/
def surplusCycleClaims (s : ℕ) : List (Fin 3 × Fin 3) :=
  [(0, 1), (1, 2), (2, 0)] ++ List.replicate s (0, 1)

def cycleFlow : Fin 3 → Fin 3 → ℚ := weightOf [(0, 1), (1, 2), (2, 0)]

private theorem cycleFlow_apply (u v : Fin 3) : cycleFlow u v = if v = u + 1 then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp [cycleFlow, weightOf]

private theorem weightOf_surplus (s : ℕ) (u v : Fin 3) :
    weightOf (surplusCycleClaims s) u v = cycleFlow u v + if u = 0 ∧ v = 1 then (s : ℚ) else 0 := by
  unfold weightOf surplusCycleClaims cycleFlow weightOf
  rw [List.count_append, List.count_replicate, Nat.cast_add]
  congr 1
  fin_cases u <;> fin_cases v <;> simp

/-- Cancel one unit around the cycle and leave the surplus claims alone. -/
def cycleClearing (s : ℕ) : Clearing (DebtGraph.ofClaims (surplusCycleClaims s)) where
  flow := cycleFlow
  circulation := by
    refine ⟨fun v => ?_, fun u v => ?_⟩
    · fin_cases v <;>
        (unfold netBalance
         rw [Fin.sum_univ_three, Fin.sum_univ_three]
         simp [cycleFlow, weightOf])
    · rw [cycleFlow_apply]
      split_ifs <;> norm_num
  feasible u v := by
    change cycleFlow u v ≤ weightOf (surplusCycleClaims s) u v
    rw [weightOf_surplus]
    split_ifs
    · exact le_add_of_nonneg_right (Nat.cast_nonneg s)
    · exact (add_zero _).ge

private theorem owed_cleared_cycle (s : ℕ) :
    owed ((DebtGraph.ofClaims (surplusCycleClaims s)).clear (cycleClearing s)).w 0 = s := by
  change ∑ u, (weightOf (surplusCycleClaims s) 0 u - cycleFlow 0 u) = s
  rw [Fin.sum_univ_three]
  simp only [weightOf_surplus]
  simp

private theorem owed_cycle (s : ℕ) :
    owed (DebtGraph.ofClaims (surplusCycleClaims s)).w 0 = 1 + s := by
  change ∑ u, weightOf (surplusCycleClaims s) 0 u = 1 + s
  rw [Fin.sum_univ_three]
  simp only [weightOf_surplus]
  simp [cycleFlow, weightOf]

/-- The wronged parties of the same claims, entered as linear stock. -/
def cycleStock (s : ℕ) : Multiset (Source (Fin 3) Unit) :=
  (bearers (surplusCycleClaims s)).map Sum.inl

/-- The cycle's three units clear at no cost to any party, leaving exactly the
surplus. Entered as wrongs, all `3 + s` claims remain: none is released by the
cycle, none by publication, and each leaves only as still due or as paid to its
bearer. A creditor who reissues the debts as freely discardable can drop them. -/
theorem cycle3_financial_clearing_vs_moral_debt_impossibility (s : ℕ) :
    grossDebt (DebtGraph.ofClaims (surplusCycleClaims s)).w = 3 + s ∧
    grossDebt ((DebtGraph.ofClaims (surplusCycleClaims s)).clear (cycleClearing s)).w = s ∧
    (∀ v, netBalance ((DebtGraph.ofClaims (surplusCycleClaims s)).clear (cycleClearing s)).w v =
      netBalance (DebtGraph.ofClaims (surplusCycleClaims s)).w v) ∧
    (netBalance (DebtGraph.ofClaims (surplusCycleClaims s)).w 0 = -s ∧
      netBalance (DebtGraph.ofClaims (surplusCycleClaims s)).w 1 = s ∧
      netBalance (DebtGraph.ofClaims (surplusCycleClaims s)).w 2 = 0) ∧
    (∀ (publications : Multiset Unit) (pays : Multiset (Fin 3)),
      ¬ Ledger (cycleStock s) (publications.map Sum.inr) pays []) ∧
    (∀ (publications : Multiset Unit) (pays : Multiset (Fin 3)) (plan : List (Entry (Fin 3) Unit)),
      Ledger (cycleStock s) (publications.map Sum.inr) pays plan →
        3 + s ≤ outstanding plan + pays.card) ∧
    Ledger (T := Unit) 0 (cycleStock s) 0 [] := by
  have clearing := financial_circulation_jubilee_preserves_all_net_balances
    (DebtGraph.ofClaims (surplusCycleClaims s)) (cycleClearing s)
  have gross : grossDebt (DebtGraph.ofClaims (surplusCycleClaims s)).w = 3 + s := by
    change grossDebt (weightOf (surplusCycleClaims s)) = 3 + s
    rw [grossDebt_weightOf]
    simp [surplusCycleClaims]
    ring
  have cycleGross : grossDebt cycleFlow = 3 := by
    change grossDebt (weightOf [(0, 1), (1, 2), (2, 0)]) = 3
    rw [grossDebt_weightOf]
    norm_num
  have count : (bearers (surplusCycleClaims s)).card = 3 + s := by
    simp [bearers, surplusCycleClaims]
    omega
  have b0 : netBalance (DebtGraph.ofClaims (surplusCycleClaims s)).w 0 = -s := by
    change netBalance (weightOf (surplusCycleClaims s)) 0 = _
    unfold netBalance
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [weightOf_surplus]
    simp [cycleFlow, weightOf]
  have b1 : netBalance (DebtGraph.ofClaims (surplusCycleClaims s)).w 1 = s := by
    change netBalance (weightOf (surplusCycleClaims s)) 1 = _
    unfold netBalance
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [weightOf_surplus]
    simp [cycleFlow, weightOf]
  have b2 : netBalance (DebtGraph.ofClaims (surplusCycleClaims s)).w 2 = 0 := by
    change netBalance (weightOf (surplusCycleClaims s)) 2 = _
    unfold netBalance
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [weightOf_surplus]
    simp [cycleFlow, weightOf]
  refine ⟨gross, ?_, clearing.1, ⟨b0, b1, b2⟩, ?_, ?_, ?_⟩
  · rw [clearing.2.1, gross]
    change (3 : ℚ) + s - grossDebt cycleFlow = s
    rw [cycleGross]
    ring
  · intro publications pays
    apply moral_debts_never_vanish_on_empty_plan
    intro empty
    have := congrArg Multiset.card empty
    rw [count] at this
    simp at this
  · intro publications pays plan valid
    have h := count_of_due_budget (bearers (surplusCycleClaims s)) pays plan
      (budget ((ledger_iff_integerValid _ _ _ _).1 valid) duePrice
        (duePrice_free_on_publications publications))
    rwa [count] at h
  · exact (promoted_portfolio_erases (T := Unit) (bearers (surplusCycleClaims s))).1

/-- For the cycle with any number of surplus claims, whatever is published, a plan
that leaves nothing due closes only if the payments cover every bearer with its
full multiplicity. The plan that issues one receipt per claim attains the bound
with exactly those payments. -/
theorem cycle3_settlement_requires_each_bearer (s : ℕ) (publications : Multiset Unit)
    (pays : Multiset (Fin 3)) (plan : List (Entry (Fin 3) Unit))
    (settled : outstanding plan = 0) :
    (Ledger (cycleStock s) (publications.map Sum.inr) pays plan →
      bearers (surplusCycleClaims s) ≤ pays) ∧
    Ledger (cycleStock s) (publications.map Sum.inr) (bearers (surplusCycleClaims s))
      ((surplusCycleClaims s).map fun claim => Entry.receipt claim.2) := by
  refine ⟨fun valid =>
    (settlement_without_dues_pays_every_bearer _ publications pays plan valid).2 settled, ?_⟩
  have delivered : ∀ claims : List (Fin 3 × Fin 3),
      deliveries (claims.map fun claim => Entry.receipt (T := Unit) claim.2) = bearers claims := by
    intro claims
    induction claims with
    | nil => rfl
    | cons a rest ih =>
      change a.2 ::ₘ deliveries (rest.map fun claim => Entry.receipt (T := Unit) claim.2) = _
      rw [ih]
      rfl
  have needed : ∀ claims : List (Fin 3 × Fin 3),
      demand (claims.map fun claim => Entry.receipt (T := Unit) claim.2) =
        (bearers claims).map Sum.inl := by
    intro claims
    simp [demand, bearers, need, Function.comp_def]
  have closes := ledger_of_draws (stock := cycleStock s)
    (offers := publications.map (Sum.inr : Unit → Source (Fin 3) Unit))
    (plan := (surplusCycleClaims s).map fun claim => Entry.receipt claim.2) 0
    (Multiset.zero_subset _) (by rw [add_zero, needed]; rfl)
  rwa [delivered] at closes

/-- For the bare cycle, the plan that issues one receipt to each bearer closes
exactly when one payment is directed to each of the three bearers. -/
theorem cycle3_exact_settlement_iff (pays : Multiset (Fin 3)) :
    Ledger (cycleStock 0) 0 pays [.receipt 1, .receipt 2, .receipt 0] ↔ pays = {1, 2, 0} := by
  rw [ledger_iff]
  constructor
  · rintro ⟨paid, _⟩
    exact paid
  · rintro rfl
    exact ⟨rfl, le_of_eq (by decide), fun _ _ => by
      congr 1⟩

/-! ### A path with no cycle: the gap that no clearing closes -/

/-- The path `0 → 1 → 2` with one unit on each edge and no edge back. -/
def pathClaims : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]

private theorem weightOf_path (u v : Fin 3) :
    weightOf pathClaims u v = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp [weightOf, pathClaims]

/-- On the path the net claims come to one while gross debt is two, and the gap
cannot be closed: the only feasible circulation is zero on every edge, so every
clearing leaves gross debt at two. The floor of `imbalance_floor_le_grossDebt` is
reached by clearing exactly when the surplus over it lies on cycles. -/
theorem acyclic_path_gap_survives_every_clearing :
    imbalanceFloor (DebtGraph.ofClaims pathClaims).w = 1 ∧
    grossDebt (DebtGraph.ofClaims pathClaims).w = 2 ∧
    ∀ K : Clearing (DebtGraph.ofClaims pathClaims),
      (∀ u v, K.flow u v = 0) ∧
      grossDebt ((DebtGraph.ofClaims pathClaims).clear K).w = 2 := by
  have gross : grossDebt (DebtGraph.ofClaims pathClaims).w = 2 := by
    change grossDebt (weightOf pathClaims) = 2
    rw [grossDebt_weightOf]
    norm_num [pathClaims]
  refine ⟨?_, gross, fun K => ?_⟩
  · change ∑ v, max 0 (netBalance (weightOf pathClaims) v) = 1
    simp only [netBalance, Fin.sum_univ_three, weightOf_path]
    norm_num
  · have upper (u v : Fin 3) :
        K.flow u v ≤ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else 0 :=
      (K.feasible u v).trans_eq (weightOf_path u v)
    have lower := K.circulation.2
    have at0 := K.circulation.1 0
    have at2 := K.circulation.1 2
    simp only [netBalance, Fin.sum_univ_three] at at0 at2
    have u00 := upper 0 0
    have u02 := upper 0 2
    have u10 := upper 1 0
    have u11 := upper 1 1
    have u20 := upper 2 0
    have u21 := upper 2 1
    have u22 := upper 2 2
    norm_num at u00 u02 u10 u11 u20 u21 u22
    have z00 : K.flow 0 0 = 0 := le_antisymm u00 (lower 0 0)
    have z02 : K.flow 0 2 = 0 := le_antisymm u02 (lower 0 2)
    have z10 : K.flow 1 0 = 0 := le_antisymm u10 (lower 1 0)
    have z11 : K.flow 1 1 = 0 := le_antisymm u11 (lower 1 1)
    have z20 : K.flow 2 0 = 0 := le_antisymm u20 (lower 2 0)
    have z21 : K.flow 2 1 = 0 := le_antisymm u21 (lower 2 1)
    have z22 : K.flow 2 2 = 0 := le_antisymm u22 (lower 2 2)
    have z01 : K.flow 0 1 = 0 := by linarith
    have z12 : K.flow 1 2 = 0 := by linarith
    have zero : ∀ u v, K.flow u v = 0 := by
      intro u v
      fin_cases u <;> fin_cases v <;> assumption
    refine ⟨zero, ?_⟩
    rw [(financial_circulation_jubilee_preserves_all_net_balances _ K).2.1, gross]
    simp [grossDebt, zero]

/-! ### Compound interest on what clearing leaves -/

section DebtTrap

variable {V : Type} [Fintype V]

/-- A node trapped on its gross obligations can become solvent through clearing
alone, with every party's net balance untouched. What the node still owes may be
anything from zero upward. If clearing leaves it owing nothing, the schedule that
pays nothing already has zero balance at every date. -/
theorem circulation_clearing_lifts_gross_debt_trap (G : DebtGraph V) (K : Clearing G) (v : V)
    {r capacity : ℝ} {pay : ℕ → ℝ} (hr : 0 < r) (hp : Feasible capacity pay)
    (trapped : capacity < r * ((owed G.w v : ℚ) : ℝ))
    (cleared : ((owed (G.clear K).w v : ℚ) : ℝ) < capacity / r) :
    0 ≤ owed (G.clear K).w v ∧
    Tendsto (debt r ((owed G.w v : ℚ) : ℝ) pay) atTop atTop ∧
    (∃ schedule, Feasible capacity schedule ∧
      (∀ t, 0 ≤ debt r ((owed (G.clear K).w v : ℚ) : ℝ) schedule t ∧
        0 < surplus capacity schedule t) ∧
      ∃ N, ∀ t ≥ N, debt r ((owed (G.clear K).w v : ℚ) : ℝ) schedule t = 0 ∧ schedule t = 0) ∧
    ∀ u, netBalance (G.clear K).w u = netBalance G.w u := by
  have nonneg : 0 ≤ owed (G.clear K).w v := Finset.sum_nonneg fun u _ => (G.clear K).nonneg v u
  refine ⟨nonneg, (debt_trap_escape_impossibility hr hp trapped).2.2, ?_,
    (financial_circulation_jubilee_preserves_all_net_balances G K).1⟩
  rcases nonneg.eq_or_lt with none | some
  · rw [← none] at cleared ⊢
    have room : (0 : ℝ) < capacity := by
      have h := (lt_div_iff₀ hr).1 cleared
      simpa using h
    have flat (t : ℕ) : debt r ((0 : ℚ) : ℝ) (fun _ => 0) t = 0 := by
      simpa using debt_fixed_payment r 0 0 t
    exact ⟨fun _ => 0, fun _ => ⟨le_rfl, room.le⟩,
      fun t => ⟨(flat t).ge, by simpa [surplus] using room⟩, 0, fun t _ => ⟨flat t, rfl⟩⟩
  · exact (finite_payoff_iff hr (by exact_mod_cast some)).2 cleared

/-- When interest on a node's net debt alone exceeds its capacity, every clearing
leaves it trapped: under any feasible payments the balance grows without bound.
A dated write-down to a serviceable cap then pays off on a stated date, on a
schedule that stays within capacity throughout and leaves cash over at every
date from the write-down on. -/
theorem net_debtor_trap_survives_every_circulation_clearing (G : DebtGraph V) (K : Clearing G)
    (v : V) {r capacity cap : ℝ} {period : ℕ} {before : ℕ → ℝ} (hr : 0 < r)
    (hperiod : 0 < period) (hc : 0 ≤ cap) (hcap : cap < capacity / r)
    (hp : Feasible capacity before)
    (trap : capacity < r * -((netBalance G.w v : ℚ) : ℝ)) :
    StrictMono (debt r ((owed (G.clear K).w v : ℚ) : ℝ) before) ∧
    Tendsto (debt r ((owed (G.clear K).w v : ℚ) : ℝ) before) atTop atTop ∧
    Feasible capacity
      (resetSchedule period before (service r cap (installment r capacity cap))) ∧
    (∀ n, 0 < surplus capacity
      (resetSchedule period before (service r cap (installment r capacity cap))) (period + n)) ∧
    (jubileeDebt r ((owed (G.clear K).w v : ℚ) : ℝ) cap period
        (resetSchedule period before (service r cap (installment r capacity cap))) period = cap ∧
      cap < debt r ((owed (G.clear K).w v : ℚ) : ℝ) before period) ∧
    ∀ n ≥ ⌈cap / installment r capacity cap⌉₊,
      jubileeDebt r ((owed (G.clear K).w v : ℚ) : ℝ) cap period
        (resetSchedule period before (service r cap (installment r capacity cap))) (period + n) = 0 := by
  have floor : -((netBalance G.w v : ℚ) : ℝ) ≤ ((owed (G.clear K).w v : ℚ) : ℝ) := by
    exact_mod_cast owed_after_clearing_ge_net_debt G K v
  have still : capacity < r * ((owed (G.clear K).w v : ℚ) : ℝ) :=
    trap.trans_le (mul_le_mul_of_nonneg_left floor hr.le)
  have grows := debt_trap_escape_impossibility hr hp still
  have reset := periodic_jubilee_solvency_reset hr hperiod hc hcap hp still
  exact ⟨grows.2.1, grows.2.2, reset.1, fun n => (reset.2.2.2.1 n).1, reset.2.2.1,
    fun n hn => ((reset.2.2.2.1 n).2).2 hn⟩

/-- Book the node's remaining obligation as the principal of an institution. If
interest on the node's net debt exceeds capacity, then whatever was cleared, the
institution stays stable exactly under a Jubilee period within its deadline, routed
audits and outside escrow, and the deadline cannot exceed the bound set by the
net debt alone. -/
theorem residual_net_debt_still_needs_timed_jubilee_and_escrow (I : MultiGenInstitution)
    (G : DebtGraph V) (K : Clearing G) (v : V)
    (book : I.principal = ((owed (G.clear K).w v : ℚ) : ℝ))
    (trap : I.capacity < I.rate * -((netBalance G.w v : ℚ) : ℝ))
    {period : ℕ} (hperiod : 0 < period) (routing : Routing) (funding : Funding) :
    0 < I.delta ∧
    ((∀ g, I.StableAt (I.state period routing funding g)) ↔
      period ≤ I.tMax ∧ routing = .expander ∧ funding = .external) ∧
    I.tMax ≤ ⌈(I.xCrit - I.xReset) /
      (I.rate * -((netBalance G.w v : ℚ) : ℝ) - I.capacity)⌉₊ := by
  have floor : -((netBalance G.w v : ℚ) : ℝ) ≤ I.principal := by
    rw [book]
    exact_mod_cast owed_after_clearing_ge_net_debt G K v
  have gap : 0 < I.rate * -((netBalance G.w v : ℚ) : ℝ) - I.capacity := sub_pos.mpr trap
  have unfunded : I.rate * -((netBalance G.w v : ℚ) : ℝ) - I.capacity ≤ I.delta := by
    have h := mul_le_mul_of_nonneg_left floor I.rate_pos.le
    have m := le_max_right 0 (I.rate * I.principal - I.capacity)
    unfold MultiGenInstitution.delta
    linarith [I.proxyStep_nonneg]
  have hδ : 0 < I.delta := gap.trans_le unfunded
  exact ⟨hδ, wave8_multigen_institutional_antidecay_master I hδ hperiod routing funding,
    Nat.ceil_le_ceil (div_le_div_of_nonneg_left (sub_pos.mpr I.initially_healthy).le gap unfunded)⟩

end DebtTrap

/-! ## Section 2. A court that certifies its own verdicts -/

section ExtraNos

variable {W : Type}

/-- A nonempty court that satisfies Löb's law cannot also guarantee that whatever
it certifies is so. It even has a stage that certifies every claim, including a
claim true nowhere. -/
theorem internal_self_reassurance_reflection_impossible (court : KripkeFrame W) [Nonempty W]
    (loebValid : Valid court (loeb letter)) :
    ¬ Valid court (reflection letter) ∧ ∃ w, ∀ claim : Set W, w ∈ court.box claim := by
  constructor
  · intro reflects
    exact not_isEmpty_of_nonempty W ((reflection_loeb_iff_isEmpty court).1 ⟨reflects, loebValid⟩)
  · have wf := ((valid_loeb_iff court).1 loebValid).2
    obtain ⟨w, -, last⟩ := wf.has_min Set.univ Set.univ_nonempty
    exact ⟨w, fun claim v hv => (last v (Set.mem_univ v) hv).elim⟩

open Classical in
/-- Reassure at full intensity at every step on which the court's certificate for
the claim holds at the agent's stage. -/
def certificatePolicy (court : KripkeFrame W) (claim : Set W) (stage : W)
    (p : ReassuranceParams) : ℕ → ℚ :=
  fun _ => if stage ∈ court.box claim then p.R_max else 0

/-- The reflection-valid counterpart. A court whose certificates guarantee their
own truth never certifies the claim that is true nowhere, at any stage. So
reassurance keyed to its certificate for that claim is never delivered, and
compulsion is the pure geometric decay `α ^ t * C₀`, which falls below every
positive bound. Compare `extra_nos_internal_certificate_spiral_vs_external_anchor`,
where the Löb-valid court does certify that claim and compulsion settles at a
positive level. -/
theorem reflective_court_withholds_empty_certificate_and_compulsion_decays
    (court : KripkeFrame W) (reflects : Valid court (reflection letter))
    (p : ReassuranceParams) {C₀ : ℚ} (hC₀ : 0 ≤ C₀) :
    (∀ (w : W) (claim : Set W), w ∈ court.box claim → w ∈ claim) ∧
    ∀ w : W, w ∉ court.box ∅ ∧
      certificatePolicy court ∅ w p = (fun _ => 0) ∧
      (∀ t : ℕ, compulsionTraj p C₀ (certificatePolicy court ∅ w p) t = p.α ^ t * C₀) ∧
      (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        0 ≤ compulsionTraj p C₀ (certificatePolicy court ∅ w p) t ∧
          compulsionTraj p C₀ (certificatePolicy court ∅ w p) t < ε) := by
  have refl := (valid_reflection_iff court).1 reflects
  have sound (w : W) (claim : Set W) (h : w ∈ court.box claim) : w ∈ claim := h w (refl.refl w)
  refine ⟨sound, fun w => ?_⟩
  have honest : w ∉ court.box ∅ := fun h => sound w ∅ h
  have silent : certificatePolicy court ∅ w p = fun _ => 0 := by
    funext t
    exact ite_eq_right honest
  have gate : hysteresisPolicy (fun _ : ℕ => (0 : ℚ)) 0 = fun _ => 0 := by
    funext t
    simp [hysteresisPolicy]
  have anchor := hysteresis_gate_lyapunov_converges_to_zero p hC₀ (ΔE := fun _ => 0) 0
    (fun _ => le_rfl)
  simp only [hysteresisTraj, gate] at anchor
  rw [silent]
  exact ⟨honest, rfl, anchor.1, anchor.2.2.2.1⟩

/-- Self-examination walks along the court's accessibility relation. Under Löb's
law no walk goes on for ever. A rule that moves to an accessible stage whenever
one exists reaches, from any starting stage and after finitely many steps, a
stage with nothing further to consult. Every earlier stage of the walk still had
somewhere to go, each stage of the walk is accessible from the start, and the
final stage certifies every claim. -/
theorem loeb_self_examination_reaches_blind_stage (court : KripkeFrame W)
    (loebValid : Valid court (loeb letter)) (next : W → W)
    (advances : ∀ w, w ∉ court.box ∅ → court.access w (next w)) (start : W) :
    (∀ chain : ℕ → W, ∃ n, ¬ court.access (chain n) (chain (n + 1))) ∧
    ∃ n : ℕ, (∀ k, k < n → next^[k] start ∉ court.box ∅) ∧
      (∀ k, 1 ≤ k → k ≤ n → court.access start (next^[k] start)) ∧
      ∀ claim : Set W, next^[n] start ∈ court.box claim := by
  classical
  obtain ⟨trans, wf⟩ := (valid_loeb_iff court).1 loebValid
  have halts : ∀ w, ∃ n, next^[n] w ∈ court.box ∅ := by
    intro w
    induction w using wf.induction with
    | _ w ih =>
      by_cases blind : w ∈ court.box ∅
      · exact ⟨0, blind⟩
      · obtain ⟨n, hn⟩ := ih (next w) (advances w blind)
        exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
  refine ⟨fun chain => ?_, Nat.find (halts start), fun k hk => Nat.find_min (halts start) hk,
    fun k => ?_, fun claim v hv => (Nat.find_spec (halts start) v hv).elim⟩
  · obtain ⟨_, ⟨n, rfl⟩, least⟩ := wf.has_min (Set.range chain) ⟨_, 0, rfl⟩
    exact ⟨n, least _ ⟨n + 1, rfl⟩⟩
  · induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      have step : court.access (next^[k] start) (next^[k + 1] start) := by
        rw [Function.iterate_succ_apply']
        exact advances _ (Nat.find_min (halts start) (by omega))
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · exact step
      · exact trans.trans _ _ _ (ih pos (by omega)) step

/-- Every court has such a rule: move to some accessible stage when there is one. -/
theorem every_court_has_a_self_examination_rule (court : KripkeFrame W) :
    ∃ next : W → W, ∀ w, w ∉ court.box ∅ → court.access w (next w) := by
  refine ⟨fun w => @Classical.epsilon W ⟨w⟩ (court.access w), fun w open_ => ?_⟩
  apply Classical.epsilon_spec
  by_contra closed
  exact open_ fun v hv => (closed ⟨v, hv⟩).elim

/-- One verdict from outside, of any intensity up to the maximum, followed by
silence. Compulsion then falls below every positive bound. It is never above the
self-reassuring trajectory after the first step, it is strictly below from the
second step on by the exact amount stated, and under strong reinforcement the
self-reassuring agent ends with the higher immediate distress as well. -/
theorem single_external_verdict_stays_below_self_reassurance (p : ReassuranceParams) {C₀ : ℚ}
    (hC₀ : 0 ≤ C₀) {ΔE : ℕ → ℚ} {ruling : ℚ} (hr : 0 ≤ ruling) (bounded : ruling ≤ p.R_max)
    (once : 0 < ΔE 0) (thenQuiet : ∀ t : ℕ, 1 ≤ t → ΔE t ≤ 0) :
    (∀ k : ℕ, greedyTraj p C₀ (k + 1) - hysteresisTraj p C₀ ΔE ruling (k + 1) =
      (1 - p.α ^ k) * p.fixedPoint + p.α ^ k * p.β * (p.R_max - ruling)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      0 ≤ hysteresisTraj p C₀ ΔE ruling t ∧ hysteresisTraj p C₀ ΔE ruling t < ε) ∧
    hysteresisTraj p C₀ ΔE ruling 1 ≤ greedyTraj p C₀ 1 ∧
    (∀ t : ℕ, 2 ≤ t → hysteresisTraj p C₀ ΔE ruling t < greedyTraj p C₀ t) ∧
    (p.γ * (1 - p.α) < p.β → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      distressTraj p C₀ (hysteresisPolicy ΔE ruling) t <
        distressTraj p C₀ (greedyPolicy p) t) := by
  obtain ⟨form, fades⟩ := single_ruling_impulse_decays_back_to_zero p hC₀ hr once thenQuiet
  have spiral := greedy_reassurance_inflates_compulsion_fixed_point p hC₀
  have gapAt (k : ℕ) : greedyTraj p C₀ (k + 1) - hysteresisTraj p C₀ ΔE ruling (k + 1) =
      (1 - p.α ^ k) * p.fixedPoint + p.α ^ k * p.β * (p.R_max - ruling) := by
    rw [greedyTraj_closed_form, form, pow_succ]
    linear_combination (p.α ^ k) * p.fixedPoint_mul_one_sub
  have nonneg (t : ℕ) : 0 ≤ hysteresisTraj p C₀ ΔE ruling t := by
    cases t with
    | zero => exact hC₀
    | succ k =>
      rw [form]
      exact mul_nonneg (pow_nonneg p.α_pos.le k)
        (add_nonneg (mul_nonneg p.α_pos.le hC₀) (mul_nonneg p.β_pos.le hr))
  have extra (k : ℕ) : 0 ≤ p.α ^ k * p.β * (p.R_max - ruling) :=
    mul_nonneg (mul_nonneg (pow_nonneg p.α_pos.le k) p.β_pos.le) (sub_nonneg.mpr bounded)
  have below (t : ℕ) (ht : 2 ≤ t) : hysteresisTraj p C₀ ΔE ruling t < greedyTraj p C₀ t := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have pos : 0 < (1 - p.α ^ k) * p.fixedPoint :=
      mul_pos (sub_pos.mpr (pow_lt_one₀ p.α_pos.le p.α_lt_one (by omega))) p.fixedPoint_pos
    linarith [gapAt k, extra k]
  refine ⟨gapAt, fun ε hε => ?_, ?_, below, fun strong => ?_⟩
  · obtain ⟨N, small⟩ := fades ε hε
    exact ⟨N, fun t ht => ⟨nonneg t, small t ht⟩⟩
  · have h : greedyTraj p C₀ 1 - hysteresisTraj p C₀ ΔE ruling 1 =
        (1 - p.α ^ 0) * p.fixedPoint + p.α ^ 0 * p.β * (p.R_max - ruling) := gapAt 0
    have e := extra 0
    simp only [pow_zero, sub_self, zero_mul, zero_add, one_mul] at h e
    linarith
  · have h1 : 0 < 1 - p.α := sub_pos.mpr p.α_lt_one
    have margin : 0 < p.fixedPoint - p.γ * p.R_max := by
      have h : 0 < (p.fixedPoint - p.γ * p.R_max) * (1 - p.α) := by
        rw [sub_mul, p.fixedPoint_mul_one_sub]
        nlinarith [mul_pos p.R_max_pos (sub_pos.mpr strong)]
      exact (mul_pos_iff_of_pos_right h1).1 h
    obtain ⟨N₁, small⟩ := fades _ (half_pos margin)
    obtain ⟨N₂, near⟩ := spiral.2.2.2.2.2.2.2 _ (half_pos margin)
    refine ⟨max (max N₁ N₂) 1, fun t ht => ?_⟩
    have ht1 : N₁ ≤ t := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans ht)
    have ht2 : N₂ ≤ t := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans ht)
    have ht3 : 1 ≤ t := (le_max_right _ 1).trans ht
    have quietNow : hysteresisPolicy ΔE ruling t = 0 :=
      hysteresisPolicy_eq_zero_of_no_new_evidence (thenQuiet t ht3)
    have lower := (abs_lt.1 (near t ht2)).1
    have s := small t ht1
    change hysteresisTraj p C₀ ΔE ruling t - p.γ * hysteresisPolicy ΔE ruling t <
      greedyTraj p C₀ t - p.γ * p.R_max
    rw [quietNow]
    linarith

/-- Follow any self-examination rule from any starting stage of a Löb-valid court.
The court does not validate reflection. After finitely many steps the walk stands
at a stage that certifies every claim, and no earlier stage of the walk certified
the claim that is true nowhere, so until then certificate-keyed reassurance for
that claim was withheld. From that stage on it is the greedy policy: lowest
distress at the first step, compulsion carried to its positive fixed point. An
agent who instead hears one verdict from outside and then nothing sends compulsion
to zero, is never above after the first step and strictly below from the second,
and under strong reinforcement ends with the lower immediate distress as well. -/
theorem extra_nos_internal_certificate_spiral_vs_external_anchor (court : KripkeFrame W)
    (loebValid : Valid court (loeb letter)) (next : W → W)
    (advances : ∀ w, w ∉ court.box ∅ → court.access w (next w)) (start : W)
    (p : ReassuranceParams) {C₀ : ℚ} (hC₀ : 0 ≤ C₀) {ΔE : ℕ → ℚ} {ruling : ℚ}
    (hr : 0 ≤ ruling) (bounded : ruling ≤ p.R_max) (once : 0 < ΔE 0)
    (thenQuiet : ∀ t : ℕ, 1 ≤ t → ΔE t ≤ 0) :
    ¬ Valid court (reflection letter) ∧
    ∃ (n : ℕ) (w : W), w = next^[n] start ∧ w ∈ court.box ∅ ∧
      (∀ k, k < n → certificatePolicy court ∅ (next^[k] start) p = fun _ => 0) ∧
      (∀ claim : Set W, certificatePolicy court claim w p = greedyPolicy p) ∧
      (∀ R, R < p.R_max → immediateDistress p C₀ p.R_max < immediateDistress p C₀ R) ∧
      0 < p.β * p.R_max / (1 - p.α) ∧
      (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        |compulsionTraj p C₀ (certificatePolicy court ∅ w p) t - p.β * p.R_max / (1 - p.α)| < ε) ∧
      (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        0 ≤ hysteresisTraj p C₀ ΔE ruling t ∧ hysteresisTraj p C₀ ΔE ruling t < ε) ∧
      hysteresisTraj p C₀ ΔE ruling 1 ≤ compulsionTraj p C₀ (certificatePolicy court ∅ w p) 1 ∧
      (∀ t : ℕ, 2 ≤ t → hysteresisTraj p C₀ ΔE ruling t <
        compulsionTraj p C₀ (certificatePolicy court ∅ w p) t) ∧
      (p.γ * (1 - p.α) < p.β → ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        distressTraj p C₀ (hysteresisPolicy ΔE ruling) t <
          distressTraj p C₀ (certificatePolicy court ∅ w p) t) := by
  have noReflection : ¬ Valid court (reflection letter) := fun reflects =>
    ((reflection_loeb_iff_isEmpty court).1 ⟨reflects, loebValid⟩).false start
  obtain ⟨-, n, early, -, blind⟩ :=
    loeb_self_examination_reaches_blind_stage court loebValid next advances start
  have keyed (claim : Set W) : certificatePolicy court claim (next^[n] start) p = greedyPolicy p := by
    funext t
    exact ite_eq_left (blind claim)
  have verdict := single_external_verdict_stays_below_self_reassurance p hC₀ hr bounded once
    thenQuiet
  have spiral := greedy_reassurance_inflates_compulsion_fixed_point p hC₀
  refine ⟨noReflection, n, _, rfl, blind ∅, fun k hk => ?_, keyed,
    (greedy_uniquely_minimizes_immediateDistress p C₀).2, spiral.1, ?_, verdict.2.1, ?_, ?_, ?_⟩
  · funext t
    exact ite_eq_right (early k hk)
  · rw [keyed]
    exact spiral.2.2.2.2.2.2.2
  · rw [keyed]
    exact verdict.2.2.1
  · rw [keyed]
    exact verdict.2.2.2.1
  · rw [keyed]
    exact verdict.2.2.2.2

/-- Give both agents the same first word at the same intensity. One hears it once
from outside and then nothing more. The other repeats it to itself at every step.
They agree at the next step and differ by a strictly positive, growing amount at
every step after that. -/
theorem external_verdict_once_vs_internal_repetition (p : ReassuranceParams) {C₀ : ℚ}
    {ΔE : ℕ → ℚ} (once : 0 < ΔE 0) (thenQuiet : ∀ t : ℕ, 1 ≤ t → ΔE t ≤ 0) (k : ℕ) :
    greedyTraj p C₀ (k + 1) - hysteresisTraj p C₀ ΔE p.R_max (k + 1) =
        (1 - p.α ^ k) * p.fixedPoint ∧
    (1 ≤ k → hysteresisTraj p C₀ ΔE p.R_max (k + 1) < greedyTraj p C₀ (k + 1)) := by
  have step : ∀ j : ℕ, hysteresisTraj p C₀ ΔE p.R_max (j + 1) =
      p.α ^ j * (p.α * C₀ + p.β * p.R_max) := by
    intro j
    induction j with
    | zero =>
      change nextCompulsion p C₀ (hysteresisPolicy ΔE p.R_max 0) = _
      rw [hysteresisPolicy_eq_ruling_of_new_evidence once]
      simp [nextCompulsion]
    | succ j ih =>
      change nextCompulsion p (hysteresisTraj p C₀ ΔE p.R_max (j + 1))
        (hysteresisPolicy ΔE p.R_max (j + 1)) = _
      rw [ih, hysteresisPolicy_eq_zero_of_no_new_evidence (thenQuiet (j + 1) (by omega))]
      simp only [nextCompulsion, pow_succ]
      ring
  have difference : greedyTraj p C₀ (k + 1) - hysteresisTraj p C₀ ΔE p.R_max (k + 1) =
      (1 - p.α ^ k) * p.fixedPoint := by
    rw [greedyTraj_closed_form, step, pow_succ]
    linear_combination (p.α ^ k) * p.fixedPoint_mul_one_sub
  refine ⟨difference, fun hk => ?_⟩
  have pos : 0 < (1 - p.α ^ k) * p.fixedPoint :=
    mul_pos (sub_pos.mpr (pow_lt_one₀ p.α_pos.le p.α_lt_one (by omega))) p.fixedPoint_pos
  linarith

/-- An agent that starts with strictly more compulsion, hears one outside verdict
of any nonnegative intensity and then nothing, ends strictly below an agent that
starts with less and reassures itself. -/
theorem anchored_far_state_overtakes_self_reassuring_close_state (p : ReassuranceParams)
    {near far : ℚ} (hnear : 0 ≤ near) (gap : near < far) {ΔE : ℕ → ℚ} {ruling : ℚ}
    (hr : 0 ≤ ruling) (once : 0 < ΔE 0) (thenQuiet : ∀ t : ℕ, 1 ≤ t → ΔE t ≤ 0) :
    greedyTraj p near 0 < hysteresisTraj p far ΔE ruling 0 ∧
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → hysteresisTraj p far ΔE ruling t < greedyTraj p near t := by
  have fades := (single_ruling_impulse_decays_back_to_zero p (hnear.trans gap.le) hr once
    thenQuiet).2
  have spiral := greedy_reassurance_inflates_compulsion_fixed_point p hnear
  have level : 0 < (1 - p.α) * p.fixedPoint := mul_pos (sub_pos.mpr p.α_lt_one) spiral.1
  obtain ⟨N, small⟩ := fades _ level
  refine ⟨gap, max N 1, fun t ht => ?_⟩
  have late : 1 ≤ t := (le_max_right N 1).trans ht
  have shrink : p.α ^ t ≤ p.α := pow_le_of_le_one p.α_pos.le p.α_lt_one.le (by omega)
  have carried : 0 ≤ p.α ^ t * near := mul_nonneg (pow_nonneg p.α_pos.le t) hnear
  have kept : (1 - p.α) * p.fixedPoint ≤ (1 - p.α ^ t) * p.fixedPoint :=
    mul_le_mul_of_nonneg_right (by linarith) spiral.1.le
  rw [spiral.2.1 t]
  linarith [small t ((le_max_left N 1).trans ht)]

end ExtraNos

/-! ## Section 3. Restart periods and relaxation after a reset -/

section Restart

/-- A waiting time with finitely many positive values. -/
structure WaitingLaw (ι : Type) [Fintype ι] where
  time : ι → ℚ
  prob : ι → ℚ
  time_pos : ∀ i, 0 < time i
  prob_nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1

namespace WaitingLaw

variable {ι : Type} [Fintype ι] (L : WaitingLaw ι)

def mean : ℚ := ∑ i, L.prob i * L.time i

def variance : ℚ := ∑ i, L.prob i * (L.time i - L.mean) ^ 2

/-- The probability that one attempt finishes within the period. -/
def doneBy (τ : ℚ) : ℚ := ∑ i, if L.time i ≤ τ then L.prob i else 0

/-- The expected time one attempt uses when it is cut off at the period. -/
def truncMean (τ : ℚ) : ℚ := ∑ i, L.prob i * min (L.time i) τ

/-- The expected time by which the wait overshoots the period. -/
def overshoot (τ : ℚ) : ℚ := ∑ i, L.prob i * max 0 (L.time i - τ)

/-- Expected completion time when every attempt is abandoned and begun afresh at
the period. First-step analysis gives the renewal equation of
`restartMean_unique_renewal_solution`.

Precondition: `0 < L.doneBy τ`. The value is an expected completion time only
when some attempt can finish within the period. If no attempt can, the restarted
process never completes, the quotient below is a division by zero, and the value
`0` it returns means nothing. Every theorem that reads this quantity as a time
carries the hypothesis `0 < L.doneBy τ` or proves it. -/
def restartMean (τ : ℚ) : ℚ := L.truncMean τ / L.doneBy τ

/-- The part of the mean carried by attempts that finish within the period. -/
def doneMass (τ : ℚ) : ℚ := ∑ i, if L.time i ≤ τ then L.prob i * L.time i else 0

/-- The same quantity when each attempt draws its period from a fixed mixture. -/
def mixedRestartMean {κ : Type} [Fintype κ] (period weight : κ → ℚ) : ℚ :=
  (∑ j, weight j * L.truncMean (period j)) / ∑ j, weight j * L.doneBy (period j)

theorem mean_pos : 0 < L.mean := by
  by_contra none
  have zero : ∀ i ∈ Finset.univ, L.prob i * L.time i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (L.prob_nonneg i) (L.time_pos i).le).1
      (le_antisymm (not_lt.mp none)
        (Finset.sum_nonneg fun i _ => mul_nonneg (L.prob_nonneg i) (L.time_pos i).le))
  have vanish : ∑ i, L.prob i = 0 := Finset.sum_eq_zero fun i hi =>
    (mul_eq_zero.mp (zero i hi)).resolve_right (L.time_pos i).ne'
  rw [L.total] at vanish
  exact one_ne_zero vanish

/-- The renewal equation has the restart mean as its only solution. -/
theorem restartMean_unique_renewal_solution {τ : ℚ} (reach : 0 < L.doneBy τ) (E : ℚ) :
    E = L.truncMean τ + (1 - L.doneBy τ) * E ↔ E = L.restartMean τ := by
  unfold restartMean
  rw [eq_div_iff reach.ne']
  constructor <;> intro h <;> linarith

theorem mean_eq_truncMean_add_overshoot (τ : ℚ) : L.mean = L.truncMean τ + L.overshoot τ := by
  unfold mean truncMean overshoot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (L.time i) τ with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

/-- A fixed restart period shortens the expected wait exactly when the restarted
mean, weighted by the chance of overrunning the period, is below the expected
overshoot. Equivalently, the restarted mean is below the mean remaining wait of
an attempt that has already overrun. -/
theorem sharp_restart_beats_waiting_iff {τ : ℚ} (reach : 0 < L.doneBy τ) :
    L.restartMean τ < L.mean ↔ (1 - L.doneBy τ) * L.restartMean τ < L.overshoot τ := by
  have renewal : L.restartMean τ * L.doneBy τ = L.truncMean τ := div_mul_cancel₀ _ reach.ne'
  rw [L.mean_eq_truncMean_add_overshoot τ]
  constructor <;> intro h <;> linarith

/-- Among finitely many restart periods, the best fixed period does at least as
well as every way of drawing the period at random, strictly better than every
mixture that gives positive weight to a period that is strictly worse, and the
mixture that always draws it attains its value. -/
theorem deterministic_restart_dominates_every_mixture {κ : Type} [Fintype κ] [Nonempty κ]
    [DecidableEq κ] (period : κ → ℚ) (reach : ∀ j, 0 < L.doneBy (period j)) :
    ∃ best, (∀ j, L.restartMean (period best) ≤ L.restartMean (period j)) ∧
      (∀ weight : κ → ℚ, (∀ j, 0 ≤ weight j) → ∑ j, weight j = 1 →
        L.restartMean (period best) ≤ L.mixedRestartMean period weight) ∧
      (∀ weight : κ → ℚ, (∀ j, 0 ≤ weight j) →
        (∃ j, 0 < weight j ∧ L.restartMean (period best) < L.restartMean (period j)) →
        L.restartMean (period best) < L.mixedRestartMean period weight) ∧
      L.mixedRestartMean period (fun j => if j = best then 1 else 0) =
        L.restartMean (period best) := by
  obtain ⟨best, least⟩ := Finite.exists_min fun j => L.restartMean (period j)
  have each (weight : κ → ℚ) (nonneg : ∀ j, 0 ≤ weight j) (j : κ) :
      L.restartMean (period best) * (weight j * L.doneBy (period j)) ≤
        weight j * L.truncMean (period j) := by
    have termwise := (le_div_iff₀ (reach j)).1 (least j)
    calc L.restartMean (period best) * (weight j * L.doneBy (period j))
        = weight j * (L.restartMean (period best) * L.doneBy (period j)) := by ring
      _ ≤ weight j * L.truncMean (period j) := mul_le_mul_of_nonneg_left termwise (nonneg j)
  have reachable (weight : κ → ℚ) (nonneg : ∀ j, 0 ≤ weight j) (j₀ : κ) (hj₀ : 0 < weight j₀) :
      0 < ∑ j, weight j * L.doneBy (period j) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (nonneg j) (reach j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (reach j₀)⟩
  refine ⟨best, least, fun weight nonneg total => ?_, fun weight nonneg worse => ?_, ?_⟩
  · have some : ∃ j, 0 < weight j := by
      by_contra none
      simp only [not_exists, not_lt] at none
      have : ∑ j, weight j ≤ 0 := Finset.sum_nonpos fun j _ => none j
      linarith
    obtain ⟨j₀, hj₀⟩ := some
    unfold mixedRestartMean
    rw [le_div_iff₀ (reachable weight nonneg j₀ hj₀), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => each weight nonneg j
  · obtain ⟨j₁, pos, slower⟩ := worse
    unfold mixedRestartMean
    rw [lt_div_iff₀ (reachable weight nonneg j₁ pos), Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j _ => each weight nonneg j) ⟨j₁, Finset.mem_univ j₁, ?_⟩
    have strict := (lt_div_iff₀ (reach j₁)).1 slower
    calc L.restartMean (period best) * (weight j₁ * L.doneBy (period j₁))
        = weight j₁ * (L.restartMean (period best) * L.doneBy (period j₁)) := by ring
      _ < weight j₁ * L.truncMean (period j₁) := mul_lt_mul_of_pos_left strict pos
  · simp [mixedRestartMean, restartMean]

/-! ### The renewal series for every finite law -/

private theorem doneBy_nonneg (τ : ℚ) : 0 ≤ L.doneBy τ :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    exacts [L.prob_nonneg i, le_rfl]

private theorem doneBy_le_one (τ : ℚ) : L.doneBy τ ≤ 1 := by
  rw [← L.total]
  exact Finset.sum_le_sum fun i _ => by
    split_ifs
    exacts [le_rfl, L.prob_nonneg i]

private theorem one_sub_doneBy (τ : ℚ) :
    1 - L.doneBy τ = ∑ i, if L.time i ≤ τ then 0 else L.prob i := by
  rw [← L.total, doneBy, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

private theorem truncMean_eq_doneMass (τ : ℚ) :
    L.truncMean τ = L.doneMass τ + (1 - L.doneBy τ) * τ := by
  rw [one_sub_doneBy, Finset.sum_mul, truncMean, doneMass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : L.time i ≤ τ
  · rw [ite_eq_left h, ite_eq_left h, min_eq_left h, zero_mul, add_zero]
  · rw [ite_eq_right h, ite_eq_right h, min_eq_right (not_le.1 h).le, zero_add]

/-- For every finite waiting law and every period that some attempt can meet, the
restart mean is the sum of the series of the restarted process itself. With
`q = doneBy τ`, the term for `k` is the chance `(1 - q) ^ k` that the first `k`
attempts are all cut off, times the expected time of finishing on the next one:
`k` wasted periods on the event of success, plus the time of the successful
attempt. -/
theorem restartMean_hasSum {τ : ℚ} (reach : 0 < L.doneBy τ) :
    HasSum (fun k : ℕ => (1 - ((L.doneBy τ : ℚ) : ℝ)) ^ k *
        (((L.doneBy τ : ℚ) : ℝ) * (k * τ) + ((L.doneMass τ : ℚ) : ℝ)))
      ((L.restartMean τ : ℚ) : ℝ) := by
  have hq : (0 : ℝ) < ((L.doneBy τ : ℚ) : ℝ) := by exact_mod_cast reach
  have hq1 : ((L.doneBy τ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast L.doneBy_le_one τ
  have geometric := hasSum_geometric_of_lt_one (r := 1 - ((L.doneBy τ : ℚ) : ℝ))
    (by linarith) (by linarith)
  have weighted := hasSum_coe_mul_geometric_of_norm_lt_one (r := 1 - ((L.doneBy τ : ℚ) : ℝ)) (by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith)
  have total := (weighted.mul_left (((L.doneBy τ : ℚ) : ℝ) * τ)).add
    (geometric.mul_left ((L.doneMass τ : ℚ) : ℝ))
  rw [show 1 - (1 - ((L.doneBy τ : ℚ) : ℝ)) = ((L.doneBy τ : ℚ) : ℝ) by ring] at total
  rw [restartMean, L.truncMean_eq_doneMass]
  push_cast
  convert total using 1
  · funext k
    ring
  · field_simp
    ring

/-- The same for a period drawn afresh from a fixed mixture at each attempt. A
round is reached with the chance that every earlier round was cut off, and each
round reached costs the mixture's expected cut-off time. -/
theorem mixedRestartMean_hasSum {κ : Type} [Fintype κ] (period weight : κ → ℚ)
    (nonneg : ∀ j, 0 ≤ weight j) (total : ∑ j, weight j = 1)
    (reach : 0 < ∑ j, weight j * L.doneBy (period j)) :
    HasSum (fun k : ℕ => (1 - ((∑ j, weight j * L.doneBy (period j) : ℚ) : ℝ)) ^ k *
        ((∑ j, weight j * L.truncMean (period j) : ℚ) : ℝ))
      ((L.mixedRestartMean period weight : ℚ) : ℝ) := by
  have le_one : ∑ j, weight j * L.doneBy (period j) ≤ 1 := by
    rw [← total]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (nonneg j) (L.doneBy_le_one _)
  have hq : (0 : ℝ) < ((∑ j, weight j * L.doneBy (period j) : ℚ) : ℝ) := by exact_mod_cast reach
  have hq1 : ((∑ j, weight j * L.doneBy (period j) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast le_one
  have geometric := hasSum_geometric_of_lt_one
    (r := 1 - ((∑ j, weight j * L.doneBy (period j) : ℚ) : ℝ)) (by linarith) (by linarith)
  have scaled := geometric.mul_right ((∑ j, weight j * L.truncMean (period j) : ℚ) : ℝ)
  rw [sub_sub_cancel] at scaled
  convert scaled using 1
  rw [mixedRestartMean, Rat.cast_div, div_eq_inv_mul]

/-! ### A coefficient of variation above one, for every finite law -/

/-- How far the mean, scaled by the chance of overrunning the period, exceeds the
expected overshoot. Restarting at the period helps exactly when this is negative. -/
private def slack (τ : ℚ) : ℚ := L.mean * (1 - L.doneBy τ) - L.overshoot τ

/-- Half the second moment of the overshoot minus the mean times the overshoot. -/
private def tailEnergy (τ : ℚ) : ℚ :=
  ∑ i, L.prob i * ((max 0 (L.time i - τ)) ^ 2 / 2 - L.mean * max 0 (L.time i - τ))

private theorem slack_eq_sum (τ : ℚ) :
    L.slack τ =
      ∑ i, L.prob i * ((if L.time i ≤ τ then 0 else L.mean) - max 0 (L.time i - τ)) := by
  rw [slack, one_sub_doneBy, Finset.mul_sum, overshoot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- Between two thresholds with no waiting time strictly between them, the tail
energy rises by at least the gap times the slack at the lower one. -/
private theorem tailEnergy_step {τ b : ℚ} (lt : τ < b)
    (gapFree : ∀ i, τ < L.time i → b ≤ L.time i) :
    L.tailEnergy τ + (b - τ) * L.slack τ ≤ L.tailEnergy b := by
  rw [slack_eq_sum, Finset.mul_sum, tailEnergy, tailEnergy, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : L.time i ≤ τ
  · rw [ite_eq_left h, max_eq_left (sub_nonpos.mpr h),
      max_eq_left (sub_nonpos.mpr (h.trans lt.le))]
    simp
  · have hb := gapFree i (not_le.1 h)
    rw [ite_eq_right h, max_eq_right (sub_nonneg.mpr (not_le.1 h).le),
      max_eq_right (sub_nonneg.mpr hb)]
    have key : L.prob i * ((L.time i - b) ^ 2 / 2 - L.mean * (L.time i - b)) -
        (L.prob i * ((L.time i - τ) ^ 2 / 2 - L.mean * (L.time i - τ)) +
          (b - τ) * (L.prob i * (L.mean - (L.time i - τ)))) =
        L.prob i * (b - τ) ^ 2 / 2 := by ring
    have square : 0 ≤ L.prob i * (b - τ) ^ 2 / 2 :=
      div_nonneg (mul_nonneg (L.prob_nonneg i) (sq_nonneg _)) (by norm_num)
    linarith

/-- If the slack is nonnegative at every waiting time, the tail energy is at most
zero at every threshold with nonnegative slack. The induction is on the number of
waiting times above the threshold, stepping to the least of them. -/
private theorem tailEnergy_nonpos (ok : ∀ i, 0 ≤ L.slack (L.time i)) :
    ∀ (n : ℕ) (τ : ℚ), (Finset.univ.filter fun i => τ < L.time i).card = n →
      0 ≤ L.slack τ → L.tailEnergy τ ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ card slackτ
    by_cases none : ∀ i, L.time i ≤ τ
    · rw [tailEnergy]
      exact (Finset.sum_eq_zero fun i _ => by
        rw [max_eq_left (sub_nonpos.mpr (none i))]
        ring).le
    · push Not at none
      obtain ⟨i₀, hi₀⟩ := none
      obtain ⟨j, hj, least⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i => τ < L.time i) L.time ⟨i₀, by simp [hi₀]⟩
      have above : τ < L.time j := (Finset.mem_filter.1 hj).2
      have gapFree : ∀ i, τ < L.time i → L.time j ≤ L.time i := fun i hi => least i (by simp [hi])
      have fewer : (Finset.univ.filter fun i => L.time j < L.time i).card < n := by
        rw [← card]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact above.trans hi]
        exact ⟨j, hj, by simp⟩
      have next := ih _ fewer (L.time j) rfl (ok j)
      have step := L.tailEnergy_step above gapFree
      linarith [mul_nonneg (sub_pos.mpr above).le slackτ]

/-- Sharp restart for every finite waiting law. If the variance exceeds the square
of the mean, some waiting time of the law is itself a restart period that some
attempt can meet and that strictly shortens the expected wait. -/
theorem exists_sharp_restart_beats_mean_of_cv_gt_one (spread : L.mean ^ 2 < L.variance) :
    ∃ i, 0 < L.doneBy (L.time i) ∧ L.restartMean (L.time i) < L.mean := by
  by_contra none
  push Not at none
  have ok : ∀ i, 0 ≤ L.slack (L.time i) := by
    intro i
    have split := L.mean_eq_truncMean_add_overshoot (L.time i)
    have trunc : 0 ≤ L.truncMean (L.time i) := Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.prob_nonneg j) (le_min (L.time_pos j).le (L.time_pos i).le)
    rw [slack]
    rcases (L.doneBy_nonneg (L.time i)).eq_or_lt with zero | reach
    · rw [← zero]
      linarith
    · have slow := none i reach
      rw [restartMean, le_div_iff₀ reach] at slow
      linarith
  have zeroSlack : 0 ≤ L.slack 0 := by
    have unmet : L.doneBy 0 = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.mpr (L.time_pos i))
    have all : L.overshoot 0 = L.mean := by
      rw [overshoot, mean]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_zero, max_eq_right (L.time_pos i).le]
    rw [slack, unmet, all]
    linarith
  have bound := L.tailEnergy_nonpos ok _ 0 rfl zeroSlack
  have first : ∑ i, L.prob i * L.time i = L.mean := rfl
  have energy : L.tailEnergy 0 =
      ∑ i, (L.prob i * L.time i ^ 2 / 2 - L.mean * (L.prob i * L.time i)) := by
    rw [tailEnergy]
    exact Finset.sum_congr rfl fun i _ => by
      rw [sub_zero, max_eq_right (L.time_pos i).le]
      ring
  have moment : L.variance = ∑ i, (L.prob i * L.time i ^ 2 -
      2 * L.mean * (L.prob i * L.time i) + L.mean ^ 2 * L.prob i) := by
    rw [variance]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [energy, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, first] at bound
  rw [moment, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, first, L.total] at spread
  linarith

end WaitingLaw

/-- A short wait `t₁` with probability `p` and a long wait `t₂` otherwise. -/
def twoPoint (p t₁ t₂ : ℚ) (hp : 0 < p) (hp1 : p < 1) (h₁ : 0 < t₁) (h₂ : t₁ < t₂) :
    WaitingLaw Bool where
  time b := if b then t₂ else t₁
  prob b := if b then 1 - p else p
  time_pos b := by cases b <;> simp <;> linarith
  prob_nonneg b := by cases b <;> simp <;> linarith
  total := by simp

private theorem twoPoint_mean {p t₁ t₂ : ℚ} (hp : 0 < p) (hp1 : p < 1) (h₁ : 0 < t₁)
    (h₂ : t₁ < t₂) : (twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean = (1 - p) * t₂ + p * t₁ := by
  simp [WaitingLaw.mean, twoPoint]

private theorem twoPoint_restart {p t₁ t₂ : ℚ} (hp : 0 < p) (hp1 : p < 1) (h₁ : 0 < t₁)
    (h₂ : t₁ < t₂) {τ : ℚ} (short : t₁ ≤ τ) (long : τ < t₂) :
    (twoPoint p t₁ t₂ hp hp1 h₁ h₂).doneBy τ = p ∧
      (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ = t₁ + (1 - p) * τ / p := by
  have done : (twoPoint p t₁ t₂ hp hp1 h₁ h₂).doneBy τ = p := by
    simp [WaitingLaw.doneBy, twoPoint, short, not_le.mpr long]
  refine ⟨done, ?_⟩
  rw [WaitingLaw.restartMean, done]
  simp only [WaitingLaw.truncMean, twoPoint, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false, min_eq_right long.le, min_eq_left short]
  field_simp
  ring

private theorem twoPoint_variance {p t₁ t₂ : ℚ} (hp : 0 < p) (hp1 : p < 1) (h₁ : 0 < t₁)
    (h₂ : t₁ < t₂) :
    (twoPoint p t₁ t₂ hp hp1 h₁ h₂).variance = p * (1 - p) * (t₂ - t₁) ^ 2 := by
  simp only [WaitingLaw.variance, twoPoint_mean hp hp1 h₁ h₂]
  simp [twoPoint]
  ring

/-- A period shorter than the short wait lets no attempt finish. -/
private theorem twoPoint_unmet {p t₁ t₂ : ℚ} (hp : 0 < p) (hp1 : p < 1) (h₁ : 0 < t₁)
    (h₂ : t₁ < t₂) {τ : ℚ} (early : τ < t₁) : (twoPoint p t₁ t₂ hp hp1 h₁ h₂).doneBy τ = 0 := by
  simp [WaitingLaw.doneBy, twoPoint, not_le.mpr early, not_le.mpr (early.trans h₂)]

/-- For the two-point law, a period that lets the short wait finish and cuts the
long one off gives restart mean `t₁ + (1 - p) τ / p`. It beats unchecked waiting
exactly when `τ < p (t₂ - t₁)`, the shortest such period is best, later periods
change nothing, and a coefficient of variation above one already guarantees that
restarting at `t₁` is a strict improvement. -/
theorem deterministic_sharp_restart_beats_unchecked_when_cv_gt_one {p t₁ t₂ : ℚ} (hp : 0 < p)
    (hp1 : p < 1) (h₁ : 0 < t₁) (h₂ : t₁ < t₂) :
    (∀ τ, t₁ ≤ τ → τ < t₂ →
      (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ = t₁ + (1 - p) * τ / p ∧
      ((twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ < (twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean ↔
        τ < p * (t₂ - t₁)) ∧
      (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean t₁ ≤
        (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ) ∧
    (∀ τ, t₂ ≤ τ → (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ =
      (twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean) ∧
    ((twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean ^ 2 < (twoPoint p t₁ t₂ hp hp1 h₁ h₂).variance →
      (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean t₁ <
        (twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean) := by
  have mean := twoPoint_mean hp hp1 h₁ h₂
  have helps (τ : ℚ) (short : t₁ ≤ τ) (long : τ < t₂) :
      (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ < (twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean ↔
        τ < p * (t₂ - t₁) := by
    rw [(twoPoint_restart hp hp1 h₁ h₂ short long).2, mean, ← sub_pos]
    have key : (1 - p) * t₂ + p * t₁ - (t₁ + (1 - p) * τ / p) =
        (1 - p) / p * (p * (t₂ - t₁) - τ) := by
      field_simp
      ring
    rw [key, mul_pos_iff_of_pos_left (div_pos (sub_pos.mpr hp1) hp), sub_pos]
  refine ⟨fun τ short long => ⟨(twoPoint_restart hp hp1 h₁ h₂ short long).2, helps τ short long, ?_⟩,
    fun τ late => ?_, fun spread => ?_⟩
  · rw [(twoPoint_restart hp hp1 h₁ h₂ short long).2,
      (twoPoint_restart hp hp1 h₁ h₂ le_rfl h₂).2]
    have step : (1 - p) * t₁ / p ≤ (1 - p) * τ / p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left short (sub_pos.mpr hp1).le) hp.le
    linarith
  · rw [mean]
    simp [WaitingLaw.restartMean, WaitingLaw.truncMean, WaitingLaw.doneBy, twoPoint, late,
      h₂.le.trans late]
  · apply (helps t₁ le_rfl h₂).2
    by_contra slow
    have d : 0 < t₂ - t₁ := sub_pos.mpr h₂
    have var : (twoPoint p t₁ t₂ hp hp1 h₁ h₂).variance = p * (1 - p) * (t₂ - t₁) ^ 2 := by
      simp only [WaitingLaw.variance, mean]
      simp [twoPoint]
      ring
    rw [mean, var] at spread
    have wide : t₂ - t₁ ≤ (1 - p) * t₂ + p * t₁ := by linarith [not_lt.mp slow]
    have sq : (t₂ - t₁) ^ 2 ≤ ((1 - p) * t₂ + p * t₁) ^ 2 := pow_le_pow_left₀ d.le wide 2
    nlinarith [mul_pos (mul_pos hp (sub_pos.mpr hp1)) (pow_pos d 2), pow_pos d 2,
      mul_pos hp (sub_pos.mpr hp1), mul_self_nonneg (p - 1 / 2)]

/-- The restart mean is the expected length of the restarted process itself:
`k` cut-off attempts of length `τ`, each with probability `1 - p`, then success. -/
theorem two_point_restart_mean_is_the_series_sum {p t₁ t₂ : ℚ} (hp : 0 < p) (hp1 : p < 1)
    (h₁ : 0 < t₁) (h₂ : t₁ < t₂) {τ : ℚ} (short : t₁ ≤ τ) (long : τ < t₂) :
    HasSum (fun k : ℕ => (1 - (p : ℝ)) ^ k * p * (k * τ + t₁))
      (((twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ : ℚ) : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1' : (p : ℝ) < 1 := by exact_mod_cast hp1
  have geometric := hasSum_geometric_of_lt_one (r := 1 - (p : ℝ)) (by linarith) (by linarith)
  have weighted := hasSum_coe_mul_geometric_of_norm_lt_one (r := 1 - (p : ℝ)) (by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith)
  have total := (weighted.mul_left ((p : ℝ) * τ)).add (geometric.mul_left ((p : ℝ) * t₁))
  rw [show 1 - (1 - (p : ℝ)) = p by ring] at total
  rw [(twoPoint_restart hp hp1 h₁ h₂ short long).2]
  push_cast
  convert total using 1
  · funext k
    ring
  · field_simp
    ring

end Restart

/-! ### A reset that relaxes faster than a nearer start -/

section Relaxation

/-- A symmetric transition rule on three parties: stay with weight 5/8 or 1/2, pass
1/4 to or from the middle party, and 1/8 between the two outer parties. -/
def relaxKernel : Fin 3 → Fin 3 → ℚ := fun i j =>
  if i = j then (if i = 1 then 1 / 2 else 5 / 8) else if i = 1 ∨ j = 1 then 1 / 4 else 1 / 8
/-- The mode that decays by one half per step. -/
def slowMode : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then 0 else -1
/-- The mode that decays by one quarter per step. -/
def fastMode : Fin 3 → ℚ := fun i => if i = 1 then -2 else 1
/-- The stationary law. -/
def uniformLaw : Fin 3 → ℚ := fun _ => 1 / 3
/-- One step of the chain acting on a row of masses. -/
def relaxStep (μ : Fin 3 → ℚ) : Fin 3 → ℚ := fun j => ∑ i, μ i * relaxKernel i j
def relaxed (μ : Fin 3 → ℚ) (t : ℕ) : Fin 3 → ℚ := relaxStep^[t] μ
/-- The stationary law displaced by `a` along the slow mode and `b` along the fast mode. -/
def modeMix (a b : ℚ) : Fin 3 → ℚ := fun i => 1 / 3 + a * slowMode i + b * fastMode i
def l1Gap (μ ν : Fin 3 → ℚ) : ℚ := ∑ i, |μ i - ν i|
def l2GapSq (μ ν : Fin 3 → ℚ) : ℚ := ∑ i, (μ i - ν i) ^ 2
/-- All mass on the middle party. It has no component along the slow mode. -/
def farStart : Fin 3 → ℚ := fun i => if i = 1 then 1 else 0
/-- A start nearer the stationary law that lies along the slow mode. -/
def closeStart : Fin 3 → ℚ := fun i => if i = 0 then 1 / 2 else if i = 1 then 1 / 3 else 1 / 6

private theorem relaxStep_modeMix (a b : ℚ) : relaxStep (modeMix a b) = modeMix (a / 2) (b / 4) := by
  funext j
  simp only [relaxStep, Fin.sum_univ_three]
  fin_cases j <;> simp [modeMix, relaxKernel, slowMode, fastMode] <;> ring

private theorem relaxed_modeMix (a b : ℚ) (t : ℕ) :
    relaxed (modeMix a b) t = modeMix (a * (1 / 2) ^ t) (b * (1 / 4) ^ t) := by
  induction t with
  | zero => simp [relaxed]
  | succ t ih =>
    rw [relaxed, Function.iterate_succ_apply', ← relaxed, ih, relaxStep_modeMix, pow_succ, pow_succ]
    congr 1 <;> ring

private theorem farStart_eq : farStart = modeMix 0 (-(1 / 3)) := by
  funext i
  fin_cases i <;> simp [farStart, modeMix, slowMode, fastMode]
  norm_num

private theorem closeStart_eq : closeStart = modeMix (1 / 6) 0 := by
  funext i
  fin_cases i <;> simp [closeStart, modeMix, slowMode, fastMode]
  all_goals norm_num

private theorem uniformLaw_eq : uniformLaw = modeMix 0 0 := by
  funext i
  simp [uniformLaw, modeMix]

private theorem l1Gap_modeMix (a b : ℚ) :
    l1Gap (modeMix a b) uniformLaw = |a + b| + 2 * |b| + |b - a| := by
  simp only [l1Gap, Fin.sum_univ_three]
  simp [modeMix, uniformLaw, slowMode, fastMode, abs_mul]
  ring_nf

private theorem far_gap (t : ℕ) : l1Gap (relaxed farStart t) uniformLaw = 4 / 3 * (1 / 4) ^ t := by
  have q : (0 : ℚ) < (1 / 4) ^ t := by positivity
  rw [farStart_eq, relaxed_modeMix, l1Gap_modeMix]
  simp only [zero_mul, zero_add, sub_zero]
  rw [abs_of_neg (mul_neg_of_neg_of_pos (by norm_num) q)]
  ring

private theorem close_gap (t : ℕ) : l1Gap (relaxed closeStart t) uniformLaw = 1 / 3 * (1 / 2) ^ t := by
  have q : (0 : ℚ) < 1 / 6 * (1 / 2) ^ t := by positivity
  rw [closeStart_eq, relaxed_modeMix, l1Gap_modeMix]
  simp only [zero_mul, add_zero, zero_sub, abs_zero, mul_zero, abs_neg]
  rw [abs_of_pos q]
  ring

private theorem quarter_pow (t : ℕ) : ((1 : ℚ) / 4) ^ t = (1 / 2) ^ t * (1 / 2) ^ t := by
  rw [← mul_pow]
  norm_num

private theorem sixteenth_pow (t : ℕ) : ((1 : ℚ) / 16) ^ t = (1 / 4) ^ t * (1 / 4) ^ t := by
  rw [← mul_pow]
  norm_num

private theorem l2GapSq_modeMix (a b : ℚ) :
    l2GapSq (modeMix a b) uniformLaw = 2 * a ^ 2 + 6 * b ^ 2 := by
  simp only [l2GapSq, Fin.sum_univ_three]
  simp [modeMix, uniformLaw, slowMode, fastMode]
  ring

private theorem far_gap_sq (t : ℕ) :
    l2GapSq (relaxed farStart t) uniformLaw = 2 / 3 * (1 / 16) ^ t := by
  rw [farStart_eq, relaxed_modeMix, l2GapSq_modeMix, sixteenth_pow]
  ring

private theorem close_gap_sq (t : ℕ) :
    l2GapSq (relaxed closeStart t) uniformLaw = 1 / 18 * (1 / 4) ^ t := by
  rw [closeStart_eq, relaxed_modeMix, l2GapSq_modeMix, quarter_pow]
  ring

/-- The chain is stochastic, strictly positive and reversible for the uniform law,
with rates one half and one quarter on its two modes. The middle start is four
times as far from the uniform law as the near start in the L1 distance (total
variation), `4/3` against `1/3`, and twelve times as far in squared L2 distance,
`2/3` against `1/18`, yet it has no slow component. Its L1 gap is `4/3 (1/4)^t`
against `1/3 (1/2)^t`, the two tie at step two, the middle start is strictly
closer from step three on, and the ratio of the L1 gaps `4 (1/2)^t` falls below
every bound. The squared L2 gaps are treated at every step in
`strong_mpemba_squared_distance_inverts_from_step_two`. -/
theorem strong_mpemba_farther_state_relaxes_strictly_faster :
    (∀ i, ∑ j, relaxKernel i j = 1) ∧ (∀ i j, 0 < relaxKernel i j) ∧
    (∀ i j, uniformLaw i * relaxKernel i j = uniformLaw j * relaxKernel j i) ∧
    relaxStep uniformLaw = uniformLaw ∧
    (relaxStep slowMode = fun i => 1 / 2 * slowMode i) ∧
    (relaxStep fastMode = fun i => 1 / 4 * fastMode i) ∧
    (∑ i, farStart i = 1 ∧ ∑ i, closeStart i = 1) ∧
    (∑ i, (farStart i - uniformLaw i) * slowMode i = 0 ∧
      ∑ i, (closeStart i - uniformLaw i) * slowMode i = 1 / 3) ∧
    (l1Gap closeStart uniformLaw < l1Gap farStart uniformLaw ∧
      l2GapSq closeStart uniformLaw < l2GapSq farStart uniformLaw) ∧
    (∀ t, l1Gap (relaxed farStart t) uniformLaw = 4 / 3 * (1 / 4) ^ t ∧
      l1Gap (relaxed closeStart t) uniformLaw = 1 / 3 * (1 / 2) ^ t ∧
      l1Gap (relaxed farStart t) uniformLaw =
        4 * (1 / 2) ^ t * l1Gap (relaxed closeStart t) uniformLaw) ∧
    IsLeast {s : ℕ | ∀ t, s ≤ t →
      l1Gap (relaxed farStart t) uniformLaw < l1Gap (relaxed closeStart t) uniformLaw} 3 ∧
    (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ t, N ≤ t →
      l1Gap (relaxed farStart t) uniformLaw < ε * l1Gap (relaxed closeStart t) uniformLaw) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    fun t => ⟨far_gap t, close_gap t, ?_⟩, ⟨fun t ht => ?_, fun s hs => ?_⟩, fun ε hε => ?_⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp [relaxKernel] <;> norm_num
  · unfold relaxKernel
    split_ifs <;> norm_num
  · simp only [uniformLaw, relaxKernel]
    fin_cases i <;> fin_cases j <;> simp
  · rw [uniformLaw_eq, relaxStep_modeMix]
    simp
  · funext j
    simp only [relaxStep, Fin.sum_univ_three]
    fin_cases j <;> simp [relaxKernel, slowMode] <;> norm_num
  · funext j
    simp only [relaxStep, Fin.sum_univ_three]
    fin_cases j <;> simp [relaxKernel, fastMode] <;> norm_num
  · simp [farStart]
  · simp [Fin.sum_univ_three, closeStart]
    norm_num
  · simp [Fin.sum_univ_three, farStart, uniformLaw, slowMode]
  · simp [Fin.sum_univ_three, closeStart, uniformLaw, slowMode]
    norm_num
  · have far := far_gap 0
    have close := close_gap 0
    simp only [relaxed, Function.iterate_zero, id_eq, pow_zero, mul_one] at far close
    rw [far, close]
    norm_num
  · simp only [l2GapSq, Fin.sum_univ_three]
    simp [closeStart, farStart, uniformLaw]
    norm_num
  · rw [far_gap, close_gap, quarter_pow]
    ring
  · rw [far_gap, close_gap, quarter_pow]
    have x : (1 : ℚ) / 2 ^ t ≤ 1 / 2 ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ht)
    rw [← one_div_pow, ← one_div_pow] at x
    have pos : (0 : ℚ) < (1 / 2) ^ t := by positivity
    nlinarith
  · by_contra early
    have tie := hs 2 (by omega)
    rw [far_gap, close_gap] at tie
    norm_num at tie
  · obtain ⟨N, small⟩ := pow_eventually_lt (r := (1 / 2 : ℚ)) (by norm_num) (by norm_num)
      (show (0 : ℚ) < ε / 4 by positivity)
    refine ⟨N, fun t ht => ?_⟩
    have pos : (0 : ℚ) < 1 / 3 * (1 / 2) ^ t := by positivity
    rw [far_gap, close_gap, quarter_pow]
    nlinarith [small t ht]

/-- The squared L2 distance at every step. Both starts are probability laws. The
middle start begins twelve times as far, its squared gap is `2/3 (1/16)^t`
against `1/18 (1/4)^t`, and the ratio `12 (1/4)^t` is already below one at step
two: `1/384` against `1/288`, at the very step where the L1 gaps tie. Step two is
the first from which the squared distance stays inverted, and from step three on
both distances are inverted. -/
theorem strong_mpemba_squared_distance_inverts_from_step_two :
    (∀ i, 0 ≤ farStart i ∧ 0 ≤ closeStart i) ∧
    (l1Gap (relaxed farStart 0) uniformLaw = 4 * l1Gap (relaxed closeStart 0) uniformLaw ∧
      l2GapSq (relaxed farStart 0) uniformLaw =
        12 * l2GapSq (relaxed closeStart 0) uniformLaw) ∧
    (∀ t, l2GapSq (relaxed farStart t) uniformLaw = 2 / 3 * (1 / 16) ^ t ∧
      l2GapSq (relaxed closeStart t) uniformLaw = 1 / 18 * (1 / 4) ^ t ∧
      l2GapSq (relaxed farStart t) uniformLaw =
        12 * (1 / 4) ^ t * l2GapSq (relaxed closeStart t) uniformLaw) ∧
    l1Gap (relaxed farStart 2) uniformLaw = l1Gap (relaxed closeStart 2) uniformLaw ∧
    (l2GapSq (relaxed farStart 2) uniformLaw = 1 / 384 ∧
      l2GapSq (relaxed closeStart 2) uniformLaw = 1 / 288) ∧
    IsLeast {s : ℕ | ∀ t, s ≤ t →
      l2GapSq (relaxed farStart t) uniformLaw < l2GapSq (relaxed closeStart t) uniformLaw} 2 ∧
    (∀ t, 3 ≤ t →
      l1Gap (relaxed farStart t) uniformLaw < l1Gap (relaxed closeStart t) uniformLaw ∧
      l2GapSq (relaxed farStart t) uniformLaw < l2GapSq (relaxed closeStart t) uniformLaw) := by
  have inverted (t : ℕ) (ht : 2 ≤ t) :
      l2GapSq (relaxed farStart t) uniformLaw < l2GapSq (relaxed closeStart t) uniformLaw := by
    rw [far_gap_sq, close_gap_sq, sixteenth_pow]
    have x : ((1 : ℚ) / 4) ^ t ≤ (1 / 4) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have pos : (0 : ℚ) < (1 / 4) ^ t := by positivity
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr x)]
  refine ⟨fun i => ?_, ⟨?_, ?_⟩, fun t => ⟨far_gap_sq t, close_gap_sq t, ?_⟩, ?_, ⟨?_, ?_⟩,
    ⟨inverted, fun s hs => ?_⟩, fun t ht => ⟨?_, inverted t (by omega)⟩⟩
  · fin_cases i <;> simp [farStart, closeStart]
  · rw [far_gap, close_gap]
    norm_num
  · rw [far_gap_sq, close_gap_sq]
    norm_num
  · rw [far_gap_sq, close_gap_sq, sixteenth_pow]
    ring
  · rw [far_gap, close_gap]
    norm_num
  · rw [far_gap_sq]
    norm_num
  · rw [close_gap_sq]
    norm_num
  · by_contra early
    have fails := hs 1 (by omega)
    rw [far_gap_sq, close_gap_sq] at fails
    norm_num at fails
  · exact strong_mpemba_farther_state_relaxes_strictly_faster.2.2.2.2.2.2.2.2.2.2.1.1 t ht

private theorem modeMix_overtaken (a b : ℚ) (loaded : a ≠ 0) :
    ∃ N : ℕ, ∀ t, N ≤ t →
      l1Gap (relaxed farStart t) uniformLaw < l1Gap (relaxed (modeMix a b) t) uniformLaw ∧
      l2GapSq (relaxed farStart t) uniformLaw <
        l2GapSq (relaxed (modeMix a b) t) uniformLaw := by
  obtain ⟨N₁, small⟩ := pow_eventually_lt (r := (1 / 2 : ℚ)) (by norm_num) (by norm_num)
    (show (0 : ℚ) < 3 * |a| / 2 by have := abs_pos.mpr loaded; positivity)
  obtain ⟨N₂, smallSq⟩ := pow_eventually_lt (r := (1 / 4 : ℚ)) (by norm_num) (by norm_num)
    (show (0 : ℚ) < 3 * a ^ 2 by have := pow_pos (abs_pos.mpr loaded) 2; rw [sq_abs] at this; positivity)
  refine ⟨max N₁ N₂, fun t ht => ⟨?_, ?_⟩⟩
  · have pos : (0 : ℚ) < (1 / 2) ^ t := by positivity
    have lower : 2 * (|a| * (1 / 2) ^ t) ≤ l1Gap (relaxed (modeMix a b) t) uniformLaw := by
      rw [relaxed_modeMix, l1Gap_modeMix, ← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
      rcases abs_cases (a * (1 / 2) ^ t) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
        linarith [le_abs_self (a * (1 / 2) ^ t + b * (1 / 4) ^ t),
          neg_abs_le (a * (1 / 2) ^ t + b * (1 / 4) ^ t),
          le_abs_self (b * (1 / 4) ^ t - a * (1 / 2) ^ t),
          neg_abs_le (b * (1 / 4) ^ t - a * (1 / 2) ^ t), abs_nonneg (b * (1 / 4) ^ t)]
    refine lt_of_lt_of_le ?_ lower
    rw [far_gap, quarter_pow]
    nlinarith [small t ((le_max_left N₁ N₂).trans ht), abs_nonneg a]
  · have pos : (0 : ℚ) < (1 / 4) ^ t := by positivity
    have tiny := smallSq t ((le_max_right N₁ N₂).trans ht)
    have half : ((1 : ℚ) / 2) ^ t * (1 / 2) ^ t = (1 / 4) ^ t := (quarter_pow t).symm
    have slowPart : (a * (1 / 2) ^ t) ^ 2 = a ^ 2 * (1 / 4) ^ t := by
      rw [mul_pow, sq ((1 / 2 : ℚ) ^ t), half]
    rw [far_gap_sq, relaxed_modeMix, l2GapSq_modeMix, sixteenth_pow, slowPart]
    nlinarith [mul_pos pos (sub_pos.mpr tiny), sq_nonneg (b * (1 / 4) ^ t)]

/-- Whatever the starting law, if it has any slow component then moving all mass to
the middle party, which may increase the distance at once, is strictly closer to
the stationary law from some step on, in the L1 distance and in squared L2
distance alike. The starting law is any row of three rationals with total one
whose deviation from the uniform law is not orthogonal to the slow mode. -/
theorem reset_to_fast_state_overtakes_every_slow_loaded_start (μ : Fin 3 → ℚ)
    (total : ∑ i, μ i = 1) (loaded : ∑ i, (μ i - uniformLaw i) * slowMode i ≠ 0) :
    ∃ N : ℕ, ∀ t, N ≤ t →
      l1Gap (relaxed farStart t) uniformLaw < l1Gap (relaxed μ t) uniformLaw ∧
      l2GapSq (relaxed farStart t) uniformLaw < l2GapSq (relaxed μ t) uniformLaw := by
  rw [Fin.sum_univ_three] at total loaded
  have shape : μ = modeMix ((μ 0 - μ 2) / 2) ((1 / 3 - μ 1) / 2) := by
    funext i
    fin_cases i <;> simp [modeMix, slowMode, fastMode] <;> linarith
  have slow : (μ 0 - μ 2) / 2 ≠ 0 := by
    intro flat
    apply loaded
    simp [uniformLaw, slowMode]
    linarith
  obtain ⟨N, overtaken⟩ := modeMix_overtaken ((μ 0 - μ 2) / 2) ((1 / 3 - μ 1) / 2) slow
  exact ⟨N, fun t ht => by
    have h := overtaken t ht
    rwa [← shape] at h⟩

end Relaxation

/-! ## Section 4. One list, one court, one period -/

/-- Take one list of claims, a clearing of it, and a debtor whose remaining
obligation is the principal of an institution, with interest on the debtor's net
debt above capacity. Let the court satisfy Löb's law, let self-examination follow
any rule along the court's accessibility relation from any starting stage, and
let the debtor publish sets of stages as statements in a ledger that is valid for
the same claims.

Money. Gross debt after clearing stays above the net claims, what was cancelled
plus what remains is covered claim for claim by debts listed as due and payments
to bearers, and the cancelled flow is orthogonal to every gradient.

Wrongs. Each bearer appears among the payments and the dues at least as often as
it was wronged. With any claim outstanding no ledger closes on the empty plan,
whatever is paid, while the creditor's own reissue of the debts as freely
discardable does close on it.

The period. One period keeps the institution stable, can be met by some attempt,
beats unchecked waiting, and lets the reset state overtake, exactly when it lies
between three and the institution's deadline, at or above the short wait, below
`p (t₂ - t₁)`, with routed audits and outside escrow. The deadline itself is a
cutoff that the short wait meets and the long wait does not, any cutoff at or
beyond the long wait gains nothing, and the deadline is bounded by the net debt
alone.

The court. It does not validate reflection. After finitely many steps the walk
stands at a stage that certifies every claim, so in particular every published
statement, and the ledger still counts every claim as due or paid: certified
publications retire nothing. Before that stage certificate-keyed reassurance for
the claim true nowhere was withheld, from it on it is the greedy policy, one
outside verdict from the same start is strictly below it from the second step,
and an agent who starts with more compulsion and hears one outside verdict ends
strictly below.

Scope of the coupling. The parts share parameters and nothing more is claimed.
The same `claims` give the cleared network, the principal `book` and the linear
stock. The same `publications` are the ledger's offers and the sets the final
stage certifies. The restart law is tied to the institution only by the
hypotheses `window` and `breach`, which place the short wait within the deadline
and the long wait beyond it; that placement is assumed, and nothing here derives
the waiting law from the institution's dynamics. The relaxation chain is one
fixed three-state example and enters only through the index `period`. The
reassurance parameters are independent of the court; the court fixes only which
policy is in force. -/
theorem wave10_jubilee_hodge_and_extra_nos_master
    {V : Type} [Fintype V] [DecidableEq V] (claims : List (V × V))
    (K : Clearing (DebtGraph.ofClaims claims)) (debtor : V)
    {W : Type} (court : KripkeFrame W) (loebValid : Valid court (loeb letter))
    (next : W → W) (advances : ∀ w, w ∉ court.box ∅ → court.access w (next w)) (start : W)
    (publications : Multiset (Set W)) (pays : Multiset V) (plan : List (Entry V (Set W)))
    (valid : Ledger ((bearers claims).map Sum.inl) (publications.map Sum.inr) pays plan)
    (I : MultiGenInstitution)
    (book : I.principal = ((owed ((DebtGraph.ofClaims claims).clear K).w debtor : ℚ) : ℝ))
    (trap : I.capacity <
      I.rate * -((netBalance (DebtGraph.ofClaims claims).w debtor : ℚ) : ℝ))
    {period : ℕ} (hperiod : 0 < period) (routing : Routing) (funding : Funding)
    {p t₁ t₂ : ℚ} (hp : 0 < p) (hp1 : p < 1) (h₁ : 0 < t₁) (h₂ : t₁ < t₂)
    (window : t₁ ≤ I.tMax) (breach : (I.tMax : ℚ) < t₂)
    (params : ReassuranceParams) {near far : ℚ} (hnear : 0 ≤ near) (gap : near < far)
    {ΔE : ℕ → ℚ} {ruling : ℚ} (hr : 0 ≤ ruling) (bounded : ruling ≤ params.R_max)
    (once : 0 < ΔE 0) (thenQuiet : ∀ t : ℕ, 1 ≤ t → ΔE t ≤ 0) :
    (imbalanceFloor (DebtGraph.ofClaims claims).w ≤
        grossDebt ((DebtGraph.ofClaims claims).clear K).w ∧
      grossDebt ((DebtGraph.ofClaims claims).clear K).w + grossDebt K.flow ≤
        ((outstanding plan + pays.card : ℕ) : ℚ) ∧
      ∀ φ : V → ℚ, edgeInner K.flow (grad φ) = 0) ∧
    ((∀ v, (bearers claims).count v ≤ pays.count v + outstanding plan) ∧
      (claims ≠ [] → ∀ paid : Multiset V,
        ¬ Ledger ((bearers claims).map Sum.inl) (publications.map Sum.inr) paid []) ∧
      Ledger (T := Set W) 0 ((bearers claims).map Sum.inl) 0 []) ∧
    (((∀ g, I.StableAt (I.state period routing funding g)) ∧
        0 < (twoPoint p t₁ t₂ hp hp1 h₁ h₂).doneBy period ∧
        (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean period <
          (twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean ∧
        (∀ t, period ≤ t → l1Gap (relaxed farStart t) uniformLaw <
          l1Gap (relaxed closeStart t) uniformLaw)) ↔
      (3 ≤ period ∧ t₁ ≤ period ∧ period ≤ I.tMax ∧ (period : ℚ) < p * (t₂ - t₁)) ∧
        routing = .expander ∧ funding = .external) ∧
    ((twoPoint p t₁ t₂ hp hp1 h₁ h₂).doneBy I.tMax = p ∧
      (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean I.tMax = t₁ + (1 - p) * I.tMax / p ∧
      ∀ τ, t₂ ≤ τ → (twoPoint p t₁ t₂ hp hp1 h₁ h₂).restartMean τ =
        (twoPoint p t₁ t₂ hp hp1 h₁ h₂).mean) ∧
    I.tMax ≤ ⌈(I.xCrit - I.xReset) /
      (I.rate * -((netBalance (DebtGraph.ofClaims claims).w debtor : ℚ) : ℝ) - I.capacity)⌉₊ ∧
    ¬ Valid court (reflection letter) ∧
    ∃ (n : ℕ) (w : W), w = next^[n] start ∧
      (∀ claim : Set W, w ∈ court.box claim) ∧
      (∀ S ∈ publications, w ∈ court.box S) ∧
      claims.length ≤ outstanding plan + pays.card ∧
      (∀ k, k < n → certificatePolicy court ∅ (next^[k] start) params = fun _ => 0) ∧
      (∀ claim : Set W, certificatePolicy court claim w params = greedyPolicy params) ∧
      (∀ t : ℕ, 2 ≤ t → hysteresisTraj params near ΔE ruling t <
        compulsionTraj params near (certificatePolicy court ∅ w params) t) ∧
      ∃ N : ℕ, ∀ t : ℕ, N ≤ t → hysteresisTraj params far ΔE ruling t <
        compulsionTraj params near (certificatePolicy court ∅ w params) t := by
  classical
  have cleared := financial_circulation_jubilee_preserves_all_net_balances
    (DebtGraph.ofClaims claims) K
  have counted := moral_claims_conserved_under_valid_ledger _ _ _ _ valid
  have same : (bearers claims).card = claims.length := by simp [bearers]
  rw [same] at counted
  have issued : grossDebt (DebtGraph.ofClaims claims).w = claims.length := grossDebt_weightOf claims
  have institution := residual_net_debt_still_needs_timed_jubilee_and_escrow I
    (DebtGraph.ofClaims claims) K debtor book trap hperiod routing funding
  have sharp := deterministic_sharp_restart_beats_unchecked_when_cv_gt_one hp hp1 h₁ h₂
  have crossover := strong_mpemba_farther_state_relaxes_strictly_faster.2.2.2.2.2.2.2.2.2.2.1
  have beyond (timely : period ≤ I.tMax) : (period : ℚ) < t₂ :=
    lt_of_le_of_lt (by exact_mod_cast timely) breach
  obtain ⟨noReflection, n, w, here, blind, earlier, keyed, -, -, -, -, -, below, -⟩ :=
    extra_nos_internal_certificate_spiral_vs_external_anchor court loebValid next advances start
      params hnear hr bounded once thenQuiet
  have everything (claim : Set W) : w ∈ court.box claim := fun v hv => (blind v hv).elim
  obtain ⟨N, overtakes⟩ :=
    (anchored_far_state_overtakes_self_reassuring_close_state params hnear gap hr once
      thenQuiet).2
  refine ⟨⟨clearing_never_breaks_imbalance_floor _ K, ?_,
      (clearing_leaves_gradient_component_untouched _ K).1⟩,
    ⟨(settlement_without_dues_pays_every_bearer _ _ _ _ valid).1, fun owing paid => ?_,
      (promoted_portfolio_erases (T := Set W) (bearers claims)).1⟩,
    ⟨?_, ?_⟩, ⟨(twoPoint_restart hp hp1 h₁ h₂ window breach).1,
      (twoPoint_restart hp hp1 h₁ h₂ window breach).2, sharp.2.1⟩, institution.2.2,
    noReflection, n, w, here, everything, fun S _ => everything S, counted, earlier, keyed,
    below, N, ?_⟩
  · rw [cleared.2.1, issued, sub_add_cancel]
    exact_mod_cast counted
  · apply moral_debts_never_vanish_on_empty_plan
    intro empty
    apply owing
    apply List.eq_nil_of_length_eq_zero
    rw [← same, empty, Multiset.card_zero]
  · rintro ⟨stable, reachable, helps, after⟩
    have regime := institution.2.1.1 stable
    have short : t₁ ≤ period := by
      by_contra early
      rw [twoPoint_unmet hp hp1 h₁ h₂ (not_le.1 early)] at reachable
      exact lt_irrefl _ reachable
    exact ⟨⟨crossover.2 after, short, regime.1,
      ((sharp.1 period short (beyond regime.1)).2.1).1 helps⟩, regime.2⟩
  · rintro ⟨⟨late, short, timely, brief⟩, regime⟩
    refine ⟨institution.2.1.2 ⟨timely, regime⟩, ?_,
      ((sharp.1 period short (beyond timely)).2.1).2 brief,
      fun t ht => crossover.1 t (late.trans ht)⟩
    rw [(twoPoint_restart hp hp1 h₁ h₂ short (beyond timely)).1]
    exact hp
  · rw [keyed]
    exact overtakes

/-- Every one of the seven claims of the cycle with four surplus claims, still due. -/
private def witnessPlan : List (Entry (Fin 3) (Set Bool)) :=
  (surplusCycleClaims 4).map fun claim => .due claim.2

private theorem witnessLedger :
    Ledger ((bearers (surplusCycleClaims 4)).map Sum.inl)
      (({∅} : Multiset (Set Bool)).map Sum.inr) 0 witnessPlan :=
  ledger_of_draws (plan := witnessPlan) 0 (Multiset.zero_subset _) rfl

/-- In the strict two-stage court, moving to the second stage is a rule of
self-examination: the second stage has nothing further to consult. -/
private theorem strictPair_advances :
    ∀ w, w ∉ strictPair.box ∅ → strictPair.access w ((fun _ : Bool => true) w) := by
  intro w open_
  cases w
  · exact ⟨rfl, rfl⟩
  · exact (open_ fun v hv => Bool.noConfusion hv.1).elim

private theorem exampleInstitution_tMax : exampleInstitution.tMax = 3 := by
  have step : exampleInstitution.delta = 2 := by
    norm_num [MultiGenInstitution.delta, exampleInstitution]
  have upper : exampleInstitution.tMax ≤ 3 := Nat.ceil_le.2 (by
    rw [step]
    norm_num [exampleInstitution])
  have lower := ((wave8_multigen_institutional_antidecay_master exampleInstitution
    (by rw [step]; norm_num) (T := 3) (by norm_num) .expander .external).1
    concrete_three_generation_frontier.1).1
  omega

/-- A waiting law with coefficient of variation above one: nine attempts in ten
finish at time one and the tenth takes a hundred. -/
private def heavyTail : WaitingLaw Bool :=
  twoPoint (9 / 10) 1 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/- The cycle with four surplus claims from party zero to party one, cleared around
the cycle, leaves party zero owing four: the principal of the example institution,
whose capacity of one is below the interest of two on that net debt, and whose
deadline is three generations. The short wait of one lies within that deadline
and the long wait of a hundred beyond it. The strict two-stage court publishes
one statement, the walk from the first stage reaches the stage that certifies it,
and no claim is retired: seven claims, seven still due. One outside verdict at
full intensity, heard at the start by the agent with the higher compulsion, ends
strictly below the self-reassuring agent. -/
#ddf_witness wave10_jubilee_hodge_and_extra_nos_master :
    exampleInstitution.tMax = 3 ∧
    grossDebt ((DebtGraph.ofClaims (surplusCycleClaims 4)).clear (cycleClearing 4)).w +
      grossDebt cycleFlow ≤ 7 ∧
    ∃ (n : ℕ) (w : Bool), w = (fun _ : Bool => true)^[n] false ∧ w ∈ strictPair.box ∅ ∧
      (∀ S ∈ ({∅} : Multiset (Set Bool)), w ∈ strictPair.box S) ∧
      ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        hysteresisTraj witnessReassuranceParams 1 (fun t => if t = 0 then 1 else 0) 1 t <
          compulsionTraj witnessReassuranceParams (1 / 2)
            (certificatePolicy strictPair ∅ w witnessReassuranceParams) t := by
  have net : netBalance (DebtGraph.ofClaims (surplusCycleClaims 4)).w 0 = -4 := by
    simpa using (cycle3_financial_clearing_vs_moral_debt_impossibility 4).2.2.2.1.1
  have deadline := exampleInstitution_tMax
  have h := wave10_jubilee_hodge_and_extra_nos_master (surplusCycleClaims 4) (cycleClearing 4) 0
    strictPair strictPair_separates.1 (fun _ => true) strictPair_advances false {∅} 0
    witnessPlan witnessLedger exampleInstitution
    (by rw [owed_cleared_cycle]; norm_num [exampleInstitution])
    (by rw [net]; norm_num [exampleInstitution])
    (period := 3) (by norm_num) .expander .external
    (p := 1 / 2) (t₁ := 1) (t₂ := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [deadline]; norm_num) (by rw [deadline]; norm_num)
    witnessReassuranceParams (near := 1 / 2) (far := 1)
    (by norm_num) (by norm_num) (ΔE := fun t => if t = 0 then 1 else 0) (ruling := 1)
    (by norm_num) (le_refl 1) (by norm_num) (fun t ht => by simp [show t ≠ 0 by omega])
  obtain ⟨⟨-, counted, -⟩, -, -, -, -, -, n, w, here, blind, certified, -, -, -, -, overtakes⟩ := h
  refine ⟨deadline, ?_, n, w, here, blind ∅, certified, overtakes⟩
  have seven : outstanding witnessPlan + Multiset.card (0 : Multiset (Fin 3)) = 7 := rfl
  rw [seven] at counted
  exact_mod_cast counted

/- On the cycle with one surplus claim, party zero owes two gross and one after the
cycle is cleared. At rate one and capacity three halves the gross debt grows
without bound under any feasible payments, while the cleared debt is paid off. -/
#ddf_witness circulation_clearing_lifts_gross_debt_trap :
    Tendsto (debt 1 2 (fun _ => 0)) atTop atTop ∧
    ∃ schedule : ℕ → ℝ, Feasible (3 / 2) schedule ∧
      ∃ N, ∀ t ≥ N, debt 1 1 schedule t = 0 := by
  have h := circulation_clearing_lifts_gross_debt_trap
    (DebtGraph.ofClaims (surplusCycleClaims 1)) (cycleClearing 1) 0 (r := 1) (capacity := 3 / 2)
    (pay := fun _ => 0) one_pos (fun _ => ⟨le_rfl, by norm_num⟩)
    (by rw [owed_cycle]; norm_num) (by rw [owed_cleared_cycle]; norm_num)
  obtain ⟨-, grows, ⟨schedule, feasible, -, N, done⟩, -⟩ := h
  rw [owed_cycle] at grows
  refine ⟨by convert grows using 2; norm_num, schedule, feasible, N, fun t ht => ?_⟩
  have paid := (done t ht).1
  rw [owed_cleared_cycle] at paid
  simpa using paid

/- For the law that finishes at time one nine times in ten and otherwise takes a
hundred, the variance exceeds the squared mean, and one of its two waiting times
is a restart period that strictly shortens the expected wait. -/
#ddf_witness WaitingLaw.exists_sharp_restart_beats_mean_of_cv_gt_one :
    heavyTail.mean ^ 2 < heavyTail.variance ∧
    ∃ b : Bool, 0 < heavyTail.doneBy (heavyTail.time b) ∧
      heavyTail.restartMean (heavyTail.time b) < heavyTail.mean := by
  have spread : heavyTail.mean ^ 2 < heavyTail.variance := by
    unfold heavyTail
    rw [twoPoint_mean, twoPoint_variance]
    norm_num
  exact ⟨spread, WaitingLaw.exists_sharp_restart_beats_mean_of_cv_gt_one heavyTail spread⟩

/- The near start is a law with total one and slow loading one third, so the
middle start overtakes it in both distances. -/
#ddf_witness reset_to_fast_state_overtakes_every_slow_loaded_start :
    ∃ N : ℕ, ∀ t, N ≤ t →
      l1Gap (relaxed farStart t) uniformLaw < l1Gap (relaxed closeStart t) uniformLaw ∧
      l2GapSq (relaxed farStart t) uniformLaw < l2GapSq (relaxed closeStart t) uniformLaw :=
  reset_to_fast_state_overtakes_every_slow_loaded_start closeStart
    strong_mpemba_farther_state_relaxes_strictly_faster.2.2.2.2.2.2.1.2
    (by
      rw [strong_mpemba_farther_state_relaxes_strictly_faster.2.2.2.2.2.2.2.1.2]
      norm_num)

/-! ## Typed constraint transfers and kernel checks -/

def wave10JubileeHodgeExtraNosTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W10JH.MORALWALL"
      sourceNode := .r8_moralObligation
      targetNode := .r2_causalRole
      sourceLawName := (``budget).toString
      targetConsequenceName :=
        (``cycle3_financial_clearing_vs_moral_debt_impossibility).toString
      kind := .forbids
      eliminates := ["Retiring a bearer's claim by netting it around a cycle or by publishing a statement"]
      pricesOrShapes := "Pricing each debt at minus one makes the count of claims a lower bound on dues plus payments, while the same cycle clears as money at no cost to any net balance."
      leavesOpen := "A creditor may reissue a debt as freely discardable."
      regime := "Linear stock of debts, reusable published statements, directed payments, and the three-party cycle with any number of surplus claims." }
  , { bridgeId := "XFER.W10JH.REFLECTION"
      sourceNode := .layer0Ground
      targetNode := .r7_consciousWelfare
      sourceLawName := (``reflection_loeb_iff_isEmpty).toString
      targetConsequenceName :=
        (``extra_nos_internal_certificate_spiral_vs_external_anchor).toString
      kind := .forbids
      eliminates := ["A court of self-examination with any stage whose certificates guarantee their own truth while it satisfies the Löb law"]
      pricesOrShapes := "Every walk of self-examination ends at a stage that certifies every claim, and reassurance keyed to that certificate carries compulsion to its positive fixed point."
      leavesOpen := "A verdict from outside the court is not covered by the frame."
      regime := "An accessibility frame that validates the Löb formula, any starting stage, any rule that moves to an accessible stage when one exists." }
  , { bridgeId := "XFER.W10JH.SPIRAL"
      sourceNode := .r7_consciousWelfare
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``greedy_reassurance_inflates_compulsion_fixed_point).toString
      targetConsequenceName :=
        (``anchored_far_state_overtakes_self_reassuring_close_state).toString
      kind := .prices
      eliminates := ["A lasting advantage from starting with less compulsion while reassuring oneself"]
      pricesOrShapes := "The self-reassuring trajectory stays above one minus alpha times the fixed point from the first step, and one outside verdict decays below that level."
      leavesOpen := "The crossing step depends on the starting gap, the intensity of the verdict and the retention factor."
      regime := "One outside verdict of nonnegative intensity at the start, silence after it, nonnegative initial compulsion." }
  , { bridgeId := "XFER.W10JH.NETTRAP"
      sourceNode := .r1_disposition
      targetNode := .r8_moralObligation
      sourceLawName := (``periodic_jubilee_solvency_reset).toString
      targetConsequenceName := (``net_debtor_trap_survives_every_circulation_clearing).toString
      kind := .prices
      eliminates := ["Escape from a net-debt trap by cancelling cycles alone"]
      pricesOrShapes := "The balance left after any clearing still grows without bound until a dated write-down to a serviceable cap."
      leavesOpen := "The cap and the period are chosen by the institution."
      regime := "Positive rate, capacity below interest on the node's net debt." }
  , { bridgeId := "XFER.W10JH.DEADLINE"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``wave8_multigen_institutional_antidecay_master).toString
      targetConsequenceName := (``residual_net_debt_still_needs_timed_jubilee_and_escrow).toString
      kind := .leavesOpen
      eliminates := ["A clearing that removes the need for a timed Jubilee, routed audits or outside escrow"]
      pricesOrShapes := "The net debt alone bounds the longest stable Jubilee period."
      leavesOpen := "Any period within the deadline is stable, and the clearing chosen can lengthen the deadline up to that bound."
      regime := "An institution whose principal is the debtor's obligation after clearing." }
  , { bridgeId := "XFER.W10JH.RELAXATION"
      sourceNode := .r1_disposition
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``pow_eventually_lt).toString
      targetConsequenceName := (``strong_mpemba_farther_state_relaxes_strictly_faster).toString
      kind := .shapes
      eliminates := ["Ranking two starts by their distance from the stationary law alone"]
      pricesOrShapes := "Geometric decay puts the ratio of the two gaps below every bound, so the start with no slow component ends closer although it began four times as far in the L1 distance."
      leavesOpen := "The step of the crossing depends on the two rates and the two loadings."
      regime := "The symmetric three-state chain with rates one half and one quarter." } ]

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Jubilee Hodge Decomposition and Extra-Nos Restoration"
  master := some ``wave10_jubilee_hodge_and_extra_nos_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
  checkStructureFieldsLive := [``DebtGraph, ``Clearing, ``WaitingLaw]
  transfers := AuditTransfer.ofList wave10JubileeHodgeExtraNosTransfers
  reachabilityMode := .directPruned
  bridgeIdPrefix := "XFER.W10JH."
  requireImportedSources := true
  requireLocalTargets := true
  requireUniqueTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

run_cmd do
  for tr in wave10JubileeHodgeExtraNosTransfers do
    unless tr.sourceNode != tr.targetNode do
      throwError "Transfer {tr.bridgeId} starts and ends on one node"

end

end DDF.UnifiedReality.JusticeAndInstitutions.JubileeHodgeAndExtraNos
