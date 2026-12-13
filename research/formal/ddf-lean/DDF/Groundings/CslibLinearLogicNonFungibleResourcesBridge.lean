import DDF.Meta.KernelHygieneAndVacuityAudit
import Cslib.Logics.LinearLogic.CLL.Basic
import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.Foundations.ResourceAllocationAndFairness
import DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress

/-!
# Linear settlement of directed claims

Each atom names a claim. An invoice tensors its entries together, and a
receipt supplies one dual atom. A settlement is a proof in CSLib's full
one-sided calculus. Such a proof exists exactly when the multisets of names
agree, including their multiplicities.

For measured wounds, a name records the event, bearer and good. Counting a
receipt records its use. Its face value and the initial balance determine
how much of the wound it repairs.
-/

namespace DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge

open Cslib.Logic.CLL
open DDF.Foundations.NonFungibleMatchingAndPhase (IntPhase)

variable {K : Type*}

/-! ## Exact matching of invoices and receipts -/

/-- The multiplicative unit is the empty invoice. Each tensor adds one occurrence. -/
def invoice : List K → Proposition K
  | [] => .one
  | k :: ks => .tensor (.atom k) (invoice ks)

/-- The multiset context makes the presentation order of receipts immaterial. -/
def Settles (paid : Multiset K) (claims : List K) : Prop :=
  Nonempty (Proof (invoice claims ::ₘ paid.map Proposition.atomDual))

private theorem matching_proof (claims : List K) :
    Settles (claims : Multiset K) claims := by
  induction claims with
  | nil => exact ⟨Proof.one⟩
  | cons k ks ih =>
    obtain ⟨p⟩ := ih
    have idProof : Proof (Proposition.atom k ::ₘ {Proposition.atomDual k}) := Proof.ax
    exact ⟨by simpa [invoice] using Proof.tensor idProof p⟩

private def probe [DecidableEq K] (k i : K) : ℤ := if k = i then 1 else 0

private theorem invoice_charge [DecidableEq K] (k : K) (claims : List K) :
    IntPhase.value .exactZero (probe k) (invoice claims) =
      .elem ((claims : Multiset K).count k : ℤ) := by
  induction claims with
  | nil => rfl
  | cons i ks ih =>
    simp only [invoice, IntPhase.value, ih, IntPhase.tensor_elem]
    by_cases h : k = i <;>
      simp [probe, h, add_comm, eq_comm]

private theorem receipt_charge [DecidableEq K] (k : K) (paid : Multiset K) :
    IntPhase.context .exactZero (probe k) (paid.map Proposition.atomDual) =
      .elem (-(paid.count k : ℤ)) := by
  induction paid using Multiset.induction_on with
  | empty => rfl
  | cons i s ih =>
    simp only [Multiset.map_cons, IntPhase.context_cons, IntPhase.value, ih]
    by_cases h : k = i <;>
      simp [IntPhase.par, probe, h, add_comm]

/-- Classification in the unrestricted calculus, for all finite invoices including repeated names. -/
theorem settles_iff (paid : Multiset K) (claims : List K) :
    Settles paid claims ↔ paid = (claims : Multiset K) := by
  classical
  constructor
  · rintro ⟨p⟩
    apply Multiset.ext.mpr
    intro k
    have h : ((claims : Multiset K).count k : ℤ) + -(paid.count k : ℤ) = 0 :=
      IntPhase.exactZero_charge_balance (probe k) p (by
        simp only [IntPhase.context_cons, invoice_charge, receipt_charge, IntPhase.par])
    omega
  · rintro rfl
    exact matching_proof claims

/-- Collect the dual receipts into the dual of their tensor, in any surrounding context. -/
private def collect_receipts (ks : List K) (Γ : Sequent K)
    (p : Proof ((ks : Multiset K).map Proposition.atomDual + Γ)) :
    Proof ((invoice ks).dual ::ₘ Γ) := by
  induction ks generalizing Γ with
  | nil => exact Proof.bot (by simpa using p)
  | cons k ks ih =>
    apply Proof.parr
    rw [Multiset.cons_swap]
    apply ih
    simpa only [Proposition.dual, ← Multiset.cons_coe, Multiset.map_cons,
      Multiset.cons_add, Multiset.add_cons] using p

/-- A linear implication between two invoices is derivable exactly for a reordering. -/
theorem invoice_implication_iff (xs ys : List K) :
    Nonempty (Proof {(invoice xs).linImpl (invoice ys)}) ↔
      (xs : Multiset K) = (ys : Multiset K) := by
  constructor
  · rintro ⟨implication⟩
    obtain ⟨p⟩ := matching_proof xs
    have expanded := Proof.parrInversion (Γ := 0) (a := (invoice xs).dual)
      (b := invoice ys) implication
    apply (settles_iff _ ys).mp
    have result : Proof ((xs : Multiset K).map Proposition.atomDual + {invoice ys}) :=
      Proof.cut p expanded
    rw [add_comm, Multiset.singleton_add] at result
    exact ⟨result⟩
  · intro same
    obtain ⟨p⟩ := (settles_iff _ ys).mpr same
    apply Nonempty.intro
    apply Proof.parr (Γ := 0)
    apply collect_receipts xs {invoice ys}
    rw [add_comm, Multiset.singleton_add]
    exact p

/-- With the rest of the invoice balanced, the new receipt must name the new claim. -/
theorem extension_iff_same_claim {paid : Multiset K} {claims : List K}
    (balanced : Settles paid claims) (receipt claim : K) :
    Settles (receipt ::ₘ paid) (claim :: claims) ↔ receipt = claim := by
  rw [settles_iff] at balanced ⊢
  subst paid
  simp only [← Multiset.cons_coe, ← Multiset.singleton_add, add_left_inj,
    Multiset.singleton_inj]

/-- One unmatched entry on either side prevents settlement, even among repeated names. -/
theorem no_unmatched_entry {paid : Multiset K} {claims : List K}
    (balanced : Settles paid claims) (k : K) :
    ¬ Settles paid (k :: claims) ∧ ¬ Settles (k ::ₘ paid) claims := by
  have sizes := congrArg Multiset.card ((settles_iff ..).mp balanced)
  constructor <;> intro h <;> have extra := congrArg Multiset.card ((settles_iff ..).mp h) <;>
    simp at sizes extra <;> omega

/-- A balanced surrounding transaction cannot hide use of one receipt for two claims. -/
theorem one_receipt_cannot_cover_two {paid : Multiset K} {claims : List K}
    (balanced : Settles paid claims) (receipt first second : K) :
    ¬ Settles (receipt ::ₘ paid) (first :: second :: claims) := by
  intro h
  have sizes := congrArg Multiset.card ((settles_iff ..).mp balanced)
  have extra := congrArg Multiset.card ((settles_iff ..).mp h)
  simp at sizes extra
  omega

/-! ## Directed transfers and outstanding balances -/

open DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
open DDF.Foundations.ResourceAllocationAndFairness (Pipeline)
open scoped NNReal

variable {P G : Type*} [DecidableEq P] [DecidableEq G]

/-- For an open claim, one grant clears the balance exactly when its name
settles the one-entry invoice and its amount covers the outstanding balance. -/
theorem single_grant_clears_iff (life : Life P G) (receipts : Occasion P G → ℝ≥0)
    (grant : Grant P G) (k : Occasion P G) (unpaid : 0 < owed life receipts k) :
    owed life (grant.credit receipts) k = 0 ↔
      Settles {grant.purpose} [k] ∧ owed life receipts k ≤ grant.amount := by
  by_cases h : k = grant.purpose
  · subst k
    simpa [settles_iff] using (personal_payment life receipts grant).2
  · rw [(credit_at_another_occasion life receipts grant h).1]
    simp [settles_iff, Ne.symm h, unpaid.ne']

/-- Two distinct bearers with positive balances cannot both be cleared by a
single directed grant of any size. The same grant supplies only one CLL atom. -/
theorem separate_victims_one_grant (life : Life P G) (receipts : Occasion P G → ℝ≥0)
    (grant : Grant P G) (a b : Occasion P G) (distinct : a.bearer ≠ b.bearer)
    (ha : 0 < owed life receipts a) (hb : 0 < owed life receipts b) :
    ¬ Settles {grant.purpose} [a, b] ∧
      (0 < owed life (grant.credit receipts) a ∨ 0 < owed life (grant.credit receipts) b) := by
  refine ⟨one_receipt_cannot_cover_two (matching_proof []) grant.purpose a b, ?_⟩
  by_cases h : a = grant.purpose
  · have other : b ≠ grant.purpose := fun e =>
      distinct (congrArg (fun k : Occasion P G => k.bearer) (h.trans e.symm))
    exact Or.inr ((credit_at_another_occasion life receipts grant other).1.symm ▸ hb)
  · exact Or.inl ((credit_at_another_occasion life receipts grant h).1.symm ▸ ha)

/-! ## Settlement of a portfolio of valued grants

Here each atom is an entire grant, so exchanging the order of transfers
preserves both the occasion and the face value on each line of the invoice.
The accounting test below also allows prior receipts and overpayment.
-/

/-- Post a batch by applying the directed credit operation once per grant. -/
noncomputable def post (receipts : Occasion P G → ℝ≥0) : List (Grant P G) → Occasion P G → ℝ≥0
  | [] => receipts
  | grant :: rest => grant.credit (post receipts rest)

/-- Total face value directed to a particular dated claim. -/
noncomputable def amountAt (grants : Multiset (Grant P G)) (k : Occasion P G) : ℝ≥0 :=
  (grants.map (fun grant => if k = grant.purpose then grant.amount else 0)).sum

/-- Posting realizes exactly the directed face value at every occasion. -/
theorem post_eq (receipts : Occasion P G → ℝ≥0) (grants : List (Grant P G)) (k : Occasion P G) :
    post receipts grants k = receipts k + amountAt (grants : Multiset _) k := by
  induction grants with
  | nil => simp [post, amountAt]
  | cons g gs ih =>
    simp only [post, Grant.credit, ih, amountAt, ← Multiset.cons_coe,
      Multiset.map_cons, Multiset.sum_cons]
    ac_rfl

/-- A proof of settlement transports the invoice amounts to the actual posting history. -/
theorem settled_shortfall (life : Life P G) (receipts : Occasion P G → ℝ≥0)
    {paid invoiceLines : List (Grant P G)} (proof : Settles (paid : Multiset _) invoiceLines)
    (k : Occasion P G) :
    owed life (post receipts paid) k =
      max 0 (wound life k - ((receipts k : ℝ) + amountAt (invoiceLines : Multiset _) k)) := by
  rw [owed_eq_shortfall, post_eq, (settles_iff ..).mp proof, NNReal.coe_add]

/-- Aggregate full delivery is equivalent to coverage at every occasion in the
portfolio, using the invoice justified by the CLL proof. Capped delivery
prevents an excess at one occasion from filling a deficit at another. -/
theorem settled_portfolio_full_iff (life : Life P G) (receipts : Occasion P G → ℝ≥0)
    {paid invoiceLines : List (Grant P G)} (proof : Settles (paid : Multiset _) invoiceLines)
    (portfolio : Finset (Occasion P G)) :
    let accounts := account life (post receipts paid)
    (Pipeline.aggregate portfolio accounts).delivered =
      (Pipeline.aggregate portfolio accounts).entitled ↔
    ∀ k ∈ portfolio, wound life k ≤ (receipts k : ℝ) + amountAt (invoiceLines : Multiset _) k := by
  dsimp only
  rw [← Pipeline.full_delivery_iff_total]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  have shortfall := settled_shortfall life receipts proof k
  calc
    _ ↔ (account life (post receipts paid) k).entitled =
        (account life (post receipts paid) k).delivered := eq_comm
    _ ↔ owed life (post receipts paid) k = 0 := sub_eq_zero.symm
    _ ↔ _ := by rw [shortfall]; simp

#ddf_audit_axioms

end DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge
