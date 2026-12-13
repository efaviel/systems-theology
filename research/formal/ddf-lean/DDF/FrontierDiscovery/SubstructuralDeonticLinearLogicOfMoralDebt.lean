import Cslib.Logics.LinearLogic.CLL.Basic
import DDF.Foundations.NonFungibleMatchingAndPhase
import Mathlib

/-!
# Linear debts, directed payments and public offers

A finite ledger asks for a tensor of outstanding debts, settlement certificates
and published statements. Its inputs are linear stock, directed payments and
reusable offers. Both necessity and sufficiency refer to Cslib's full proof type.
The integer pole consists of the nonnegative integers. Its order detects the
direction of a shortfall even when an account has a reusable offer.
-/

namespace DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt

open Cslib.Logic.CLL
open DDF.Foundations.NonFungibleMatchingAndPhase (IntPhase)

/-! ## Ordered integer phases -/

/-- The closed upper rays for the integer pole, including both improper facts. -/
inductive Phase where
  | empty
  | ray (lower : ℤ)
  | all
  deriving DecidableEq

namespace Phase

def contains : Phase → ℤ → Prop
  | .empty, _ => False
  | .ray a, x => a ≤ x
  | .all, _ => True

def neg : Phase → Phase
  | .empty => .all
  | .ray a => .ray (-a)
  | .all => .empty

private def toIntPhase : Phase → IntPhase
  | .empty => .empty
  | .ray a => .elem a
  | .all => .all

private theorem toIntPhase_contains (a : Phase) (x : ℤ) :
    a.toIntPhase.contains .nonnegRay x ↔ a.contains x := by
  cases a <;> rfl

private theorem toIntPhase_neg (a : Phase) :
    a.neg.toIntPhase = a.toIntPhase.neg := by
  cases a <;> rfl

/-- A counterweight is orthogonal exactly when every joint weight is nonnegative. -/
theorem polar (a : Phase) (y : ℤ) :
    a.neg.contains y ↔ ∀ x, a.contains x → 0 ≤ x + y := by
  have h := IntPhase.polar_nonnegRay a.toIntPhase y
  rw [← toIntPhase_neg, toIntPhase_contains] at h
  exact h.trans (forall_congr' fun x => by rw [toIntPhase_contains])

def par : Phase → Phase → Phase
  | .all, _ | _, .all => .all
  | .empty, _ | _, .empty => .empty
  | .ray a, .ray b => .ray (a + b)

instance : Std.Commutative par where
  comm a b := by cases a <;> cases b <;> simp [par, add_comm]

instance : Std.Associative par where
  assoc a b c := by cases a <;> cases b <;> cases c <;> simp [par, add_assoc]

def tensor (a b : Phase) := neg (par a.neg b.neg)

def join : Phase → Phase → Phase
  | .all, _ | _, .all => .all
  | .empty, x | x, .empty => x
  | .ray a, .ray b => .ray (min a b)

def meet (a b : Phase) := neg (join a.neg b.neg)

def quest : Phase → Phase
  | .empty => .ray 0
  | .all => .all
  | .ray a => if 0 ≤ a then .ray 0 else .all

def bang (a : Phase) := neg (quest a.neg)

@[simp] theorem neg_neg (a : Phase) : neg (neg a) = a := by cases a <;> simp [neg]
@[simp] theorem par_unit (a : Phase) : par a (.ray 0) = a := by cases a <;> simp [par]

def value {K : Type*} (w : K → ℤ) : Proposition K → Phase
  | .atom k => .ray (w k)
  | .atomDual k => .ray (-w k)
  | .one | .bot => .ray 0
  | .top => .all
  | .zero => .empty
  | .parr a b => par (value w a) (value w b)
  | .tensor a b => tensor (value w a) (value w b)
  | .oplus a b => join (value w a) (value w b)
  | .with a b => meet (value w a) (value w b)
  | .quest a => quest (value w a)
  | .bang a => bang (value w a)

variable {K : Type*}

@[simp] theorem value_dual (w : K → ℤ) (a : Proposition K) :
    value w a.dual = neg (value w a) := by
  induction a <;> simp_all only [Proposition.dual, value, tensor, meet, bang, neg_neg] <;> simp [neg]

def context (w : K → ℤ) (Γ : Sequent K) :=
  (Γ.map (value w)).fold par (.ray 0)

@[simp] theorem context_cons (w : K → ℤ) (a : Proposition K) (Γ : Sequent K) :
    context w (a ::ₘ Γ) = par (value w a) (context w Γ) := by simp [context]

@[simp] theorem context_add (w : K → ℤ) (Γ Δ : Sequent K) :
    context w (Γ + Δ) = par (context w Γ) (context w Δ) := by
  simpa [context] using Multiset.fold_add par (.ray 0) (.ray 0)
    (Γ.map (value w)) (Δ.map (value w))

private theorem toIntPhase_par (a b : Phase) :
    (par a b).toIntPhase = IntPhase.par a.toIntPhase b.toIntPhase := by
  cases a <;> cases b <;> rfl

private theorem toIntPhase_tensor (a b : Phase) :
    (tensor a b).toIntPhase = IntPhase.tensor a.toIntPhase b.toIntPhase := by
  simp only [tensor, IntPhase.tensor, toIntPhase_neg, toIntPhase_par]

private theorem toIntPhase_join (a b : Phase) :
    (join a b).toIntPhase = IntPhase.join .nonnegRay a.toIntPhase b.toIntPhase := by
  cases a <;> cases b <;> rfl

private theorem toIntPhase_meet (a b : Phase) :
    (meet a b).toIntPhase = IntPhase.meet .nonnegRay a.toIntPhase b.toIntPhase := by
  simp only [meet, IntPhase.meet, toIntPhase_neg, toIntPhase_join]

private theorem toIntPhase_quest (a : Phase) :
    (quest a).toIntPhase = IntPhase.quest .nonnegRay a.toIntPhase := by
  cases a with
  | empty | all => rfl
  | ray x =>
    by_cases hx : 0 ≤ x <;>
      simp [quest, IntPhase.quest, IntPhase.questVal, toIntPhase, hx]

private theorem toIntPhase_bang (a : Phase) :
    (bang a).toIntPhase = IntPhase.bang .nonnegRay a.toIntPhase := by
  simp only [bang, IntPhase.bang, toIntPhase_neg, toIntPhase_quest]

private theorem toIntPhase_value (w : K → ℤ) (a : Proposition K) :
    (value w a).toIntPhase = IntPhase.value .nonnegRay w a := by
  induction a <;>
    simp_all only [value, IntPhase.value, toIntPhase_par, toIntPhase_tensor,
      toIntPhase_join, toIntPhase_meet, toIntPhase_quest, toIntPhase_bang] <;>
    rfl

private theorem toIntPhase_context (w : K → ℤ) (Γ : Sequent K) :
    (context w Γ).toIntPhase = IntPhase.context .nonnegRay w Γ := by
  induction Γ using Multiset.induction_on with
  | empty => rfl
  | cons a Γ ih =>
    simp only [context_cons, IntPhase.context_cons, toIntPhase_par, toIntPhase_value, ih]

/-- Soundness for every Cslib proof, including cuts on arbitrary formulas. -/
theorem sound (w : K → ℤ) {Γ : Sequent K} (p : Proof Γ) : (context w Γ).contains 0 := by
  rw [← toIntPhase_contains, toIntPhase_context]
  exact IntPhase.sound_nonnegRay w p

end Phase

/-! ## The ledger as a sequent -/

inductive Entry (V T : Type*) where
  | due (bearer : V)
  | receipt (bearer : V)
  | truth (statement : T)
  deriving DecidableEq

variable {V T : Type*}
abbrev Source (V T : Type*) := Sum V T
abbrev Formula (V T : Type*) := Proposition (Entry V T)

def Debt (v : V) : Formula V T := .atom (.due v)
def Settled (v : V) : Formula V T := .atom (.receipt v)
def Truth (t : T) : Formula V T := .atom (.truth t)
def Permission (t : T) : Formula V T := .bang (Truth t)
def Payment (v : V) : Formula V T := (Debt v).linImpl (Settled v)

def issue : Source V T → Entry V T
  | .inl v => .due v
  | .inr t => .truth t

def need : Entry V T → Source V T
  | .due v | .receipt v => .inl v
  | .truth t => .inr t

def bundle : List (Entry V T) → Formula V T
  | [] => .one
  | a :: rest => .tensor (.atom a) (bundle rest)

def deliveries : List (Entry V T) → Multiset V
  | [] => 0
  | .receipt v :: rest => v ::ₘ deliveries rest
  | .due _ :: rest | .truth _ :: rest => deliveries rest

def demand (plan : List (Entry V T)) : Multiset (Source V T) :=
  (plan : Multiset _).map need

def linear (s : Source V T) : Formula V T := .atomDual (issue s)
def reusable (s : Source V T) : Formula V T := .quest (linear s)
def tender (v : V) : Formula V T := (Payment v).dual

/-- Antecedents appear in their dual form in the one-sided calculus. -/
def Ledger (stock offers : Multiset (Source V T)) (pays : Multiset V)
    (plan : List (Entry V T)) : Prop :=
  Nonempty (Proof (bundle plan ::ₘ (stock.map linear + offers.map reusable + pays.map tender)))

/-! ## Integer certificates for necessary conditions -/

def weight {A : Type*} (f : A → ℤ) (s : Multiset A) : ℤ := (s.map f).sum

private theorem bundle_value (w : Entry V T → ℤ) (plan : List (Entry V T)) :
    Phase.value w (bundle plan) = .ray (weight w plan) := by
  induction plan with
  | nil => rfl
  | cons a rest ih =>
    simp [bundle, Phase.value, Phase.tensor, ih, Phase.neg, Phase.par, weight, ← Multiset.cons_coe,
      add_comm]

private theorem charge_map {A K : Type*} (w : K → ℤ) (f : A → Proposition K) (q : A → ℤ)
    (s : Multiset A) (h : ∀ a ∈ s, Phase.value w (f a) = .ray (q a)) :
    Phase.context w (s.map f) = .ray (weight q s) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp [h a (by simp), ih (fun b hb => h b (by simp [hb])), weight, Phase.par]

/-- A directed implication carries the output price minus the input price. -/
def paymentWeight (w : Entry V T → ℤ) (v : V) := w (.receipt v) - w (.due v)

theorem weight_neg {A : Type*} (f : A → ℤ) (s : Multiset A) :
    weight (fun a => -f a) s = -weight f s := by
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons a s ih => simp_all [weight, add_comm]

/-- The weight of the unit indicator at `k` over a multiset `s` equals its multiplicity
`(s.count k : ℤ)`. -/
theorem weight_indicator_eq_count {A : Type*} [DecidableEq A] (k : A) (s : Multiset A) :
    weight (fun x => if x = k then (1 : ℤ) else 0) s = (s.count k : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    unfold weight at ih ⊢
    by_cases h : a = k
    · subst h; simp [ih, add_comm]
    · have hne : k ≠ a := Ne.symm h
      simp [h, hne, ih]

/-- Nominal linear debt stock assembling `balance v` copies of `Sum.inl v` across a
finite bearer type `V`. -/
def nominalStock {V T : Type*} [Fintype V] (balance : V → ℕ) : Multiset (Source V T) :=
  ∑ v : V, Multiset.replicate (balance v) (.inl v)

theorem nominalStock_count_inl {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (balance : V → ℕ) (v : V) :
    (nominalStock (T := T) balance).count (.inl v) = balance v := by
  unfold nominalStock
  rw [Multiset.count_sum']
  have hpt : ∀ u : V, (Multiset.replicate (balance u) (Sum.inl u : Source V T)).count (.inl v) =
      if u = v then balance v else 0 := by
    intro u
    by_cases h : u = v
    · subst h; simp
    · simp [h, Multiset.count_replicate]
  simp [hpt]

theorem nominalStock_count_inr {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (balance : V → ℕ) (t : T) :
    (nominalStock (T := T) balance).count (.inr t) = 0 := by
  unfold nominalStock
  rw [Multiset.count_sum']
  exact Finset.sum_eq_zero fun u _ => by simp [Multiset.count_replicate]

/-- Every bearer multiset mapped through `Sum.inl` equals `nominalStock` of its count function. -/
theorem map_inl_eq_nominalStock {V T : Type*} [Fintype V] [DecidableEq V]
    (m : Multiset V) :
    m.map (Sum.inl : V → Source V T) = nominalStock (T := T) (fun v => m.count v) := by
  classical
  ext s
  cases s with
  | inl v =>
    rw [Multiset.count_map_eq_count' _ _ Sum.inl_injective v, nominalStock_count_inl]
  | inr t =>
    rw [nominalStock_count_inr, Multiset.count_eq_zero]
    simp

private theorem weight_zero {A : Type*} (s : Multiset A) : weight (fun _ => 0) s = 0 := by
  simp [weight]

/-- Universal validity of the actual sequent in the ordered integer model. -/
def IntegerValid (stock offers : Multiset (Source V T)) (pays : Multiset V)
    (plan : List (Entry V T)) : Prop :=
  ∀ w, (Phase.context w (bundle plan ::ₘ
    (stock.map linear + offers.map reusable + pays.map tender))).contains 0

theorem ledger_sound {stock offers : Multiset (Source V T)} {pays plan}
    (h : Ledger stock offers pays plan) : IntegerValid stock offers pays plan :=
  fun w => Phase.sound w h.some

/-- Every admissible assignment of integer prices gives a one-sided budget inequality.
A reusable input is admissible at any nonpositive price. -/
theorem budget {stock offers : Multiset (Source V T)} {pays plan}
    (p : IntegerValid stock offers pays plan) (w : Entry V T → ℤ)
    (allowed : ∀ s ∈ offers, w (issue s) ≤ 0) :
    weight w plan ≤ weight (fun s => w (issue s)) stock + weight (paymentWeight w) pays := by
  have h := p w
  have lin := charge_map w linear (fun s => -w (issue s)) stock (fun _ _ => rfl)
  have pub := charge_map w reusable (fun _ => 0) offers (fun s hs => by
    simp [reusable, linear, Phase.value, Phase.quest, allowed s hs])
  have pay := charge_map w tender (fun v => -paymentWeight w v) pays (fun v _ => by
    simp [tender, Payment, Debt, Settled, Proposition.linImpl, Proposition.dual, Phase.value,
      Phase.tensor, Phase.par, Phase.neg, paymentWeight, sub_eq_add_neg, add_comm])
  simp only [Phase.context_cons, Phase.context_add, bundle_value, lin, pub, pay,
    Phase.par, Phase.contains, weight_zero, weight_neg, add_zero] at h
  omega

private def tick {A : Type*} [DecidableEq A] (k x : A) : ℤ := if k = x then 1 else 0

private theorem tick_weight {A : Type*} [DecidableEq A] (k : A) (s : Multiset A) :
    weight (tick k) s = (s.count k : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => by_cases h : k = a <;> simp_all [weight, tick, add_comm]

private def receiptPrice (f : V → ℤ) : Entry V T → ℤ
  | .receipt v => f v
  | _ => 0

private theorem price_deliveries (f : V → ℤ) (plan : List (Entry V T)) :
    weight (receiptPrice (T := T) f) plan = weight f (deliveries plan) := by
  induction plan with
  | nil => rfl
  | cons a rest ih => cases a <;> simp_all [weight, deliveries, ← Multiset.cons_coe, receiptPrice]

private theorem payment_bound {stock offers : Multiset (Source V T)} {pays plan}
    (p : IntegerValid stock offers pays plan) (f : V → ℤ) :
    weight f (deliveries plan) ≤ weight f pays := by
  have hi (s : Source V T) : receiptPrice f (issue s) = 0 := by cases s <;> rfl
  have hf : paymentWeight (receiptPrice (T := T) f) = f := by funext v; simp [paymentWeight, receiptPrice]
  simpa only [price_deliveries, hi, weight_zero, hf, zero_add] using
    budget p (receiptPrice f) (fun s _ => (hi s).le)

private theorem source_bound {stock offers : Multiset (Source V T)} {pays plan}
    (p : IntegerValid stock offers pays plan) (f : Source V T → ℤ) (h : ∀ s ∈ offers, f s ≤ 0) :
    weight f (demand plan) ≤ weight f stock := by
  have hi (s : Source V T) : need (issue s) = s := by cases s <;> rfl
  have e : weight (fun a => f (need a)) plan = weight f (demand plan) := by
    simp [weight, demand, Function.comp_def]
  have hf : paymentWeight (fun a => f (need a)) = fun _ => 0 := by funext v; simp [paymentWeight, need]
  simpa only [e, hi, hf, weight_zero, add_zero] using
    budget p (fun a => f (need a)) (by simpa only [hi] using h)

/-- A negative unit price detects surplus linear stock even at a licensed name.
The positive unit price is available exactly where the name has no offer. -/
theorem bounds_of_valid [DecidableEq V] [DecidableEq T]
    {stock offers : Multiset (Source V T)} {pays plan} (p : IntegerValid stock offers pays plan) :
    pays = deliveries plan ∧ stock ≤ demand plan ∧
      ∀ s ∉ offers, (demand plan).count s = stock.count s := by
  constructor
  · ext v
    have pos := payment_bound p (tick v)
    have neg := payment_bound p (fun x => -tick v x)
    simp only [weight_neg, tick_weight] at pos neg
    omega
  · have lo (s : Source V T) : stock.count s ≤ (demand plan).count s := by
      have h := source_bound p (fun x => -tick s x) (fun x _ => by
        by_cases e : s = x <;> simp [tick, e])
      simp only [weight_neg, tick_weight] at h
      omega
    refine ⟨Multiset.le_iff_count.mpr lo, ?_⟩
    intro s hs
    have h := source_bound p (tick s) (fun x hx => by
      have e : s ≠ x := fun eq => hs (eq ▸ hx)
      simp [tick, e])
    simp only [tick_weight] at h
    exact le_antisymm (by exact_mod_cast h) (lo s)

/-! ## Constructing the attaining derivation -/

private theorem rotateThree {A : Type*} (a b c : A) : a ::ₘ b ::ₘ {c} = b ::ₘ c ::ₘ {a} := by
  simp only [← Multiset.singleton_add]
  ac_rfl

private def deliverOne (v : V) :
    Proof (Settled (T := T) v ::ₘ linear (.inl v) ::ₘ {tender v}) := by
  have h := Proof.tensor (Proof.ax (a := Debt (T := T) v)) (Proof.ax' (a := Settled (T := T) v))
  change Proof (Settled v ::ₘ (Debt v).dual ::ₘ
    {.tensor (Debt v) (Settled v).dual})
  apply h.rwConclusion
  rw [Multiset.singleton_add]
  exact (rotateThree _ _ _).trans (Multiset.cons_swap ..)

private def exactLine (a : Entry V T) :
    Proof (.atom a ::ₘ ({linear (need a)} + (deliveries [a]).map tender)) := by
  cases a with
  | receipt v => simpa [need, deliveries, Settled] using deliverOne (T := T) v
  | due v => simpa [need, deliveries, linear, issue, Debt, Proposition.dual] using Proof.ax (a := Debt (T := T) v)
  | truth t => simpa [need, deliveries, linear, issue, Truth, Proposition.dual] using Proof.ax (a := Truth (V := V) t)

private theorem deliveries_cons (a : Entry V T) (rest : List (Entry V T)) :
    deliveries (a :: rest) = deliveries [a] + deliveries rest := by cases a <;> simp [deliveries]

private def exactPlan (plan : List (Entry V T)) :
    Proof (bundle plan ::ₘ ((demand plan).map linear + (deliveries plan).map tender)) := by
  induction plan with
  | nil => exact Proof.one
  | cons a rest ih =>
    have h := Proof.tensor (exactLine a) ih
    apply h.rwConclusion
    simp only [bundle, demand, ← Multiset.cons_coe, Multiset.map_singleton, deliveries_cons a rest,
      Multiset.map_add, ← Multiset.singleton_add]
    ac_rfl

private theorem addOffers (offers : Multiset (Source V T)) {Γ : Sequent (Entry V T)}
    (p : Proof Γ) : Nonempty (Proof (offers.map reusable + Γ)) := by
  induction offers using Multiset.induction_on with
  | empty => simpa using Nonempty.intro p
  | cons s rest ih =>
    obtain ⟨q⟩ := ih
    exact ⟨by simpa [reusable] using Proof.weaken (a := linear s) q⟩

private theorem realizeDraws (draws offers : Multiset (Source V T)) (licensed : draws ⊆ offers)
    (Γ : Sequent (Entry V T)) (p : Proof (draws.map linear + Γ)) :
    Nonempty (Proof (offers.map reusable + Γ)) := by
  induction draws using Multiset.induction_on generalizing Γ with
  | empty => exact addOffers offers (by simpa using p)
  | cons s rest ih =>
    have hs : s ∈ offers := licensed (by simp)
    have tail : rest ⊆ offers := fun x hx => licensed (by simp [hx])
    obtain ⟨q⟩ := ih tail (linear s ::ₘ Γ) (by simpa using p)
    obtain ⟨other, rfl⟩ := Multiset.exists_cons_of_mem hs
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] at q ⊢
    exact ⟨Proof.contract (Proof.quest q)⟩

/-- A witness specifies exactly which linear uses were drawn from reusable names.
Only membership matters for an offer. Each ordinary input still has one use. -/
theorem ledger_of_draws {stock offers : Multiset (Source V T)} {plan}
    (draws : Multiset (Source V T)) (licensed : draws ⊆ offers)
    (balanced : stock + draws = demand plan) :
    Ledger stock offers (deliveries plan) plan := by
  have p := exactPlan plan
  rw [← balanced, Multiset.map_add] at p
  let Γ : Sequent (Entry V T) := bundle plan ::ₘ (stock.map linear + (deliveries plan).map tender)
  obtain ⟨q⟩ := realizeDraws draws offers licensed Γ (by
    apply p.rwConclusion
    dsimp [Γ]
    rw [Multiset.add_cons]
    rw [add_comm (stock.map linear) (draws.map linear), add_assoc])
  refine ⟨q.rwConclusion ?_⟩
  dsimp [Γ]
  rw [Multiset.add_cons]
  congr 1
  ac_rfl

/-- Exact account test for derivability, with no restriction on intermediate CLL formulas. -/
theorem ledger_iff [DecidableEq V] [DecidableEq T]
    (stock offers : Multiset (Source V T)) (pays : Multiset V) (plan : List (Entry V T)) :
    Ledger stock offers pays plan ↔ pays = deliveries plan ∧ stock ≤ demand plan ∧
      ∀ s ∉ offers, (demand plan).count s = stock.count s := by
  constructor
  · exact fun p => bounds_of_valid (ledger_sound p)
  · rintro ⟨rfl, le, closed⟩
    obtain ⟨draws, eq⟩ := exists_add_of_le le
    apply ledger_of_draws draws _ eq.symm
    intro s hs
    by_contra absent
    have h := closed s absent
    rw [eq, Multiset.count_add] at h
    have := Multiset.count_pos.mpr hs
    omega

/-- The ordered integer model is complete on this interface, even with arbitrarily
many public offers, repeated debts and directed payments. -/
theorem ledger_iff_integerValid (stock offers : Multiset (Source V T)) (pays : Multiset V)
    (plan : List (Entry V T)) : Ledger stock offers pays plan ↔ IntegerValid stock offers pays plan := by
  classical
  exact ⟨ledger_sound, fun h => (ledger_iff ..).2 (bounds_of_valid h)⟩

/-- One offer for each name in the deficit is necessary and sufficient. The deficit
itself gives an attaining multiset of uses, including the multiplicity of each draw. -/
theorem minimum_offer_support [DecidableEq V] [DecidableEq T]
    {stock : Multiset (Source V T)} {plan} (feasible : stock ≤ demand plan)
    (offers : Multiset (Source V T)) :
    Ledger stock offers (deliveries plan) plan ↔ (demand plan - stock) ⊆ offers := by
  constructor
  · intro p s hs
    by_contra absent
    have closed := ((ledger_iff ..).1 p).2.2 s absent
    have := Multiset.mem_sub.mp hs
    omega
  · intro licenses
    apply ledger_of_draws _ licenses
    rw [add_comm, Multiset.sub_add_cancel feasible]

/-- Minimum total number of offers, counting duplicate offers against the budget.
One offer per distinct deficit name attains the lower bound for every feasible stock. -/
theorem least_offer_count [DecidableEq V] [DecidableEq T] {stock : Multiset (Source V T)} {plan}
    (feasible : stock ≤ demand plan) :
    IsLeast {n : ℕ | ∃ offers, Ledger stock offers (deliveries plan) plan ∧ offers.card = n}
      (demand plan - stock).toFinset.card := by
  let missing := (demand plan - stock).toFinset
  constructor
  · refine ⟨missing.val, (minimum_offer_support feasible _).2 ?_, rfl⟩
    intro s hs
    exact Multiset.mem_toFinset.mpr hs
  · rintro n ⟨offers, proved, rfl⟩
    have cover := (minimum_offer_support feasible offers).1 proved
    apply le_trans _ (Multiset.toFinset_card_le offers)
    apply Finset.card_le_card
    intro s hs
    exact Multiset.mem_toFinset.mpr (cover (Multiset.mem_toFinset.mp hs))

/-- With only public statements licensed, every bearer must still be answered individually. -/
theorem public_truth_conservativity (stock : Multiset V) (publications : Multiset T)
    (pays : Multiset V) (plan : List (Entry V T)) (financial : ∀ t, Sum.inr t ∉ demand plan) :
    Ledger (stock.map Sum.inl) (publications.map Sum.inr) pays plan ↔
      pays = deliveries plan ∧ stock.map Sum.inl = demand plan := by
  classical
  rw [ledger_iff]
  constructor
  · rintro ⟨hp, _, closed⟩
    refine ⟨hp, Multiset.ext.mpr (fun s => ?_)⟩
    cases s with
    | inl v => exact (closed (.inl v) (by simp)).symm
    | inr t => simp [Multiset.count_eq_zero_of_notMem (financial t)]
  · rintro ⟨hp, eq⟩
    exact ⟨hp, eq.le, fun _ _ => eq ▸ rfl⟩

/-- A general offer of one statement supports arbitrarily many broadcasts while
the original permission remains in the output tensor. -/
def broadcasts (t : T) : ℕ → Formula V T
  | 0 => Permission t
  | n + 1 => .tensor (Truth t) (broadcasts t n)

def broadcast_retaining_permission (t : T) (n : ℕ) :
    Proof (broadcasts (V := V) t n ::ₘ {(Permission t).dual}) := by
  induction n with
  | zero => exact Proof.ax
  | succ n ih =>
    have single : Proof (Truth (V := V) t ::ₘ {(Permission t).dual}) := by
      rw [show Truth (V := V) t ::ₘ {(Permission t).dual} =
        (Permission t).dual ::ₘ {Truth t} from Multiset.pair_comm ..]
      exact Proof.quest (Proof.ax' (a := Truth t))
    have many := Proof.tensor single ih
    change Proof {.tensor (Truth t) (broadcasts (V := V) t n), (Permission t).dual}
    rw [Multiset.pair_comm]
    apply Proof.contract
    apply many.rwConclusion
    rw [Multiset.singleton_add]
    exact rotateThree _ _ _

/-! ## Exponential collapse and its exact boundary -/

/-- A completely empty output and payment-free retirement is possible exactly
when the linear stock is empty, regardless of how many distinct names are reusable. -/
theorem zero_delivery_iff (stock offers : Multiset (Source V T)) (pays : Multiset V) :
    Ledger stock offers pays [] ↔ stock = 0 ∧ pays = 0 := by
  classical
  constructor
  · intro p
    obtain ⟨hp, hs, _⟩ := (ledger_iff ..).1 p
    exact ⟨le_zero_iff.mp (by simpa [demand] using hs), hp⟩
  · rintro ⟨rfl, rfl⟩
    apply (ledger_iff ..).2
    simp [deliveries, demand]

/-- Any portfolio, including one with pairwise distinct bearers, can disappear
without a delivery once its debts are issued with the exponential. -/
theorem promoted_portfolio_erases (bearers : Multiset V) :
    Ledger (T := T) 0 (bearers.map Sum.inl) 0 [] ∧
      (Ledger (T := T) (bearers.map Sum.inl) 0 0 [] ↔ bearers = 0) := by
  simp [zero_delivery_iff]

/-- A derivable implication in the official one-sided calculus. -/
def Entails {K : Type*} (a b : Proposition K) := Nonempty (Proof {a.linImpl b})

private theorem implication_test {K : Type*} {a b : Proposition K} (h : Entails a b) (w : K → ℤ) :
    (Phase.par (Phase.value w a).neg (Phase.value w b)).contains 0 := by
  simpa [Phase.context, Multiset.fold_singleton, Proposition.linImpl, Phase.value] using
    Phase.sound w h.some

/-- Reclassifying a debt permits erasure. CLL refutes erasure, duplication and
unrestricted promotion for the original debt. The separating prices are just ±1. -/
theorem exponential_collapse (v : V) :
    Entails (Debt (T := T) v).bang .one ∧
    ¬ Entails (Debt (T := T) v) .one ∧
    ¬ Entails (Debt (T := T) v) (.tensor (Debt v) (Debt v)) ∧
    ¬ Entails (Debt (T := T) v) (Debt v).bang := by
  refine ⟨⟨Proof.parr (Γ := 0) (Proof.weaken Proof.one)⟩, ?_, ?_, ?_⟩
  · intro h
    have bad := implication_test h (fun _ => -1)
    norm_num [Debt, Phase.value, Phase.neg, Phase.par, Phase.contains] at bad
  · intro h
    have bad := implication_test h (fun _ => 1)
    norm_num [Debt, Phase.value, Phase.neg, Phase.tensor, Phase.par, Phase.contains] at bad
  · intro h
    have bad := implication_test h (fun _ => 1)
    norm_num [Debt, Phase.value, Phase.bang, Phase.quest, Phase.neg, Phase.par, Phase.contains] at bad

/-- The payment arrow consumes precisely its own debt and issues precisely its own certificate. -/
theorem directed_payment_iff (debtor payer recipient : V) :
    Entails (.tensor (Debt (T := T) debtor) (Payment payer)) (Settled recipient) ↔
      debtor = payer ∧ payer = recipient := by
  classical
  constructor
  · intro h
    have balance (w : Entry V T → ℤ) :
        w (.due payer) - w (.due debtor) + w (.receipt recipient) - w (.receipt payer) ≤ 0 := by
      have test := implication_test h w
      simp [Debt, Settled, Payment, Proposition.linImpl, Proposition.dual, Phase.value,
        Phase.neg, Phase.tensor, Phase.par, Phase.contains] at test
      omega
    constructor
    · by_contra ne
      have test := balance (fun s => if s = .due payer then 1 else 0)
      simp [ne] at test
    · by_contra ne
      have test := balance (fun s => if s = .receipt recipient then 1 else 0)
      simp [ne] at test
  · rintro ⟨rfl, rfl⟩
    refine ⟨Proof.parr (Γ := 0) (Proof.parr (Γ := {Settled debtor}) ?_)⟩
    apply (deliverOne (T := T) debtor).rwConclusion
    exact rotateThree _ _ _

/-- Even if all account names have offers, one directed payment cannot produce
two certificates. This includes two copies for the very same bearer. -/
theorem one_payment_cannot_clear_two (stock offers : Multiset (Source V T)) (payer u v : V) :
    ¬ Ledger stock offers {payer} [.receipt u, .receipt v] := by
  classical
  intro h
  have cards := congrArg Multiset.card ((ledger_iff ..).1 h).1
  simp [deliveries] at cards

/-- At a licensed bearer, m ordinary debts coexist with one promoted debt.
Exactly the output multiplicities at least m can be left outstanding at zero delivery. -/
theorem mixed_debt_spectrum (v : V) (m n : ℕ) :
    Ledger (T := T) (Multiset.replicate m (.inl v)) {.inl v} 0
      (List.replicate n (.due v)) ↔ m ≤ n := by
  classical
  have hd : demand (List.replicate n (Entry.due (T := T) v)) = Multiset.replicate n (.inl v) := by
    simp [demand, need, Multiset.coe_replicate]
  have hp : deliveries (List.replicate n (Entry.due (T := T) v)) = 0 := by
    clear hd
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, deliveries] using ih
  rw [ledger_iff, hd, hp, Multiset.replicate_le_replicate]
  constructor
  · exact fun h => h.2.1
  · intro le
    refine ⟨rfl, le, ?_⟩
    intro s absent
    have ne : Sum.inl v ≠ s := fun eq => absent (by simp [eq])
    simp [Multiset.count_replicate, ne]

end DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
