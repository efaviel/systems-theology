import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite public-coin proofs and exact transcript simulation

A prover fixes a commitment before receiving a uniform challenge. All verifier
decisions are public. Private prover coins select a strategy independently of the
challenge. Repetition samples an actual finite tape and accepts its conjunction.

The identification protocol proves membership in the image of an additive
homomorphism. Translation of a uniform nonce gives an exact simulator. Two
different challenges at the same commitment instead give a witness extractor.
-/

namespace DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs

open scoped BigOperators Topology
open Filter

variable {X W M C R S : Type*}

/-- Public messages in their order of transmission. -/
structure Transcript (M C R : Type*) where
  commitment : M
  challenge : C
  response : R
  deriving DecidableEq

/-- Fixing the private coins fixes the first message and a response to each challenge. -/
structure Prover (M C R : Type*) where
  commit : M
  respond : C → R

def Prover.view (p : Prover M C R) (c : C) : Transcript M C R :=
  ⟨p.commit, c, p.respond c⟩

/-- The relation gives the meaning of a statement. Only the honest prover needs a witness. -/
structure Protocol (X W M C R S : Type*) where
  relation : X → W → Prop
  honest : X → W → S → Prover M C R
  verify : X → Transcript M C R → Bool

noncomputable def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem indicator_nonneg (b : Bool) : 0 ≤ indicator b := by
  cases b <;> norm_num [indicator]

variable (P : Protocol X W M C R S)

/-- Acceptance for a fixed commitment and response function, averaged over the challenge. -/
noncomputable def acceptance [Fintype C] [Nonempty C] (x : X) (p : Prover M C R) : ℝ :=
  𝔼 c, indicator (P.verify x (p.view c))

/-- Independent uniform private coins and public challenges define the experiment. -/
noncomputable def randomizedAcceptance {U : Type*} [Fintype U] [Nonempty U] [Fintype C] [Nonempty C]
    (x : X) (p : U → Prover M C R) : ℝ :=
  𝔼 u : U × C, indicator (P.verify x ((p u.1).view u.2))

def PerfectCompleteness [Fintype C] [Nonempty C] [Fintype S] [Nonempty S] : Prop :=
  ∀ x w, P.relation x w → randomizedAcceptance P x (P.honest x w) = 1

/-- Soundness quantifies over every response function on each false public statement. -/
def Soundness [Fintype C] [Nonempty C] (ε : ℝ) : Prop :=
  ∀ x, (¬ ∃ w, P.relation x w) → ∀ p, acceptance P x p ≤ ε

theorem Soundness.randomized [Fintype C] [Nonempty C] {ε : ℝ} (h : Soundness P ε)
    {U : Type*} [Fintype U] [Nonempty U] {x : X} (hx : ¬ ∃ w, P.relation x w)
    (p : U → Prover M C R) : randomizedAcceptance P x p ≤ ε := by
  unfold randomizedAcceptance
  rw [← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_le Finset.univ_nonempty fun u _ => h x hx (p u)

/-- The simulator receives public data and fresh coins. Equality for all real
observations includes indicators of arbitrary events in the public transcript. -/
def PerfectZeroKnowledge [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    (sim : X → C → S → Transcript M C R) : Prop :=
  ∀ x w, P.relation x w → ∀ test : Transcript M C R → ℝ,
    (𝔼 c, 𝔼 s, test ((P.honest x w s).view c)) = 𝔼 c, 𝔼 s, test (sim x c s)

theorem PerfectZeroKnowledge.witness_independent [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {sim} (h : PerfectZeroKnowledge P sim) {x : X} {w₀ w₁ : W}
    (h₀ : P.relation x w₀) (h₁ : P.relation x w₁) (test : Transcript M C R → ℝ) :
    (𝔼 c, 𝔼 s, test ((P.honest x w₀ s).view c)) =
      𝔼 c, 𝔼 s, test ((P.honest x w₁ s).view c) :=
  (h x w₀ h₀ test).trans (h x w₁ h₁ test).symm

section Repetition

variable {U : Type*} [Fintype U]

/-- A tape has one independent uniform coordinate per round. The empty tape passes. -/
noncomputable def repeatedProbability [Nonempty U] (accept : U → Bool) (k : ℕ) : ℝ :=
  𝔼 tape : Fin k → U, if ∀ i, accept (tape i) = true then (1 : ℝ) else 0

private theorem conjunction_indicator {k : ℕ} (b : Fin k → Bool) :
    (if ∀ i, b i = true then (1 : ℝ) else 0) = ∏ i, indicator (b i) := by
  by_cases h : ∀ i, b i = true
  · simp [h, indicator]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h, eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator, hi])

variable [Nonempty U]

/-- Counting the accepting tapes factors their probability into one factor per round. -/
theorem repeatedProbability_eq_pow (accept : U → Bool) (k : ℕ) :
    repeatedProbability accept k = (𝔼 u, indicator (accept u)) ^ k := by
  unfold repeatedProbability
  simp_rw [conjunction_indicator]
  simpa only [Fintype.piFinset_univ] using
    (Finset.expect_pow Finset.univ (fun u => indicator (accept u)) k).symm

/-- Independent all-pass repetition preserves perfect completeness, including at depth zero. -/
theorem amplified_completeness [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    (h : PerfectCompleteness P)
    {x : X} {w : W} (hw : P.relation x w) (k : ℕ) :
    repeatedProbability (fun u : S × C => P.verify x ((P.honest x w u.1).view u.2)) k = 1 := by
  rw [repeatedProbability_eq_pow]
  change randomizedAcceptance P x (P.honest x w) ^ k = 1
  rw [h x w hw, one_pow]

theorem amplified_soundness [Fintype C] [Nonempty C] {ε : ℝ} (h : Soundness P ε)
    {x : X} (hx : ¬ ∃ w, P.relation x w) (p : U → Prover M C R) (k : ℕ) :
    repeatedProbability (fun u : U × C => P.verify x ((p u.1).view u.2)) k ≤ ε ^ k := by
  rw [repeatedProbability_eq_pow]
  exact pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => indicator_nonneg _)
    (h.randomized P hx p) k

/-- An error strictly below one drives actual acceptance to zero. -/
theorem amplified_tendsto_zero [Fintype C] [Nonempty C] {ε : ℝ}
    (hε : ε < 1) (h : Soundness P ε) {x : X} (hx : ¬ ∃ w, P.relation x w)
    (p : U → Prover M C R) :
    Tendsto (fun k => repeatedProbability (fun u : U × C => P.verify x ((p u.1).view u.2)) k)
      atTop (𝓝 0) := by
  simp_rw [repeatedProbability_eq_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (Finset.expect_nonneg fun _ _ => indicator_nonneg _) ((h.randomized P hx p).trans_lt hε)

end Repetition

section Sequential

/-- Each node fixes a strategy before the next challenge. Later commitments can
depend on the entire public history along the branch leading to that node. -/
inductive StrategyTree (M C R : Type*) : ℕ → Type _
  | done : StrategyTree M C R 0
  | step {k} (prover : Prover M C R) (next : C → StrategyTree M C R k) :
      StrategyTree M C R (k + 1)

/-- Conditional probability of passing every remaining check with fresh challenges. -/
noncomputable def treeAcceptance [Fintype C] [Nonempty C] (x : X) :
    {k : ℕ} → StrategyTree M C R k → ℝ
  | _, .done => 1
  | _, .step p next =>
      𝔼 c, indicator (P.verify x (p.view c)) * treeAcceptance x (next c)

/-- Even an adaptive prover has at most the product bound. Conditioning on its
private tape yields a deterministic tree to which this inequality applies. -/
theorem adaptive_soundness [Fintype C] [Nonempty C] {ε : ℝ} (hε : 0 ≤ ε) (h : Soundness P ε)
    {x : X} (hx : ¬ ∃ w, P.relation x w) {k : ℕ} (tree : StrategyTree M C R k) :
    treeAcceptance P x tree ≤ ε ^ k := by
  induction tree with
  | done => simp [treeAcceptance]
  | @step n p next ih =>
    calc
      treeAcceptance P x (.step p next) ≤
          𝔼 c, indicator (P.verify x (p.view c)) * ε ^ n :=
        Finset.expect_le_expect fun c _ => mul_le_mul_of_nonneg_left (ih c) (indicator_nonneg _)
      _ = acceptance P x p * ε ^ n := (Finset.expect_mul _ _ _).symm
      _ ≤ ε * ε ^ n := mul_le_mul_of_nonneg_right (h x hx p) (pow_nonneg hε n)
      _ = ε ^ (n + 1) := (pow_succ' ε n).symm

private theorem treeAcceptance_nonneg [Fintype C] [Nonempty C] (x : X) {k : ℕ}
    (tree : StrategyTree M C R k) : 0 ≤ treeAcceptance P x tree := by
  induction tree with
  | done => exact zero_le_one
  | step p next ih =>
    exact Finset.expect_nonneg fun c _ => mul_nonneg (indicator_nonneg _) (ih c)

/-- The prover may choose a different adaptive strategy for each repetition depth. -/
theorem adaptive_tendsto_zero [Fintype C] [Nonempty C] {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε < 1)
    (h : Soundness P ε) {x : X} (hx : ¬ ∃ w, P.relation x w)
    (trees : (k : ℕ) → StrategyTree M C R k) :
    Tendsto (fun k => treeAcceptance P x (trees k)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁)
    (fun k => treeAcceptance_nonneg P x (trees k))
    (fun k => adaptive_soundness P h₀ h hx (trees k))

end Sequential

namespace Identification

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable (f : G →+ H)

/-- The honest prover commits to the image of its nonce before seeing the bit. -/
def honest (w r : G) : Prover H Bool G :=
  ⟨f r, fun c => if c then r + w else r⟩

/-- The public equation compares the image of the response to the shifted commitment. -/
def verify [DecidableEq H] (x : H) (t : Transcript H Bool G) : Bool :=
  decide (f t.response = t.commitment + (if t.challenge then x else 0))

def protocol [DecidableEq H] : Protocol H G H Bool G G where
  relation x w := f w = x
  honest _ := honest f
  verify := verify f

theorem honest_accepts [DecidableEq H] {x : H} {w : G} (hw : f w = x) (r : G) (c : Bool) :
    verify f x ((honest f w r).view c) = true := by
  cases c <;> simp [verify, Prover.view, honest, hw]

theorem perfect_completeness [Fintype G] [DecidableEq H] : PerfectCompleteness (protocol f) := by
  intro x w hw
  change (𝔼 u : G × Bool, indicator (verify f x ((honest f w u.1).view u.2))) = 1
  simp only [honest_accepts f hw]
  exact Fintype.expect_const 1

/-- For either challenge a uniform response determines the simulated commitment. -/
def simulate (x : H) (c : Bool) (z : G) : Transcript H Bool G :=
  ⟨f z - (if c then x else 0), c, z⟩

theorem simulated_accepts [DecidableEq H] (x : H) (c : Bool) (z : G) :
    verify f x (simulate f x c z) = true := by
  apply decide_eq_true
  change f z = (f z - (if c then x else 0)) + (if c then x else 0)
  abel

/-- The nonce-to-response translation is a bijection even for a noninjective public map. -/
def responseEquiv (w : G) (c : Bool) : G ≃ G :=
  if c then Equiv.addRight w else Equiv.refl G

theorem view_eq_simulate {x : H} {w : G} (hw : f w = x) (r : G) (c : Bool) :
    (honest f w r).view c = simulate f x c (responseEquiv w c r) := by
  cases c <;> simp [honest, Prover.view, simulate, responseEquiv, hw]

/-- Equality holds for each challenge separately and for every observation of the full view. -/
theorem fixed_challenge_simulation [Fintype G] {x : H} {w : G} (hw : f w = x)
    (c : Bool) (test : Transcript H Bool G → ℝ) :
    (𝔼 r, test ((honest f w r).view c)) = 𝔼 z, test (simulate f x c z) :=
  Fintype.expect_equiv (responseEquiv w c) _ _ fun r => congrArg test (view_eq_simulate f hw r c)

/-- Fresh nonces give exact joint simulation for any challenge vector. The observation
can use all of the transcripts together, including correlations across rounds. -/
theorem repeated_view_simulation [Fintype G] {x : H} {w : G} (hw : f w = x)
    {k : ℕ} (challenges : Fin k → Bool) (test : (Fin k → Transcript H Bool G) → ℝ) :
    (𝔼 r : Fin k → G, test (fun i => (honest f w (r i)).view (challenges i))) =
      𝔼 z : Fin k → G, test (fun i => simulate f x (challenges i) (z i)) := by
  apply Fintype.expect_equiv (Equiv.piCongrRight fun i => responseEquiv w (challenges i))
  intro r
  exact congrArg test (funext fun i => view_eq_simulate f hw (r i) (challenges i))

theorem perfect_zero_knowledge [Fintype G] [DecidableEq H] :
    PerfectZeroKnowledge (protocol f) (simulate f) := by
  intro x w hw test
  exact Finset.expect_congr rfl fun c _ => fixed_challenge_simulation f hw c test

section VerifierChoice

/-- After fixing its private coins, a verifier may compute its challenge from the
commitment. The simulator can enumerate the consistent pairs using only public data. -/
abbrev ConsistentSeed (x : H) (choose : H → Bool) :=
  {q : Bool × G // choose (simulate f x q.1 q.2).commitment = q.1}

/-- Uniform sampling from the consistent pairs simulates a commitment-dependent verifier. -/
def simulateChoice (x : H) (choose : H → Bool) (s : ConsistentSeed f x choose) :
    Transcript H Bool G := simulate f x s.val.1 s.val.2

/-- The witness supplies a proof of bijectivity. The simulator itself only tests consistency. -/
def consistentSeedEquiv {x : H} {w : G} (hw : f w = x) (choose : H → Bool) :
    G ≃ ConsistentSeed f x choose where
  toFun r := ⟨(choose (f r), responseEquiv w (choose (f r)) r), by
    change choose (simulate f x (choose (f r)) (responseEquiv w (choose (f r)) r)).commitment = _
    rw [← view_eq_simulate f hw]
    rfl⟩
  invFun s := (responseEquiv w s.val.1).symm s.val.2
  left_inv r := (responseEquiv w (choose (f r))).symm_apply_apply r
  right_inv := by
    rintro ⟨⟨c, z⟩, h⟩
    let r := (responseEquiv w c).symm z
    have hz : responseEquiv w c r = z := (responseEquiv w c).apply_symm_apply z
    have hv := view_eq_simulate f hw r c
    rw [hz] at hv
    have hc : choose (f r) = c := (congrArg (fun t => choose t.commitment) hv).trans h
    apply Subtype.ext
    change (choose (f r), responseEquiv w (choose (f r)) r) = (c, z)
    rw [hc, hz]

/-- Exactly half the bit-response pairs pass the simulator's public consistency test. -/
theorem consistent_seed_count [Fintype G] {x : H} {w : G} (hw : f w = x)
    (choose : H → Bool) :
    2 * Fintype.card (ConsistentSeed f x choose) = Fintype.card (Bool × G) := by
  rw [← Fintype.card_congr (consistentSeedEquiv f hw choose), Fintype.card_prod, Fintype.card_bool]

/-- This law compares full transcripts for every verifier challenge rule, pointwise
in the verifier's private tape. It covers a challenge chosen after the commitment. -/
theorem verifier_choice_simulation [Fintype G] {x : H} {w : G} (hw : f w = x)
    (choose : H → Bool) (test : Transcript H Bool G → ℝ) :
    (𝔼 r, test ((honest f w r).view (choose (f r)))) =
      𝔼 s, test (simulateChoice f x choose s) := by
  apply Fintype.expect_equiv (consistentSeedEquiv f hw choose)
  intro r
  exact congrArg test (view_eq_simulate f hw r (choose (f r)))

end VerifierChoice

/-- Accepting responses to both bits at one commitment give an explicit preimage of x. -/
theorem extract [DecidableEq H] {x a : H} {z₀ z₁ : G}
    (h₀ : verify f x ⟨a, false, z₀⟩ = true) (h₁ : verify f x ⟨a, true, z₁⟩ = true) :
    f (z₁ - z₀) = x := by
  simp [verify] at h₀ h₁
  rw [map_sub, h₀, h₁, add_sub_cancel_left]

private theorem expect_bit (g : Bool → ℝ) : (𝔼 c, g c) = (g true + g false) / 2 := by
  have h := Fintype.card_mul_expect g
  rw [Fintype.card_bool, Fintype.sum_bool] at h
  push_cast at h
  linarith

/-- A false statement allows at most one accepting bit at every fixed commitment. -/
theorem half_soundness [DecidableEq H] : Soundness (protocol f) (1 / 2) := by
  intro x hx p
  have incompatible : ¬ (verify f x (p.view false) = true ∧ verify f x (p.view true) = true) :=
    fun ⟨h₀, h₁⟩ => hx ⟨p.respond true - p.respond false, extract f h₀ h₁⟩
  change (𝔼 c, indicator (verify f x (p.view c))) ≤ 1 / 2
  rw [expect_bit]
  cases h₀ : verify f x (p.view false) <;> cases h₁ : verify f x (p.view true) <;>
    simp_all [indicator]

/-- Always answer zero after committing to zero. On a nonzero statement exactly the
false challenge accepts, so the worst-case bound on a false instance is attained. -/
def zeroProver : Prover H Bool G := ⟨0, fun _ => 0⟩

theorem zeroProver_check [DecidableEq H] {x : H} (hx : x ≠ 0) (c : Bool) :
    verify f x (zeroProver.view c) = !c := by
  cases c <;> simp [verify, Prover.view, zeroProver, Ne.symm hx]

theorem zeroProver_rate [DecidableEq H] {x : H} (hx : x ≠ 0) :
    acceptance (protocol f) x zeroProver = 1 / 2 := by
  change (𝔼 c, indicator (verify f x (zeroProver.view c))) = _
  rw [expect_bit]
  norm_num [zeroProver_check f hx, indicator]

/-- Reusing an honest nonce for both challenges reveals the actual witness. -/
theorem nonce_reuse_recovers_witness (w r : G) :
    (honest f w r).respond true - (honest f w r).respond false = w := by
  simp [honest]

end Identification

namespace TwoBitExample

open Identification

/-- The public map reveals the first bit. The second bit lies in its kernel. -/
abbrev Bits := ZMod 2 × ZMod 2

def publicMap : Bits →+ Bits where
  toFun u := (u.1, 0)
  map_zero' := rfl
  map_add' u v := by simp

/-- Two distinct secrets certify the same public statement. -/
theorem two_witnesses :
    ((1, 0) : Bits) ≠ (1, 1) ∧
    publicMap (1, 0) = (1, 0) ∧ publicMap (1, 1) = (1, 0) := by decide

/-- No transcript observation, including any decoding of the last message,
distinguishes the two values of the private bit. -/
theorem private_bit_hidden (test : Transcript Bits Bool Bits → ℝ) :
    (𝔼 c, 𝔼 r, test ((honest publicMap (1, 0) r).view c)) =
      𝔼 c, 𝔼 r, test ((honest publicMap (1, 1) r).view c) :=
  (perfect_zero_knowledge publicMap).witness_independent _ (x := (1, 0))
    two_witnesses.2.1 two_witnesses.2.2 test

/-- No input maps to a pair with a nonzero second coordinate. -/
theorem false_statement : ¬ ∃ w, publicMap w = (0, 1) := by
  rintro ⟨w, hw⟩
  have impossible : (0 : ZMod 2) = 1 := congrArg Prod.snd hw
  exact zero_ne_one impossible

private theorem target_ne_zero : ((0, 1) : Bits) ≠ 0 := by decide

/-- A false instance has an explicit strategy attaining the independent bound at every depth. -/
theorem sharp_repeated_rate (k : ℕ) :
    repeatedProbability (fun c => verify publicMap (0, 1) (zeroProver.view c)) k =
      (1 / 2 : ℝ) ^ k := by
  rw [repeatedProbability_eq_pow]
  exact congrArg (fun p : ℝ => p ^ k) (zeroProver_rate publicMap target_ne_zero)

theorem sharp_rate_tendsto_zero :
    Tendsto (fun k => repeatedProbability
      (fun c => verify publicMap (0, 1) (zeroProver.view c)) k) atTop (𝓝 0) := by
  simp_rw [sharp_repeated_rate]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Reusing a public bit for two checks leaves acceptance at one half.
Two fresh public bits give one quarter on the same false statement and strategy. -/
theorem reused_challenge_counterexample :
    (𝔼 c, indicator (verify publicMap (0, 1) (zeroProver.view c) &&
      verify publicMap (0, 1) (zeroProver.view c))) = 1 / 2 ∧
    repeatedProbability (fun c => verify publicMap (0, 1) (zeroProver.view c)) 2 = 1 / 4 := by
  constructor
  · simp only [Bool.and_self]
    exact zeroProver_rate publicMap target_ne_zero
  · rw [sharp_repeated_rate]
    norm_num

end TwoBitExample

end DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs
