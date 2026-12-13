import Foundation.ProvabilityLogic.Logic

/-!
# Provability and cooperation

A move is a formula saying that one player cooperates in a particular match.
Agent equations are theorems of GL, so they also constrain play below every box.
The implication used to initiate mutual cooperation is weaker than a full FairBot
equation. The converse implication matters when ruling out exploitation.

We solve the interaction with an opponent who rewards *provable defection*.
Its unique solution has two different thresholds in the consistency hierarchy.
Finite ranks distinguish these thresholds, while a sound reading of provability
rules out unilateral exploitation. The guard used by PrudentBot tests a third
match, the opponent's response to unconditional defection.
-/

namespace DDF.FrontierDiscovery.SelfReferentialAgentsLobianCooperation

open FFL FFL.Entailment FFL.ProvabilityLogic FFL.ProvabilityLogic.Formula
open FFL.ProvabilityLogic.Logic.normalOf

variable {α : Type*} {A B C F T P D : Formula α}

/-- Definitionally the presentation of `Logic.GL` in
`Foundation.ProvabilityLogic.GL.Basic`, using the compiled normal calculus. -/
abbrev GL {α : Type*} : Logic α :=
  Logic.normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A})

theorem four : GL ⊢ □A 🡒 □□A := axm (.inl ⟨A, rfl⟩)

theorem loeb : GL ⊢ □(□A 🡒 A) 🡒 □A := axm (.inr ⟨A, rfl⟩)

theorem loeb_rule (step : GL ⊢ □A 🡒 A) : GL ⊢ A :=
  step ⨀ (loeb ⨀ nec step)

/-- Bootstrapping the conjunction requires only the two forward policies. -/
theorem fairbot_vs_fairbot_cooperate
    (left : GL ⊢ □B 🡒 A) (right : GL ⊢ □A 🡒 B) : GL ⊢ A ⋏ B := by
  have getA : GL ⊢ □(A ⋏ B) 🡒 A := C_trans (box_mono and₂) left
  have getB : GL ⊢ □(A ⋏ B) 🡒 B := C_trans (box_mono and₁) right
  apply loeb_rule
  cl_prover [getA, getB]

/-- The two directional rules also characterize provable joint cooperation. -/
theorem cooperation_iff_responses :
    (GL ⊢ A ⋏ B) ↔ (GL ⊢ □B 🡒 A) ∧ (GL ⊢ □A 🡒 B) :=
  ⟨fun h => ⟨C_of_conseq (K_left h), C_of_conseq (K_right h)⟩,
    fun ⟨l, r⟩ => fairbot_vs_fairbot_cooperate l r⟩

abbrev Fair (F B : Formula α) := GL ⊢ F 🡘 □B
abbrev Troll (T F : Formula α) := GL ⊢ T 🡘 □(∼F)
abbrev Defects (D : Formula α) := GL ⊢ ∼D

private theorem box_congr (h : GL ⊢ A 🡘 B) : GL ⊢ □A 🡘 □B :=
  E_intro (box_mono (C_of_E_mp h)) (box_mono (C_of_E_mpr h))

private theorem iter_mono (n : ℕ) (h : GL ⊢ A 🡒 B) : GL ⊢ □^[n]A 🡒 □^[n]B := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [boxItr_succ] using box_mono ih

private theorem iter_congr (n : ℕ) (h : GL ⊢ A 🡘 B) : GL ⊢ □^[n]A 🡘 □^[n]B :=
  E_intro (iter_mono n (C_of_E_mp h)) (iter_mono n (C_of_E_mpr h))

/-- The rank cut `cut n` is the formula obtained by boxing falsity `n` times. -/
abbrev cut (n : ℕ) : Formula α := □^[n](⊥ : Formula α)

private theorem iter_cut (n m : ℕ) :
    □^[n](cut m : Formula α) = cut (n + m) := by
  exact (Function.iterate_add_apply (□·) n m (⊥ : Formula α)).symm

private theorem iter_inner (n : ℕ) (A : Formula α) : □^[n](□A) = □^[n+1]A :=
  (Function.iterate_succ_apply (□·) n A).symm

/-- FairBot against a refutable opponent recognizes exactly boxed falsity. -/
theorem fairbot_vs_defectbot (fair : Fair F D) (defect : Defects D) :
    GL ⊢ F 🡘 cut 1 := by
  have eqBot : GL ⊢ D 🡘 ⊥ := E_intro defect efq
  exact E_trans fair (box_congr eqBot)

/-- A box that rejects every terminal world collapses to boxed falsity.
The forward direction is Löb at falsity applied after contravariance. -/
private theorem boxed_rejection (terminal : GL ⊢ □(⊥ : Formula α) 🡒 F) :
    GL ⊢ □(∼F) 🡘 □(⊥ : Formula α) := by
  have contra : GL ⊢ ∼F 🡒 (□(⊥ : Formula α) 🡒 ⊥) := by cl_prover [terminal]
  exact E_intro (C_trans (box_mono contra) loeb) (box_mono efq)

private theorem terminal_iter (n : ℕ) (A : Formula α) :
    GL ⊢ □(⊥ : Formula α) 🡒 □^[n+1]A := by
  rw [boxItr_succ]
  exact box_mono efq

/-- Solve both guarded equations for any positive numbers of nested boxes.
The cuts are forced up to provable equivalence, uniformly in the formulas. -/
theorem delayed_match_normal_form (n m : ℕ)
    (fair : GL ⊢ F 🡘 □^[n+1]T) (troll : GL ⊢ T 🡘 □^[m+1](∼F)) :
    (GL ⊢ T 🡘 cut (m+1)) ∧ (GL ⊢ F 🡘 cut ((n+1) + (m+1))) := by
  have terminal := C_trans (terminal_iter n T) (C_of_E_mpr fair)
  have reject := iter_congr m (boxed_rejection terminal)
  rw [iter_inner, iter_inner] at reject
  have t := E_trans troll reject
  refine ⟨t, E_trans fair ?_⟩
  simpa only [iter_cut] using iter_congr (n+1) (show GL ⊢ T 🡘 cut (m+1) from t)

/-- The computed cuts themselves satisfy the equations inside GL. -/
theorem delayed_match_witness (n m : ℕ) :
    let t : Formula α := cut (m+1)
    let f : Formula α := cut ((n+1) + (m+1))
    (GL ⊢ f 🡘 □^[n+1]t) ∧ (GL ⊢ t 🡘 □^[m+1](∼f)) := by
  dsimp only
  rw [iter_cut]
  refine ⟨E_intro (by cl_prover) (by cl_prover), ?_⟩
  have term := terminal_iter (n + (m+1)) (⊥ : Formula α)
  rw [show n + (m+1) + 1 = (n+1) + (m+1) by omega] at term
  have reject := iter_congr m (E_symm (boxed_rejection term))
  simpa only [iter_inner, cut] using reject

theorem fairbot_vs_trollbot (fair : Fair F T) (troll : Troll T F) :
    (GL ⊢ T 🡘 cut 1) ∧ (GL ⊢ F 🡘 cut 2) :=
  delayed_match_normal_form 0 0 fair troll

/-! ## The counterfactual check

`D` records the opponent's cooperation with DefectBot. Level one is the
usual consistency extension. Level zero asks for a proof in the base theory.
-/

abbrev guardAt (k : ℕ) (D : Formula α) : Formula α := □(∼(cut k) 🡒 ∼D)

abbrev PrudentAt (k : ℕ) (P B D : Formula α) := GL ⊢ P 🡘 □B ⋏ guardAt k D

abbrev Prudent (P B D : Formula α) := PrudentAt 1 P B D

private theorem cut_le {j k : ℕ} (h : j ≤ k) : GL ⊢ (cut j : Formula α) 🡒 cut k := by
  induction h with
  | refl => cl_prover
  | @step k h ih =>
    have step := iter_mono k (show GL ⊢ (⊥ : Formula α) 🡒 □⊥ from efq)
    rw [iter_inner] at step
    exact C_trans ih step

private theorem guard_of_bound {j k : ℕ} (bound : j ≤ k) (eqn : GL ⊢ D 🡘 cut j) :
    GL ⊢ guardAt k D := by
  have h := C_trans (C_of_E_mp eqn) (cut_le bound)
  apply nec
  cl_prover [h]

/-- Passing the counterfactual test recovers the full FairBot response. -/
theorem prudent_as_fair {k : ℕ} (prudent : PrudentAt k P B D) (test : GL ⊢ guardAt k D) :
    Fair P B := by
  change GL ⊢ P 🡘 □B
  cl_prover [prudent, test]

/-- Solve the guarded match even when the counterfactual check is undecidable
in GL. Positive introspection transports the check through each response. -/
theorem guarded_fair_normal_form (k : ℕ) (prudent : PrudentAt k P F D) (fair : Fair F P) :
    (GL ⊢ P 🡘 guardAt k D) ∧ (GL ⊢ F 🡘 □(guardAt k D)) := by
  let G := guardAt k D
  have persists : GL ⊢ G 🡒 □G := four
  have distributeF : GL ⊢ □(G 🡒 F) 🡒 □G 🡒 □F := axiomK
  have distributeP : GL ⊢ □(G 🡒 P) 🡒 □G 🡒 □P := axiomK
  have accepts : GL ⊢ □F ⋏ G 🡒 P := C_of_E_mpr prudent
  have reciprocates := C_of_E_mpr fair
  have p : GL ⊢ □(G 🡒 F) 🡒 (G 🡒 P) := by cl_prover [distributeF, persists, accepts]
  have f : GL ⊢ □(G 🡒 P) 🡒 (G 🡒 F) := by cl_prover [distributeP, persists, reciprocates]
  have eqn : GL ⊢ P 🡘 G :=
    E_intro (C_trans (C_of_E_mp prudent) and₂) (K_left (fairbot_vs_fairbot_cooperate p f))
  exact ⟨eqn, E_trans fair (box_congr eqn)⟩

/-- These closed-form responses attain the equations for every counterfactual
formula and every level, including levels too weak to pass the check. -/
theorem guarded_fair_witness (k : ℕ) (D : Formula α) :
    let G := guardAt k D
    PrudentAt k G (□G) D ∧ Fair (□G) G := by
  let G := guardAt k D
  have persists : GL ⊢ G 🡒 □G := four
  have twice : GL ⊢ G 🡒 □□G := C_trans persists four
  change (GL ⊢ G 🡘 □□G ⋏ G) ∧ (GL ⊢ □G 🡘 □G)
  exact ⟨by cl_prover [twice], by cl_prover⟩

/-- DefectBot's move against either player is refutable. -/
theorem prudentbot_vs_defectbot (prudent : Prudent P B D) (defect : Defects B)
    (counterfactual : Defects D) : GL ⊢ P 🡘 cut 1 := by
  have test : GL ⊢ guardAt 1 D := nec (C_of_conseq counterfactual)
  exact fairbot_vs_defectbot (prudent_as_fair prudent test) defect

/-- The opponent's behavior against DefectBot supplies the missing direction
of the Löbian cycle. This applies both to FairBot and to PrudentBot itself. -/
theorem prudentbot_vs_fairbot (prudent : Prudent P F D) (fair : Fair F P)
    (againstDefect : GL ⊢ D 🡘 cut 1) : GL ⊢ P ⋏ F := by
  have asFair := prudent_as_fair prudent (guard_of_bound (by decide : 1 ≤ 1) againstDefect)
  exact fairbot_vs_fairbot_cooperate (C_of_E_mpr asFair) (C_of_E_mpr fair)

theorem prudentbot_self_cooperate (prudent : Prudent P P D) (againstDefect : GL ⊢ D 🡘 cut 1) :
    GL ⊢ P :=
  loeb_rule (C_of_E_mpr (prudent_as_fair prudent (guard_of_bound (by decide : 1 ≤ 1) againstDefect)))

/-- A provably cooperative counterfactual turns the guard into the next cut. -/
theorem guard_of_cooperator (k : ℕ) (cooperates : GL ⊢ D) : GL ⊢ guardAt k D 🡘 cut (k+1) := by
  have equiv : GL ⊢ (∼(cut k : Formula α) 🡒 ∼D) 🡘 cut k := by cl_prover [cooperates]
  simpa only [cut, boxItr_succ] using box_congr equiv

theorem prudentbot_vs_cooperatebot (prudent : Prudent P B D) (here : GL ⊢ B)
    (there : GL ⊢ D) : GL ⊢ P 🡘 cut 2 := by
  have test := guard_of_cooperator 1 there
  have accept := nec here
  cl_prover [prudent, test, accept]

theorem trollbot_vs_defectbot (troll : Troll T D) (defect : Defects D) : GL ⊢ T :=
  C_of_E_mpr troll ⨀ nec defect

/-- The two independent proof tests intersect their rank cuts. -/
theorem guarded_troll_normal_form (k : ℕ) (prudent : PrudentAt k P T D) (troll : Troll T P)
    (there : GL ⊢ D) : (GL ⊢ T 🡘 cut 1) ∧ (GL ⊢ P 🡘 cut 2 ⋏ cut (k+1)) := by
  have test := guard_of_cooperator k there
  have first : GL ⊢ (cut 1 : Formula α) 🡒 □T := box_mono efq
  have second : GL ⊢ (cut 1 : Formula α) 🡒 cut (k+1) := cut_le (by omega)
  have terminal : GL ⊢ □(⊥ : Formula α) 🡒 P := by
    change GL ⊢ (cut 1 : Formula α) 🡒 P
    cl_prover [first, second, test, prudent]
  have t := E_trans troll (boxed_rejection terminal)
  have b : GL ⊢ □T 🡘 cut 2 := box_congr t
  refine ⟨t, ?_⟩
  cl_prover [b, test, prudent]

/-- Every level of the guarded match has an explicit, letterless solution. -/
theorem guarded_troll_witness (k : ℕ) :
    let p : Formula α := cut 2 ⋏ cut (k+1)
    PrudentAt k p (cut 1) ⊤ ∧ Troll (cut 1) p := by
  dsimp only
  have test := guard_of_cooperator k (show GL ⊢ (⊤ : Formula α) from Entailment.verum)
  have first : GL ⊢ (cut 1 : Formula α) 🡒 cut 2 := four
  have second : GL ⊢ (cut 1 : Formula α) 🡒 cut (k+1) := cut_le (by omega)
  have terminal : GL ⊢ (cut 1 : Formula α) 🡒 cut 2 ⋏ cut (k+1) := by cl_prover [first, second]
  refine ⟨?_, E_symm (boxed_rejection terminal)⟩
  change GL ⊢ ((cut 2 : Formula α) ⋏ cut (k+1)) 🡘 cut 2 ⋏ guardAt k ⊤
  cl_prover [test]

/-- The usual consistency guard has the same solution as FairBot. -/
theorem prudentbot_vs_trollbot (prudent : Prudent P T D) (troll : Troll T P)
    (there : GL ⊢ D) : (GL ⊢ T 🡘 cut 1) ∧ (GL ⊢ P 🡘 cut 2) := by
  obtain ⟨t, p⟩ := guarded_troll_normal_form 1 prudent troll there
  exact ⟨t, E_trans p (by cl_prover)⟩

/-- The base-level guard loses provable cooperation with a FairBot whose move
against DefectBot is the first cut. Löb collapses the guard to that same cut. -/
theorem base_guard_against_fair (prudent : PrudentAt 0 P B D) (againstDefect : GL ⊢ D 🡘 cut 1) :
    GL ⊢ P 🡒 cut 1 := by
  have step : GL ⊢ (∼(cut 0 : Formula α) 🡒 ∼D) 🡒 (□(⊥ : Formula α) 🡒 ⊥) := by
    change GL ⊢ (∼(⊥ : Formula α) 🡒 ∼D) 🡒 (cut 1 🡒 ⊥)
    cl_prover [againstDefect]
  have bound : GL ⊢ guardAt 0 D 🡒 cut 1 := C_trans (box_mono step) loeb
  cl_prover [prudent, bound]

/-! ## Finite ranks and sharpness

At rank `r`, a proof sees all ranks strictly below `r`. Each such world
therefore has a finite generated frame. We prove soundness on these chains
by induction on Foundation derivations, including the Löb schema.
-/

def AtRank (v : α → ℕ → Prop) : Formula α → ℕ → Prop
  | .atom a, r => v a r
  | .falsum, _ => False
  | .imp A B, r => AtRank v A r → AtRank v B r
  | .box A, r => ∀ s < r, AtRank v A s

theorem rank_sound (proof : GL ⊢ A) (v : α → ℕ → Prop) : ∀ r, AtRank v A r := by
  change Logic.NormalOf _ A at proof
  induction proof with
  | axm h =>
    rcases h with ⟨B, rfl⟩ | ⟨B, rfl⟩
    · exact fun _ hb _ hs _ ht => hb _ (lt_trans ht hs)
    · intro r step s
      induction s using Nat.strong_induction_on with
      | ind s ih => exact fun hs => step s hs fun t ht => ih t ht (lt_trans ht hs)
  | mdp _ _ imp arg => exact fun r => imp r (arg r)
  | nec _ ih => exact fun _ s _ => ih s
  | axiomK => exact fun _ imp arg s hs => imp s hs (arg s hs)
  | verum => exact fun _ h => h
  | implyK => exact fun _ h _ => h
  | implyS => exact fun _ f g h => f h (g h)
  | andElimL => exact fun _ h => Classical.byContradiction fun hn => h (fun a _ => hn a)
  | andElimR => exact fun _ h => Classical.byContradiction fun hn => h (fun _ b => hn b)
  | andIntro => exact fun _ a b h => h a b
  | orIntroL => exact fun _ a h => (h a).elim
  | orIntroR => exact fun _ b _ => b
  | @orElim X _ _ =>
    intro r f g disj
    by_cases hx : AtRank v X r
    · exact f hx
    · exact g (disj hx)
  | dne => exact fun _ => Classical.byContradiction

theorem rank_congr (eqn : GL ⊢ A 🡘 B) (v : α → ℕ → Prop) (r : ℕ) :
    AtRank v A r ↔ AtRank v B r :=
  ⟨rank_sound (C_of_E_mp eqn) v r, rank_sound (C_of_E_mpr eqn) v r⟩

/-- Every additional box buys exactly one rank. -/
theorem rank_cut (v : α → ℕ → Prop) (k r : ℕ) : AtRank v (cut k) r ↔ r < k := by
  induction k generalizing r with
  | zero => exact ⟨False.elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    change AtRank v (□^[k+1](⊥ : Formula α)) r ↔ _
    rw [boxItr_succ]
    change (∀ s < r, AtRank v (cut k) s) ↔ _
    constructor
    · intro h
      by_contra! bad
      exact (Nat.lt_irrefl k) ((ih k).mp (h k (by omega)))
    · exact fun h s hs => (ih s).mpr (by omega)

/-- Exact strength required for the counterfactual proof. At level `k+1`
of the chain the guard can inspect rank `k`, which separates the cuts. -/
theorem prudent_guard_iff {j k : ℕ} (eqn : GL ⊢ D 🡘 cut j) :
    (GL ⊢ guardAt k D) ↔ j ≤ k := by
  refine ⟨?_, fun h => guard_of_bound h eqn⟩
  intro proof
  by_contra! tooSmall
  let v : α → ℕ → Prop := fun _ _ => False
  have check := rank_sound proof v (k+1) k (Nat.lt_succ_self k)
  exact check (fun h => (Nat.lt_irrefl k) ((rank_cut v k k).mp h))
    ((rank_congr eqn v k).mpr ((rank_cut v j k).mpr tooSmall))

/-- With a reciprocating opponent, the least consistency level for provable
joint cooperation is the cut of the opponent's move against DefectBot. -/
theorem guarded_cooperation_iff {j k : ℕ} (prudent : PrudentAt k P B D)
    (reciprocates : GL ⊢ □P 🡒 B) (againstDefect : GL ⊢ D 🡘 cut j) :
    (GL ⊢ P ⋏ B) ↔ j ≤ k := by
  have need : GL ⊢ P 🡒 guardAt k D := C_trans (C_of_E_mp prudent) and₂
  constructor
  · intro h
    exact (prudent_guard_iff againstDefect).mp (need ⨀ K_left h)
  · intro h
    have fair := prudent_as_fair prudent (guard_of_bound h againstDefect)
    exact fairbot_vs_fairbot_cooperate (C_of_E_mpr fair) reciprocates

/-- The ranks at which FairBot cooperates alone form a half-open interval.
Both endpoints are exact for every choice of positive box depths. -/
theorem delayed_exploitation_iff (n m : ℕ) (fair : GL ⊢ F 🡘 □^[n+1]T)
    (troll : GL ⊢ T 🡘 □^[m+1](∼F)) (v : α → ℕ → Prop) (r : ℕ) :
    (AtRank v F r ∧ ¬ AtRank v T r) ↔ m+1 ≤ r ∧ r < (n+1) + (m+1) := by
  obtain ⟨t, f⟩ := delayed_match_normal_form n m fair troll
  rw [rank_congr f v r, rank_congr t v r, rank_cut, rank_cut]
  omega

theorem fairbot_trollbot_rank_one (fair : Fair F T) (troll : Troll T F)
    (v : α → ℕ → Prop) (r : ℕ) : (AtRank v F r ∧ ¬ AtRank v T r) ↔ r = 1 := by
  rw [delayed_exploitation_iff 0 0 fair troll]
  omega

theorem prudentbot_trollbot_rank_one (prudent : Prudent P T D) (troll : Troll T P)
    (there : GL ⊢ D) (v : α → ℕ → Prop) (r : ℕ) :
    (AtRank v P r ∧ ¬ AtRank v T r) ↔ r = 1 := by
  obtain ⟨t, p⟩ := prudentbot_vs_trollbot prudent troll there
  rw [rank_congr p v r, rank_congr t v r, rank_cut, rank_cut]
  omega

/-- Only the base-level guard removes the rank-one vulnerability. -/
theorem guarded_troll_exploitation_iff (k : ℕ) (prudent : PrudentAt k P T D)
    (troll : Troll T P) (there : GL ⊢ D) (v : α → ℕ → Prop) (r : ℕ) :
    (AtRank v P r ∧ ¬ AtRank v T r) ↔ 0 < k ∧ r = 1 := by
  obtain ⟨t, p⟩ := guarded_troll_normal_form k prudent troll there
  have split : AtRank v (cut 2 ⋏ cut (k+1)) r ↔ AtRank v (cut 2) r ∧ AtRank v (cut (k+1)) r := by
    change (¬ (AtRank v (cut 2) r → ¬ AtRank v (cut (k+1)) r)) ↔ _
    tauto
  rw [rank_congr p v r, split, rank_congr t v r, rank_cut, rank_cut, rank_cut]
  omega

/-- Internal negation of FairBot's move against DefectBot would prove the
consistency of the base theory. The two smallest ranks separate both signs. -/
theorem fairbot_vs_defectbot_independent (fair : Fair F D) (defect : Defects D) :
    (¬ (GL ⊢ F)) ∧ (¬ (GL ⊢ ∼F)) := by
  let v : α → ℕ → Prop := fun _ _ => False
  have eqn := fairbot_vs_defectbot fair defect
  constructor
  · intro proof
    exact (Nat.lt_irrefl 1) ((rank_cut v 1 1).mp ((rank_congr eqn v 1).mp (rank_sound proof v 1)))
  · intro proof
    exact rank_sound proof v 0 ((rank_congr eqn v 0).mpr ((rank_cut v 1 0).mpr (by decide)))

/-- At level zero even GL proves safety against this TrollBot. At every
positive level the two-world chain refutes that safety implication. -/
theorem guarded_troll_internal_safety_iff (k : ℕ) (prudent : PrudentAt k P T D)
    (troll : Troll T P) (there : GL ⊢ D) : (GL ⊢ P 🡒 T) ↔ k = 0 := by
  constructor
  · intro h
    by_contra! positive
    let v : α → ℕ → Prop := fun _ _ => False
    obtain ⟨p, t⟩ := (guarded_troll_exploitation_iff k prudent troll there v 1).mpr ⟨by omega, rfl⟩
    exact t (rank_sound h v 1 p)
  · rintro rfl
    obtain ⟨t, p⟩ := guarded_troll_normal_form 0 prudent troll there
    exact C_trans (C_trans (C_of_E_mp p) and₂) (C_of_E_mpr t)

/-- Use the same policy level in two distinct matches. It achieves provable
joint cooperation with FairBot exactly when internal safety against TrollBot
fails. The failure is witnessed at rank one. -/
theorem guard_tradeoff (k : ℕ) {Q E : Formula α}
    (withFair : PrudentAt k P F E) (fair : Fair F P) (fairVsDefect : GL ⊢ E 🡘 cut 1)
    (withTroll : PrudentAt k Q T D) (troll : Troll T Q) (trollVsDefect : GL ⊢ D) :
    (GL ⊢ P ⋏ F) ↔ ¬ (GL ⊢ Q 🡒 T) := by
  rw [guarded_cooperation_iff withFair (C_of_E_mpr fair) fairVsDefect,
    guarded_troll_internal_safety_iff k withTroll troll trollVsDefect]
  omega

/-! ## Outcomes under sound provability

A sound reading accepts GL theorems and interprets a successful proof as
evidence of truth at the actual outcome. Reflection here is an external
property of that reading. Internalizing it as a GL theorem would change
the match. The stabilized finite-chain interpretation below supplies an
explicit sound reading for every valuation of the propositional letters.
-/

structure SoundReading (α : Type*) where
  holds : Formula α → Prop
  sound {A : Formula α} : (GL ⊢ A) → holds A
  bot : ¬ holds ⊥
  imp (A B : Formula α) : holds (A 🡒 B) ↔ (holds A → holds B)
  reflect (A : Formula α) : holds (□A) → holds A

namespace SoundReading

variable (S : SoundReading α)

theorem transfer (h : GL ⊢ A 🡒 B) : S.holds A → S.holds B :=
  (S.imp A B).mp (S.sound h)

theorem rejects_cut (k : ℕ) : ¬ S.holds (cut k) := by
  induction k with
  | zero => exact S.bot
  | succ k ih =>
    change ¬ S.holds (□^[k+1](⊥ : Formula α))
    rw [boxItr_succ]
    exact fun h => ih (S.reflect _ h)

/-- Only the proof requirement, one direction of the policy, is needed. -/
theorem unexploitable_of_proof_required (onlyIf : GL ⊢ A 🡒 □B) :
    S.holds A → S.holds B := fun h => S.reflect B (S.transfer onlyIf h)

theorem fairbot_unexploitable (fair : Fair F B) : S.holds F → S.holds B :=
  S.unexploitable_of_proof_required (C_of_E_mp fair)

theorem prudentbot_unexploitable (k : ℕ) (prudent : PrudentAt k P B D) :
    S.holds P → S.holds B :=
  S.unexploitable_of_proof_required (C_trans (C_of_E_mp prudent) and₁)

theorem fairbot_defectbot_mutual_defection (fair : Fair F D) (defect : Defects D) :
    ¬ S.holds F ∧ ¬ S.holds D := by
  have d : ¬ S.holds D := fun h => S.bot (S.transfer defect h)
  exact ⟨fun h => d (S.fairbot_unexploitable fair h), d⟩

theorem fairbot_trollbot_mutual_defection (fair : Fair F T) (troll : Troll T F) :
    ¬ S.holds F ∧ ¬ S.holds T := by
  obtain ⟨t, f⟩ := fairbot_vs_trollbot fair troll
  exact ⟨fun h => S.rejects_cut 2 (S.transfer (C_of_E_mp f) h),
    fun h => S.rejects_cut 1 (S.transfer (C_of_E_mp t) h)⟩

theorem prudentbot_trollbot_mutual_defection (prudent : Prudent P T D) (troll : Troll T P)
    (there : GL ⊢ D) : ¬ S.holds P ∧ ¬ S.holds T := by
  obtain ⟨t, _⟩ := prudentbot_vs_trollbot prudent troll there
  have rejects : ¬ S.holds T := fun h => S.rejects_cut 1 (S.transfer (C_of_E_mp t) h)
  exact ⟨fun h => rejects (S.prudentbot_unexploitable 1 prudent h), rejects⟩

/-- FairBot reciprocates unconditional cooperation. PrudentBot declines it. -/
theorem split_on_cooperatebot (fair : Fair F B) (prudent : Prudent P A D)
    (withFair : GL ⊢ B) (withPrudent : GL ⊢ A) (withDefect : GL ⊢ D) :
    S.holds F ∧ ¬ S.holds P := by
  have p := prudentbot_vs_cooperatebot prudent withPrudent withDefect
  exact ⟨S.sound (C_of_E_mpr fair ⨀ nec withFair),
    fun h => S.rejects_cut 2 (S.transfer (C_of_E_mp p) h)⟩

end SoundReading

/-- A limit truth assignment. A box tests its argument at every finite rank,
and the propositional letters retain the supplied valuation throughout. -/
def AtLimit (v : α → Prop) : Formula α → Prop
  | .atom a => v a
  | .falsum => False
  | .imp A B => AtLimit v A → AtLimit v B
  | .box A => ∀ r, AtRank (fun a _ => v a) A r

/-- Every formula stabilizes to its limit truth value. A single finite
counterexample to a box remains visible at all strictly greater ranks. -/
theorem rank_stabilizes (v : α → Prop) (A : Formula α) :
    ∃ N, ∀ r ≥ N, AtRank (fun a _ => v a) A r ↔ AtLimit v A := by
  induction A with
  | atom a => simp [AtRank, AtLimit]
  | falsum => simp [AtRank, AtLimit]
  | imp A B ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨max n m, fun r hr =>
      imp_congr (hn r (le_trans (le_max_left _ _) hr)) (hm r (le_trans (le_max_right _ _) hr))⟩
  | box A _ =>
    by_cases all : ∀ s, AtRank (fun a _ => v a) A s
    · exact ⟨0, fun _ _ => ⟨fun _ => all, fun _ s _ => all s⟩⟩
    · obtain ⟨s, miss⟩ := not_forall.mp all
      exact ⟨s+1, fun _ hr => ⟨fun h => (miss (h s hr)).elim, fun h => (all h).elim⟩⟩

/-- A concrete model of all the requirements on a sound reading. -/
def limitReading (v : α → Prop) : SoundReading α where
  holds := AtLimit v
  sound := by
    intro A proof
    obtain ⟨n, hn⟩ := rank_stabilizes v A
    exact (hn n (le_refl _)).mp (rank_sound proof _ n)
  bot := fun h => h
  imp A B := ⟨fun h => h, fun h => h⟩
  reflect A h := by
    obtain ⟨n, hn⟩ := rank_stabilizes v A
    exact (hn n (le_refl _)).mp (h n)

end DDF.FrontierDiscovery.SelfReferentialAgentsLobianCooperation

/-
Check transitive dependencies for every local declaration, including the
concrete interpretation and the private derivations used by public theorems.
-/
open Lean in
run_cmd
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for (decl, _) in (← getEnv).constants.map₂.toList do
    let extra := (← collectAxioms decl).filter fun dep => !permitted.contains dep
    unless extra.isEmpty do
      throwError "Unexpected logical dependency in {decl}: {extra}"
