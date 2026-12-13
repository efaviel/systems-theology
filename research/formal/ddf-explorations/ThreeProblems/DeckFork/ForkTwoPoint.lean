import DeckFork.ForkTrimPlacement

/-! Coherent observation of the full marked two-point deck, with both bounds retained. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

local instance (priority := 1100) : DecidableEq (Fin 2) :=
  fun a c => Classical.propDecidable (a=c)

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

private def Inside (P : BoundedCausalSet (Fin (m+1))) (f : Fin 2 → Fin (m+1)) : Prop := ∀ i, f i ≠ P.bot

private theorem inside_sum (F : MiddleFork P) (b : Bool) (W : Probe (ForkRoot ⊕ Fin 2)) :
    rooted (trimRel P) W (F.trimOrder b) =
      ∑ f ∈ univ.filter (Inside P), evalProbe P.before W (Sum.elim (F.order b) f) := by
  unfold rooted
  apply Finset.sum_bij (fun f _ => skip P ∘ f)
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,fun _ => skip_ne _ _⟩
  · intro f _ g _ eq
    exact funext fun i => (skip P).injective (congrFun eq i)
  · intro f hf
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun i => skip_onto P ((mem_filter.mp hf).2 i))
    exact ⟨u,mem_univ _,funext hu⟩
  · intro f _
    have extn : Sum.elim (F.order b) (skip P ∘ f) = skip P ∘ Sum.elim (F.trimOrder b) f := by
      funext i
      cases i with
      | inl j => exact (F.skip_trimOrder b j).symm
      | inr j => rfl
    rw [extn]
    unfold evalProbe
    congr 1
    funext i j
    exact decide_eq_decide.mpr (skip P).injective.eq_iff.symm

private theorem root_map (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} (g : Equiv.Perm (Fin (m+1)))
    (tags : ∀ x,attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (i : ForkRoot) : g (F.order false i) = G.order b i := (tag_condition (tags _) i).1.mpr rfl

private theorem with_bottom (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} (g : Equiv.Perm (Fin (m+1)))
    (tags : ∀ x,attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (bot : g P.bot = Q.bot) (W : Probe (ForkRoot ⊕ Fin 2)) (f : Fin 2 → Fin (m+1)) (hit : ¬Inside P f) :
    evalProbe P.before W (Sum.elim (F.order false) f) =
      evalProbe Q.before W (Sum.elim (G.order b) (g ∘ f)) := by
  have extn : Sum.elim (G.order b) (g ∘ f) = g ∘ Sum.elim (F.order false) f := by
    funext i
    cases i with
    | inl j => exact (root_map F G g tags j).symm
    | inr j => rfl
  rw [extn]
  have rel (i j : ForkRoot ⊕ Fin 2) : Q.before (g (Sum.elim (F.order false) f i))
      (g (Sum.elim (F.order false) f j)) ↔ P.before (Sum.elim (F.order false) f i) (Sum.elim (F.order false) f j) := by
    cases i with
    | inl a =>
      rw [Sum.elim_inl,root_map F G g tags a]
      exact (tag_condition (tags _) a).2.2
    | inr a =>
      cases j with
      | inl c =>
        rw [Sum.elim_inl,root_map F G g tags c]
        exact (tag_condition (tags _) c).2.1
      | inr c =>
        change Q.before (g (f a)) (g (f c)) ↔ P.before (f a) (f c)
        by_cases same : f a = f c
        · simp [same,P.irrefl,Q.irrefl]
        have other : a ≠ c := fun eq => same (congrArg f eq)
        have someBot : ∃ i, f i = P.bot := by simpa only [Inside,not_forall,not_not] using hit
        obtain ⟨v,hv⟩ := someBot
        have split : v = a ∨ v = c := by fin_cases v <;> fin_cases a <;> fin_cases c <;> simp_all
        rcases split with rfl | rfl
        · have pn : f c ≠ P.bot := fun eq => same (hv.trans eq.symm)
          have qn : g (f c) ≠ Q.bot := fun eq => pn (g.injective (eq.trans bot.symm))
          rw [hv,bot]
          exact iff_of_true (Q.bot_before _ qn) (P.bot_before _ pn)
        · have pn : f a ≠ P.bot := fun eq => same (eq.trans hv.symm)
          have qn : g (f a) ≠ Q.bot := fun eq => pn (g.injective (eq.trans bot.symm))
          rw [hv,bot]
          exact iff_of_false (Q.asymm (Q.bot_before _ qn)) (P.asymm (P.bot_before _ pn))
  unfold evalProbe
  congr 1
  · funext i j
    exact decide_eq_decide.mpr g.injective.eq_iff.symm
  · funext i j
    exact (decide_eq_decide.mpr (rel i j)).symm

theorem restore_pair (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} (g : Equiv.Perm (Fin (m+1)))
    (tags : ∀ x,attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (bot : g P.bot = Q.bot) (W : Probe (ForkRoot ⊕ Fin 2)) (trimmed : rooted (trimRel P) W (F.trimOrder false) =
      rooted (trimRel Q) W (G.trimOrder b)) :
    rooted P.before W (F.order false) = rooted Q.before W (G.order b) := by
  rw [inside_sum,inside_sum] at trimmed
  have complement : (∑ f ∈ univ.filter (fun f => ¬Inside P f), evalProbe P.before W (Sum.elim (F.order false) f)) =
      ∑ f ∈ univ.filter (fun f => ¬Inside Q f), evalProbe Q.before W (Sum.elim (G.order b) f) := by
    have inside (f : Fin 2 → Fin (m+1)) : Inside Q (g ∘ f) ↔ Inside P f := by
      unfold Inside
      rw [← bot]
      exact forall_congr' fun _ => g.injective.eq_iff.not
    apply Finset.sum_bij (fun f _ => g ∘ f)
    · intro f hf
      exact mem_filter.mpr ⟨mem_univ _,(inside f).not.mpr (mem_filter.mp hf).2⟩
    · intro f _ h _ eq
      exact funext fun i => g.injective (congrFun eq i)
    · intro f hf
      let a := g.symm ∘ f
      have eq : g ∘ a = f := by ext i; simp [a]
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hf).2 (eq ▸ (inside a).mpr h)⟩,eq⟩
    · exact fun f hf => with_bottom F G g tags bot W f (mem_filter.mp hf).2
  unfold rooted
  rw [← Finset.sum_filter_add_sum_filter_not univ (Inside P), ← Finset.sum_filter_add_sum_filter_not univ (Inside Q)]
  exact congrArg₂ (· + ·) trimmed complement

/-- Forks with unequal branch degrees or a common proper successor share the full
two-point extension statistics at one common numbering of all three middle
events. This conclusion allows arbitrary orders on the extremal base. -/
theorem full_pair_statistics (F : MiddleFork P) (G : MiddleFork Q)
    (geometry : DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right ∨ CommonUpper F)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    ∃ (b : Bool) (g : Equiv.Perm (Fin (m+1))),
      (∀ x,attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x) ∧
      (∀ x,layer Q (g x) = layer P x) ∧
      (∀ W : Probe (ForkRoot ⊕ Fin 2), rooted P.before W (F.order false) = rooted Q.before W (G.order b)) := by
  obtain ⟨b,ones,twos⟩ := observe_two_around_fork F G geometry deck hkm hk
  have cards (t : ForkTag) : Fintype.card {x // attachTag P.before (F.order false) x = t} =
      Fintype.card {x // attachTag Q.before (G.order b) x = t} := by
    have eq := ones t
    rw [rooted_tagProbe,rooted_tagProbe] at eq
    exact_mod_cast eq
  let E t := Fintype.equivOfCardEq (cards t)
  obtain ⟨g,tags,layers⟩ := refine_tag_alignment F G b (Equiv.ofFiberEquiv E) (Equiv.ofFiberEquiv_map E) five.2.2.2.1
  have bot : g P.bot = Q.bot := (layer_bottom_iff _).1 ((layers _).trans ((layer_bottom_iff _).2 rfl))
  exact ⟨b,g,tags,layers,fun W => restore_pair F G g tags bot W (twos W)⟩

#print axioms full_pair_statistics
end
end DeckFork
