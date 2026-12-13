import DeckFork.Middle

/-! Extremal ranks and their possible comparisons outside a three-point middle. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

inductive ForkLayer | bottom | top | lower | upper | isolated | middle
  deriving DecidableEq

variable {n : ℕ} {P Q : BoundedCausalSet (Fin n)} [DecidableRel P.before] [DecidableRel Q.before]

def layer (P : BoundedCausalSet (Fin n)) [DecidableRel P.before] (x : Fin n) : ForkLayer :=
  if inDeg P.before x = 0 then .bottom else if outDeg P.before x = 0 then .top else
  if IsMiddle P.before x then .middle else if 2 ≤ outDeg P.before x then .lower else
  if 2 ≤ inDeg P.before x then .upper else .isolated

def CompleteBase (P : BoundedCausalSet (Fin n)) [DecidableRel P.before] : Prop :=
  ∀ x y, layer P x = .lower → layer P y = .upper → P.before x y

def permitted (a b : ForkLayer) : Prop :=
  (a = .bottom ∧ b ≠ .bottom) ∨ (b = .top ∧ a ≠ .top) ∨ (a = .lower ∧ b = .upper)

theorem in_zero_iff (x : Fin n) : inDeg P.before x = 0 ↔ x = P.bot := by
  constructor
  · intro h
    by_contra ne
    have pos : 0 < inDeg P.before x :=
      Finset.card_pos.mpr ⟨P.bot,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.bot_before x ne⟩⟩
    omega
  · rintro rfl
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have rel := (Finset.mem_filter.mp hy).2
    by_cases eq : y = P.bot
    · exact P.irrefl _ (eq ▸ rel)
    · exact P.asymm (P.bot_before y eq) rel

theorem out_zero_iff (x : Fin n) : outDeg P.before x = 0 ↔ x = P.top := by
  constructor
  · intro h
    by_contra ne
    have pos : 0 < outDeg P.before x :=
      Finset.card_pos.mpr ⟨P.top,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.before_top x ne⟩⟩
    omega
  · rintro rfl
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have rel := (Finset.mem_filter.mp hy).2
    by_cases eq : y = P.top
    · exact P.irrefl _ (eq ▸ rel)
    · exact P.asymm (P.before_top y eq) rel

theorem layer_of_labels {x y : Fin n} (h : DeckLocal.Height.label Q.before y = DeckLocal.Height.label P.before x) :
    layer Q y = layer P x := by
  have o : outDeg Q.before y = outDeg P.before x := congrArg Prod.fst h
  have i : inDeg Q.before y = inDeg P.before x := congrArg Prod.snd h
  simp only [layer,IsMiddle,o,i]

theorem MiddleFork.bounds_distinct (F : MiddleFork P) : P.bot ≠ P.top := by
  apply P.bot_ne_top_of_nontrivial
  by_cases h : F.left = P.bot
  · exact ⟨F.right,fun hh => F.apart (h.trans hh.symm)⟩
  · exact ⟨F.left,h⟩

theorem layer_bottom_iff (x : Fin n) : layer P x = .bottom ↔ x = P.bot := by
  unfold layer
  split_ifs <;> simp_all [in_zero_iff]

theorem layer_top_iff (F : MiddleFork P) (x : Fin n) : layer P x = .top ↔ x = P.top := by
  unfold layer
  split_ifs <;> simp_all [in_zero_iff,out_zero_iff,F.bounds_distinct]

theorem layer_mid (x : Fin n) (hm : IsMiddle P.before x) : layer P x = .middle := by
  have i : inDeg P.before x ≠ 0 := by have := hm.2; omega
  have o : outDeg P.before x ≠ 0 := by have := hm.1; omega
  simp [layer,i,o,hm]

theorem lower_of_out (x : Fin n) (nm : ¬ IsMiddle P.before x) (b : x ≠ P.bot)
    (o : 2 ≤ outDeg P.before x) : layer P x = .lower := by
  have i := (in_zero_iff (P := P) x).not.mpr b
  have oz : outDeg P.before x ≠ 0 := by omega
  simp [layer,i,oz,nm,o]

theorem upper_of_in (x : Fin n) (nm : ¬ IsMiddle P.before x) (t : x ≠ P.top)
    (i : 2 ≤ inDeg P.before x) : layer P x = .upper := by
  have o := (out_zero_iff (P := P) x).not.mpr t
  have iz : inDeg P.before x ≠ 0 := by omega
  have small : ¬ 2 ≤ outDeg P.before x := fun h => nm ⟨h,i⟩
  simp [layer,o,iz,nm,small,i]

theorem permitted_of_outside_edge (F : MiddleFork P) {x y : Fin n}
    (hx : ¬IsMiddle P.before x) (hy : ¬IsMiddle P.before y) (xy : P.before x y) :
    permitted (layer P x) (layer P y) := by
  have ne : x ≠ y := fun e => P.irrefl _ (e ▸ xy)
  by_cases bot : x = P.bot
  · exact Or.inl ⟨(layer_bottom_iff _).2 bot, fun h => ne (bot.trans ((layer_bottom_iff _).1 h).symm)⟩
  by_cases top : y = P.top
  · exact Or.inr (Or.inl ⟨(layer_top_iff F _).2 top,
      fun h => ne (((layer_top_iff F _).1 h).trans top.symm)⟩)
  have a := two_out (P := P.toCausalSet) xy (P.before_top y top)
  have b := two_into (P := P.toCausalSet) (P.bot_before x bot) xy
  exact Or.inr (Or.inr ⟨lower_of_out x hx bot a,upper_of_in y hy top b⟩)

theorem edge_of_permitted (F : MiddleFork P) (full : CompleteBase P) {x y : Fin n}
    (h : permitted (layer P x) (layer P y)) : P.before x y := by
  rcases h with ⟨b,yb⟩ | ⟨t,xt⟩ | ⟨l,u⟩
  · rw [(layer_bottom_iff _).1 b]
    exact P.bot_before y (fun h => yb ((layer_bottom_iff _).2 h))
  · rw [(layer_top_iff F _).1 t]
    exact P.before_top x (fun h => xt ((layer_top_iff F _).2 h))
  · exact full x y l u

#print axioms permitted_of_outside_edge
end DeckFork
