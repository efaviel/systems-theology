import DeckFork.ForkBase
import DeckFork.ForkMatching
import DeckFork.ForkTags

/-! Reconstruction of arbitrary attachments of a three-point fork over a
complete bipartite extremal base. Only the first order is assumed to have
this form. Both orientations of the branch attachment are admitted. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped Classical

variable {n k : ℕ} {P Q : BoundedCausalSet (Fin n)} [DecidableRel P.before] [DecidableRel Q.before]

/-- Saturation of the extremal base transfers to every mate, including
vertices having no strict comparison with any of the three middle points. -/
theorem completeBase_of_deck (F : MiddleFork P) (G : MiddleFork Q) (full : CompleteBase P)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : CompleteBase Q := by
  classical
  obtain ⟨e,h⟩ := DeckLocal.Height.match_labels five.2.2.2.1
  let d : Equiv.Perm (Fin n × Fin n) := e.prodCongr e
  have valid (x : Fin n) : IsMiddle Q.before (e x) ↔ IsMiddle P.before x :=
    middle_iff_of_signature (h x)
  have layerE (x : Fin n) : layer Q (e x) = layer P x := layer_of_labels (h x)
  have sub : outsidePairs Q ⊆ (outsidePairs P).map d.toEmbedding := by
    rintro ⟨x',y'⟩ hy
    obtain ⟨x,rfl⟩ := e.surjective x'
    obtain ⟨y,rfl⟩ := e.surjective y'
    obtain ⟨nx,ny,xy⟩ := (Finset.mem_filter.mp hy).2
    have permit := permitted_of_outside_edge G nx ny xy
    rw [layerE,layerE] at permit
    exact Finset.mem_map.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun hx => nx ((valid x).2 hx),fun hy => ny ((valid y).2 hy),edge_of_permitted F full permit⟩,rfl⟩
  have size := outside_pairs_card_eq P Q F G deck hkn hk
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa only [Finset.card_map] using size.le)
  intro x' y' lx uy
  obtain ⟨x,rfl⟩ := e.surjective x'
  obtain ⟨y,rfl⟩ := e.surjective y'
  rw [layerE] at lx uy
  have nx : ¬ IsMiddle P.before x := fun hm => by simp [layer_mid x hm] at lx
  have ny : ¬ IsMiddle P.before y := fun hm => by simp [layer_mid y hm] at uy
  have mem : (e x,e y) ∈ outsidePairs Q :=
    eq.symm ▸ Finset.mem_map.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,nx,ny,full x y lx uy⟩,rfl⟩
  exact (Finset.mem_filter.mp mem).2.2.2

theorem MiddleFork.member {x : Fin n} (F : MiddleFork P) (flip : Bool) :
    IsMiddle P.before x ↔ ∃ i : ForkRoot, x = F.order flip i := by
  simpa only [away,not_forall,not_not] using (not_congr (F.away_iff flip x)).symm

theorem MiddleFork.middleAt (F : MiddleFork P) (flip : Bool) (i : ForkRoot) :
    IsMiddle P.before (F.order flip i) := (F.member flip).2 ⟨i,rfl⟩

private theorem middle_ne_bot {x : Fin n} (h : IsMiddle P.before x) : x ≠ P.bot := by
  intro e
  have h0 := (in_zero_iff (P := P) x).2 e
  have := h.2
  omega

private theorem middle_ne_top {x : Fin n} (h : IsMiddle P.before x) : x ≠ P.top := by
  intro e
  have h0 := (out_zero_iff (P := P) x).2 e
  have := h.1
  omega

theorem MiddleFork.bot_tag (F : MiddleFork P) (flip : Bool) :
    attachTag P.before (F.order flip) P.bot = fun _ => (false,true,false) := by
  funext i
  have n := middle_ne_bot (F.middleAt flip i)
  have h := P.bot_before _ n
  simp [attachTag,n.symm,h,P.asymm h]

theorem MiddleFork.top_tag (F : MiddleFork P) (flip : Bool) :
    attachTag P.before (F.order flip) P.top = fun _ => (false,false,true) := by
  funext i
  have n := middle_ne_top (F.middleAt flip i)
  have h := P.before_top _ n
  simp [attachTag,n.symm,h,P.asymm h]

/-- A point with no comparison or equality to any core vertex. -/
def neutralTag : ForkTag := fun _ => (false,false,false)

theorem tag_condition {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    {z v : ForkRoot → Fin n} {x y : Fin n} (h : attachTag s v y = attachTag r z x) (i : ForkRoot) :
    (y = v i ↔ x = z i) ∧ (s y (v i) ↔ r x (z i)) ∧ (s (v i) y ↔ r (z i) x) := by
  have e := congrFun h i
  exact ⟨decide_eq_decide.mp (congrArg Prod.fst e),
    decide_eq_decide.mp (congrArg (fun t => t.2.1) e),decide_eq_decide.mp (congrArg (fun t => t.2.2) e)⟩

private theorem nonneutral {r : Fin n → Fin n → Prop} [DecidableRel r]
    {z : ForkRoot → Fin n} {x : Fin n} (h : attachTag r z x ≠ neutralTag) :
    (∃ i, x = z i) ∨ (∃ i, r x (z i)) ∨ (∃ i, r (z i) x) := by
  by_contra! bad
  apply h
  funext i
  simp [attachTag,neutralTag,bad.1 i,bad.2.1 i,bad.2.2 i]

theorem middle_tag_iff (F : MiddleFork P) (G : MiddleFork Q) (b : Bool)
    {x y : Fin n} (h : attachTag Q.before (G.order b) y = attachTag P.before (F.order false) x) :
    IsMiddle Q.before y ↔ IsMiddle P.before x := by
  rw [G.member b,F.member false]
  exact exists_congr fun i => (tag_condition h i).1

private theorem layer_attached (F : MiddleFork P) (G : MiddleFork Q) {b : Bool}
    (e : Equiv.Perm (Fin n)) (align : ∀ x, attachTag Q.before (G.order b) (e x) =
      attachTag P.before (F.order false) x) (bot : e P.bot = Q.bot) (top : e P.top = Q.top)
    (x : Fin n) (active : attachTag P.before (F.order false) x ≠ neutralTag) :
    layer Q (e x) = layer P x := by
  by_cases xb : x = P.bot
  · subst x
    rw [bot,(layer_bottom_iff _).2 rfl,(layer_bottom_iff _).2 rfl]
  by_cases xt : x = P.top
  · subst x
    rw [top,(layer_top_iff G _).2 rfl,(layer_top_iff F _).2 rfl]
  have yb : e x ≠ Q.bot := fun h => xb (e.injective (h.trans bot.symm))
  have yt : e x ≠ Q.top := fun h => xt (e.injective (h.trans top.symm))
  have mid := middle_tag_iff F G b (align x)
  by_cases mx : IsMiddle P.before x
  · rw [layer_mid x mx,layer_mid (e x) (mid.2 mx)]
  have my : ¬IsMiddle Q.before (e x) := fun h => mx (mid.1 h)
  rcases nonneutral active with ⟨i,eq⟩ | ⟨i,h⟩ | ⟨i,h⟩
  · exact False.elim (mx ((F.member false).2 ⟨i,eq⟩))
  · have t := (tag_condition (align x) i).2.1.mpr h
    have a := two_out (P := P.toCausalSet) h (P.before_top _ (middle_ne_top (F.middleAt false i)))
    have c := two_out (P := Q.toCausalSet) t (Q.before_top _ (middle_ne_top (G.middleAt b i)))
    rw [lower_of_out _ mx xb a,lower_of_out _ my yb c]
  · have t := (tag_condition (align x) i).2.2.mpr h
    have a := two_into (P := P.toCausalSet) (P.bot_before _ (middle_ne_bot (F.middleAt false i))) h
    have c := two_into (P := Q.toCausalSet) (Q.bot_before _ (middle_ne_bot (G.middleAt b i))) t
    rw [upper_of_in _ mx xt a,upper_of_in _ my yt c]

/-- Refine a chosen branch alignment by the native degree profile. The selected
orientation is retained when the neutral tag mixes several extremal ranks. -/
theorem refine_tag_alignment (F : MiddleFork P) (G : MiddleFork Q) (b : Bool)
    (e : Equiv.Perm (Fin n)) (matchTag : ∀ x, attachTag Q.before (G.order b) (e x) =
      attachTag P.before (F.order false) x) (profile : degreeProfile P.before = degreeProfile Q.before) :
    ∃ g : Equiv.Perm (Fin n), (∀ x, attachTag Q.before (G.order b) (g x) =
      attachTag P.before (F.order false) x) ∧ (∀ x, layer Q (g x) = layer P x) := by
  classical
  obtain ⟨f,tagf,bot,top⟩ := pin_two e matchTag P.bot P.top Q.bot Q.top F.bounds_distinct G.bounds_distinct
    ((G.bot_tag b).trans (F.bot_tag false).symm) ((G.top_tag b).trans (F.top_tag false).symm)
  obtain ⟨d,degrees⟩ := DeckLocal.Height.match_labels profile
  have ranks (x : Fin n) : layer Q (d x) = layer P x := layer_of_labels (degrees x)
  exact align_last_fiber neutralTag f d tagf ranks (layer_attached F G f tagf bot top)

/-- Every fork mate admits one orientation and a vertex bijection preserving
both the full three-point attachment type and the extremal rank. -/
theorem align_layers (F : MiddleFork P) (G : MiddleFork Q)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) :
    ∃ (b : Bool) (g : Equiv.Perm (Fin n)),
      (∀ x, attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x) ∧
      (∀ x, layer Q (g x) = layer P x) := by
  obtain ⟨b,e,h⟩ := align_tags P Q F G deck hkn hk
  exact ⟨b,refine_tag_alignment F G b e h five.2.2.2.1⟩

theorem iso_of_outside (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} (g : Equiv.Perm (Fin n))
    (tags : ∀ x, attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (outside : ∀ x y, ¬IsMiddle P.before x → ¬IsMiddle P.before y →
      (Q.before (g x) (g y) ↔ P.before x y)) : Nonempty (P.before ≃r Q.before) := by
  refine ⟨⟨g,fun {x y} => ?_⟩⟩
  by_cases xm : IsMiddle P.before x
  · obtain ⟨i,eq⟩ := (F.member false).1 xm
    have eq' := (tag_condition (tags x) i).1.mpr eq
    rw [eq',eq]
    exact (tag_condition (tags y) i).2.2
  by_cases ym : IsMiddle P.before y
  · obtain ⟨i,eq⟩ := (F.member false).1 ym
    have eq' := (tag_condition (tags y) i).1.mpr eq
    rw [eq',eq]
    exact (tag_condition (tags x) i).2.1
  exact outside x y xm ym

/-- An aligned map that sends each peripheral comparison of the mate back to
a source comparison is already an isomorphism. The two peripheral edge sets
have the same cardinality by a nine-slot rooted test. -/
theorem iso_of_outside_inclusion (F : MiddleFork P) (G : MiddleFork Q) {b : Bool}
    (g : Equiv.Perm (Fin n))
    (tags : ∀ x, attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (dom : ∀ x y, ¬IsMiddle P.before x → ¬IsMiddle P.before y → Q.before (g x) (g y) → P.before x y)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) : Nonempty (P.before ≃r Q.before) := by
  let d := g.prodCongr g
  have sub : outsidePairs Q ⊆ (outsidePairs P).map d.toEmbedding := by
    rintro ⟨u,v⟩ h
    obtain ⟨x,rfl⟩ := g.surjective u
    obtain ⟨y,rfl⟩ := g.surjective v
    obtain ⟨nx,ny,edge⟩ := (Finset.mem_filter.mp h).2
    have xx := (middle_tag_iff F G b (tags x)).not.mp nx
    have yy := (middle_tag_iff F G b (tags y)).not.mp ny
    exact Finset.mem_map.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,xx,yy,dom x y xx yy edge⟩,rfl⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by simp only [Finset.card_map]; exact
    (outside_pairs_card_eq P Q F G deck hkn hk).le)
  apply iso_of_outside F G g tags
  intro x y nx ny
  have xx := (middle_tag_iff F G b (tags x)).not.mpr nx
  have yy := (middle_tag_iff F G b (tags y)).not.mpr ny
  have mem := Finset.ext_iff.mp eq (g x,g y)
  change (g x,g y) ∈ outsidePairs Q ↔ d.toEmbedding (x,y) ∈ _ at mem
  rw [Finset.mem_map'] at mem
  simpa only [outsidePairs,Finset.mem_filter,Finset.mem_univ,true_and,nx,ny,xx,yy,not_false_eq_true] using mem

/-- The two extremal ranks may have arbitrary sizes. The three middle points
form a fork, and the lower extremal rank lies entirely below the upper one.
There is no assumption about the mate, any attachment subset, or equality
of the two branch profiles. Isolated interior vertices are allowed. -/
theorem reconstruct_complete_fork (F : MiddleFork P) (full : CompleteBase P)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  have qfull := completeBase_of_deck F G full deck hkn hk five
  obtain ⟨b,g,tags,layers⟩ := align_layers F G deck hkn hk five
  apply iso_of_outside F G g tags
  intro x y xm ym
  have xx := (middle_tag_iff F G b (tags x)).not.mpr xm
  have yy := (middle_tag_iff F G b (tags y)).not.mpr ym
  constructor
  · intro h
    exact edge_of_permitted F full (by simpa only [layers] using permitted_of_outside_edge G xx yy h)
  · intro h
    exact edge_of_permitted G qfull (by simpa only [layers] using permitted_of_outside_edge F xm ym h)


#print axioms reconstruct_complete_fork
end DeckFork
