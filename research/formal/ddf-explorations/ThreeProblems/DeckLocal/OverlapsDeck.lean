import DeckLocal.OverlapsMoments

/-!
# Isomorphisms forced by repeated anchors

With two spare positions, the ordinary directed deck suffices if all named
anchors have the same populations, or if there are exactly two named anchors.
In both cases the source must admit a common rule recovering comparisons
from the two vertex signatures. The mate is arbitrary.
-/

namespace DeckLocal.Overlaps

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I : Type} [Fintype I] {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s]

/-- In the constant case every target occurrence is compatible with the
chosen source occurrence. The number of shared anchor vertices is unrestricted. -/
theorem uniform_anchor_iso (h : SameDeck r s k) (hkn : k ≤ n)
    (H : I → I → Bool) (budget : Fintype.card I + 2 ≤ k) (rule : Tag I → Tag I → Bool)
    (coherent : Coherent H r rule) (a : I → Fin n) (ha : IsCopy H r a)
    (uniform : ∀ b, IsCopy H r b → ∀ t, population r b t = population r a t) :
    ∃ b, IsCopy H s b ∧ ∃ e : r ≃r s, ∀ i, e (a i) = b i := by
  classical
  have number := copy_count_eq h hkn H (by omega)
  have present : (copies H s).Nonempty := card_pos.mp (number ▸ card_pos.mpr ⟨a,mem_copies.mpr ha⟩)
  obtain ⟨b, hb⟩ := present
  have hist (t : Tag I) : population s b t = population r a t := by
    let m := population r a t
    have first : ∑ v ∈ copies H r, population r v t = (copies H r).card*m := by
      calc
        _ = ∑ _v ∈ copies H r, m :=
          sum_congr rfl (fun v hv => uniform v (mem_copies.mp hv) t)
        _ = _ := by simp
    have second : ∑ v ∈ copies H r, population r v t * population r v t =
        (copies H r).card*(m*m) := by
      calc
        _ = ∑ _v ∈ copies H r, m*m := by
          apply sum_congr rfl
          intro v hv
          rw [uniform v (mem_copies.mp hv) t]
        _ = _ := by simp
    rw [number] at first second
    exact constant_of_moments (copies H s) (fun v => population s v t) m
      ((first_moment h hkn H (by omega) t).symm.trans first)
      ((mixed_moment h hkn H budget t t).symm.trans second) b hb
  refine ⟨b,mem_copies.mp hb,?_⟩
  exact iso_of_signatures a b rule (fun t => (hist t).symm) (coherent a ha)
    (coherent_transfer h hkn H budget rule coherent b (mem_copies.mp hb))

/-- If there are exactly two named anchor embeddings, their entire population
vectors form an unordered pair determined by the mixed second moments. -/
theorem two_anchor_iso (h : SameDeck r s k) (hkn : k ≤ n)
    (H : I → I → Bool) (budget : Fintype.card I + 2 ≤ k) (rule : Tag I → Tag I → Bool)
    (coherent : Coherent H r rule) (a b : I → Fin n) (hab : a ≠ b)
    (anchors : copies H r = {a,b}) :
    ∃ c, IsCopy H s c ∧ ∃ e : r ≃r s, ∀ i, e (a i) = c i := by
  classical
  have number : (copies H s).card = 2 := by
    rw [← copy_count_eq h hkn H (by omega),anchors]
    simp [hab]
  obtain ⟨c,d,hcd,target⟩ := card_eq_two.mp number
  have sum (t : Tag I) : population r a t + population r b t =
      population s c t + population s d t := by
    simpa [anchors,target,hab,hcd] using first_moment h hkn H (by omega) t
  have mixed (t u : Tag I) :
      population r a t * population r a u + population r b t * population r b u =
      population s c t * population s c u + population s d t * population s d u := by
    simpa [anchors,target,hab,hcd] using mixed_moment h hkn H budget t u
  have ha : IsCopy H r a := mem_copies.mp (by rw [anchors]; simp)
  have tag := coherent_transfer h hkn H budget rule coherent
  rcases two_populations sum mixed with eq | eq
  · have hc : IsCopy H s c := mem_copies.mp (by rw [target]; simp)
    exact ⟨c,hc,iso_of_signatures a c rule (congrFun eq) (coherent a ha) (tag c hc)⟩
  · have hd : IsCopy H s d := mem_copies.mp (by rw [target]; simp)
    exact ⟨d,hd,iso_of_signatures a d rule (congrFun eq) (coherent a ha) (tag d hd)⟩

theorem map_copy {I A B : Type*} {H : I → I → Bool}
    {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) {a : I → A} (ha : IsCopy H r a) : IsCopy H s (fun i => e (a i)) := by
  refine ⟨e.injective.comp ha.1,fun i j => ?_⟩
  exact (decide_eq_decide.mpr e.map_rel_iff).trans (ha.2 i j)

/-- The same global map transports both copies. Its induced matching of
shared vertices is exactly the matching in the source, including all overlaps. -/
theorem overlapping_pair_iso (h : SameDeck r s k) (hkn : k ≤ n)
    (H : I → I → Bool) (budget : Fintype.card I + 2 ≤ k) (rule : Tag I → Tag I → Bool)
    (coherent : Coherent H r rule) (a b : I → Fin n) (hab : a ≠ b)
    (anchors : copies H r = {a,b}) :
    ∃ e : r ≃r s,
      copies H s = {fun i => e (a i),fun i => e (b i)} ∧
      ∀ i j, e (a i) = e (b j) ↔ a i = b j := by
  classical
  obtain ⟨_,_,e,_⟩ := two_anchor_iso h hkn H budget rule coherent a b hab anchors
  refine ⟨e,?_,fun i j => e.injective.eq_iff⟩
  ext c
  rw [mem_copies,mem_insert,mem_singleton]
  constructor
  · intro hc
    have inv := map_copy e.symm hc
    have mem := mem_copies.mpr inv
    rw [anchors,mem_insert,mem_singleton] at mem
    rcases mem with eq | eq
    · left
      funext i
      simpa using congrArg e (congrFun eq i)
    · right
      funext i
      simpa using congrArg e (congrFun eq i)
  · rintro (rfl | rfl)
    · apply map_copy e
      exact mem_copies.mp (by rw [anchors]; simp)
    · apply map_copy e
      exact mem_copies.mp (by rw [anchors]; simp)

/-- In a failed reconstruction with exactly two copies, the source itself
contains two indistinguishable ordered pairs with different comparisons.
The two witnessing anchors may coincide. -/
theorem conflicting_pairs_of_noniso (h : SameDeck r s k) (hkn : k ≤ n)
    (H : I → I → Bool) (budget : Fintype.card I + 2 ≤ k)
    (two : (copies H r).card = 2) (noniso : ¬Nonempty (r ≃r s)) :
    ∃ a b x y z w, IsCopy H r a ∧ IsCopy H r b ∧
      signature r a x = signature r b z ∧ signature r a y = signature r b w ∧
      r x y ∧ ¬r z w := by
  classical
  by_contra missing
  let rule (t u : Tag I) := decide (∃ a x y, IsCopy H r a ∧
    signature r a x = t ∧ signature r a y = u ∧ r x y)
  have coherent : Coherent H r rule := by
    intro a ha x y
    apply decide_eq_decide.mpr
    constructor
    · intro hxy
      exact ⟨a,x,y,ha,rfl,rfl,hxy⟩
    · rintro ⟨b,z,w,hb,eqx,eqy,hzw⟩
      by_contra hxy
      exact missing ⟨b,a,z,w,x,y,hb,ha,eqx,eqy,hzw,hxy⟩
  obtain ⟨a,b,diff,equal⟩ := card_eq_two.mp two
  obtain ⟨_,_,e,_⟩ := two_anchor_iso h hkn H budget rule coherent a b diff equal
  exact noniso ⟨e⟩

end DeckLocal.Overlaps

#print axioms DeckLocal.Overlaps.uniform_anchor_iso
#print axioms DeckLocal.Overlaps.overlapping_pair_iso
#print axioms DeckLocal.Overlaps.conflicting_pairs_of_noniso
