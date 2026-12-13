import DeckTwins.Markers
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic

/-!
# Extending isomorphisms of small sets of colors

A witness on a selection of colors is written as a global color-preserving
bijection whose comparison condition is required on that selection alone.
A common finite color histogram supplies a matching of the complementary
fibers. The final theorem accepts isomorphisms only on the selected classes.
-/

namespace DeckTwins.Restrictions

open Finset DeckTwins.Markers

set_option maxHeartbeats 800000

variable {α β κ γ : Type*}

structure ColorEquiv (c : α → κ) (d : β → κ) where
  map : α ≃ β
  color_eq : ∀ x, d (map x) = c x

variable {c : α → κ} {d : β → κ} (r : α → α → γ) (w : β → β → γ)

private def word (r : α → α → γ) (x y : α) := (r x y, r y x)

def Preserves (e : ColorEquiv c d) (J : Finset κ) : Prop :=
  ∀ x y, c x ∈ J → c y ∈ J → w (e.map x) (e.map y) = r x y

private theorem color_inv (e : ColorEquiv c d) (y : β) : c (e.map.symm y) = d y := by
  simpa only [Equiv.apply_symm_apply] using (e.color_eq (e.map.symm y)).symm

private theorem preserves_word {e : ColorEquiv c d} {J : Finset κ}
    (h : Preserves r w e J) (x y : α) (hx : c x ∈ J) (hy : c y ∈ J) :
    word w (e.map x) (e.map y) = word r x y :=
  Prod.ext (h x y hx hy) (h y x hy hx)

/-- Two admissible maps give the same refined profile after one of them
is used to pull their images back to the source. -/
private theorem aligned (M : List α) (valid : History c (word r) M)
    {e f : ColorEquiv c d} {I J : Finset κ}
    (he : Preserves r w e I) (hf : Preserves r w f J)
    (hmI : ∀ v ∈ M, c v ∈ I) (hmJ : ∀ v ∈ M, c v ∈ J)
    (x : α) (hxI : c x ∈ I) (hxJ : c x ∈ J) :
    profile c (word r) M (e.map.symm (f.map x)) = profile c (word r) M x := by
  let p (a : α) := e.map.symm (f.map a)
  have pc (a) : c (p a) = c a := (color_inv e _).trans (f.color_eq a)
  have pr (a b) (ai : c a ∈ I) (bi : c b ∈ I) (aj : c a ∈ J) (bj : c b ∈ J) :
      word r (p a) (p b) = word r a b := by
    have h := preserves_word r w he (p a) (p b) ((pc a).symm ▸ ai) ((pc b).symm ▸ bi)
    simp only [p, Equiv.apply_symm_apply] at h
    exact h.symm.trans (preserves_word r w hf a b aj bj)
  have fixM := pins_unique c (word r) M valid p (fun a _ => pc a)
    (fun a ha b hb => pr a b (hmI a ha) (hmI b hb) (hmJ a ha) (hmJ b hb))
  apply Prod.ext (pc x)
  apply List.map_congr_left
  intro v hv
  have h := pr x v hxI (hmI v hv) hxJ (hmJ v hv)
  rwa [fixM v hv] at h

private def patch (piece : κ → ColorEquiv c d) : ColorEquiv c d where
  map := {
    toFun := fun x => (piece (c x)).map x
    invFun := fun y => (piece (d y)).map.symm y
    left_inv := fun x => by rw [(piece (c x)).color_eq x, Equiv.symm_apply_apply]
    right_inv := fun y => by rw [color_inv (piece (d y)) y, Equiv.apply_symm_apply]
  }
  color_eq := fun x => (piece (c x)).color_eq x

/-- Restrictions to at most s+2 original colors force one global isomorphism,
where s is the excess of the number of vertices over the number of colors. -/
theorem exists_global [Fintype α] [DecidableEq κ]
    (localIso : ∀ J : Finset κ, J.card ≤ Fintype.card α - (univ.image c).card + 2 →
      ∃ e : ColorEquiv c d, Preserves r w e J) :
    ∃ e : ColorEquiv c d, ∀ x y, w (e.map x) (e.map y) = r x y := by
  classical
  let excess := Fintype.card α - (univ.image c).card
  obtain ⟨M, valid, stable, steps, _⟩ := exists_stable c (word r)
  rw [empty_cells_card] at steps
  let seed := M.toFinset.image c
  let core := sampledColors c (word r) M
  have seedSize : seed.card ≤ excess :=
    (card_image_le.trans (List.toFinset_card_le M)).trans (by dsimp [excess]; omega)
  have seedCore : seed ⊆ core := by
    intro k hk
    obtain ⟨v, hv, eq⟩ := mem_image.mp hk
    apply mem_union.mpr
    exact Or.inl (mem_image.mpr ⟨v, hv, eq⟩)
  have coreSize := sampled_colors_budget c (word r) M valid
  rw [empty_cells_card] at coreSize
  change core.card ≤ excess at coreSize
  obtain ⟨star, starGood⟩ := localIso core (by change core.card ≤ excess+2; omega)
  have small (k : κ) : ∃ e : ColorEquiv c d, Preserves r w e (insert k seed) :=
    localIso _ (by have h := card_insert_le k seed; change _ ≤ excess+2; omega)
  let piece (k : κ) := if k ∈ core then star else (small k).choose
  let region (k : κ) := if k ∈ core then core else insert k seed
  have pieceGood (k : κ) : Preserves r w (piece k) (region k) := by
    by_cases h : k ∈ core
    · simpa [piece,region,h] using starGood
    · simpa [piece,region,h] using (small k).choose_spec
  have own (k : κ) : k ∈ region k := by by_cases h : k ∈ core <;> simp [region,h]
  have seedSub (k : κ) : seed ⊆ region k := by
    by_cases h : k ∈ core
    · simpa [region,h] using seedCore
    · simp [region,h]
  have mark {v : α} (hv : v ∈ M) : c v ∈ seed := mem_image_of_mem _ (List.mem_toFinset.mpr hv)
  let F := patch piece
  have against (x y : α) (single : Fixed c (word r) M y) :
      word w (F.map x) (F.map y) = word r x y := by
    let J := insert (c x) (insert (c y) seed)
    have jsize : J.card ≤ excess+2 := by
      have a := card_insert_le (c x) (insert (c y) seed)
      have b := card_insert_le (c y) seed
      dsimp [J]
      omega
    obtain ⟨q, hq⟩ := localIso J jsize
    have jx : c x ∈ J := mem_insert_self ..
    have jy : c y ∈ J := mem_insert_of_mem (mem_insert_self ..)
    have jm (v) (hv : v ∈ M) : c v ∈ J := mem_insert_of_mem (mem_insert_of_mem (mark hv))
    have alignedAt (a : α) (ha : c a ∈ J) :
        profile c (word r) M (q.map.symm (F.map a)) = profile c (word r) M a :=
      aligned r w M valid hq (pieceGood (c a)) jm
        (fun v hv => seedSub (c a) (mark hv)) a ha (own (c a))
    have sy := single _ (alignedAt y jy)
    have ey : F.map y = q.map y := by simpa only [Equiv.apply_symm_apply] using congrArg q.map sy
    let x' := q.map.symm (F.map x)
    have ex : c x' = c x := (color_inv q _).trans (F.color_eq x)
    have constant : word r x' y = word r x y := by
      by_contra bad
      exact stable y single ⟨x', x, alignedAt x jx, bad⟩
    have rel := preserves_word r w hq x' y (ex.symm ▸ jx) jy
    simpa only [x', Equiv.apply_symm_apply, ← ey] using rel.trans constant
  refine ⟨F, fun x y => ?_⟩
  by_cases sy : Fixed c (word r) M y
  · exact congrArg Prod.fst (against x y sy)
  by_cases sx : Fixed c (word r) M x
  · exact congrArg Prod.snd (against y x sx)
  have inCore (v : α) (h : ¬ Fixed c (word r) M v) : c v ∈ core := by
    apply mem_union.mpr
    exact Or.inr (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)
  have hx := inCore x sx
  have hy := inCore y sy
  change w ((piece (c x)).map x) ((piece (c y)).map y) = r x y
  simpa only [piece, ite_eq_left hx, ite_eq_left hy] using starGood x y hx hy

/-- A color-preserving equivalence of whole selected color classes extends across their complement. -/
private theorem extend_restriction (base : ColorEquiv c d) (J : Finset κ)
    (p : ColorEquiv (fun x : {a // c a ∈ J} => c x) (fun y : {b // d b ∈ J} => d y))
    (hp : ∀ x y, w (p.map x).val (p.map y).val = r x.val y.val) :
    ∃ e : ColorEquiv c d, Preserves r w e J := by
  classical
  let outside : {x // c x ∉ J} ≃ {y // d y ∉ J} :=
    base.map.subtypeEquiv fun x => by rw [base.color_eq x]
  let e := ((Equiv.sumCompl (fun x => c x ∈ J)).symm.trans (p.map.sumCongr outside)).trans
    (Equiv.sumCompl (fun y => d y ∈ J))
  have insideMap (x : α) (h : c x ∈ J) : e x = (p.map ⟨x,h⟩).val := by
    simp [e, h]
  have outsideMap (x : α) (h : c x ∉ J) : e x = base.map x := by
    simp [e, h, outside]
  let whole : ColorEquiv c d := {
    map := e
    color_eq := fun x => by
      by_cases h : c x ∈ J
      · rw [insideMap x h]
        exact p.color_eq ⟨x,h⟩
      · rw [outsideMap x h, base.color_eq]
  }
  refine ⟨whole, fun x y hx hy => ?_⟩
  change w (e x) (e y) = r x y
  rw [insideMap x hx, insideMap y hy]
  exact hp ⟨x,hx⟩ ⟨y,hy⟩

/-- A common histogram and isomorphisms of the actual induced restrictions
on every set of at most s+2 named colors determine the whole binary structure. -/
theorem from_restrictions [Fintype α] [Fintype β] [DecidableEq κ]
    (histogram : ∀ k, Fintype.card {x // c x = k} = Fintype.card {y // d y = k})
    (small : ∀ J : Finset κ, J.card ≤ Fintype.card α - (univ.image c).card + 2 →
      ∃ p : ColorEquiv (fun x : {a // c a ∈ J} => c x) (fun y : {b // d b ∈ J} => d y),
        ∀ x y, w (p.map x).val (p.map y).val = r x.val y.val) :
    ∃ e : ColorEquiv c d, ∀ x y, w (e.map x) (e.map y) = r x y := by
  classical
  let perColor (k : κ) : {x // c x = k} ≃ {y // d y = k} :=
    Fintype.equivOfCardEq (histogram k)
  let base : ColorEquiv c d := ⟨Equiv.ofFiberEquiv perColor, Equiv.ofFiberEquiv_map perColor⟩
  apply exists_global r w
  intro J h
  obtain ⟨p, hp⟩ := small J h
  exact extend_restriction r w base J p hp

#print axioms exists_global
#print axioms from_restrictions

end DeckTwins.Restrictions

