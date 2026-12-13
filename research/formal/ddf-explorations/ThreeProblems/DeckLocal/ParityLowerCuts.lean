import DeckLocal.ParityLowerTransport

/-! # The exact number of tail events that meets every one-level prefix swap -/

namespace DeckLocal.ParityLower
open DeckParity Finset

variable {t L n : ℕ} (E : Tail t L ↪ Fin n)

/-- An arm ending just before the row is eligible and has no event to occupy. -/
def vacant (S : Finset (Fin n)) (g : ℕ) : Finset (Fin t) :=
  univ.filter (fun i => g ≤ L + i.val ∧ ∀ h : g < L + i.val, E ⟨(g,i),h⟩ ∉ S)

theorem mem_vacant {S : Finset (Fin n)} {g : ℕ} {i : Fin t} :
    i ∈ vacant E S g ↔ g ≤ L + i.val ∧ ∀ h : g < L + i.val, E ⟨(g,i),h⟩ ∉ S := by
  simp [vacant]

def gaps (S : Finset (Fin n)) : Finset ℕ :=
  (range (L+t)).filter (fun g => 1 < (vacant E S g).card)

def cutoff (t L : ℕ) := (t-1)*L + t*(t-1)/2

theorem has_gap (ht : 0 < t) (S : Finset (Fin n)) (hs : S.card < cutoff t L) :
    (gaps E S).Nonempty := by
  classical
  let : Finite (Tail t L) := Finite.of_injective E E.injective
  let : Fintype (Tail t L) := Fintype.ofFinite _
  by_contra hn
  have small (g : ℕ) (hg : g < L+t) : (vacant E S g).card ≤ 1 := by
    by_contra! bad
    exact hn ⟨g, mem_filter.mpr ⟨mem_range.mpr hg,bad⟩⟩
  have absent (p : Tail t L) (hp : E p ∉ S) : p.val.2 ∈ vacant E S p.val.1 := by
    apply (mem_vacant E).2
    exact ⟨p.property.le,fun _ => hp⟩
  have before (p : Tail t L) (hp : E p ∉ S) : p.val.1 < L := by
    by_contra! late
    have plen := p.property
    have labelLt := p.val.2.isLt
    let i : Fin t := ⟨p.val.1-L, by omega⟩
    have terminal : p.val.1 = L+i.val := by dsimp [i]; omega
    have hi : i ∈ vacant E S p.val.1 :=
      (mem_vacant E).2 ⟨terminal.le,fun h => (Nat.lt_irrefl _ (terminal ▸ h)).elim⟩
    have eq := card_le_one_iff.mp (small p.val.1 (by omega)) hi (absent p hp)
    have := congrArg Fin.val eq
    omega
  let missing := univ.filter fun p : Tail t L => E p ∉ S
  have miss : missing.card ≤ L := by
    calc
      missing.card ≤ (range L).card := by
        apply card_le_card_of_injOn (fun p : Tail t L => p.val.1)
        · intro p hp
          exact mem_range.mpr (before p (mem_filter.mp hp).2)
        · intro p hp q hq eq
          change p.val.1 = q.val.1 at eq
          have pp := (mem_filter.mp hp).2
          have qq := (mem_filter.mp hq).2
          have qa := absent q qq
          rw [← eq] at qa
          have qi := card_le_one_iff.mp (small p.val.1 (by have := before p pp; omega))
            (absent p pp) qa
          exact Subtype.ext (Prod.ext eq qi)
      _ = L := card_range L
  have present : (univ.filter fun p : Tail t L => E p ∈ S).card ≤ S.card := by
    apply card_le_card_of_injOn E
    · exact fun _ hp => (mem_filter.mp hp).2
    · exact E.injective.injOn
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Tail t L)))
    (fun p => E p ∈ S)
  change _ + missing.card = _ at split
  rw [card_univ, ← Nat.card_eq_fintype_card, tail_count] at split
  have mul : (t-1)*L+L=t*L := by rw [← Nat.succ_mul, show (t-1).succ=t by omega]
  unfold cutoff at hs
  omega

namespace Cut
variable (c : Cut t L)

noncomputable def rowPerm (g : ℕ) : Equiv.Perm (Fin t) :=
  if g < c.pos then c.switch else Equiv.refl _

private theorem lengths (g : ℕ) (i : Fin t) :
    (g ≤ L+(c.rowPerm g i).val ↔ g ≤ L+i.val) ∧
    (g < L+(c.rowPerm g i).val ↔ g < L+i.val) := by
  by_cases early : g < c.pos
  · rw [rowPerm, ite_eq_left early]
    by_cases h : i = c.left
    · subst i
      rw [switch, Equiv.swap_apply_left]
      exact ⟨iff_of_true (early.trans_le c.right_long).le (early.trans_le c.left_long).le,
        iff_of_true (early.trans_le c.right_long) (early.trans_le c.left_long)⟩
    by_cases h' : i = c.right
    · subst i
      rw [switch, Equiv.swap_apply_right]
      exact ⟨iff_of_true (early.trans_le c.left_long).le (early.trans_le c.right_long).le,
        iff_of_true (early.trans_le c.left_long) (early.trans_le c.right_long)⟩
    rw [switch, Equiv.swap_apply_of_ne_of_ne h h']
    exact ⟨Iff.rfl,Iff.rfl⟩
  · simp [rowPerm,early]

variable {E} (φ : Equiv.Perm (Fin n)) (acts : ∀ p : Tail t L, φ (E p) = E (c.onTail p))
include acts

theorem vacant_image (S : Finset (Fin n)) (g : ℕ) :
    vacant E (S.image φ) g = (vacant E S g).image (c.rowPerm g) := by
  ext j
  obtain ⟨i,rfl⟩ := (c.rowPerm g).surjective j
  rw [mem_vacant, mem_image]
  have mem : (∃ j ∈ vacant E S g, c.rowPerm g j = c.rowPerm g i) ↔ i ∈ vacant E S g := by
    simp [(c.rowPerm g).injective.eq_iff]
  rw [mem, mem_vacant, (c.lengths g i).1]
  apply and_congr_right
  intro _
  have event (hi : g < L + i.val) (hj : g < L+(c.rowPerm g i).val) :
      φ (E ⟨(g,i),hi⟩) = E ⟨(g,c.rowPerm g i),hj⟩ := by
    rw [acts]
    apply congrArg E
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · by_cases h : g < c.pos <;> simp [label,rowPerm,h]
  constructor
  · intro h hi he
    have hj := (c.lengths g i).2.mpr hi
    exact h hj (mem_image.mpr ⟨_,he,event hi hj⟩)
  · intro h hj he
    have hi := (c.lengths g i).2.mp hj
    obtain ⟨x,hx,eq⟩ := mem_image.mp he
    exact h hi ((φ.injective (eq.trans (event hi hj).symm)) ▸ hx)

theorem gaps_image (S : Finset (Fin n)) :
    gaps E (S.image φ) = gaps E S := by
  ext g
  simp only [gaps, mem_filter, c.vacant_image φ acts S g,
    card_image_of_injective _ (c.rowPerm g).injective]

theorem cut_row_image (S : Finset (Fin n)) :
    vacant E (S.image φ) c.pos = vacant E S c.pos := by
  rw [c.vacant_image φ acts]
  simp [rowPerm]

end Cut
end DeckLocal.ParityLower
