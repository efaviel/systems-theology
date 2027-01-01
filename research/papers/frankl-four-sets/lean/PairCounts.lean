import PairLift

namespace Paper7Threshold.Pairs
open Ordered

noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} (p : Prefix n) (G : Blocks (n-4))

abbrev Anchor (p : Prefix n) := ↥(anchors p)
abbrev Tip (p : Prefix n) := ↥(tips p)
abbrev Old (n : ℕ) := Fin (n-4)

def hit (x y : Fin n) (s : Labels n) : ℕ := if x ∈ s ∧ y ∈ s then 1 else 0

theorem countSum (H : Blocks n) (x y : Fin n) :
    pairCount H x y = ∑ s ∈ H, hit x y s := by
  unfold pairCount hit
  rw [←Finset.sum_filter]
  simp

def spoke (p : Prefix n) (t : Tip p) (i : Old n) :=
  arm p (t.val,tailLabel p i)

theorem sumSplit (f : Labels n → ℕ) :
    ∑ s ∈ make p G, f s =
    (f (support p) + ∑ t : Tip p, ∑ i : Old n, f (spoke p t i)) +
    ∑ s ∈ G, f (tailSet p s) := by
  have dis : Disjoint (front p) (G.map (tailSet p)) := by
    apply Finset.disjoint_left.mpr
    intro s hf ht
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨b,hb,hs⟩ := (frontMem.mp hf).2.2
    exact Finset.disjoint_left.mp (tailAway p t) hs (Finset.mem_union_right _ hb)
  have missing : support p ∉ (tags p).image (arm p) := by
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    have no := Finset.mem_compl.mp (Finset.mem_product.mp hz).2
    apply no
    rw [←he]
    exact Finset.mem_insert_self _ _
  have inj : Set.InjOn (arm p) (tags p) := by
    apply Finset.card_image_iff.mp
    have h := frontSize p
    rw [allArms,Finset.card_insert_of_notMem missing] at h
    have eq : (tags p).card = 2*(n-4) := by
      rw [tags,Finset.card_product,tipCard,Finset.card_compl,Fintype.card_fin,supportCard]
    omega
  have hu : Finset.univ.map (tailLabel p) = (support p)ᶜ := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact (tailEquiv p i).property
    · intro h
      obtain ⟨i,e⟩ := (tailEquiv p).surjective ⟨x,h⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val e⟩
  rw [make,Finset.sum_union dis,Finset.sum_map,allArms,Finset.sum_insert missing,
      Finset.sum_image inj,tags,Finset.sum_product]
  congr 2
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [← hu,Finset.sum_map]
  rfl

theorem anchorOn (a : Anchor p) : a.val ∈ support p :=
  Finset.mem_union_left _ a.property

theorem tipOn (b : Tip p) : b.val ∈ support p :=
  Finset.mem_union_right _ b.property

theorem oldOff (i : Old n) : tailLabel p i ∉ support p :=
  Finset.mem_compl.mp (tailEquiv p i).property

theorem anchorOffTail (a : Anchor p) (s : Labels (n-4)) : a.val ∉ tailSet p s :=
  fun h => Finset.disjoint_left.mp (tailAway p s) h (anchorOn p a)

theorem tipOffTail (b : Tip p) (s : Labels (n-4)) : b.val ∉ tailSet p s :=
  fun h => Finset.disjoint_left.mp (tailAway p s) h (tipOn p b)

theorem oldOnTail (i : Old n) (s : Labels (n-4)) :
    tailLabel p i ∈ tailSet p s ↔ i ∈ s := Finset.mem_map' _

theorem anchorSpoke (a : Anchor p) (t : Tip p) (i : Old n) : a.val ∈ spoke p t i :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a.property)

theorem tipSpoke (b t : Tip p) (i : Old n) : b.val ∈ spoke p t i ↔ b = t := by
  have h : b.val ≠ tailLabel p i := fun eq => oldOff p i (eq ▸ tipOn p b)
  simp [spoke,arm,h,away p b.property]

theorem oldSpoke (i : Old n) (t : Tip p) (j : Old n) :
    tailLabel p i ∈ spoke p t j ↔ i = j := by
  have a : tailLabel p i ∉ anchors p := fun h => oldOff p i (Finset.mem_union_left _ h)
  have b : tailLabel p i ≠ t.val := fun eq => oldOff p i (eq.symm ▸ tipOn p t)
  simp [spoke,arm,a,b]

theorem aa (a b : Anchor p) :
    pairCount (make p G) a.val b.val = 1 + 2*(n-4) := by
  rw [countSum,sumSplit]
  simp [hit,anchorOn,anchorSpoke,anchorOffTail,Tip,Old,tipCard]

theorem atip (a : Anchor p) (b : Tip p) :
    pairCount (make p G) a.val b.val = 1 + (n-4) := by
  rw [countSum,sumSplit]
  simp [hit,anchorOn,tipOn,anchorSpoke,tipSpoke,anchorOffTail,Old]

theorem ao (a : Anchor p) (i : Old n) :
    pairCount (make p G) a.val (tailLabel p i) = 2 := by
  rw [countSum,sumSplit]
  simp [hit,anchorSpoke,oldSpoke,oldOff,anchorOffTail,Tip,tipCard]

theorem tt (a b : Tip p) (ne : a ≠ b) :
    pairCount (make p G) a.val b.val = 1 := by
  have no (t : Tip p) : ¬(a = t ∧ b = t) := fun h => ne (h.1.trans h.2.symm)
  rw [countSum,sumSplit]
  simp [hit,tipOn,tipSpoke,no,tipOffTail]

theorem toOld (b : Tip p) (i : Old n) :
    pairCount (make p G) b.val (tailLabel p i) = 1 := by
  rw [countSum,sumSplit]
  simp [hit,tipSpoke,oldSpoke,oldOff,tipOffTail,ite_and]

theorem oo (i j : Old n) (ne : i ≠ j) :
    pairCount (make p G) (tailLabel p i) (tailLabel p j) = pairCount G i j := by
  have no (k : Old n) : ¬(i = k ∧ j = k) := fun h => ne (h.1.trans h.2.symm)
  rw [countSum,sumSplit,countSum]
  simp [hit,oldSpoke,oldOff,oldOnTail,no]


/-- Each unordered pair contributes twice to the ordered sum. -/
def mark (H : Blocks n) (x y : Fin n) :=
  if x ≠ y ∧ pairCount H x y = 2 then 1 else 0

def p2 (H : Blocks n) := (∑ x, ∑ y, mark H x y) / 2

theorem markSymm (H : Blocks n) (x y : Fin n) : mark H x y = mark H y x := by
  have count : pairCount H x y = pairCount H y x := by
    unfold pairCount
    simp only [and_comm]
  by_cases e : x = y
  · subst y
    rfl
  · have rev : y ≠ x := fun h => e h.symm
    simp [mark,e,rev,count]

theorem splitLabels (f : Fin n → ℕ) :
    ∑ x, f x = (∑ a : Anchor p, f a.val) +
       ((∑ b : Tip p, f b.val) + ∑ i : Old n, f (tailLabel p i)) := by
  rw [←(place p).sum_comp f]
  unfold Pieces
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

theorem p2Lift :
    p2 (make p G) = p2 G + 2*(n-4) + (if n-4 = 1 then 4 else 0) := by
  have hAA (a b : Anchor p) : mark (make p G) a.val b.val = 0 := by
    unfold mark
    rw [aa]
    split <;> omega
  have hAT (a : Anchor p) (b : Tip p) :
      mark (make p G) a.val b.val = if n-4 = 1 then 1 else 0 := by
    have ne : a.val ≠ b.val := fun eq => away p b.property (eq ▸ a.property)
    unfold mark
    rw [atip]
    split_ifs <;> omega
  have hTA (b : Tip p) (a : Anchor p) :
      mark (make p G) b.val a.val = if n-4 = 1 then 1 else 0 :=
    (markSymm _ _ _).trans (hAT a b)
  have hAO (a : Anchor p) (i : Old n) : mark (make p G) a.val (tailLabel p i) = 1 := by
    have ne : a.val ≠ tailLabel p i := fun eq => oldOff p i (eq ▸ anchorOn p a)
    simp [mark,ne,ao]
  have hOA (i : Old n) (a : Anchor p) : mark (make p G) (tailLabel p i) a.val = 1 :=
    (markSymm _ _ _).trans (hAO a i)
  have hTT (a b : Tip p) : mark (make p G) a.val b.val = 0 := by
    by_cases e : a = b
    · subst b; simp [mark]
    · simp [mark,tt p G a b e]
  have hTO (b : Tip p) (i : Old n) : mark (make p G) b.val (tailLabel p i) = 0 := by
    simp [mark,toOld]
  have hOT (i : Old n) (b : Tip p) : mark (make p G) (tailLabel p i) b.val = 0 :=
    (markSymm _ _ _).trans (hTO b i)
  have hOO (i j : Old n) :
      mark (make p G) (tailLabel p i) (tailLabel p j) = mark G i j := by
    by_cases e : i = j
    · subst j; simp [mark]
    · simp [mark,oo p G i j e]
  unfold p2
  simp_rw [splitLabels p,hAA,hAT,hTA,hAO,hOA,hTT,hTO,hOT,hOO]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Anchor, Tip, Old, Fintype.card_coe, Fintype.card_fin, anchorCard, tipCard]
  split_ifs <;> omega

theorem invariant (hn : 6 ≤ n) :
    4*(p2 (make p G) : ℤ) - (n:ℤ)*((n:ℤ)-4) =
    4*(p2 G : ℤ) - ((n:ℤ)-4)*((n:ℤ)-8) := by
  rw [p2Lift,ite_eq_right (show ¬n-4=1 by omega)]
  push_cast
  rw [show ((n-4 : ℕ):ℤ) = (n:ℤ)-4 by omega]
  ring

#print axioms p2Lift
#print axioms invariant
#print axioms aa
#print axioms atip
#print axioms ao
#print axioms tt
#print axioms toOld
#print axioms oo

end
end Paper7Threshold.Pairs
