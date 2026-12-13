import DeckLocal.SeventeenDisconnectedLines

/-! The two endpoint palettes from a common finite set of degree colors. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound

def transposeColors (D : Finset Color) := D.map (Equiv.prodComm ℕ ℕ).toEmbedding

@[simp] theorem mem_transpose {x : Color} {D : Finset Color} : x∈transposeColors D ↔ x.swap∈D := by
  constructor
  · rintro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact hy
  · intro h
    exact mem_map.mpr ⟨x.swap,h,Prod.swap_swap x⟩

@[simp] theorem transpose_twice (D : Finset Color) : transposeColors (transposeColors D)=D := by
  ext x
  simp

def otherAt (t : ℕ) (D : Finset Color) := D.filter fun x => 0<x.1 ∧ x.2=0 ∧ x.1≠t

abbrev otherMin := otherAt 1

def internal (D : Finset Color) := D.filter fun x => 0<x.1 ∧ 0<x.2

theorem internal_transpose (D : Finset Color) : internal (transposeColors D)=transposeColors (internal D) := by
  ext x
  simp [internal,and_comm]

theorem max_group (V : Finset Color) (f : Color → Option ℚ) :
    ∃ c,∀ z,(group V f z).card≤(group V f c).card := by
  by_cases non : V.Nonempty
  · obtain ⟨x,_,hi⟩ := V.exists_max_image (fun x => (group V f (f x)).card) non
    refine ⟨f x,?_⟩
    intro z
    by_cases yes : (group V f z).Nonempty
    · obtain ⟨y,hy⟩ := yes
      obtain ⟨hm,he⟩ := mem_filter.mp hy
      simpa [he] using hi y hm
    · simp [not_nonempty_iff_eq_empty.mp yes]
  · simp [not_nonempty_iff_eq_empty.mp non,group]

theorem group_swap (t : ℕ) (V : Finset Color) (c : Option ℚ) :
    group (transposeColors V) (direction t) c = transposeColors (group V (fun x => direction t x.swap) c) := by
  ext x
  simp [group]

theorem extremal_lines (t : ℕ) (D : Finset Color) (c : Option ℚ)
    (hi : ∀ z,(group (internal D) (direction t) z).card≤(group (internal D) (direction t) c).card) :
    ∃ L : List Line,
      L.length ≤ max (max (otherAt t D).card (group (internal D) (direction t) c).card)
        (((otherAt t D).card+(internal D).card+1)/2) ∧
      value L (t,0)≠0 ∧ ∀ x∈D,0<x.1 → x≠(t,0) → value L x=0 := by
  let P := otherAt t D
  let V := internal D
  let d := max (max P.card (group V (direction t) c).card) ((P.card+V.card+1)/2)
  have zero : (t,0)∉P∪V := by simp [P,V,otherAt,internal]
  have total : (P∪V).card≤2*d := by
    have := card_union_le P V
    dsimp [d]
    omega
  have bound (z : Option ℚ) : (group (P∪V) (direction t) z).card≤d := by
    cases z with
    | none =>
      have sub : group (P∪V) (direction t) none ⊆ P := by
        intro x hx
        obtain ⟨isin,dir⟩ := mem_filter.mp hx
        rcases mem_union.mp isin with p|v
        · exact p
        · have pos := (mem_filter.mp v).2.2
          simp [direction,pos.ne'] at dir
      have one := card_le_card sub
      dsimp [d]
      omega
    | some z =>
      have sub : group (P∪V) (direction t) (some z) ⊆ group V (direction t) (some z) := by
        intro x hx
        obtain ⟨isin,dir⟩ := mem_filter.mp hx
        rcases mem_union.mp isin with p|v
        · have eq := (mem_filter.mp p).2.2.1
          simp [direction,eq] at dir
        · exact mem_filter.mpr ⟨v,dir⟩
      have one := (card_le_card sub).trans (hi _)
      exact one.trans ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨L,len,live,cov⟩ := line_cover _ t d zero total bound
  refine ⟨L,len,live,?_⟩
  intro x hx pos neq
  apply cov
  by_cases h : x.2=0
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,pos,h,fun eq => neq (Prod.ext eq h)⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,pos,Nat.pos_of_ne_zero h⟩)

structure PlanAt (t : ℕ) (D : Finset Color) (population budget : ℕ) where
  lines : List Line
  size : lines.length+min population (otherAt t (transposeColors D)).card ≤ budget
  live : value lines (t,0) ≠ 0
  clear : ∀ x∈D,0<x.1 → x≠(t,0) → value lines x=0

/-- Every degree palette satisfying the vertex count admits a choice of
direction within the half-size budget. -/
theorem choose_plan_at (t : ℕ) (ht : 0<t) (D : Finset Color)
    (base : ∀ x ∈ internal D, x.1+x.2≠t) {l u n : ℕ} (hl : 0<l) (hu : 0<u)
    (total : (otherAt t D).card+(otherAt t (transposeColors D)).card+(internal D).card+l+u≤n) :
    Nonempty (PlanAt t D l (n/2)) ∨ Nonempty (PlanAt t (transposeColors D) u (n/2)) := by
  let V := internal D
  let f := direction t
  let g := fun x : Color => direction t x.swap
  obtain ⟨a,ha⟩ := max_group V f
  obtain ⟨b,hb⟩ := max_group V g
  let X := group V f a
  let Y := group V g b
  have xs : X⊆V := filter_subset .. 
  have ys : Y⊆V := filter_subset .. 
  have overlap : (X∩Y).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xf,xg⟩ := mem_inter.mp hx
    obtain ⟨yf,yg⟩ := mem_inter.mp hy
    obtain ⟨_,xp,xq⟩ := mem_filter.mp (xs xf)
    obtain ⟨_,yp,yq⟩ := mem_filter.mp (xs yf)
    exact direction_pair_injective ht xp xq yp yq (base x (xs xf))
      ((mem_filter.mp xf).2.trans (mem_filter.mp yf).2.symm)
      ((mem_filter.mp xg).2.trans (mem_filter.mp yg).2.symm)
  have cross : X.card+Y.card≤V.card+1 := by
    have := card_union_add_card_inter X Y
    have := card_le_card (union_subset xs ys)
    omega
  rcases endpoint_budget hl hu total (card_le_card xs) (card_le_card ys) cross with ca|cb
  · obtain ⟨L,le,live,clear⟩ := extremal_lines t D a ha
    exact Or.inl ⟨⟨L,(Nat.add_le_add_right le _).trans ca,live,clear⟩⟩
  · have sg (z : Option ℚ) :
        (group (internal (transposeColors D)) f z).card=(group V g z).card := by
      rw [internal_transpose]
      dsimp [V,g,f]
      rw [group_swap,transposeColors,card_map]
    obtain ⟨L,le,live,clear⟩ := extremal_lines t (transposeColors D) b (fun z => (sg z).le.trans ((hb z).trans (sg b).symm.le))
    have vsize : (internal (transposeColors D)).card=V.card := by rw [internal_transpose,transposeColors,card_map]
    change L.length ≤ max (max (otherAt t (transposeColors D)).card (group (internal (transposeColors D)) f b).card)
      (((otherAt t (transposeColors D)).card+(internal (transposeColors D)).card+1)/2) at le
    rw [sg,vsize] at le
    refine Or.inr ⟨⟨L,?_,live,clear⟩⟩
    rw [transpose_twice]
    exact (Nat.add_le_add_right le _).trans cb

abbrev Plan := PlanAt 1

theorem choose_plan (D : Finset Color) {l u n : ℕ} (hl : 0<l) (hu : 0<u)
    (total : (otherMin D).card+(otherMin (transposeColors D)).card+(internal D).card+l+u≤n) :
    Nonempty (Plan D l (n/2)) ∨ Nonempty (Plan (transposeColors D) u (n/2)) := by
  apply choose_plan_at 1 (by decide) D _ hl hu total
  intro x hx
  obtain ⟨_,a,b⟩ := mem_filter.mp hx
  omega

#print axioms choose_plan_at
#print axioms choose_plan

end DeckLocal.Seventeen
