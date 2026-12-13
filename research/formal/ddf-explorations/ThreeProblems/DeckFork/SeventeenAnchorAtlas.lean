import DeckFork.SeventeenAnchorFlags
import DeckLocal.Transfer

/-! Gluing distinct recognizable directed charts. Two names can be read
together when the union of their source charts fits on one card. Visible
edges need only generate the strict source order by transitivity. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

theorem unique_chart {M : Type} [Fintype M] (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool)
    (a : M→Fin n) (ha : ∀ z,IsCopy H r z ↔ z=a) (small : Fintype.card M≤k) :
    ∃ b,∀ z,IsCopy H s z ↔ z=b := by
  obtain ⟨b,hb⟩ := pin_transfer deck hk (bareCopy H) a (unique_pins H a ha) (by simpa using small)
  refine ⟨b,fun z => ?_⟩
  have eq := hb z
  rw [rooted_bareCopy] at eq
  by_cases hz : z=b <;> by_cases copy : IsCopy H s z <;> simp_all

def commonRoom {d : Fin n → ℕ} (A : (x : Fin n) → Fin (d x) → Fin n) (k : ℕ) (x y : Fin n) : Prop :=
  ((univ.image (A x)) ∪ (univ.image (A y))).card ≤ k

def relationBit (r : Fin n → Fin n → Prop) [DecidableRel r] (x y : Fin n) : ℤ := if r x y then 1 else 0

private theorem edge_total (deck : SameDeck r s k) (hk : k≤n) (two : 2≤k) :
    ∑ x,∑ y,relationBit r x y=∑ x,∑ y,relationBit s x y := by
  let P : RootProbe 0 := fun _ _ => 1
  have unit (q : Fin n → Fin n → Prop) [DecidableRel q] (x : Fin n) : atRoot q P x=1 := by
    simp [atRoot,rooted,evalProbe,P]
  exact (by simpa only [unit,mul_one,relationBit] using edgePair_eq deck hk P P (by omega))

/-- An injective order-preserving alignment already reflects comparisons
when both relations have the same ordinary deck. -/
theorem iso_of_mono (deck : SameDeck r s k) (hk : k≤n) (two : 2≤k) (f : Fin n → Fin n)
    (inj : Function.Injective f) (mono : ∀ x y,r x y → s (f x) (f y)) : Nonempty (r ≃r s) := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj)
  have renamed : ∑ x,∑ y,relationBit s (f x) (f y)=∑ x,∑ y,relationBit s x y := calc
    _ = ∑ x,∑ y,relationBit s (f x) y := sum_congr rfl fun x _ => e.sum_comp (relationBit s (f x))
    _ = _ := e.sum_comp (fun z => ∑y,relationBit s z y)
  have total := edge_total deck hk two
  have zero : ∑ x,∑ y,(relationBit s (f x) (f y)-relationBit r x y)=0 := by
    simp only [sum_sub_distrib,renamed,total,sub_self]
  have pos (x y : Fin n) : 0≤relationBit s (f x) (f y)-relationBit r x y := by
    by_cases h : r x y
    · simp [relationBit,h,mono x y h]
    · simp [relationBit,h]; split <;> decide
  have good (x y : Fin n) : relationBit s (f x) (f y)-relationBit r x y=0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun z (_ : z∈univ) =>
      sum_nonneg (fun w (_ : w∈univ) => pos z w))).1 zero x (mem_univ _)
    exact (sum_eq_zero_iff_of_nonneg (fun w (_ : w∈univ) => pos x w)).1 h y (mem_univ _)
  refine ⟨{toEquiv := e,map_rel_iff' := fun {x y} => ⟨?_,mono x y⟩}⟩
  intro h
  have g := good x y
  by_contra bad
  change s (f x) (f y) at h
  simp [relationBit,h,bad] at g

/-- Every vertex receives a recognizable chart and a position in it. A pair
is visible when its charts together fit on a card. Each remaining pair must
be distinguished by a third vertex visible from both ends, unless the two
charts themselves fit. Only a generating set of the directed order must be
visible. All chart data and visibility tests are on the source. -/
theorem atlas_iso (deck : SameDeck r s k) (hk : k≤n) (two : 2≤k)
    (targetTrans : ∀ {x y z},s x y → s y z → s x z)
    (d : Fin n → ℕ) (A : (x : Fin n) → Fin (d x) → Fin n) (p : (x : Fin n) → Fin (d x))
    (name : ∀ x,A x (p x)=x) (small : ∀x,d x≤k) (H : (x : Fin n) → Fin (d x) → Fin (d x) → Bool)
    (unique : ∀ x z,IsCopy (H x) r z ↔ z=A x)
    (separate : ∀x y : Fin n,x≠y → commonRoom A k x y ∨ ∃ z,commonRoom A k x z ∧
      commonRoom A k y z ∧ (¬(r x z ↔ r y z) ∨ ¬(r z x ↔ r z y)))
    (generates : ∀ x y,r x y → Relation.TransGen (fun u v => commonRoom A k u v ∧ r u v) x y) :
    Nonempty (r ≃r s) := by
  classical
  choose B uniq using fun x => unique_chart deck hk (H x) (A x) (unique x) (by simpa using small x)
  let f (x : Fin n) := B x (p x)
  have read (x y : Fin n) (ok : commonRoom A k x y) :
      (f x=f y ↔ x=y) ∧ (s (f x) (f y) ↔ r x y) ∧ (s (f y) (f x) ↔ r y x) := by
    let S := univ.image (A x) ∪ univ.image (A y)
    obtain ⟨e,loc⟩ := DeckLocal.local_perm deck hk S ok
    have lifted (v : Fin n) (incl : ∀ i,A v i∈S) : e ∘ A v = B v := by
      have src := (unique v (A v)).2 rfl
      apply (uniq v _).1
      exact ⟨e.injective.comp src.1,fun i j =>
        (decide_eq_decide.2 (loc _ (incl i) _ (incl j))).trans (src.2 i j)⟩
    have lx (i) : A x i∈S := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have ly (i) : A y i∈S := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have ex : e x=f x := by simpa only [Function.comp_apply,name] using congrFun (lifted x lx) (p x)
    have ey : e y=f y := by simpa only [Function.comp_apply,name] using congrFun (lifted y ly) (p y)
    have xin : x∈S := name x ▸ lx (p x)
    have yin : y∈S := name y ▸ ly (p y)
    rw [←ex,←ey]
    exact ⟨e.injective.eq_iff,loc _ xin _ yin,loc _ yin _ xin⟩
  have inj : Function.Injective f := by
    intro x y eq
    by_contra bad
    rcases separate x y bad with xy|⟨z,xz,yz,side|side⟩
    · exact bad ((read x y xy).1.mp eq)
    · apply side
      simp only [←(read x z xz).2.1,←(read y z yz).2.1,eq]
    · apply side
      simp only [←(read x z xz).2.2,←(read y z yz).2.2,eq]
  apply iso_of_mono deck hk two f inj
  intro x y xy
  have path := generates x y xy
  clear xy
  induction path with
  | single h => exact (read _ _ h.1).2.1.2 h.2
  | tail _ h ih => exact targetTrans ih ((read _ _ h.1).2.1.2 h.2)

#print axioms atlas_iso
end
end DeckFork.SeventeenAnchor

