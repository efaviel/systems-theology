import DeckLocal.IdealPalette
import DeckLocal.CardCount

/-! Recovering target degrees on selected edges by affine interpolation. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

structure Line where
  c : ℤ
  a : ℤ
  b : ℤ

def Line.eval (f : Line) (x : Color) : ℤ := f.c+f.a*x.1+f.b*x.2

def Line.source (f : Line) : Affine := ⟨f.c,f.a,f.b,0,0⟩

def value (L : List Line) (x : Color) : ℤ := (L.map (fun f => f.eval x)).prod

def selected {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (o : Color) :
    Finset (Fin n × Fin n) := univ.filter fun e => r e.1 e.2 ∧ color r e.1=o

private def targetFactor : Affine := ⟨0,0,0,0,1⟩

private theorem weight_line (L : List Line) (j : ℕ) (x y : Color) :
    weight (L.map Line.source ++ List.replicate j targetFactor) x y = value L x*(y.2:ℤ)^j := by
  simp [weight,value,Line.source,Affine.eval,Line.eval,targetFactor,List.map_map,Function.comp_def]

private theorem selected_pairing {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (o : Color) (L : List Line) (clear : ∀ x y,r x y → color r x≠o → value L (color r x)=0)
    (j : ℕ) :
    pairing r (fun x y => value L x*(y.2:ℤ)^j) =
      value L o * ∑ e∈selected r o, (inDeg r e.2 : ℤ)^j := by
  simp only [pairing,selected,mul_sum,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases xy : r x y
  · by_cases col : color r x=o
    · simp [xy,col]
      exact Or.inl rfl
    · simp [xy,col,clear x y xy col]
  · simp [xy]

/-- Given lines separating a designated source color from the other sources,
the remaining card budget measures powers of the targets' incoming degrees. -/
theorem selected_powers {k n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : SameDeck r s k) (hkn : k≤n) (hn : 0<n) (o : Color) (L : List Line)
    (live : value L o≠0)
    (ar : ∀ x y,r x y → color r x≠o → value L (color r x)=0)
    (as' : ∀ x y,s x y → color s x≠o → value L (color s x)=0) (j : ℕ)
    (budget : L.length+j+2≤k) :
    (∑ e∈selected r o, (inDeg r e.2 : ℤ)^j) = ∑ e∈selected s o, (inDeg s e.2 : ℤ)^j := by
  have obs := pairing_list hn (L.map Line.source ++ List.replicate j targetFactor)
    (by simpa using budget) (fun t ht => DeckLocal.sameDeck_down hd hkn ht)
  have wt : weight (L.map Line.source ++ List.replicate j targetFactor) =
      fun x y => value L x*(y.2:ℤ)^j := funext fun x => funext fun y => weight_line L j x y
  rw [wt,selected_pairing r o L ar,selected_pairing s o L as'] at obs
  exact mul_left_cancel₀ live obs

/-- The full multiset is determined once the available degree reaches either
the population size or one less than the number of possible target degrees. -/
theorem different_functions_bounded {A B : Type} [Fintype A] [Fintype B]
    (X : Finset A) (Y : Finset B) (f : A → ℕ) (g : B → ℕ) (D : Finset ℕ)
    (sizes : X.card=Y.card) (hx : ∀ x∈X,f x∈D) (hy : ∀ y∈Y,g y∈D)
    (moments : ∀ j ≤ min X.card (D.card-1), (∑ x∈X, (f x:ℤ)^j) = ∑ y∈Y, (g y:ℤ)^j) :
    X.val.map f=Y.val.map g := by
  classical
  let Xt := X.map (Function.Embedding.inl : A ↪ A ⊕ B)
  let Yt := Y.map (Function.Embedding.inr : B ↪ A ⊕ B)
  let d := Sum.elim f g
  have a (x) (h : x∈Xt) : d x∈D := by
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact hx _ hv
  have b (y) (h : y∈Yt) : d y∈D := by
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact hy _ hv
  have eqn := Ideal.matched_bounded Xt Yt d D (by simpa [Xt,Yt] using sizes) a b (fun j hj => by
    simpa [Ideal.powers,Xt,Yt,d] using moments j (by simpa [Xt] using hj))
  simpa [Xt,Yt,d,Multiset.map_map,Function.comp_def] using eqn

theorem target_degrees_eq {k n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : SameDeck r s k) (hkn : k≤n) (hn : 0<n) (o : Color) (L : List Line)
    (live : value L o≠0)
    (ar : ∀ x y,r x y → color r x≠o → value L (color r x)=0)
    (as' : ∀ x y,s x y → color s x≠o → value L (color s x)=0)
    (D : Finset ℕ)
    (hr : ∀ e∈selected r o,inDeg r e.2∈D) (hs : ∀ e∈selected s o,inDeg s e.2∈D)
    (budget : L.length+min (selected r o).card (D.card-1)+2≤k) :
    (selected r o).val.map (fun e => inDeg r e.2) = (selected s o).val.map (fun e => inDeg s e.2) := by
  have powers := selected_powers hd hkn hn o L live ar as'
  have zero := powers 0 (by omega)
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one] at zero
  apply different_functions_bounded _ _ _ _ D (by exact_mod_cast zero) hr hs
  intro j hj
  exact powers j (by omega)

#print axioms target_degrees_eq

end DeckLocal.Seventeen
