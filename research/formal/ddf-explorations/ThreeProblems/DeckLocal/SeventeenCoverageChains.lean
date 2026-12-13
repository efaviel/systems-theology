import DeckLocal.ComponentsOrdinalMinimum
import Mathlib.Data.Fin.Tuple.Reflection

/-! A union of disjoint chains is recognized from its three-point comparisons.
All homogeneous counts let us recover a largest chain even if it exceeds the card size. -/

namespace DeckLocal.SeventeenCoverage

open DeckLocal.Components DeckLocal.Deletion Finset Relation
open scoped Classical

variable {A B I : Type} {r : A → A → Prop} {s : B → B → Prop}

def Together (r : A → A → Prop) (x y : A) : Prop := x=y ∨ r x y ∨ r y x

def ChainComponents (r : A → A → Prop) : Prop := ∀ x y z,Together r x y → Together r y z → Together r x z

private theorem together_map (f : r ↪r s) (x y : A) : Together s (f x) (f y) ↔ Together r x y := by
  simp [Together,f.map_rel_iff]

private theorem together_symm {x y : A} (h : Together r x y) : Together r y x := by
  rcases h with eq|xy|yx
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inr xy)
  · exact Or.inr (Or.inl yx)

theorem chainComponents_transfer [Finite A] [Finite B] {k : ℕ} (counts : CountsThrough k r s)
    (low : 3≤k) (h : ChainComponents r) : ChainComponents s := by
  intro x y z hxy hyz
  by_contra no
  have xz : x≠z := fun eq => no (Or.inl eq)
  have xy : x≠y := fun eq => no (eq ▸ hyz)
  have yz : y≠z := fun eq => no (eq ▸ hxy)
  let g : Fin 3 → B := ![x,y,z]
  let p (i j : Fin 3) := s (g i) (g j)
  have inj : Function.Injective g := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [g,Ne.symm]
  let e : p ↪r s := ⟨⟨g,inj⟩,Iff.rfl⟩
  obtain ⟨f⟩ := (compare_occurrences counts p (by simpa using low)).mpr ⟨e⟩
  have yes := h (f 0) (f 1) (f 2) ((together_map f 0 1).mpr ((together_map e 0 1).mp hxy))
    ((together_map f 1 2).mpr ((together_map e 1 2).mp hyz))
  exact no ((together_map e 0 2).mpr ((together_map f 0 2).mp yes))

private theorem connected_dense (h : ChainComponents r) {S : Set A} (conn : Connected (restrict r S)) :
    Dense (restrict r S) := by
  intro x y different
  have convertWalk {a b : S} (p : EqvGen (restrict r S) a b) : Together r a.val b.val := by
    induction p with
    | rel x y e => exact Or.inr (Or.inl e)
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact together_symm ih
    | trans _ _ _ _ _ hp hq => exact h _ _ _ hp hq
  rcases convertWalk (conn.2 x y) with eq|xy|yx
  · exact (different (Subtype.ext eq)).elim
  · exact Or.inl xy
  · exact Or.inr yx

private theorem common_chain [Finite A] [Finite B] [Fintype I] {p : I → I → Prop}
    (hom : HomogeneousCounts r s) (total : Dense p) : Nonempty (p ↪r r) ↔ Nonempty (p ↪r s) := by
  have eq := hom I p (Or.inl total)
  constructor <;> intro ne
  · exact (Nat.card_pos_iff.mp (eq ▸ (Nat.card_pos_iff.mpr ⟨ne,inferInstance⟩ : 0<Nat.card (p ↪r r)))).1
  · exact (Nat.card_pos_iff.mp (eq.symm ▸ (Nat.card_pos_iff.mpr ⟨ne,inferInstance⟩ : 0<Nat.card (p ↪r s)))).1

private theorem largest_chain_match [Finite A] [Finite B] {k : ℕ} (counts : CountsThrough k r s)
    (hom : HomogeneousCounts r s) (low : 3≤k) (source : ChainComponents r)
    {S : Set A} (connected : Connected (restrict r S))
    (largest : ∀ U : Set A,Connected (restrict r U) → U.ncard≤S.ncard) :
    ∃ T : Set B,matchesCut False False s T ∧ Nonempty (restrict r S ≃r restrict s T) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have target := chainComponents_transfer counts low source
  have limit (Z : Set B) (cz : Connected (restrict s Z)) : Z.ncard≤S.ncard := by
    obtain ⟨f⟩ := (common_chain hom (connected_dense target cz)).mpr ⟨inclusion s Z⟩
    let e := imageIso f
    exact (Nat.card_congr e.toEquiv).trans_le (largest (Set.range f) (connected_iso e cz))
  obtain ⟨g⟩ := (common_chain hom (connected_dense source connected)).mp ⟨inclusion r S⟩
  let iso := imageIso g
  have eq : (Set.range g).ncard=S.ncard := (Nat.card_congr iso.toEquiv).symm
  exact ⟨Set.range g,largest_cut (connected_iso iso connected)
    (fun Z cz => (limit Z cz).trans_eq eq.symm),⟨iso⟩⟩

private theorem chainComponents_restrict (h : ChainComponents r) (S : Set A) :
    ChainComponents (restrict r S) := by
  intro x y z xy yz
  let e := inclusion r S
  exact (together_map e x z).mp (h x.val y.val z.val ((together_map e x y).mpr xy)
    ((together_map e y z).mpr yz))

private theorem homogeneous_strip [Finite A] [Finite B] {S : Set A} {T : Set B} {lr rl : Prop}
    (cut : matchesCut lr rl r S) (matched : matchesCut lr rl s T) (f : restrict r S ≃r restrict s T)
    (hom : HomogeneousCounts r s) : HomogeneousCounts (restrict r Sᶜ) (restrict s Tᶜ) := by
  apply (homogeneous_join_iff (restrict r S) lr rl).mp
  exact homogeneous_congr (cutIso cut).symm
    ((cutIso matched).symm.trans (joinCongr lr rl f.symm (RelIso.refl _))) hom

/-- The competitor is arbitrary and the sizes of the chain components are unrestricted. -/
theorem chain_components_reconstruct [Finite A] [Finite B] {k : ℕ} (counts : CountsThrough k r s)
    (hom : HomogeneousCounts r s) (same : Nat.card A=Nat.card B) (low : 3≤k)
    (source : ChainComponents r) : Nonempty (r ≃r s) := by
  classical
  have recur (m : ℕ) : ∀ (A B : Type) [Finite A] [Finite B]
      (r : A → A → Prop) (s : B → B → Prop), Nat.card A=m → Nat.card B=m →
      CountsThrough k r s → HomogeneousCounts r s → ChainComponents r → Nonempty (r ≃r s) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A B fa fb r s ha hb cs hom src
      by_cases inhabited : Nonempty A
      · let : Nonempty A := inhabited
        obtain ⟨S,cn,largest⟩ := exists_largest r
        obtain ⟨T,matched,⟨f⟩⟩ := largest_chain_match cs hom low src cn largest
        have cut := largest_cut cn largest
        have pos : 0<S.ncard := Nat.card_pos_iff.mpr ⟨cn.1,inferInstance⟩
        have sum := S.ncard_add_ncard_compl
        have dec : Sᶜ.ncard < m := by omega
        have eq : S.ncard=T.ncard := Nat.card_congr f.toEquiv
        have rest : Tᶜ.ncard=Sᶜ.ncard := by rw [Set.ncard_compl,Set.ncard_compl,ha,hb,eq]
        obtain ⟨g⟩ := ih _ dec ↥(Sᶜ : Set A) ↥(Tᶜ : Set B) _ _ rfl rest
          (strip_common cut matched f cs) (homogeneous_strip cut matched f hom) (chainComponents_restrict src Sᶜ)
        exact glue_iso cut matched f g
      · let : IsEmpty A := not_nonempty_iff.mp inhabited
        have zero : Nat.card A=0 := Nat.card_eq_zero.mpr (.inl inferInstance)
        have zb : Nat.card B=0 := by omega
        let : IsEmpty B := not_nonempty_iff.mp fun ne =>
          (Nat.card_pos_iff.mpr ⟨ne,fb⟩).ne' zb
        exact ⟨RelIso.relIsoOfIsEmpty _ _⟩
  exact recur _ A B r s rfl same.symm counts hom source

#print axioms chain_components_reconstruct

end DeckLocal.SeventeenCoverage

