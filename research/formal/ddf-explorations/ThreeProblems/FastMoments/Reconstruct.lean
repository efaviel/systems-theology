import FastMoments.Observables

namespace FastMoments.Reconstruct

open Finset Chart Four Data Observables
open ThreeProblems.Core ThreeProblems.Core.SmallSource
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

variable {n : ℕ} {r s : Rel n} [DecidableRel r] [DecidableRel s]

private theorem position_pair : ∀ x y : V, x ≠ y → ∃ p : Equiv.Perm V, p 0 = x ∧ p 1 = y := by decide +kernel

private theorem pair_gate (f : Matrix4) (c : V → ℕ) (symm : ∀ i j, f i j = f j i)
    (zero : ∀ i, f i i = 0) :
    pairSum f c (c 2) (c 3) = (f 0 1 : ℤ) *
      (2 * gate (c 0) (c 2) (c 3) * gate (c 1) (c 2) (c 3)) := by
  simp [pairSum,gate,Fin.sum_univ_succ,zero,symm 1 0]
  ring

theorem named (D : Input r s) (l : Labels r V) (m : Labels s V)
    (names : ∀ i, code r l i = code s m i) (x y : V) (ne : x ≠ y)
    (apart : ∀ z, z ≠ x → z ≠ y → code r l z ≠ code r l x ∧ code r l z ≠ code r l y) :
    edge r l x y = edge s m x y := by
  classical
  obtain ⟨p,px,py⟩ := position_pair x y ne
  let u := p.trans l
  let v := p.trans m
  let C := code r u
  have aligned : code s v = C := by funext i; simp only [C,u,v,code_move]; exact (names _).symm
  have eq := gated D u v (C 2) (C 3)
  change pairSum (edge r u) C (C 2) (C 3) = _ at eq
  rw [aligned, pair_gate _ C (edge_symm r u) (edge_zero r u), pair_gate _ C (edge_symm s v) (edge_zero s v)] at eq
  have outside (i : V) (d0 : i ≠ 0) (d1 : i ≠ 1) : C i ≠ C 0 ∧ C i ≠ C 1 := by
    dsimp only [C,u]; simp only [code_move,px,py]
    exact apart (p i) (px ▸ p.injective.ne d0) (py ▸ p.injective.ne d1)
  have h2 := outside 2 (by decide) (by decide)
  have h3 := outside 3 (by decide) (by decide)
  have gate_nz (i : V) (e2 : C i ≠ C 2) (e3 : C i ≠ C 3) : gate (C i) (C 2) (C 3) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast e2)) (sub_ne_zero.mpr (by exact_mod_cast e3))
  have nz := mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0) (gate_nz 0 h2.1.symm h3.1.symm))
    (gate_nz 1 h2.2.symm h3.2.symm)
  have keep : edge r u 0 1 = edge s v 0 1 := by exact_mod_cast mul_right_cancel₀ nz eq
  simpa only [u,v,edge_move,px,py] using keep

private theorem set_types : ∀ T : Finset V, T = ∅ ∨ T = univ ∨
    ∃ i, T = {i} ∨ T = univ.erase i ∨ ∃ j, i ≠ j ∧ T = {i,j} := by decide +kernel

/-- All sixteen attachment masses of four active rows are recovered by a
single simultaneous labeling. This uses the ordinary nine-deck and the
number of active rows. The order among those four rows is unrestricted. -/
theorem column_orbit (D : Input r s) (l : Labels r V) (b : Labels s V) :
    ∃ m : Labels s V, ∀ T, mass r l T = mass s m T := by
  classical
  obtain ⟨p, cp⟩ := colors D l b
  let v := p.trans b
  have same (i : V) : code r l i = code s v i := by simpa only [v,code_move] using cp i
  obtain ⟨q,cq,eq⟩ := Four.rigidity (code r l) (edge r l) (edge s v)
    (edge_symm r l) (edge_symm s v) (edge_zero r l) (edge_zero s v)
    (fun g => by
      funext i
      rw [pack_row _ (edge_symm r l) (edge_zero r l),pack_row _ (edge_symm s v) (edge_zero s v)]
      exact (decode (same (g i))).2.2)
    (fun g i j eq => by
      rw [pack_row _ (edge_symm r l) (edge_zero r l),pack_row _ (edge_symm r l) (edge_zero r l)]
      exact (decode eq).2.2)
    (fun g j hj => by
      have eqj := edges D l v j hj
      rw [← pack_moment _ (edge_symm r l) g,← pack_moment _ (edge_symm s v) g] at eqj
      omega)
    (named D l v same)
  let m := q.trans v
  have c (i : V) : code r l i = code s m i := by
    rw [show m = q.trans v from rfl, code_move]; exact (cq i).trans (same (q i))
  refine ⟨m, fun T => ?_⟩
  rcases set_types T with rfl | rfl | ⟨i, rfl | rfl | ⟨j,ne,rfl⟩⟩
  · exact invariant_mass D l m _ (fun _ => map_empty _)
  · exact invariant_mass D l m _ (fun z => map_univ_equiv z)
  · exact (decode (c i)).1
  · exact (decode (c i)).2.1
  · have h : edge r l i j = edge s m i j := by simpa only [m,edge_move] using eq i j
    simpa only [edge_eq, ne, ite_false] using h

private theorem assemble (l : Labels r V) (m : Labels s V) (h : ∀ T, mass r l T = mass s m T)
    (left : HeightTwo r) (right : HeightTwo s) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  let e := l.symm.trans m
  apply assemble_all e
  · exact fun i j => iff_of_false (fun xy => left _ _ xy j.2) (fun xy => right _ _ xy (e j).2)
  · intro T
    let S := T.map l.symm.toEmbedding
    have maps (R : Rel n) [DecidableRel R] (a : Labels R V) (b : ↥(active r) ≃ ↥(active R))
        (compat : ∀ i, b (l i) = a i) (y : Fin n) :
        allColumn R b y = T ↔ mask R a y = S := by
      constructor
      · intro yes
        ext i
        have bit := Finset.ext_iff.mp yes (l i)
        simpa only [S,mask,mem_filter,mem_univ,true_and,mem_map_equiv,Equiv.symm_symm,
          mem_allColumn,compat] using bit
      · intro yes
        ext x
        obtain ⟨i,rfl⟩ := l.surjective x
        have bit := Finset.ext_iff.mp yes i
        simpa only [S,mask,mem_filter,mem_univ,true_and,mem_map_equiv,Equiv.symm_symm,
          mem_allColumn,compat] using bit
    have lr (y) := maps r l (Equiv.refl _) (fun _ => rfl) y
    have sr (y) := maps s m e (fun i => by simp [e]) y
    simp only [SparseColumns.fiber, SparseColumns.count, lr, sr]
    have counts (R : Rel n) [DecidableRel R] (a : Labels R V) :
        (∑ y, if mask R a y = S then (1 : ℤ) else 0) = (mass R a S : ℤ) := by
      rw [mass, total, Nat.cast_sum]
      apply sum_congr rfl
      intro y _
      by_cases hit : mask R a y = S <;> simp [atom, hit]
    exact (counts r l).trans ((congrArg (fun z : ℕ => (z : ℤ)) (h S)).trans (counts s m).symm)

/-- Four active rows in a height-two relation are fully reconstructible
with their repeated neighborhood columns, even when every degree repeats. -/
theorem height_two (D : Input r s) (left : HeightTwo r) (right : HeightTwo s) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  let l : Labels r V := Fintype.equivOfCardEq (by simp [D.four])
  let b : Labels s V := Fintype.equivOfCardEq (by simp [←D.size,D.four])
  obtain ⟨m,h⟩ := column_orbit D l b
  exact assemble l m h left right

theorem height_two_degree_profile (deck : SameDeck r s 9) (fit : 9 ≤ n)
    (profile : degreeProfile r = degreeProfile s) (four : (active r).card = 4) (left : HeightTwo r) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  have right : HeightTwo s := by
    obtain ⟨e,labels⟩ := DeckLocal.Separation.degree_alignment r s profile
    intro x y hxy liveRow
    have hin : 0 < inDeg s y := Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [(labels z).2] at hin
    obtain ⟨w,hw⟩ := card_pos.mp hin
    apply left w z (mem_filter.mp hw).2
    simpa [active, (labels z).1] using liveRow
  exact height_two ⟨deck,fit,four,card_active profile⟩ left right

#print axioms column_orbit
#print axioms height_two_degree_profile

end FastMoments.Reconstruct
