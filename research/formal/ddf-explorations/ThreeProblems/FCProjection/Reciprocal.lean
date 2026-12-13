import FCProjection.Pattern0001
import FCProjection.Pattern0002
import FCAsym.SingletonOrdering
import FCDual.Embedding

/-!
# Reciprocal extensions of two triples

Two disjoint triples of degree at least three can have at most four
mutual singleton extensions in a family with a deficient extension.
-/

namespace FCProjection

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual Finset FCAsym

variable {n : ℕ} {G : Family (Fin n)}

private theorem exclude6 (bad : HasDeficientExtension G)
    (a b c d e f : Fin n) (distinct : [a,b,c,d,e,f].Nodup)
    (h0 : {a, b, c, d} ∈ G)
    (h1 : {a, b, c, e} ∈ G)
    (h2 : {a, b, c, f} ∈ G)
    (h3 : {a, d, e, f} ∈ G)
    (h4 : {b, d, e, f} ∈ G)
    (h5 : {c, d, e, f} ∈ G) : False := by
  let f : Fin 6 → Fin n := ![a,b,c,d,e,f]
  have inj : Function.Injective f := by
    intro i j eq
    have distinct' := distinct
    simp only [List.nodup_cons, List.mem_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, not_or] at distinct'
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let e : Fin 6 ↪ Fin n := ⟨f, inj⟩
  apply Pattern0001.positive (pullback_deficient e ?_ bad)
  intro s hs
  obtain ⟨mask,hm,rfl⟩ := mem_maskFamily.mp hs
  simp only [Pattern0001.generators, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show maskSet 6 15 = {0,1,2,3} by decide +kernel]
    simpa [e, f] using h0
  · rw [show maskSet 6 23 = {0,1,2,4} by decide +kernel]
    simpa [e, f] using h1
  · rw [show maskSet 6 39 = {0,1,2,5} by decide +kernel]
    simpa [e, f] using h2
  · rw [show maskSet 6 57 = {0,3,4,5} by decide +kernel]
    simpa [e, f] using h3
  · rw [show maskSet 6 58 = {1,3,4,5} by decide +kernel]
    simpa [e, f] using h4
  · rw [show maskSet 6 60 = {2,3,4,5} by decide +kernel]
    simpa [e, f] using h5

private theorem exclude7 (bad : HasDeficientExtension G)
    (a b c d e f g : Fin n) (distinct : [a,b,c,d,e,f,g].Nodup)
    (h0 : {a, b, c, d} ∈ G)
    (h1 : {a, b, c, e} ∈ G)
    (h2 : {a, b, c, g} ∈ G)
    (h3 : {a, d, e, f} ∈ G)
    (h4 : {b, d, e, f} ∈ G)
    (h5 : {c, d, e, f} ∈ G) : False := by
  let f : Fin 7 → Fin n := ![a,b,c,d,e,f,g]
  have inj : Function.Injective f := by
    intro i j eq
    have distinct' := distinct
    simp only [List.nodup_cons, List.mem_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, not_or] at distinct'
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let e : Fin 7 ↪ Fin n := ⟨f, inj⟩
  apply Pattern0002.positive (pullback_deficient e ?_ bad)
  intro s hs
  obtain ⟨mask,hm,rfl⟩ := mem_maskFamily.mp hs
  simp only [Pattern0002.generators, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show maskSet 7 15 = {0,1,2,3} by decide +kernel]
    simpa [e, f] using h0
  · rw [show maskSet 7 23 = {0,1,2,4} by decide +kernel]
    simpa [e, f] using h1
  · rw [show maskSet 7 71 = {0,1,2,6} by decide +kernel]
    simpa [e, f] using h2
  · rw [show maskSet 7 57 = {0,3,4,5} by decide +kernel]
    simpa [e, f] using h3
  · rw [show maskSet 7 58 = {1,3,4,5} by decide +kernel]
    simpa [e, f] using h4
  · rw [show maskSet 7 60 = {2,3,4,5} by decide +kernel]
    simpa [e, f] using h5

private theorem blocked (bad : HasDeficientExtension G) {A B : Finset (Fin n)}
    (hA : A.card = 3) (hB : B.card = 3) (apart : Disjoint A B)
    (high : 3 ≤ (leafSet G A).card) (full : A ⊆ leafSet G B)
    (two : 2 ≤ ((leafSet G A) ∩ B).card) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,Aeq⟩ := card_eq_three.mp hA
  obtain ⟨d,hd,e,he,hde⟩ := one_lt_card.mp two
  obtain ⟨hda,hdB⟩ := mem_inter.mp hd
  obtain ⟨hea,heB⟩ := mem_inter.mp he
  have short : ({d,e} : Finset (Fin n)).card < 3 := Nat.lt_succ_of_le card_le_two
  obtain ⟨f,hf⟩ := sdiff_nonempty_of_card_lt_card (t := B) (short.trans_eq hB.symm)
  obtain ⟨hfB,hfn⟩ := mem_sdiff.mp hf
  have hdf : d ≠ f := fun eq => hfn (by simp [eq])
  have hef : e ≠ f := fun eq => hfn (by simp [eq])
  have Beq : B = {d,e,f} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      have hx' : x = d ∨ x = e ∨ x = f := by simpa using hx
      rcases hx' with rfl | rfl | rfl <;> assumption
    · rw [hB]
      simp [Finset.card_insert_of_notMem, hde,hdf,hef]
  obtain ⟨g,hg⟩ := sdiff_nonempty_of_card_lt_card (t := leafSet G A) (short.trans_le high)
  obtain ⟨hga,hgn⟩ := mem_sdiff.mp hg
  have hfl (x) (hx : x ∈ A) := (mem_filter.mp (full hx)).2.2
  have hpl (x) (hx : x ∈ leafSet G A) := (mem_filter.mp hx).2.2
  have ng : g ∉ A := (mem_filter.mp hga).2.1
  have diff (x) (hx : x ∈ A) (y) (hy : y ∈ B) : x ≠ y :=
    fun eq => Finset.disjoint_left.mp apart hx (eq ▸ hy)
  have ds : [a,b,c,d,e,f].Nodup := by
    have hx (x) (hx : x ∈ ({a,b,c} : Finset _)) (y) (hy : y ∈ ({d,e,f} : Finset _)) : x ≠ y :=
      diff _ (Aeq ▸ hx) _ (Beq ▸ hy)
    simp_all
  have hfull := show ∀ x ∈ ({a,b,c} : Finset _), insert x ({d,e,f} : Finset _) ∈ G by
    simpa only [Aeq, Beq] using hfl
  have partD := hpl d hda
  have partE := hpl e hea
  have partG := hpl g hga
  have rotate (x : Fin n) : insert x A = {a,b,c,x} := by
    ext z
    simp only [Aeq, mem_insert, mem_singleton]
    tauto
  rw [rotate] at partD partE partG
  by_cases eq : g = f
  · subst g
    exact exclude6 bad a b c d e f ds partD partE partG
      (hfull a (by simp)) (hfull b (by simp)) (hfull c (by simp))
  · have gdiff : g ≠ a ∧ g ≠ b ∧ g ≠ c := by simpa [Aeq] using ng
    have gde : g ≠ d ∧ g ≠ e := by simpa using hgn
    have ds' : [a,b,c,d,e,f,g].Nodup := by
      rw [show [a,b,c,d,e,f,g] = [a,b,c,d,e,f] ++ [g] by rfl, List.nodup_append]
      simp_all [ne_comm]
    exact exclude7 bad a b c d e f g ds' partD partE partG
      (hfull a (by simp)) (hfull b (by simp)) (hfull c (by simp))

private theorem card_three_full {X Y : Finset (Fin n)} (s : Y.card = 3)
    (h : 3 ≤ (X ∩ Y).card) : Y ⊆ X := by
  have eq := eq_of_subset_of_card_le (inter_subset_right : X ∩ Y ⊆ Y) (s ▸ h)
  exact eq ▸ inter_subset_left

/-- All triples of degree at least three, including overlapping triples. -/
theorem reciprocal_bound (bad : HasDeficientExtension G) {A B : Finset (Fin n)}
    (hA : A.card = 3) (hB : B.card = 3)
    (hda : 3 ≤ (leafSet G A).card) (hdb : 3 ≤ (leafSet G B).card) :
    ((leafSet G A) ∩ B).card + ((leafSet G B) ∩ A).card ≤ 4 := by
  have ab := (card_le_card (inter_subset_right : (leafSet G A) ∩ B ⊆ B)).trans_eq hB
  have ba := (card_le_card (inter_subset_right : (leafSet G B) ∩ A ⊆ A)).trans_eq hA
  by_contra! h
  have branch {X Y : Finset (Fin n)} (hx : X.card = 3) (hy : Y.card = 3)
      (hd : 3 ≤ (leafSet G X).card) (big : 3 ≤ ((leafSet G Y) ∩ X).card)
      (two : 2 ≤ ((leafSet G X) ∩ Y).card) : False := by
    have full := card_three_full hx big
    have apart : Disjoint X Y := Finset.disjoint_left.mpr (fun _ h => (mem_filter.mp (full h)).2.1)
    exact blocked bad hx hy apart hd full two
  by_cases big : 3 ≤ ((leafSet G B) ∩ A).card
  · exact branch hA hB hda big (by omega)
  · exact branch hB hA hdb (by omega) (by omega)

#print axioms reciprocal_bound

end FCProjection
