import DeckLocal.Transfer

/-! A single ordinary directed deck determines equality-aware tuple weights
and exact multiplicities of labelled induced embeddings. -/

namespace DeckLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

set_option maxHeartbeats 2000000

variable {ι : Type*} [Fintype ι]
variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

private abbrev Weight (ι : Type*) := (ι → ι → Bool) → (ι → ι → Bool) → ℕ

private def supp {α : Type*} [DecidableEq α] (f : ι → α) : Finset α := univ.image f

private def value {α : Type*} [DecidableEq α] (W : Weight ι)
    (q : α → α → Prop) [DecidableRel q] (f : ι → α) : ℕ :=
  W (fun i j => decide (f i = f j)) (fun i j => decide (q (f i) (f j)))

private noncomputable def tuples (ι : Type*) [Fintype ι] (m t : ℕ) : Finset (ι → Fin m) := by
  classical exact univ.filter (fun f => (supp f).card = t)

private noncomputable def inside (W : Weight ι) (q : Fin n → Fin n → Prop)
    [DecidableRel q] (t : ℕ) (U : Finset (Fin n)) : ℕ := by
  classical exact ∑ f ∈ (tuples ι n t).filter (fun f => supp f ⊆ U), value W q f

private def matrixValue (W : Weight ι) (M : List (List Bool)) (f : ι → Fin k) : ℕ :=
  W (fun i j => decide (f i = f j))
    (fun i j => (M.getD (f i).val []).getD (f j).val false)

private theorem equiv_supp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → β) (f : ι → α) :
    supp (g ∘ f) = (supp f).image g := by
  simp [supp,Finset.image_image,Function.comp_def]

private theorem matrix_inside (W : Weight ι) (q : Fin n → Fin n → Prop)
    [DecidableRel q] (t : ℕ) (l : List (Fin n)) (hn : l.Nodup) (hk : l.length = k) :
    (∑ f ∈ tuples ι k t, matrixValue W (cardMatrix q l) f) =
      inside W q t l.toFinset := by
  classical
  subst k
  unfold inside
  have membership (f : ι → Fin l.length) :
      (l.get ∘ f) ∈ (tuples ι n t).filter (fun g => supp g ⊆ l.toFinset) ↔
        f ∈ tuples ι l.length t := by
    have sub : supp (l.get ∘ f) ⊆ l.toFinset := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (l.get_mem _)
    have card : (supp (l.get ∘ f)).card = (supp f).card := by
      rw [equiv_supp,Finset.card_image_of_injective _ hn.injective_get]
    simp only [tuples,Finset.mem_filter,Finset.mem_univ,true_and,card,sub,and_true]
  apply Finset.sum_bij (fun f _ => l.get ∘ f)
  · exact fun f hf => (membership f).mpr hf
  · intro f _ g _ eq
    exact funext fun i => hn.injective_get (congrFun eq i)
  · intro g hg
    have sub := (Finset.mem_filter.mp hg).2
    have pre (i) : ∃ j, l.get j = g i := List.mem_iff_get.mp (List.mem_toFinset.mp
      (sub (Finset.mem_image_of_mem g (Finset.mem_univ i))))
    choose f hf using pre
    have eq : l.get ∘ f = g := funext hf
    exact ⟨f,(membership f).mp (by simpa only [eq] using hg),eq⟩
  · intro f _
    unfold matrixValue value
    congr 1
    · funext i j
      exact decide_eq_decide.mpr hn.injective_get.eq_iff.symm
    · funext i j
      simp [cardMatrix]

private theorem sum_cards (k : ℕ) (F : Finset (Fin n) → ℕ) :
    ((eventCards n k).map (fun l => F l.toFinset)).sum =
      ∑ U ∈ (univ : Finset (Fin n)).powersetCard k, F U := by
  let u : Finset (Fin n) := univ
  change _ = ((u.powersetCard k).val.map F).sum
  have hu := Finset.map_val_val_powersetCard u k
  calc
    _ = ((u.val.powersetCard k).map (fun S => F S.toFinset)).sum := by
      simp only [u,Finset.val_univ_fin,Multiset.powersetCard_coe,Multiset.map_coe,
        Multiset.sum_coe,eventCards,List.map_map,Function.comp_def]
      rfl
    _ = _ := by rw [← hu,Multiset.map_map]; simp

private theorem inside_agrees (hd : SameDeck r s k) (W : Weight ι) (t : ℕ) :
    ∑ U ∈ univ.powersetCard k, inside W r t U =
      ∑ U ∈ univ.powersetCard k, inside W s t U := by
  classical
  obtain ⟨f,g,hf,hg,hm⟩ := hd
  let V := fun M => ∑ z ∈ tuples ι k t, matrixValue W M z
  have align (q : Fin n → Fin n → Prop) [DecidableRel q]
      (p : List (Fin n) → List (Fin n)) (hp : ∀ l, (p l).Perm l) :
      ((eventCards n k).map (fun l => V (cardMatrix q (p l)))).sum =
        ∑ U ∈ univ.powersetCard k, inside W q t U := by
    rw [← sum_cards]
    congr 1
    apply List.map_congr_left
    intro l h
    obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp h
    have nodup := ((List.pairwise_lt_finRange n).sublist sub).nodup
    have eq : (p l).toFinset = l.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      exact (hp l).mem_iff
    exact (matrix_inside W q t (p l) ((hp l).nodup_iff.mpr nodup)
      ((hp l).length_eq.trans len)).trans (congrArg (inside W q t) eq)
  have eq := (hm.map V).sum_eq
  simp only [List.map_map,Function.comp_def] at eq
  exact (align r f hf).symm.trans (eq.trans (align s g hg))

private theorem extension_sum (W : Weight ι) (q : Fin n → Fin n → Prop)
    [DecidableRel q] {t : ℕ} (ht : t ≤ k) :
    ∑ U ∈ univ.powersetCard k, inside W q t U =
      (n-t).choose (k-t) * ∑ f ∈ tuples ι n t, value W q f := by
  classical
  let U : Finset (Fin n) := univ
  calc
    _ = ∑ S ∈ U.powersetCard k, ∑ f ∈ tuples ι n t,
        if supp f ⊆ S then value W q f else 0 := by
      simp only [inside,Finset.sum_filter,U]
    _ = ∑ f ∈ tuples ι n t, ∑ S ∈ (U.powersetCard k).filter (supp f ⊆ ·),
        value W q f := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ = ∑ f ∈ tuples ι n t, (n-t).choose (k-t) * value W q f := by
      apply Finset.sum_congr rfl
      intro f hf
      have he : (supp f).card = t := (Finset.mem_filter.mp hf).2
      rw [Finset.sum_const,smul_eq_mul,
        Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by simpa only [he] using ht),he]
      simp
    _ = _ := (Finset.mul_sum ..).symm

open scoped Classical in
/-- Equality and directed adjacency are observed on every ordered tuple.
When some tuple entries coincide, its number of extensions to a k-card is
computed using the number of distinct vertices in the tuple. -/
theorem allMapWeight_eq (h : SameDeck r s k) (hkn : k ≤ n)
    (W : (ι → ι → Bool) → (ι → ι → Bool) → ℕ) (hι : Fintype.card ι ≤ k) :
    (∑ f : ι → Fin n, W (fun i j => decide (f i = f j)) (fun i j => decide (r (f i) (f j)))) =
      ∑ f : ι → Fin n, W (fun i j => decide (f i = f j)) (fun i j => decide (s (f i) (f j))) := by
  classical
  have total (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ f : ι → Fin n, value W q f) =
        ∑ t ∈ range (k+1), ∑ f ∈ tuples ι n t, value W q f := by
    have bounds (f : ι → Fin n) (_ : f ∈ (univ : Finset (ι → Fin n))) :
        (supp f).card ∈ range (k+1) := by
      apply Finset.mem_range.mpr
      have hc : (supp f).card ≤ Fintype.card ι := by
        simpa only [supp,Finset.card_univ] using (Finset.card_image_le (s := univ) (f := f))
      exact Nat.lt_succ_of_le (hc.trans hι)
    exact (Finset.sum_fiberwise_of_maps_to bounds (value W q)).symm
  change (∑ f : ι → Fin n, value W r f) = ∑ f : ι → Fin n, value W s f
  rw [total,total]
  apply Finset.sum_congr rfl
  intro t ht
  have he : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have eq := inside_agrees h W t
  rw [extension_sum W r he,extension_sum W s he] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) eq

/-- The same ordinary k-deck determines arbitrary full-matrix weights on
labelled injective maps. -/
theorem embeddingWeight_eq (h : SameDeck r s k) (hkn : k ≤ n)
    (W : (ι → ι → Bool) → ℕ) (hι : Fintype.card ι ≤ k) :
    (∑ e : ι ↪ Fin n, W (fun i j => decide (r (e i) (e j)))) =
      ∑ e : ι ↪ Fin n, W (fun i j => decide (s (e i) (e j))) := by
  classical
  let V : Weight ι := fun E A => if ∀ i j, E i j = true → i = j then W A else 0
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ f : ι → Fin n, V (fun i j => decide (f i = f j)) (fun i j => decide (q (f i) (f j)))) =
        ∑ e : ι ↪ Fin n, W (fun i j => decide (q (e i) (e j))) := by
    let F := fun f : ι → Fin n => W (fun i j => decide (q (f i) (f j)))
    have cond (f : ι → Fin n) : (∀ i j, decide (f i = f j) = true → i = j) ↔ Function.Injective f := by
      simp only [decide_eq_true_eq]
      exact ⟨fun hf _ _ => hf _ _,fun hf _ _ => @hf _ _⟩
    calc
      _ = ∑ f : ι → Fin n, if Function.Injective f then F f else 0 := by simp only [V,cond,F]
      _ = ∑ f : {f : ι → Fin n // Function.Injective f}, F f.val := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp) F
      _ = _ := Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding ι (Fin n)) _ _ (fun _ => rfl)
  exact (one r).symm.trans ((allMapWeight_eq h hkn V hι).trans (one s))

/-- Number of labelled embeddings preserving and reflecting the full relation. -/
noncomputable def patternCount {α β : Type*} (p : α → α → Prop) (q : β → β → Prop) : ℕ :=
  Nat.card (p ↪r q)

private def relEquiv {α β : Type*} (p : α → α → Prop) (q : β → β → Prop) :
    (p ↪r q) ≃ {e : α ↪ β // ∀ i j, q (e i) (e j) ↔ p i j} where
  toFun f := ⟨f.toEmbedding,fun _ _ => f.map_rel_iff⟩
  invFun e := ⟨e.val,fun {_ _} => e.property _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact equality of the count of every labelled induced pattern of size at most k. -/
theorem patternCount_eq (h : SameDeck r s k) (hkn : k ≤ n) (p : ι → ι → Prop)
    (hι : Fintype.card ι ≤ k) : patternCount p r = patternCount p s := by
  classical
  let W := fun A : ι → ι → Bool => if ∀ i j, (A i j = true ↔ p i j) then 1 else 0
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] :
      patternCount p q = ∑ e : ι ↪ Fin n, W (fun i j => decide (q (e i) (e j))) := by
    rw [patternCount,Nat.card_congr (relEquiv p q),Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [W,Finset.sum_boole]
  exact (one r).trans ((embeddingWeight_eq h hkn W hι).trans (one s).symm)


private abbrev RawMatrix := List (List Bool)

private def listMatrix {α : Type*} (q : α → α → Bool) (l : List α) : RawMatrix :=
  l.map fun x => l.map fun y => q x y

private def orbit {α : Type*} (q : α → α → Bool) (l : List α) : Finset RawMatrix :=
  (l.permutations.map (listMatrix q)).toFinset

private theorem orbit_perm {α : Type*} (q : α → α → Bool) {l m : List α} (h : l.Perm m) :
    orbit q l = orbit q m := by
  ext M
  simp only [orbit,List.mem_toFinset,List.mem_map,List.mem_permutations]
  exact ⟨fun ⟨p,hp,hm⟩ => ⟨p,hp.trans h,hm⟩,fun ⟨p,hp,hm⟩ => ⟨p,hp.trans h.symm,hm⟩⟩

private theorem orbit_map {α β : Type*} (q : β → β → Bool) (e : α → β) (l : List α) :
    orbit (fun x y => q (e x) (e y)) l = orbit q (l.map e) := by
  unfold orbit
  rw [← List.map_permutations,List.map_map]
  simp [listMatrix,List.map_map,Function.comp_def]
  rfl

private noncomputable def representative (V : Finset RawMatrix) : RawMatrix :=
  if h : V.Nonempty then Classical.choose h else []

private theorem has_representative {α : Type*} (q : α → α → Bool) (l : List α) :
    ∃ m, m.Perm l ∧ listMatrix q m = representative (orbit q l) := by
  have ne : (orbit q l).Nonempty :=
    ⟨listMatrix q l,List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,List.mem_permutations.mpr (List.Perm.refl l),rfl⟩)⟩
  have hm : representative (orbit q l) ∈ orbit q l := by
    simp only [representative,dite_eq_left ne]
    exact Classical.choose_spec ne
  obtain ⟨m,hp,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact ⟨m,List.mem_permutations.mp hp,eq⟩

private noncomputable def orderList {α : Type*} (q : α → α → Bool) (l : List α) :=
  Classical.choose (has_representative q l)

private theorem ordered_perm {α : Type*} (q : α → α → Bool) (l : List α) :
    (orderList q l).Perm l := (Classical.choose_spec (has_representative q l)).1

private theorem ordered_matrix {α : Type*} (q : α → α → Bool) (l : List α) :
    listMatrix q (orderList q l) = representative (orbit q l) :=
  (Classical.choose_spec (has_representative q l)).2

private noncomputable def classWeight (j : ℕ) (M : RawMatrix) : Weight (Fin j) :=
  fun _ A => if representative (orbit A (List.finRange j)) = M then 1 else 0

private noncomputable def labelings (j : ℕ) := (tuples (Fin j) j j).card

private theorem labelings_pos (j : ℕ) : 0 < labelings j := by
  let : DecidableEq (Fin j) := fun a b => Classical.propDecidable (a = b)
  apply Finset.card_pos.mpr
  refine ⟨id,?_⟩
  apply Finset.mem_filter.mpr
  constructor
  · exact @Finset.mem_univ _ _ id
  · simp [supp]

private theorem permute_full {j : ℕ} (f : Fin j → Fin j) (hf : f ∈ tuples (Fin j) j j) :
    ((List.finRange j).map f).Perm (List.finRange j) := by
  have hc : (supp f).card = j := (Finset.mem_filter.mp hf).2
  have cover : supp f = univ := Finset.eq_univ_of_card _ (by simpa using hc)
  have onto : Function.Surjective f := by
    intro y
    have mem : y ∈ supp f := by rw [cover]; exact Finset.mem_univ y
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
    exact ⟨i,hi⟩
  exact Equiv.Perm.map_finRange_perm (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩)

private theorem full_weight (q : Fin n → Fin n → Prop) [DecidableRel q] (l : List (Fin n))
    (M : RawMatrix) (f : Fin l.length → Fin l.length) (hf : f ∈ tuples (Fin l.length) l.length l.length) :
    matrixValue (classWeight l.length M) (cardMatrix q l) f =
      if representative (orbit (fun x y => decide (q x y)) l) = M then 1 else 0 := by
  have p : ((List.finRange l.length).map (l.get ∘ f)).Perm l := by
    rw [← List.map_map]
    simpa only [List.map_get_finRange] using (permute_full f hf).map l.get
  have entries (i j : Fin l.length) :
      ((cardMatrix q l).getD (f i).val []).getD (f j).val false = decide (q (l.get (f i)) (l.get (f j))) := by
    simp [cardMatrix]
  simp only [matrixValue,classWeight,entries]
  have eq := (orbit_map (fun x y => decide (q x y)) (l.get ∘ f) (List.finRange l.length)).trans (orbit_perm _ p)
  simpa only [Function.comp_apply] using congrArg (fun O => if representative O = M then 1 else 0) eq

private theorem local_class (q : Fin n → Fin n → Prop) [DecidableRel q] {j : ℕ}
    (l : List (Fin n)) (hn : l.Nodup) (hl : l.length = j) (M : RawMatrix) :
    inside (classWeight j M) q j l.toFinset =
      if representative (orbit (fun x y => decide (q x y)) l) = M then labelings j else 0 := by
  subst j
  rw [← matrix_inside (classWeight l.length M) q l.length l hn rfl]
  rw [Finset.sum_congr rfl (fun f hf => full_weight q l M f hf)]
  by_cases h : representative (orbit (fun x y => decide (q x y)) l) = M <;> simp [h,labelings]

private theorem count_weight {α : Type*} (L : List α) (F : α → RawMatrix) (M : RawMatrix) (c : ℕ) :
    (L.map (fun x => if F x = M then c else 0)).sum = c * (L.map F).count M := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases h : F x = M
    · simp [h,ih,Nat.mul_add,Nat.add_comm]
    · simp [h,ih]

private theorem class_sum (q : Fin n → Fin n → Prop) [DecidableRel q] (j : ℕ) (M : RawMatrix) :
    (∑ S ∈ univ.powersetCard j, inside (classWeight j M) q j S) =
      labelings j * ((eventCards n j).map (fun l =>
        representative (orbit (fun x y => decide (q x y)) l))).count M := by
  rw [← sum_cards,← count_weight]
  congr 1
  apply List.map_congr_left
  intro l hl
  obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hl
  exact local_class q l (((List.pairwise_lt_finRange n).sublist sub).nodup) len M

private theorem class_counts (h : SameDeck r s k) (hkn : k ≤ n) {j : ℕ} (hj : j ≤ k)
    (M : RawMatrix) :
    ((eventCards n j).map (fun l => representative (orbit (fun x y => decide (r x y)) l))).count M =
      ((eventCards n j).map (fun l => representative (orbit (fun x y => decide (s x y)) l))).count M := by
  let W := classWeight j M
  have large := inside_agrees h W j
  rw [extension_sum W r hj,extension_sum W s hj] at large
  have full := Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) large
  have small (q : Fin n → Fin n → Prop) [DecidableRel q] :
      ∑ S ∈ univ.powersetCard j, inside W q j S = ∑ f ∈ tuples (Fin j) n j, value W q f := by
    rw [extension_sum W q (le_refl j)]
    simp
  have eq := (small r).trans (full.trans (small s).symm)
  change (∑ S ∈ univ.powersetCard j, inside (classWeight j M) r j S) =
    ∑ S ∈ univ.powersetCard j, inside (classWeight j M) s j S at eq
  rw [class_sum,class_sum] at eq
  exact Nat.eq_of_mul_eq_mul_left (labelings_pos j) eq

/-- A single ordinary k-deck determines every smaller ordinary deck, with
the smaller decks expressed in the original list-permutation representation. -/
theorem sameDeck_down (h : SameDeck r s k) (hkn : k ≤ n) {j : ℕ} (hj : j ≤ k) :
    SameDeck r s j := by
  let R := fun x y => decide (r x y)
  let S := fun x y => decide (s x y)
  refine ⟨orderList R,orderList S,ordered_perm R,ordered_perm S,List.perm_iff_count.mpr ?_⟩
  intro M
  change ((eventCards n j).map (fun l => listMatrix R (orderList R l))).count M =
    ((eventCards n j).map (fun l => listMatrix S (orderList S l))).count M
  simp_rw [ordered_matrix]
  exact class_counts h hkn hj M

#print axioms sameDeck_down

#print axioms allMapWeight_eq
#print axioms embeddingWeight_eq
#print axioms patternCount_eq

end DeckLocal
