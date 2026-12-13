import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
import Mathlib.Data.Fintype.CardEmbedding

/-! The ordinary directed k-deck determines mixed binomial degree moments.
Ordered stars may have a common predecessor and successor in an arbitrary
relation. Grouping them by their actual support size gives a uniform
number of extensions to a k-card in each stratum. -/

namespace ThreeProblems.DeckDegrees

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

set_option maxHeartbeats 1400000

private abbrev Label (a b : ℕ) := Option (Fin a ⊕ Fin b)

private def valid {α : Type*} (r : α → α → Prop) {a b : ℕ} (f : Label a b → α) : Prop :=
  (∀ i, r (f (some (.inl i))) (f none)) ∧
  (∀ j, r (f none) (f (some (.inr j)))) ∧
  Function.Injective (fun i => f (some (.inl i))) ∧
  Function.Injective (fun j => f (some (.inr j)))

private noncomputable def stars {α : Type*} [Fintype α] (r : α → α → Prop) (a b : ℕ) :
    Finset (Label a b → α) := by classical exact univ.filter (valid r)

private def supp {α : Type*} [DecidableEq α] {a b : ℕ} (f : Label a b → α) :=
  univ.image f

private noncomputable def stratum {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) (a b t : ℕ) :=
  (stars r a b).filter (fun f => (supp f).card = t)

private noncomputable def localStars {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) (a b t : ℕ) (S : Finset α) :=
  (stratum r a b t).filter (fun f => supp f ⊆ S)

private theorem mem_stratum {α : Type*} [Fintype α] [DecidableEq α] {r : α → α → Prop}
    {a b t : ℕ} {f : Label a b → α} :
    f ∈ stratum r a b t ↔ valid r f ∧ (supp f).card = t := by
  classical
  simp [stratum,stars]

private theorem mapped_valid {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : α → β) (hi : Function.Injective e) (hr : ∀ x y, s (e x) (e y) ↔ r x y)
    {a b : ℕ} (f : Label a b → α) : valid s (e ∘ f) ↔ valid r f := by
  unfold valid
  simp only [Function.comp_apply,hr]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (hi.of_comp_iff _) (hi.of_comp_iff _)

private theorem mapped_supp {α β : Type*} [DecidableEq α] [DecidableEq β]
    {a b : ℕ} (e : α → β) (f : Label a b → α) :
    supp (e ∘ f) = (supp f).image e := by
  simp [supp,Finset.image_image,Function.comp_def]

private theorem getD_map {α β : Type*} (l : List α) (f : α → β) (d : β)
    (i : Fin l.length) : (l.map f).getD i.val d = f (l.get i) := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map]
  rfl

private def matrixRel (k : ℕ) (M : List (List Bool)) (i j : Fin k) : Prop :=
  (M.getD i.val []).getD j.val false = true

private theorem matrix_count {n k a b t : ℕ} (r : Fin n → Fin n → Prop)
    [DecidableRel r] (l : List (Fin n)) (hn : l.Nodup) (hl : l.length = k) :
    (stratum (matrixRel k (cardMatrix r l)) a b t).card =
      (localStars r a b t l.toFinset).card := by
  classical
  subst k
  have rel (i j : Fin l.length) : r (l.get i) (l.get j) ↔ matrixRel l.length (cardMatrix r l) i j := by
    simp [matrixRel,cardMatrix]
  have equiv (f : Label a b → Fin l.length) :
      (l.get ∘ f) ∈ localStars r a b t l.toFinset ↔
        f ∈ stratum (matrixRel l.length (cardMatrix r l)) a b t := by
    have sub : supp (l.get ∘ f) ⊆ l.toFinset := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (l.get_mem _)
    rw [localStars,Finset.mem_filter,and_iff_left sub,mem_stratum,mem_stratum,
      mapped_valid l.get hn.injective_get rel,mapped_supp,Finset.card_image_of_injective _ hn.injective_get]
  apply Finset.card_bij (fun f _ => l.get ∘ f)
  · exact fun f hf => (equiv f).mpr hf
  · intro f _ g _ he
    exact funext fun i => hn.injective_get (congrFun he i)
  · intro g hg
    have sub := (Finset.mem_filter.mp hg).2
    have pre (u) : ∃ i, l.get i = g u := List.mem_iff_get.mp (List.mem_toFinset.mp
      (sub (Finset.mem_image_of_mem g (Finset.mem_univ u))))
    choose f hf using pre
    have eq : l.get ∘ f = g := funext hf
    exact ⟨f,(equiv f).mp (eq ▸ hg),eq⟩

private theorem sum_cards {n : ℕ} (k : ℕ) (F : Finset (Fin n) → ℕ) :
    ((eventCards n k).map (fun l => F l.toFinset)).sum =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, F S := by
  let u : Finset (Fin n) := univ
  change _ = ((u.powersetCard k).val.map F).sum
  have hu := Finset.map_val_val_powersetCard u k
  calc
    _ = ((u.val.powersetCard k).map (fun S => F S.toFinset)).sum := by
      simp only [u, Finset.val_univ_fin, Multiset.powersetCard_coe, Multiset.map_coe,
        Multiset.sum_coe, eventCards, List.map_map, Function.comp_def]
      rfl
    _ = _ := by rw [← hu,Multiset.map_map]; simp

private theorem local_agrees {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (hd : SameDeck r s k) (a b t : ℕ) :
    ∑ S ∈ univ.powersetCard k, (localStars r a b t S).card =
      ∑ S ∈ univ.powersetCard k, (localStars s a b t S).card := by
  obtain ⟨f,g,hf,hg,hm⟩ := hd
  let W := fun M => (stratum (matrixRel k M) a b t).card
  have align (q : Fin n → Fin n → Prop) [DecidableRel q]
      (p : List (Fin n) → List (Fin n)) (hp : ∀ l, (p l).Perm l) :
      ((eventCards n k).map (fun l => W (cardMatrix q (p l)))).sum =
        ∑ S ∈ univ.powersetCard k, (localStars q a b t S).card := by
    rw [← sum_cards]
    congr 1
    apply List.map_congr_left
    intro l h
    obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp h
    have nodup := ((List.pairwise_lt_finRange n).sublist sub).nodup
    have subsetEq : (p l).toFinset = l.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      exact (hp l).mem_iff
    exact (matrix_count q (p l) ((hp l).nodup_iff.mpr nodup) ((hp l).length_eq.trans len)).trans
      (congrArg (fun S => (localStars q a b t S).card) subsetEq)
  have h := (hm.map W).sum_eq
  simp only [List.map_map,Function.comp_def] at h
  exact (align r f hf).symm.trans (h.trans (align s g hg))

private theorem count_extensions {n k t : ℕ} (r : Fin n → Fin n → Prop)
    (a b : ℕ) (ht : t ≤ k) :
    ∑ S ∈ univ.powersetCard k, (localStars r a b t S).card =
      (stratum r a b t).card * (n-t).choose (k-t) := by
  classical
  let U : Finset (Fin n) := univ
  let A := stratum r a b t
  calc
    _ = ∑ S ∈ U.powersetCard k, ∑ f ∈ A, if supp f ⊆ S then 1 else 0 := by
      simp [U,A,localStars,Finset.sum_boole]
    _ = ∑ f ∈ A, ((U.powersetCard k).filter (supp f ⊆ ·)).card := by
      rw [Finset.sum_comm]
      simp [Finset.sum_boole]
    _ = ∑ _f ∈ A, (n-t).choose (k-t) := by
      apply Finset.sum_congr rfl
      intro f hf
      have he := (mem_stratum.mp hf).2
      rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (he ▸ ht),he]
      simp
    _ = _ := by simp [A]

private theorem star_card_agrees {n k a b : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (hd : SameDeck r s k) (hk : k ≤ n) (hab : a+b+1 ≤ k) :
    (stars r a b).card = (stars s a b).card := by
  classical
  have total (q : Fin n → Fin n → Prop) : (stars q a b).card =
      ∑ t ∈ range (k+1), (stratum q a b t).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro f _
    have h : (supp f).card ≤ a+b+1 := by
      simpa [supp,Label] using (Finset.card_image_le (s := univ) (f := f))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.trans hab))
  rw [total,total]
  apply Finset.sum_congr rfl
  intro t ht
  have he : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have eq := local_agrees hd a b t
  rw [count_extensions r a b he,count_extensions s a b he] at eq
  exact Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (by omega)) eq

private def markEquiv {n a b : ℕ} (r : Fin n → Fin n → Prop) :
    {f : Label a b → Fin n // valid r f} ≃
      Σ x : Fin n, (Fin a ↪ {y // r y x}) × (Fin b ↪ {y // r x y}) where
  toFun f := ⟨f.1 none,
    ⟨fun i => ⟨f.1 (some (.inl i)),f.2.1 i⟩,
      fun _ _ e => f.2.2.2.1 (congrArg Subtype.val e)⟩,
    ⟨fun j => ⟨f.1 (some (.inr j)),f.2.2.1 j⟩,
      fun _ _ e => f.2.2.2.2 (congrArg Subtype.val e)⟩⟩
  invFun p := ⟨fun
    | none => p.1
    | some (.inl i) => (p.2.1 i).val
    | some (.inr j) => (p.2.2 j).val,
    fun i => (p.2.1 i).property, fun j => (p.2.2 j).property,
    fun _ _ e => p.2.1.injective (Subtype.ext e),
    fun _ _ e => p.2.2.injective (Subtype.ext e)⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    rcases i with _ | (i | j) <;> rfl
  right_inv p := by rcases p with ⟨x,l,u⟩; rfl

/-- The mixed binomial moment for predecessor and successor counts. -/
def starMoment {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (a b : ℕ) : ℕ :=
  ∑ x, (inDeg r x).choose a * (outDeg r x).choose b

private theorem ordered_count {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (a b : ℕ) :
    (stars r a b).card = (a.factorial*b.factorial) * starMoment r a b := by
  classical
  have eq := Fintype.card_congr (markEquiv (a:=a) (b:=b) r)
  rw [Fintype.card_subtype] at eq
  change (stars r a b).card = _ at eq
  rw [eq,Fintype.card_sigma,starMoment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_subtype,Nat.descFactorial_eq_factorial_mul_choose,inDeg,outDeg]
  ring

/-- A single ordinary k-deck determines all mixed binomial degree moments of degree below k. -/
theorem starMoment_of_sameDeck {n k a b : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (h : SameDeck r s k) (hk : k ≤ n)
    (hab : a+b+1 ≤ k) : starMoment r a b = starMoment s a b := by
  have eq := star_card_agrees h hk hab
  rw [ordered_count,ordered_count] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) eq

#print axioms starMoment_of_sameDeck

end ThreeProblems.DeckDegrees
