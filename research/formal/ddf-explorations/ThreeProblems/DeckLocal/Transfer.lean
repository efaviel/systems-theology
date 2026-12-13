import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-! Local induced copies extracted from a single ordinary directed deck. -/

namespace DeckLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

theorem sameDeck_symm (h : SameDeck r s k) : SameDeck s r k := by
  obtain ⟨f,g,hf,hg,hm⟩ := h
  exact ⟨g,f,hg,hf,hm.symm⟩

private theorem sorted_card (U : Finset (Fin n)) (hu : U.card = k) :
    U.sort (· ≤ ·) ∈ eventCards n k := by
  apply List.mem_sublistsLen.mpr
  refine ⟨List.sublist_of_subperm_of_pairwise ?_ (U.pairwise_sort (· ≤ ·))
    ((List.pairwise_lt_finRange n).imp le_of_lt),by simpa using hu⟩
  exact (U.sort_nodup _).subperm (fun x _ => List.mem_finRange x)

private theorem matrix_entry (q : Fin n → Fin n → Prop) [DecidableRel q] (l : List (Fin n))
    (i j : Fin l.length) : ((cardMatrix q l).getD i.val []).getD j.val false =
      decide (q (l.get i) (l.get j)) := by simp [cardMatrix]

private theorem rel_of_matrices {l m : List (Fin n)} (hl : l.length = m.length)
    (hm : cardMatrix r l = cardMatrix s m) (i j : Fin l.length) :
    s (m.get (Fin.cast hl i)) (m.get (Fin.cast hl j)) ↔ r (l.get i) (l.get j) := by
  have eq := congrArg (fun M : List (List Bool) => (M.getD i.val []).getD j.val false) hm
  have left := matrix_entry r l i j
  have right : ((cardMatrix s m).getD i.val []).getD j.val false =
      decide (s (m.get (Fin.cast hl i)) (m.get (Fin.cast hl j))) :=
    matrix_entry s m (Fin.cast hl i) (Fin.cast hl j)
  exact (decide_eq_decide.mp ((left.symm.trans eq).trans right)).symm

/-- Every induced subrelation on at most k vertices occurs in every mate of
the ordinary k-deck, with its directed comparisons preserved and reflected. -/
theorem local_transfer (h : SameDeck r s k) (hkn : k ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∃ e : S ↪ Fin n, ∀ x y : S, s (e x) (e y) ↔ r x.val y.val := by
  obtain ⟨U,hSU,_,hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simpa using hkn)
  let l := U.sort (· ≤ ·)
  have hl : l ∈ eventCards n k := sorted_card U hu
  obtain ⟨f,g,hf,hg,hm⟩ := h
  have mem : cardMatrix r (f l) ∈ (eventCards n k).map (fun t => cardMatrix r (f t)) :=
    List.mem_map.mpr ⟨l,hl,rfl⟩
  obtain ⟨m,hm',eq⟩ := List.mem_map.mp (hm.mem_iff.mp mem)
  obtain ⟨msub,mlen⟩ := List.mem_sublistsLen.mp hm'
  have nd := (hg m).nodup_iff.mpr (((List.pairwise_lt_finRange n).sublist msub).nodup)
  have lengths : (f l).length = (g m).length :=
    ((hf l).length_eq.trans (List.mem_sublistsLen.mp hl).2).trans
      ((hg m).length_eq.trans mlen).symm
  have pre (x : S) : ∃ i, (f l).get i = x.val := by
    apply List.mem_iff_get.mp
    apply (hf l).mem_iff.mpr
    simpa [l] using hSU x.property
  choose idx hidx using pre
  let e : S ↪ Fin n := ⟨fun x => (g m).get (Fin.cast lengths (idx x)),by
    intro x y he
    have hi : idx x = idx y := Fin.ext
      (congrArg (fun i : Fin (g m).length => i.val) (nd.injective_get he))
    exact Subtype.ext ((hidx x).symm.trans ((congrArg _ hi).trans (hidx y)))⟩
  refine ⟨e,fun x y => ?_⟩
  change s ((g m).get (Fin.cast lengths (idx x))) ((g m).get (Fin.cast lengths (idx y))) ↔
    r x.val y.val
  simpa only [hidx] using
    rel_of_matrices lengths eq.symm (idx x) (idx y)

/-- Transfer in both directions for an arbitrarily labelled induced pattern. -/
theorem local_transfer_iff {ι : Type*} [Fintype ι] (h : SameDeck r s k) (hkn : k ≤ n)
    (hι : Fintype.card ι ≤ k) (p : ι → ι → Prop) :
    (∃ e : ι ↪ Fin n, ∀ x y, r (e x) (e y) ↔ p x y) ↔
      (∃ e : ι ↪ Fin n, ∀ x y, s (e x) (e y) ↔ p x y) := by
  classical
  have one {u v : Fin n → Fin n → Prop} [DecidableRel u] [DecidableRel v]
      (deck : SameDeck u v k) (z : ι ↪ Fin n) (hz : ∀ x y, u (z x) (z y) ↔ p x y) :
      ∃ e : ι ↪ Fin n, ∀ x y, v (e x) (e y) ↔ p x y := by
    let S := Finset.univ.map z
    let inc : ι ↪ S := ⟨fun x => ⟨z x,Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩,
      fun _ _ eq => z.injective (congrArg Subtype.val eq)⟩
    obtain ⟨g,hg⟩ := local_transfer deck hkn S (by simpa [S] using hι)
    exact ⟨inc.trans g,fun x y => (hg (inc x) (inc y)).trans (hz x y)⟩
  exact ⟨fun ⟨e,he⟩ => one h e he,fun ⟨e,he⟩ => one (sameDeck_symm h) e he⟩

/-- The induced injection on the selected set extends to a permutation of the ambient carrier. -/
theorem local_perm (h : SameDeck r s k) (hkn : k ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∃ e : Equiv.Perm (Fin n), ∀ x ∈ S, ∀ y ∈ S, s (e x) (e y) ↔ r x y := by
  obtain ⟨f,hf⟩ := local_transfer h hkn S hS
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : S → Fin n) f
    Subtype.val_injective f.injective
  refine ⟨g,fun x hx y hy => ?_⟩
  have ax : g x = f ⟨x,hx⟩ := hg ⟨x,hx⟩
  have ay : g y = f ⟨y,hy⟩ := hg ⟨y,hy⟩
  rw [ax,ay]
  exact hf _ _

/-- Existence of the corresponding bundled relation embedding of the induced set. -/
theorem local_relEmbedding (h : SameDeck r s k) (hkn : k ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    Nonempty ((fun x y : S => r x.val y.val) ↪r s) := by
  obtain ⟨f,hf⟩ := local_transfer h hkn S hS
  exact ⟨⟨f,fun {_ _} => hf _ _⟩⟩

#print axioms local_transfer
#print axioms local_transfer_iff
#print axioms local_perm

end DeckLocal
