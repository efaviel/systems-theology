import DeckLocal.PrimeTags
import DeckLocal.CardCount

/-! Ordinary deck equality recognizes a substitution with a prime quotient.
One extra point identifies its port and two extra points enforce every
cross-fiber relation. No bound on the modular widths of the children is needed. -/

namespace DeckLocal.Prime

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I : Type*} [Fintype I] {H : I → I → Prop} {n k : ℕ}
variable {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

private theorem one_bound (e : I ↪ Fin n) (x : Fin n) :
    (insert x (insert x (Finset.univ.map e))).card ≤ Fintype.card I + 1 := by
  classical
  rw [Finset.insert_idem]
  simpa using Finset.card_insert_le x (Finset.univ.map e)

private theorem pair_bound (e : I ↪ Fin n) (x y : Fin n) :
    (insert x (insert y (Finset.univ.map e))).card ≤ Fintype.card I + 2 := by
  classical
  have a := Finset.card_insert_le x (insert y (Finset.univ.map e))
  have b := Finset.card_insert_le y (Finset.univ.map e)
  simp only [Finset.card_map,Finset.card_univ] at b
  omega

/-- Transfer a labelled copy together with either one or two further specified
points. Coincidences among them or with representatives are allowed. -/
private theorem move_pair (deck : SameDeck r s k) (hkn : k ≤ n)
    (e : I ↪ Fin n) (he : IsCopy H s e) (x y : Fin n)
    (bound : (insert x (insert y (Finset.univ.map e))).card ≤ k) :
    ∃ (f : I ↪ Fin n) (p q : Fin n), IsCopy H r f ∧
      (∀ i, HasTag H r f p i ↔ HasTag H s e x i) ∧
      (∀ i, HasTag H r f q i ↔ HasTag H s e y i) ∧ (r p q ↔ s x y) := by
  classical
  let U := insert x (insert y (Finset.univ.map e))
  let inc : I ↪ U := ⟨fun i => ⟨e i,Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩,
    fun _ _ eq => e.injective (congrArg Subtype.val eq)⟩
  let xp : U := ⟨x,Finset.mem_insert_self _ _⟩
  let yp : U := ⟨y,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  obtain ⟨g,rel⟩ := DeckLocal.local_transfer (DeckLocal.sameDeck_symm deck) hkn U bound
  let f := inc.trans g
  have tags (v : U) (i : I) : HasTag H r f (g v) i ↔ HasTag H s e v.val i := by
    constructor
    · intro hx j nj
      exact ⟨(rel v (inc j)).symm.trans (hx j nj).1,
        (rel (inc j) v).symm.trans (hx j nj).2⟩
    · intro hx j nj
      exact ⟨(rel v (inc j)).trans (hx j nj).1,
        (rel (inc j) v).trans (hx j nj).2⟩
  exact ⟨f,g xp,g yp,fun i j => (rel (inc i) (inc j)).trans (he i j),
    tags xp,tags yp,rel xp yp⟩

/-- At t+1 vertices, every point in a mate has exactly one tag relative to
any fixed labelled H-copy, even when it coincides with a representative. -/
theorem one_extra (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 1 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (e : I ↪ Fin n) (he : IsCopy H s e)
    (x : Fin n) : ∃! i, HasTag H s e x i := by
  obtain ⟨f,p,_,hf,tags,_,_⟩ := move_pair deck hkn e he x x ((one_bound e x).trans size)
  obtain ⟨i,hi⟩ := (local_rules P prime large free hirr f hf).1 p
  have found := (tags i).mp hi
  exact ⟨i,found,fun _ other => tag_unique prime large other found⟩

/-- At t+2 vertices, distinct tags in the mate force precisely the
corresponding directed comparison of the quotient. -/
theorem two_extra (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 2 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (e : I ↪ Fin n) (he : IsCopy H s e)
    (x y : Fin n) {i j : I} (hx : HasTag H s e x i) (hy : HasTag H s e y j) (ne : i ≠ j) :
    s x y ↔ H i j := by
  obtain ⟨f,p,q,hf,tx,ty,eq⟩ := move_pair deck hkn e he x y ((pair_bound e x y).trans size)
  exact eq.symm.trans ((local_rules P prime large free hirr f hf).2 p q i j
    ((tx i).mpr hx) ((ty j).mpr hy) ne)

/-- Assemble the nonempty port fibers about any chosen copy of H in the mate.
The same no-copy-inside-a-single-child property holds in the resulting partition. -/
theorem recognize_around (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 2 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (e : I ↪ Fin n) (he : IsCopy H s e) :
    ∃ Q : Substitution H s, (∀ i, Q.port (e i) = i) ∧ FreeChildren Q := by
  classical
  have tags (f : I ↪ Fin n) (hf : IsCopy H s f) (x : Fin n) : ∃ i, HasTag H s f x i :=
    (one_extra deck hkn (by omega) P prime large free hirr f hf x).exists
  let which : Fin n → I := fun x => Classical.choose (tags e he x)
  have valid (x : Fin n) : HasTag H s e x (which x) := Classical.choose_spec (tags e he x)
  have anchored (i : I) : which (e i) = i :=
    tag_unique prime large (valid _) (representative_tag e he i)
  let Q : Substitution H s := {
    port := which
    onto := fun i => ⟨e i,anchored i⟩
    cross := fun {x y} ne => two_extra deck hkn size P prime large free hirr e he
      x y (valid x) (valid y) ne }
  exact ⟨Q,anchored,free_of_tagged_copies Q prime large tags⟩

/-- Ordinary directed deck recognition of a prime substitution. The input
children may be arbitrary orders avoiding the quotient. Neither an enumeration
of posets nor rigidity of the quotient is required. -/
theorem recognize (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 2 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) :
    ∃ Q : Substitution H s, FreeChildren Q := by
  obtain ⟨e,he⟩ := (DeckLocal.local_transfer_iff deck hkn (by omega) H).mp (exists_copy P hirr irr)
  obtain ⟨Q,_,freeQ⟩ := recognize_around deck hkn size P prime large free hirr e he
  exact ⟨Q,freeQ⟩

/-- Every nine-deck mate retains any prime quotient on four through seven
ports whose children avoid the quotient. -/
theorem recognize_nine {t : ℕ} {H : Fin t → Fin t → Prop} (ht : 4 ≤ t) (ht7 : t ≤ 7)
    (hn : 9 ≤ n) (deck : SameDeck r s 9) (P : Substitution H r) (prime : IsPrime H)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) :
    ∃ Q : Substitution H s, FreeChildren Q := by
  apply recognize deck hn _ P prime _ free hirr irr
  · simpa only [Fintype.card_fin] using (show t+2≤9 by omega)
  · simpa only [Fintype.card_fin] using (show 2<t by omega)

#print axioms one_extra
#print axioms two_extra
#print axioms recognize
#print axioms recognize_nine

private theorem target_irrefl (deck : SameDeck r s k) (hkn : k ≤ n) (hk : 1 ≤ k)
    (irr : ∀ x, ¬r x x) : ∀ x, ¬s x x := by
  intro x bad
  obtain ⟨g,rel⟩ := DeckLocal.local_transfer (DeckLocal.sameDeck_symm deck) hkn {x} (by simpa using hk)
  let a : ({x} : Finset (Fin n)) := ⟨x,Finset.mem_singleton_self x⟩
  exact irr (g a) ((rel a a).mpr bad)

/-- A surjectively assigned tuple in a rigid prime substitution may be
counted with arbitrary tests of all labelled comparisons and coincidences.
The ordinary uncolored deck determines its full multiplicity. -/
theorem named_tuple_count {J : Type*} [Fintype J] (deck : SameDeck r s k) (hkn : k ≤ n)
    (hJ : Fintype.card J ≤ k) (label : J → I) (onto : Function.Surjective label)
    (P : Substitution H r) (Q : Substitution H s) (prime : IsPrime H) (rigid : IsRigid H)
    (large : 2 < Fintype.card I) (freeP : FreeChildren P) (freeQ : FreeChildren Q)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (sir : ∀ x, ¬s x x)
    (test : (J → J → Bool) → (J → J → Bool) → Prop) :
    Nat.card {f : J → Fin n // (∀ j, P.port (f j) = label j) ∧
      test (fun a b => decide (f a = f b)) (fun a b => decide (r (f a) (f b)))} =
    Nat.card {f : J → Fin n // (∀ j, Q.port (f j) = label j) ∧
      test (fun a b => decide (f a = f b)) (fun a b => decide (s (f a) (f b)))} := by
  classical
  let correct := fun (E M : J → J → Bool) => ∀ a b, label a ≠ label b →
    E a b = false ∧ (M a b = true ↔ H (label a) (label b))
  let W := fun (E M : J → J → Bool) => if correct E M ∧ test E M then 1 else 0
  have side (v : Fin n → Fin n → Prop) [DecidableRel v] (R : Substitution H v)
      (free : FreeChildren R) (ir : ∀ x, ¬v x x) :
      Nat.card {f : J → Fin n // (∀ j, R.port (f j) = label j) ∧
        test (fun a b => decide (f a = f b)) (fun a b => decide (v (f a) (f b)))} =
      ∑ f : J → Fin n, W (fun a b => decide (f a = f b)) (fun a b => decide (v (f a) (f b))) := by
    have cond (f : J → Fin n) : correct (fun a b => decide (f a = f b))
        (fun a b => decide (v (f a) (f b))) ↔ ∀ j, R.port (f j) = label j := by
      simpa only [correct,Fits,decide_eq_false_iff_not,decide_eq_true_eq] using
        fits_iff_ports R prime rigid large free hirr ir label onto f
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [W,cond,Finset.sum_boole]
  exact (side r P freeP irr).trans
    ((DeckLocal.allMapWeight_eq deck hkn W hJ).trans (side s Q freeQ sir).symm)

private theorem port_products {J : Type*} [Fintype J] (deck : SameDeck r s k) (hkn : k ≤ n)
    (hJ : Fintype.card J ≤ k) (label : J → I) (onto : Function.Surjective label)
    (P : Substitution H r) (Q : Substitution H s) (prime : IsPrime H) (rigid : IsRigid H)
    (large : 2 < Fintype.card I) (freeP : FreeChildren P) (freeQ : FreeChildren Q)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (sir : ∀ x, ¬s x x) :
    (∏ j, childSize P (label j)) = ∏ j, childSize Q (label j) := by
  rw [←assignment_card,←assignment_card]
  simpa only [and_true] using named_tuple_count deck hkn hJ label onto P Q prime rigid
    large freeP freeQ hirr irr sir (fun _ _ => True)

/-- At t+1 vertices the named child sizes agree in rigid prime substitutions. -/
theorem named_sizes (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 1 ≤ k)
    (P : Substitution H r) (Q : Substitution H s) (prime : IsPrime H) (rigid : IsRigid H)
    (large : 2 < Fintype.card I) (freeP : FreeChildren P) (freeQ : FreeChildren Q)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (i : I) : childSize P i = childSize Q i := by
  classical
  have sir := target_irrefl deck hkn (by omega) irr
  have total : (∏ j, childSize P j) = ∏ j, childSize Q j :=
    port_products deck hkn (by omega) id Function.surjective_id P Q prime rigid
      large freeP freeQ hirr irr sir
  let label : I ⊕ Unit → I := Sum.elim id (fun _ => i)
  have onto : Function.Surjective label := fun j => ⟨Sum.inl j,rfl⟩
  have both := port_products deck hkn (J:=I ⊕ Unit) (by simpa using size) label onto P Q
    prime rigid large freeP freeQ hirr irr sir
  have doubled : (∏ j, childSize P j) * childSize P i =
      (∏ j, childSize Q j) * childSize Q i := by
    simpa [Fintype.prod_sum_type,label] using both
  rw [←total] at doubled
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos (fun j _ => childSize_pos P j)) doubled

/-- All labelled induced child-pattern multiplicities through k-t+1 agree.
The same single representative from the chosen port serves as the test root. -/
theorem child_patterns {B : Type*} [Fintype B] (root : B) (T : B → B → Prop)
    (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 1 ≤ k)
    (fit : Fintype.card I - 1 + Fintype.card B ≤ k)
    (P : Substitution H r) (Q : Substitution H s) (prime : IsPrime H) (rigid : IsRigid H)
    (large : 2 < Fintype.card I) (freeP : FreeChildren P) (freeQ : FreeChildren Q)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (i : I) :
    DeckLocal.patternCount T (childRel P i) = DeckLocal.patternCount T (childRel Q i) := by
  classical
  have sir := target_irrefl deck hkn (by omega) irr
  let test := fun (E M : (Other i ⊕ B) → (Other i ⊕ B) → Bool) =>
    (∀ ⦃a b : B⦄, E (Sum.inr a) (Sum.inr b) = true → a=b) ∧
    ∀ a b : B, M (Sum.inr a) (Sum.inr b) = true ↔ T a b
  have length : Fintype.card (Other i ⊕ B) ≤ k := by
    simpa only [Fintype.card_sum,Other,Fintype.card_subtype_compl,Fintype.card_subtype_eq] using fit
  have eq := named_tuple_count deck hkn length (expansionLabel i B) (expansionLabel_onto i root)
    P Q prime rigid large freeP freeQ hirr irr sir test
  have counts :
      Nat.card {f : Other i ⊕ B → Fin n // (∀ w, P.port (f w) = expansionLabel i B w) ∧ Within T r i f} =
      Nat.card {f : Other i ⊕ B → Fin n // (∀ w, Q.port (f w) = expansionLabel i B w) ∧ Within T s i f} := by
    simpa only [test,Within,Function.Injective,IsCopy,decide_eq_true_eq] using eq
  rw [expanded_card,expanded_card] at counts
  have sizes := named_sizes deck hkn size P Q prime rigid large freeP freeQ hirr irr
  simp only [← sizes] at counts
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos (fun j _ => childSize_pos P j.val)) counts

/-- The complete nine-card conclusion for rigid primes, with named sizes
and the entire family of induced test counts on each child. -/
theorem nine_child_patterns {t : ℕ} {H : Fin t → Fin t → Prop} (ht : 4 ≤ t) (ht7 : t ≤ 7)
    (hn : 9 ≤ n) (deck : SameDeck r s 9) (P : Substitution H r) (prime : IsPrime H)
    (rigid : IsRigid H) (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) :
    ∃ Q : Substitution H s, FreeChildren Q ∧ (∀ i, childSize P i = childSize Q i) ∧
      ∀ (i : Fin t) {b : ℕ}, 0 < b → b ≤ 10-t → ∀ T : Fin b → Fin b → Prop,
        DeckLocal.patternCount T (childRel P i) = DeckLocal.patternCount T (childRel Q i) := by
  obtain ⟨Q,hQ⟩ := recognize_nine ht ht7 hn deck P prime free hirr irr
  have size : Fintype.card (Fin t) + 1 ≤ 9 := by simpa only [Fintype.card_fin] using (show t+1≤9 by omega)
  have large : 2 < Fintype.card (Fin t) := by simpa only [Fintype.card_fin] using (show 2<t by omega)
  refine ⟨Q,hQ,named_sizes deck hn size P Q prime rigid large free hQ hirr irr,?_⟩
  intro i b hb hbFit T
  apply child_patterns (⟨0,hb⟩ : Fin b) T deck hn size _ P Q prime rigid large free hQ hirr irr i
  simpa only [Fintype.card_fin] using (show t-1+b≤9 by omega)

#print axioms named_tuple_count
#print axioms named_sizes
#print axioms child_patterns
#print axioms nine_child_patterns

/-- A child fitting in the named test budget is recovered up to a
directed order isomorphism. -/
theorem small_child_iso (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 1 ≤ k)
    (P : Substitution H r) (Q : Substitution H s) (prime : IsPrime H) (rigid : IsRigid H)
    (large : 2 < Fintype.card I) (freeP : FreeChildren P) (freeQ : FreeChildren Q)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (i : I)
    (small : Fintype.card I - 1 + childSize P i ≤ k) :
    Nonempty (childRel P i ≃r childRel Q i) := by
  classical
  obtain ⟨x,hx⟩ := P.onto i
  have eq := child_patterns (⟨x,hx⟩ : Child P i) (childRel P i) deck hkn size
    (by simpa only [childSize,Nat.card_eq_fintype_card] using small) P Q prime rigid large
    freeP freeQ hirr irr i
  have pos : 0 < DeckLocal.patternCount (childRel P i) (childRel P i) := Nat.card_pos
  rw [eq] at pos
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp pos).1
  have sameCard : Fintype.card (Child P i) = Fintype.card (Child Q i) := by
    simpa only [childSize,Nat.card_eq_fintype_card] using
      named_sizes deck hkn size P Q prime rigid large freeP freeQ hirr irr i
  exact ⟨RelIso.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,sameCard⟩) (fun _ _ => f.map_rel_iff)⟩

/-- A rigid prime substitution whose children all fit within the same
named-card budget is reconstructed among all ordinary directed deck mates. -/
theorem reconstruct_small (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 2 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (rigid : IsRigid H)
    (large : 2 < Fintype.card I) (free : FreeChildren P)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x)
    (small : ∀ i, Fintype.card I - 1 + childSize P i ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  obtain ⟨Q,freeQ⟩ := recognize deck hkn size P prime large free hirr irr
  exact ⟨assembleIso P Q (fun i => Classical.choice (small_child_iso deck hkn (by omega)
    P Q prime rigid large free freeQ hirr irr i (small i)))⟩

#print axioms small_child_iso
#print axioms reconstruct_small

/-- Once all other children have been identified, the original deck level k
is available throughout the remaining child. This cancellation applies to
arbitrary finite quotients, independently of primeness or rigidity. -/
theorem last_child_patterns (deck : SameDeck r s k) (hkn : k ≤ n)
    (P : Substitution H r) (Q : Substitution H s) (i : I)
    (known : ∀ j, j ≠ i → Nonempty (childRel P j ≃r childRel Q j)) :
    ∀ (B : Type) [Fintype B] (T : B → B → Prop), Fintype.card B ≤ k →
      DeckLocal.patternCount T (childRel P i) = DeckLocal.patternCount T (childRel Q i) :=
  cancel_child P Q i k known (fun _ _ T size => DeckLocal.patternCount_eq deck hkn T size)

/-- If all but one child fit the ordinary marked-test budget and the final
child has at most k vertices, the full ordered substitution is reconstructed. -/
theorem reconstruct_except_one (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 2 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (rigid : IsRigid H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (i : I)
    (small : ∀ j, j ≠ i → Fintype.card I - 1 + childSize P j ≤ k) (finalSize : childSize P i ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  obtain ⟨Q,freeQ⟩ := recognize deck hkn size P prime large free hirr irr
  have first : Fintype.card I + 1 ≤ k := by omega
  have known (j : I) (ne : j ≠ i) : Nonempty (childRel P j ≃r childRel Q j) :=
    small_child_iso deck hkn first P Q prime rigid large free freeQ hirr irr j (small j ne)
  have row := last_child_patterns deck hkn P Q i known (Child P i) (childRel P i)
    (by simpa only [childSize,Nat.card_eq_fintype_card] using finalSize)
  have pos : 0 < DeckLocal.patternCount (childRel P i) (childRel P i) := Nat.card_pos
  rw [row] at pos
  obtain ⟨e⟩ := (Nat.card_pos_iff.mp pos).1
  have same : Fintype.card (Child P i) = Fintype.card (Child Q i) := by
    simpa only [childSize,Nat.card_eq_fintype_card] using
      named_sizes deck hkn first P Q prime rigid large free freeQ hirr irr i
  let last : childRel P i ≃r childRel Q i := RelIso.ofBijective e
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,same⟩) (fun _ _ => e.map_rel_iff)
  have all (j : I) : Nonempty (childRel P j ≃r childRel Q j) := by
    by_cases eq : j=i
    · exact eq ▸ ⟨last⟩
    · exact known j eq
  exact ⟨assembleIso P Q (fun j => Classical.choice (all j))⟩

/-- At level nine one named child may have nine points while each other
child may have up to 10-t points for a rigid prime on t=4,...,7 ports. -/
theorem nine_reconstruct_except_one {t : ℕ} {H : Fin t → Fin t → Prop}
    (ht : 4 ≤ t) (ht7 : t ≤ 7) (hn : 9 ≤ n) (deck : SameDeck r s 9)
    (P : Substitution H r) (prime : IsPrime H) (rigid : IsRigid H) (free : FreeChildren P)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (i : Fin t)
    (small : ∀ j, j ≠ i → childSize P j ≤ 10-t) (finalSize : childSize P i ≤ 9) :
    Nonempty (r ≃r s) := by
  apply reconstruct_except_one deck hn _ P prime rigid _ free hirr irr i _ finalSize
  · simp only [Fintype.card_fin]; omega
  · simp only [Fintype.card_fin]; omega
  · intro j ne
    have sizej := small j ne
    simp only [Fintype.card_fin]
    omega

#print axioms last_child_patterns
#print axioms reconstruct_except_one
#print axioms nine_reconstruct_except_one

private theorem child_patterns_all {B : Type*} [Fintype B] (T : B → B → Prop)
    (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 1 ≤ k)
    (fit : Fintype.card I - 1 + Fintype.card B ≤ k)
    (P : Substitution H r) (Q : Substitution H s) (prime : IsPrime H) (rigid : IsRigid H)
    (large : 2 < Fintype.card I) (freeP : FreeChildren P) (freeQ : FreeChildren Q)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) (i : I) :
    DeckLocal.patternCount T (childRel P i) = DeckLocal.patternCount T (childRel Q i) := by
  cases isEmpty_or_nonempty B with
  | inl empty =>
    have one {C : Type} (v : C → C → Prop) : DeckLocal.patternCount T v = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨RelEmbedding.ofIsEmpty _ _,?_⟩
      intro e
      apply RelEmbedding.ext
      intro b
      exact (empty.false b).elim
    exact (one (childRel P i)).trans (one (childRel Q i)).symm
  | inr present =>
    exact child_patterns (Classical.choice present) T deck hkn size fit P Q prime rigid large
      freeP freeQ hirr irr i

/-- Recognition, named child sizes, the common smaller child decks, and
full-budget recovery of one remaining child, from one ordinary directed deck. -/
theorem prime_substitution_recognition (deck : SameDeck r s k) (hkn : k ≤ n)
    (size : Fintype.card I + 2 ≤ k) (P : Substitution H r) (prime : IsPrime H)
    (rigid : IsRigid H) (large : 2 < Fintype.card I) (free : FreeChildren P)
    (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) :
    ∃ Q : Substitution H s, FreeChildren Q ∧ (∀ i, childSize P i = childSize Q i) ∧
      (∀ (i : I) (B : Type) [Fintype B] (T : B → B → Prop),
        Fintype.card I - 1 + Fintype.card B ≤ k →
        DeckLocal.patternCount T (childRel P i) = DeckLocal.patternCount T (childRel Q i)) ∧
      (∀ i, (∀ j, j ≠ i → Nonempty (childRel P j ≃r childRel Q j)) →
        ∀ (B : Type) [Fintype B] (T : B → B → Prop), Fintype.card B ≤ k →
        DeckLocal.patternCount T (childRel P i) = DeckLocal.patternCount T (childRel Q i)) := by
  obtain ⟨Q,hQ⟩ := recognize deck hkn size P prime large free hirr irr
  refine ⟨Q,hQ,named_sizes deck hkn (by omega) P Q prime rigid large free hQ hirr irr,?_,?_⟩
  · intro i B inst T fit
    exact child_patterns_all T deck hkn (by omega) fit P Q prime rigid large free hQ hirr irr i
  · exact fun i known => last_child_patterns deck hkn P Q i known

#print axioms prime_substitution_recognition

/-- In a genuine collision with a rigid quotient, either one child exceeds
the full deck budget or two exceed the smaller named test budget. -/
theorem collision_children (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 2 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (rigid : IsRigid H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x)
    (different : ¬ Nonempty (r ≃r s)) :
    (∃ i, k < childSize P i) ∨ ∃ i j, i ≠ j ∧
      k < Fintype.card I - 1 + childSize P i ∧ k < Fintype.card I - 1 + childSize P j := by
  classical
  by_cases veryLarge : ∃ i, k < childSize P i
  · exact Or.inl veryLarge
  push Not at veryLarge
  have largeChild : ∃ i, k < Fintype.card I - 1 + childSize P i := by
    by_contra! allSmall
    exact different (reconstruct_small deck hkn size P prime rigid large free hirr irr allSmall)
  obtain ⟨i,hi⟩ := largeChild
  right
  by_contra! absent
  apply different
  apply reconstruct_except_one deck hkn size P prime rigid large free hirr irr i _ (veryLarge i)
  intro j ne
  by_contra! hj
  exact (not_lt_of_ge (absent i j ne.symm hi)) hj

/-- If a t-port rigid prime substitution has a genuine k-deck mate then it
has at least min(k+t,2k-t+2) points. Each child is only required to avoid H. -/
theorem collision_size (deck : SameDeck r s k) (hkn : k ≤ n) (size : Fintype.card I + 2 ≤ k)
    (P : Substitution H r) (prime : IsPrime H) (rigid : IsRigid H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x)
    (different : ¬ Nonempty (r ≃r s)) :
    min (k + Fintype.card I) (2*k - Fintype.card I + 2) ≤ n := by
  classical
  rcases collision_children deck hkn size P prime rigid large free hirr irr different with
    ⟨i,hi⟩ | ⟨i,j,ne,hi,hj⟩
  · have budget := selected_budget P {i}
    simp at budget
    exact (min_le_left _ _).trans (by omega)
  · have budget := selected_budget P {i,j}
    simp [ne] at budget
    exact (min_le_right _ _).trans (by omega)

/-- On fourteen or fifteen points, a four-port nine-deck collision of
this form requires a child with at least ten vertices. -/
theorem four_port_nine_obstruction {H : Fin 4 → Fin 4 → Prop}
    (hn : 9 ≤ n) (cap : n ≤ 15) (deck : SameDeck r s 9) (P : Substitution H r)
    (prime : IsPrime H) (rigid : IsRigid H) (free : FreeChildren P) (hirr : ∀ i, ¬H i i)
    (irr : ∀ x, ¬r x x) (different : ¬ Nonempty (r ≃r s)) :
    ∃ i, 10 ≤ childSize P i := by
  rcases collision_children deck hn (by decide) P prime rigid (by decide) free hirr irr different with
    a | ⟨i,j,ne,hi,hj⟩
  · exact a
  · have budget := selected_budget P {i,j}
    simp [ne] at budget
    simp only [Fintype.card_fin] at hi hj
    omega

/-- For a five-port root on at most fifteen points only one further size
profile survives the child tests, namely two six-point children and three
singletons. -/
theorem five_port_nine_obstruction {H : Fin 5 → Fin 5 → Prop}
    (hn : 9 ≤ n) (cap : n ≤ 15) (deck : SameDeck r s 9) (P : Substitution H r)
    (prime : IsPrime H) (rigid : IsRigid H) (free : FreeChildren P) (hirr : ∀ i, ¬H i i)
    (irr : ∀ x, ¬r x x) (different : ¬ Nonempty (r ≃r s)) :
    (∃ i, 10 ≤ childSize P i) ∨
      (n=15 ∧ ∃ i j, i ≠ j ∧ childSize P i = 6 ∧ childSize P j = 6 ∧
        ∀ a, a ≠ i → a ≠ j → childSize P a = 1) := by
  rcases collision_children deck hn (by decide) P prime rigid (by decide) free hirr irr different with
    a | ⟨i,j,ne,hi,hj⟩
  · exact Or.inl a
  · right
    have budget := selected_budget P {i,j}
    simp [ne] at budget
    simp only [Fintype.card_fin] at hi hj
    refine ⟨by omega,i,j,ne,by omega,by omega,?_⟩
    intro a ai aj
    have joint := selected_budget P {a,i,j}
    simp [ai,aj,ne] at joint
    have pos := childSize_pos P a
    omega

#print axioms collision_size
#print axioms four_port_nine_obstruction
#print axioms five_port_nine_obstruction

end DeckLocal.Prime

