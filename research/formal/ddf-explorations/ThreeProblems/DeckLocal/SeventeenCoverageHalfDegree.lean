import DeckLocal.CoreBoundDiscrepancy
import DeckLocal.SeventeenCoverageHeightProfile

/-! A finite moment lemma for degree sequences on the two sides of a
height-two order. Either there are at most k positive entries, or all
entries are smaller than k. The two sequences can satisfy different cases. -/

namespace DeckLocal.SeventeenCoverage.HalfDegree

open Finset
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

private def roots (T : Finset ℕ) (z : ℕ) : ℤ := ∏ t ∈ T,((z:ℤ)-t)

private theorem test {f g : A → ℕ} {k : ℕ}
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j) (T : Finset ℕ) :
    ∀ j,T.card+j≤k →
      (∑ x,roots T (f x)*(f x:ℤ)^j)=∑ x,roots T (g x)*(g x:ℤ)^j := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro j hj
    simp only [card_empty,zero_add] at hj
    simp only [roots,prod_empty,one_mul]
    exact_mod_cast mom j hj
  | @insert t T ht ih =>
    intro j hj
    rw [card_insert_of_notMem ht] at hj
    have expand (z : ℕ) : roots (insert t T) z*(z:ℤ)^j =
        roots T z*(z:ℤ)^(j+1) - (t:ℤ)*(roots T z*(z:ℤ)^j) := by
      simp only [roots,prod_insert ht,pow_succ]
      ring
    simp only [expand,sum_sub_distrib,←mul_sum,ih (j+1) (by omega),ih j (by omega)]

private theorem root_mom {f g : A → ℕ} {k : ℕ}
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j) (T : Finset ℕ) (cap : T.card≤k) :
    (∑ x,roots T (f x))=∑ x,roots T (g x) := by
  simpa using test mom T 0 (by omega)

private theorem roots_zero {z : ℕ} {T : Finset ℕ} (hz : z∈T) : roots T z=0 :=
  prod_eq_zero hz (by simp)

/-- If one sequence is supported strictly below k, equality through the
kth moment forces the same support bound on the second sequence. -/
private theorem max_transfer {f g : A → ℕ} {k : ℕ}
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j) (small : ∀ x,f x<k) : ∀ x,g x<k := by
  have equal := root_mom mom (range k) (by simp)
  have zero (x : A) : roots (range k) (f x)=0 := roots_zero (mem_range.mpr (small x))
  simp only [zero,sum_const_zero] at equal
  have pos (z : ℕ) (hz : k≤z) : 0<roots (range k) z := by
    apply prod_pos
    intro t ht
    exact sub_pos.mpr (by exact_mod_cast (mem_range.mp ht).trans_le hz)
  have nonneg (x : A) (_ : x∈(univ : Finset A)) : 0≤roots (range k) (g x) := by
    by_cases h : g x<k
    · rw [roots_zero (mem_range.mpr h)]
    · exact (pos _ (by omega)).le
  intro x
  by_contra! fail
  have le := single_le_sum nonneg (mem_univ x)
  have gt := pos _ fail
  omega

private theorem bounded_known {f g : A → ℕ} {k : ℕ}
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j) (hsmall : ∀ x,f x≤k) (gsmall : ∀ x,g x≤k) :
    univ.val.map f=univ.val.map g := by
  classical
  apply Multiset.ext.mpr
  intro v
  by_cases hv : v≤k
  · let T := (range (k+1)).erase v
    let value := roots T v
    have nonzero : value≠0 := by
      apply prod_ne_zero_iff.mpr
      intro t ht
      exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_mem_erase ht).symm)
    have calcCount (q : A → ℕ) (small : ∀ x,q x≤k) :
        (∑ x,roots T (q x))=((univ.val.map q).count v:ℤ)*value := by
      have eval (x : A) : roots T (q x)=(if q x=v then value else 0) := by
        split_ifs with eq
        · rw [eq]
        · exact roots_zero (mem_erase.mpr ⟨eq,mem_range.mpr (Nat.lt_succ_of_le (small x))⟩)
      simp only [eval,←sum_filter,sum_const,nsmul_eq_mul]
      congr 2
      rw [Multiset.count_map]
      simp only [eq_comm (a:=v)]
      rfl
    have cardT : T.card=k := by simp [T,card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hv))]
    have eq := root_mom mom T cardT.le
    rw [calcCount f hsmall,calcCount g gsmall] at eq
    exact_mod_cast mul_right_cancel₀ nonzero eq
  · have ff : ∀ x,f x≠v := fun x => by have := hsmall x; omega
    have gg : ∀ x,g x≠v := fun x => by have := gsmall x; omega
    simp [ff,gg]

private theorem bounded_hist {f g : A → ℕ} {k : ℕ}
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j) (hsmall : ∀ x,f x<k) :
    univ.val.map f=univ.val.map g :=
  bounded_known mom (fun x => (hsmall x).le) (fun x => (max_transfer mom hsmall x).le)

private theorem sparse_hist {f g : A → ℕ} {k : ℕ} (room : k≤Fintype.card A)
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j)
    (hf : (univ.filter (0 < f ·)).card≤k) (hg : (univ.filter (0 < g ·)).card≤k) :
    univ.val.map f=univ.val.map g := by
  classical
  obtain ⟨P,fp,_,pc⟩ := exists_subsuperset_card_eq (subset_univ _) hf (by simpa using room)
  obtain ⟨Q,gq,_,qc⟩ := exists_subsuperset_card_eq (subset_univ _) hg (by simpa using room)
  have outside (q : A → ℕ) (U : Finset A) (h : univ.filter (0 < q ·)⊆U) (x : A) (hx : x∉U) : q x=0 := by
    by_contra! fail
    exact hx (h (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have restrict (q : A → ℕ) (U : Finset A) (h : univ.filter (0 < q ·)⊆U) (j : ℕ) (hj : 0<j) :
      (∑ x : U,q x.val^j)=∑ x,q x^j := by
    rw [univ_eq_attach U,sum_attach U (fun x => q x^j)]
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [outside q U h x hx,zero_pow hj.ne']
  have pows (j : ℕ) (hj : j≤Fintype.card P) : (∑ x : P,f x.val^j)=∑ x : Q,g x.val^j := by
    rcases j.eq_zero_or_pos with rfl|pos
    · simp [pc,qc]
    · rw [restrict f P fp j pos,restrict g Q gq j pos]
      apply mom
      simpa only [Fintype.card_coe,pc] using hj
  have sub := CoreBound.multiset_eq_of_powers (fun x : P => f x.val) (fun x : Q => g x.val)
    (by simp [pc,qc]) pows
  have split (q : A → ℕ) (U : Finset A) (h : univ.filter (0 < q ·)⊆U) :
      univ.val.map q=(univ : Finset U).val.map (fun x => q x.val)+Multiset.replicate (Fintype.card A-U.card) 0 := by
    have eq : U ∪ Uᶜ=univ := sup_compl_eq_top
    have parts : U.val+Uᶜ.val=(univ : Finset A).val :=
      congrArg Finset.val (show U.disjUnion Uᶜ disjoint_compl_right=univ by rw [disjUnion_eq_union,eq])
    conv_lhs => rw [←parts,Multiset.map_add]
    congr 1
    · simpa [Subtype.restrict_def,Finset.filter_mem_eq_inter] using
        (univ_val_map_subtype_restrict q (· ∈ U)).symm
    · have zero : Uᶜ.val.map q=Uᶜ.val.map (fun _ => 0) := by
        apply Multiset.map_congr rfl
        intro x hx
        exact outside q U h x (mem_compl.mp hx)
      rw [zero,Multiset.map_const',Finset.card_val,card_compl]
  rw [split f P fp,split g Q gq,sub,pc,qc]

/-- Equal moments distinguish sequences obeying either a support cardinality
bound or a maximum bound, even when the choice is different on the two sides. -/
theorem recover {f g : A → ℕ} {k : ℕ} (room : k≤Fintype.card A)
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j)
    (hf : (univ.filter (0 < f ·)).card≤k ∨ ∀ x,f x<k)
    (hg : (univ.filter (0 < g ·)).card≤k ∨ ∀ x,g x<k) :
    univ.val.map f=univ.val.map g := by
  rcases hf with sparse|bounded
  · rcases hg with sparse'|bounded'
    · exact sparse_hist room mom sparse sparse'
    · exact (bounded_hist (fun j hj => (mom j hj).symm) bounded').symm
  · exact bounded_hist mom bounded

private theorem dense_transfer {f g : A → ℕ} {k : ℕ} (even : Even k)
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j) (bounded : ∀ x,f x≤k) :
    (univ.filter (0 < f ·)).card≤(univ.filter (0 < g ·)).card := by
  classical
  let T := (range (k+1)).erase 0
  have cardT : T.card=k := by simp [T,card_erase_of_mem]
  have weight : 0<roots T 0 := by
    simp only [roots,Nat.cast_zero,zero_sub,Finset.prod_neg,cardT,even.neg_one_pow,one_mul]
    apply prod_pos
    intro t ht
    exact_mod_cast Nat.pos_of_ne_zero (ne_of_mem_erase ht)
  have atSmall {z : ℕ} (pos : 0<z) (small : z≤k) : roots T z=0 :=
    roots_zero (mem_erase.mpr ⟨pos.ne',mem_range.mpr (by omega)⟩)
  have atLarge (z : ℕ) (large : k<z) : 0<roots T z := by
    apply prod_pos
    intro t ht
    have h := mem_range.mp (mem_erase.mp ht).2
    exact sub_pos.mpr (by exact_mod_cast (show t<z by omega))
  have zeros (q : A → ℕ) : (univ.filter (fun x => q x=0)).card=Fintype.card A-(univ.filter (0 < q ·)).card := by
    have sets : univ.filter (fun x => q x=0)=(univ.filter (0 < q ·))ᶜ := by ext x; simp
    rw [sets,card_compl]
  have exactF (x : A) : roots T (f x)=(if f x=0 then roots T 0 else 0) := by
    split_ifs with h
    · rw [h]
    · exact atSmall (Nat.pos_of_ne_zero h) (bounded x)
  have lower (x : A) : (if g x=0 then roots T 0 else 0)≤roots T (g x) := by
    split_ifs with h
    · rw [h]
    · by_cases small : g x≤k
      · rw [atSmall (Nat.pos_of_ne_zero h) small]
      · exact (atLarge _ (by omega)).le
  have estimate := sum_le_sum (s:=univ) (fun x _ => lower x)
  rw [←root_mom mom T cardT.le] at estimate
  simp only [exactF,←sum_filter,sum_const,nsmul_eq_mul,zeros] at estimate
  have posf : (univ.filter (0 < f ·)).card≤Fintype.card A := card_le_univ _
  have posg : (univ.filter (0 < g ·)).card≤Fintype.card A := card_le_univ _
  have z := le_of_mul_le_mul_right estimate weight
  omega

/-- For even k, the allowed maximum in the bounded case increases to k. -/
theorem recover_even {f g : A → ℕ} {k : ℕ} (even : Even k) (room : k≤Fintype.card A)
    (mom : ∀ j≤k,(∑ x,f x^j)=∑ x,g x^j)
    (hf : (univ.filter (0 < f ·)).card≤k ∨ ∀ x,f x≤k)
    (hg : (univ.filter (0 < g ·)).card≤k ∨ ∀ x,g x≤k) :
    univ.val.map f=univ.val.map g := by
  rcases hf with sf|bf
  · rcases hg with sg|bg
    · exact sparse_hist room mom sf sg
    · exact sparse_hist room mom sf ((dense_transfer even (fun j hj => (mom j hj).symm) bg).trans sf)
  · rcases hg with sg|bg
    · exact sparse_hist room mom ((dense_transfer even mom bf).trans sg) sg
    · exact bounded_known mom bf bg

#print axioms recover
#print axioms recover_even
end
end DeckLocal.SeventeenCoverage.HalfDegree

