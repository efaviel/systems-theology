import DeckFork.SeventeenAnchorCyclicGeometry
import DeckFork.SeventeenAnchorOrbit

/-! The signed difference of the two directed fork counts on a punctured
three-rank cyclic order reads the difference in its two shift counts. -/

namespace DeckFork.SeventeenAnchor.Cyclic
open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Fin.CommRing

private def bit (S : Finset G) (x : G) : ℤ := if x∈S then 1 else 0

private theorem bit_sq (S : Finset G) (x : G) : bit S x^2=bit S x := by
  by_cases h : x∈S <;> simp [bit,h]

private theorem sum_bit (S : Finset G) : ∑ x,bit S x=S.card := by simp [bit]

private theorem shift_sum (S : Finset G) (i : G) : ∑ x,bit S (x-i)=S.card := by
  let e : G ≃ G := ⟨fun x => x-i,fun x => x+i,fun x => sub_add_cancel x i,fun x => add_sub_cancel_right x i⟩
  exact (e.sum_comp (bit S)).trans (sum_bit S)

private theorem reverse_sum (S : Finset G) (i : G) : ∑ x,bit S (i-x)=S.card := by
  let e : G ≃ G := ⟨fun x => i-x,fun x => i-x,fun x => sub_sub_cancel i x,fun x => sub_sub_cancel i x⟩
  exact (e.sum_comp (bit S)).trans (sum_bit S)

def outgoing {V : Type} [Fintype V] (q : V→V→Prop) [DecidableRel q] (x : V) : ℤ :=
  ∑ y,if q x y then 1 else 0

def incoming {V : Type} [Fintype V] (q : V→V→Prop) [DecidableRel q] (x : V) : ℤ :=
  ∑ y,if q y x then 1 else 0

private theorem low_out (S T U : Finset G) (i : G) :
    outgoing (Raw S T U) (.inl i)=U.card+S.card-bit S (-i) := by
  unfold outgoing
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ _ : G,(0:ℤ))+((∑ j : Fin 4,bit S (j.succ-i))+∑ l : G,bit U (l-i))=_
  have h := Fin.sum_univ_succ (fun j : G => bit S (j-i))
  rw [shift_sum] at h
  simp only [zero_sub] at h
  simp only [sum_const_zero,zero_add,shift_sum]
  omega

private theorem high_in (S T U : Finset G) (l : G) :
    incoming (Raw S T U) (.inr (.inr l))=U.card+T.card-bit T l := by
  unfold incoming
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i : G,bit U (l-i))+((∑ j : Fin 4,bit T (l-j.succ))+∑ _ : G,(0:ℤ))=_
  have h := Fin.sum_univ_succ (fun j : G => bit T (l-j))
  rw [reverse_sum] at h
  simp only [sub_zero] at h
  simp only [sum_const_zero,add_zero,reverse_sum]
  omega

private theorem mid_out (S T U : Finset G) (j : Fin 4) :
    outgoing (Raw S T U) (.inr (.inl j))=T.card := by
  unfold outgoing
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ _ : G,(0:ℤ))+((∑ _ : Fin 4,(0:ℤ))+∑ l : G,bit T (l-j.succ))=_
  simp [shift_sum]

private theorem mid_in (S T U : Finset G) (j : Fin 4) :
    incoming (Raw S T U) (.inr (.inl j))=S.card := by
  unfold incoming
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i : G,bit S (j.succ-i))+((∑ _ : Fin 4,(0:ℤ))+∑ _ : G,(0:ℤ))=_
  simp [reverse_sum]

private theorem low_in (S T U : Finset G) (i : G) : incoming (Raw S T U) (.inl i)=0 := by
  simp only [incoming,Raw,ite_false,sum_const_zero]

private theorem high_out (S T U : Finset G) (l : G) : outgoing (Raw S T U) (.inr (.inr l))=0 := by
  simp only [outgoing,Fintype.sum_sum_type,Raw,ite_false,sum_const_zero,add_zero]

private theorem square_sum (f : G → ℤ) (N z : ℤ) (total : ∑x,f x=z) (one : ∀x,f x^2=f x) :
    ∑ x,(N-f x)^2=5*N^2-2*N*z+z := by
  calc
    _ = ∑ x,(N^2-2*N*f x+f x^2) := sum_congr rfl fun x _ => by ring
    _ = _ := by simp only [one,sum_add_distrib,sum_sub_distrib,←mul_sum,total,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_ofNat]

/-- The difference of the squared outdegree and indegree sums factors
without any assumptions on the shift sets. -/
theorem square_difference (S T U : Finset G) :
    (∑ x,outgoing (Raw S T U) x^2)-(∑ x,incoming (Raw S T U) x^2)=
      ((S.card:ℤ)-T.card)*(8*U.card+1-S.card-T.card) := by
  simp only [Fintype.sum_sum_type,low_out,mid_out,high_out,low_in,mid_in,high_in,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have lower := square_sum (fun i => bit S (-i)) ((U.card:ℤ)+S.card) S.card
    (by simpa only [zero_sub] using reverse_sum S 0) (fun i => bit_sq S (-i))
  have upper := square_sum (bit T) ((U.card:ℤ)+T.card) T.card (sum_bit T) (bit_sq T)
  rw [lower,upper]
  ring

def toIndex : Carrier ≃ Fin 14 := ((Equiv.refl G).sumCongr (finSumFinEquiv (m:=4) (n:=5))).trans finSumFinEquiv
def order (S T U : Finset G) (x y : Fin 14) := Raw S T U (toIndex.symm x) (toIndex.symm y)
instance (S T U : Finset G) : DecidableRel (order S T U) := fun x y =>
  inferInstanceAs (Decidable (Raw S T U (toIndex.symm x) (toIndex.symm y)))

private theorem raw_out_fin (S T U : Finset G) (x : Carrier) :
    outgoing (order S T U) (toIndex x)=outgoing (Raw S T U) x := by
  unfold outgoing order
  simp only [Equiv.symm_apply_apply]
  exact toIndex.symm.sum_comp (fun y => (if Raw S T U x y then (1:ℤ) else 0))

private theorem raw_in_fin (S T U : Finset G) (x : Carrier) :
    incoming (order S T U) (toIndex x)=incoming (Raw S T U) x := by
  unfold incoming order
  simp only [Equiv.symm_apply_apply]
  exact toIndex.symm.sum_comp (fun y => (if Raw S T U y x then (1:ℤ) else 0))

private theorem out_square_total {n : ℕ} (q : Fin n → Fin n → Prop) [DecidableRel q] :
    total q (glue (upperDegree () 0) (upperDegree () 0)) = ∑ x,outgoing q x^2 := by
  rw [total_rooted]
  simp only [rooted_glue,rooted_upperDegree,sub_zero]
  have same (x : Fin n) : outgoing q x = (outDeg q x : ℤ) := by simp [outgoing,outDeg,sum_boole]
  convert! vertex_sum (fun z : Unit → Fin n => (outDeg q (z ()):ℤ)*(outDeg q (z ()))) using 1
  · congr 1
    ext; simp
  · simp only [same,pow_two]

theorem square_equal_of_reversed {n k : ℕ} (q : Fin n → Fin n → Prop) [DecidableRel q] (hk : k≤n) (size : 3≤k)
    (deck : SameDeck q (fun x y => q y x) k) : ∑ x,outgoing q x^2=∑ x,incoming q x^2 := by
  have h := observes_of_sameDeck deck hk _ (glue (upperDegree () 0) (upperDegree () 0))
    (by simpa only [Fintype.card_sum,Fintype.card_unit] using size)
  exact (out_square_total q).symm.trans (h.trans (out_square_total (fun x y => q y x)))

theorem vanishing_product {k : ℕ} (floor : 3≤k) (room : k≤14) (S T U : Finset G)
    (deck : SameDeck (order S T U) (fun x y => order S T U y x) k) :
    ((S.card:ℤ)-T.card)*(8*U.card+1-S.card-T.card)=0 := by
  have eq := square_equal_of_reversed (order S T U) room floor deck
  rw [←toIndex.sum_comp (fun x => outgoing (order S T U) x^2),
    ←toIndex.sum_comp (fun x => incoming (order S T U) x^2)] at eq
  simp only [raw_out_fin,raw_in_fin] at eq
  have prod := square_difference S T U
  rw [eq,sub_self] at prod
  exact prod.symm

theorem counts_equal_general {k : ℕ} (floor : 3≤k) (room : k≤14)
    (S T U : Finset G) (cover : ∀ z,HasSum S T z → z∈U) (s0 : S.Nonempty) (t0 : T.Nonempty)
    (deck : SameDeck (order S T U) (fun x y => order S T U y x) k) : S.card=T.card := by
  have prod := vanishing_product floor room S T U deck
  have shifts (A B : Finset G) (c : G) (contains : ∀x∈A,x+c∈B) : A.card≤B.card := by
    apply card_le_card_of_injOn (fun x => x+c) contains
    exact fun x _ y _ h => add_right_cancel h
  obtain ⟨s,hs⟩ := s0
  obtain ⟨t,ht⟩ := t0
  have su := shifts S U t (fun x hx => cover (x+t) ⟨x,hx,by simpa using ht⟩)
  have tu := shifts T U s (fun x hx => cover (x+s) ⟨s,hs,by simpa using hx⟩)
  have pos : 0 < 8*(U.card:ℤ)+1-S.card-T.card := by omega
  rcases mul_eq_zero.1 prod with h|h
  · exact_mod_cast sub_eq_zero.1 h
  · omega

/-- No nonempty adjacent shift sets in this cyclic puncture family can
produce a chiral fourteen-point source with a reversal-invariant nine-deck. -/
theorem no_chiral (S T U : Finset G) (cover : ∀ z,HasSum S T z → z∈U) (s0 : S.Nonempty) (t0 : T.Nonempty)
    (deck : SameDeck (order S T U) (fun x y => order S T U y x) 9) :
    Nonempty (order S T U ≃r (fun x y => order S T U y x)) := by
  obtain ⟨f⟩ := reversal (counts_equal_general (by decide) (by decide) S T U cover s0 t0 deck) cover
  let i : Raw S T U ≃r order S T U := ⟨toIndex,by intro x y; simp [order]⟩
  let j : (fun x y => Raw S T U y x) ≃r (fun x y => order S T U y x) := ⟨toIndex,by intro x y; simp [order]⟩
  exact ⟨i.symm.trans (f.trans j)⟩

#print axioms square_difference
#print axioms no_chiral
end DeckFork.SeventeenAnchor.Cyclic

