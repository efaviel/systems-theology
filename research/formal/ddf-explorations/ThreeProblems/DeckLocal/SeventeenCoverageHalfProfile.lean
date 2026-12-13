import DeckLocal.SeventeenCoverageHalfDegree
import DeckLocal.SeventeenCoverageFourteen
import DeckLocal.SeventeenCoverageTwoDelete

/-! Reconstructing all joint degrees of a height-two relation near the
half-size deck threshold. The height restriction is imposed on the source. -/

namespace DeckLocal.SeventeenCoverage.HalfDegree

open Finset DeckLocal.Components DeckLocal.SeventeenCoverage.Middle
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private theorem support_bound {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (source : ∀ x,¬BetweenSides r x) (x : Fin n) :
    outDeg r x+(univ.filter (0 < outDeg r ·)).card≤n := by
  classical
  let U := univ.filter (0 < outDeg r ·)
  have sub : univ.filter (r x)⊆Uᶜ := by
    intro y hy
    apply mem_compl.mpr
    intro pos
    obtain ⟨z,hz⟩ := card_pos.mp (mem_filter.mp pos).2
    exact source y ⟨⟨x,(mem_filter.mp hy).2⟩,⟨z,(mem_filter.mp hz).2⟩⟩
  have hh := card_le_card sub
  rw [card_compl,Fintype.card_fin] at hh
  have hu : U.card≤n := by simpa using card_le_univ U
  change (univ.filter (r x)).card+U.card≤n
  omega

private theorem out {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s (k+1)) (fit : k+1≤n) (size : n≤2*k ∨ Even k ∧ n≤2*k+1)
    (hr : ∀ x,¬BetweenSides r x) (hs : ∀ x,¬BetweenSides s x) :
    univ.val.map (outDeg r)=univ.val.map (outDeg s) := by
  have mom := fun j (hj : j≤k) => Spectrum.power deck fit j (by omega)
  have kr : k≤Fintype.card (Fin n) := by simpa using Nat.le_of_lt fit
  have bounded (q : Fin n → Fin n → Prop) [DecidableRel q] (h : ∀ x,¬BetweenSides q x) :=
    fun x => support_bound h x
  rcases size with tight|⟨even,long⟩
  · apply recover kr mom
    · by_cases sp : (univ.filter (0 < outDeg r ·)).card≤k
      · exact Or.inl sp
      · exact Or.inr fun x => by have := bounded r hr x; omega
    · by_cases sp : (univ.filter (0 < outDeg s ·)).card≤k
      · exact Or.inl sp
      · exact Or.inr fun x => by have := bounded s hs x; omega
  · apply recover_even even kr mom
    · by_cases sp : (univ.filter (0 < outDeg r ·)).card≤k
      · exact Or.inl sp
      · exact Or.inr fun x => by have := bounded r hr x; omega
    · by_cases sp : (univ.filter (0 < outDeg s ·)).card≤k
      · exact Or.inl sp
      · exact Or.inr fun x => by have := bounded s hs x; omega

private theorem transfer {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (room : 3≤k) (fit : k≤n) (hr : ∀ x,¬BetweenSides r x) :
    ∀ x,¬BetweenSides s x := by
  intro x ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  obtain ⟨e,eq⟩ := DeckLocal.local_perm (DeckLocal.sameDeck_symm deck) fit {a,x,b} (card_le_three.trans room)
  exact hr (e x) ⟨⟨e a,(eq a (by simp) x (by simp)).mpr ha⟩,⟨e b,(eq x (by simp) b (by simp)).mpr hb⟩⟩

private theorem split (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r] (h : ∀ x,¬BetweenSides r x)
    (w : ℕ×ℕ → ℤ) : (∑ x,w (outDeg r x,inDeg r x))+(∑ _ : Fin n,w (0,0))=
      (∑ x,w (outDeg r x,0))+(∑ x,w (0,inDeg r x)) := by
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases pure_degree r x (h x) with eq|eq
  · simp [eq,add_comm]
  · simp [eq]

private theorem count (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r] (v : ℕ×ℕ) :
    ((degreeProfile r).count v:ℤ)=∑ x : Fin n,if (outDeg r x,inDeg r x)=v then 1 else 0 := by
  rw [degreeProfile,Multiset.count_map,sum_boole]
  simp only [eq_comm (a:=v)]
  rfl

private theorem weighted {n : ℕ} {f g : Fin n → ℕ} (h : univ.val.map f=univ.val.map g) (w : ℕ → ℤ) :
    (∑ x,w (f x))=∑ x,w (g x) := by
  have eq := congrArg (fun S : Multiset ℕ => (S.map w).sum) h
  simpa only [Multiset.map_map,Function.comp_def,Finset.sum_map_val] using eq

/-- An arbitrary competitor of a height-two source with the same directed
(k+1)-deck has the same full joint degrees at n≤2k, and also at n=2k+1 for even k. -/
theorem profile {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s (k+1)) (room : 2≤k) (fit : k+1≤n) (size : n≤2*k ∨ Even k ∧ n≤2*k+1)
    (source : ∀ x,¬BetweenSides r x) : degreeProfile r=degreeProfile s := by
  have mate := transfer deck (by omega) fit source
  have ow := out deck fit size source mate
  have inn := out (sameDeck_flip deck fit) fit size (fun x h => source x ⟨h.2,h.1⟩)
    (fun x h => mate x ⟨h.2,h.1⟩)
  apply Multiset.ext.mpr
  intro v
  let w (p : ℕ×ℕ) : ℤ := if p=v then 1 else 0
  have a := split n r source w
  have b := split n s mate w
  have a' := weighted ow (fun d => w (d,0))
  have b' : (∑ x,w (0,inDeg r x))=∑ x,w (0,inDeg s x) := weighted inn (fun d => w (0,d))
  have eq : (∑ x,w (outDeg r x,inDeg r x))=∑ x,w (outDeg s x,inDeg s x) := by omega
  exact_mod_cast (count n r v).trans (eq.trans (count n s v).symm)

private theorem reduced {A : Type} {n : ℕ} (r : A → A → Prop) (e : Fin n ≃ {x // ¬BetweenSides r x}) :
    ∀ i,¬BetweenSides (fun u v => r (e u).val (e v).val) i := by
  intro i ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact (e i).property ⟨⟨(e a).val,ha⟩,⟨(e b).val,hb⟩⟩

/-- A raw fourteen-point reversal candidate with two uniform middle points
reduces to a directed seven-deck pair with full joint degree agreement on twelve points. -/
theorem chiral {r : Fin 14 → Fin 14 → Prop} [DecidableRel r]
    (deck : SameDeck r (flipRel r) 9) (degree : degreeProfile r=degreeProfile (flipRel r))
    {d : Bool → ℕ} (same : Uniform r d) (two : (middles r).card=2) :
    ∃ e : Fin 12 ≃ {x : Fin 14 // ¬BetweenSides r x},
      let R := fun a b => r (e a).val (e b).val
      SameDeck R (flipRel R) 7 ∧ degreeProfile R=degreeProfile (flipRel R) := by
  obtain ⟨e,h⟩ := Middle.chiral_fourteen deck degree same two
  exact ⟨e,h,profile (k:=6) h (by decide) (by decide) (Or.inl (by decide)) (reduced r e)⟩

/-- For every numbering of the two thirteen-point bases, a bounded
seventeen-point candidate with two uniform middle events has both a matching
directed seven-deck and matching full ordered degree data after deleting them. -/
theorem seventeen (P Q : BoundedCausalSet (Fin 17)) [DecidableRel P.before] [DecidableRel Q.before]
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    {d : Bool → ℕ} (same : Uniform (inner P) d) (two : (middles (inner P)).card=2) :
    Uniform (inner Q) d ∧ (middles (inner Q)).card=2 ∧
      ∀ (e : Fin 13 ≃ {x // ¬BetweenSides (inner P) x}) (f : Fin 13 ≃ {x // ¬BetweenSides (inner Q) x}),
        let R := fun a b => inner P (e a).val (e b).val
        let S := fun a b => inner Q (f a).val (f b).val
        SameDeck R S 7 ∧ degreeProfile R=degreeProfile S := by
  classical
  obtain ⟨uq,eq,cs⟩ := bounded_two_middle (t:=15) (k:=7) P Q rfl (by decide) five deck same two.le
  refine ⟨uq,eq ▸ two,?_⟩
  intro e f
  let R (a b : Fin 13) := inner P (e a).val (e b).val
  let S (a b : Fin 13) := inner Q (f a).val (f b).val
  let u : R ≃r baseAll (inner P) := ⟨e,Iff.rfl⟩
  let v : S ≃r baseAll (inner Q) := ⟨f,Iff.rfl⟩
  have de : SameDeck R S 7 := raw_deck_of_counts (counts_congr u.symm v.symm cs) (le_refl _)
  exact ⟨de,profile (k:=6) de (by decide) (by decide) (Or.inr ⟨by decide,by decide⟩) (reduced (inner P) e)⟩

#print axioms profile
#print axioms chiral
#print axioms seventeen

end
end DeckLocal.SeventeenCoverage.HalfDegree

