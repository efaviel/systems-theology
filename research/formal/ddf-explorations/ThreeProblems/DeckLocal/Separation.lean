import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Tight degree bounds force entire rectangles of the directed relation.
In particular, every predecessor set comparable to all other predecessor
sets is recovered by its degree, even against an arbitrary competitor. -/

namespace DeckLocal.Separation

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

variable {α β : Type*} [Fintype α] [Fintype β]

def past (r : α → α → Prop) [DecidableRel r] (y : α) : Finset α :=
  univ.filter fun x => r x y

def future (r : α → α → Prop) [DecidableRel r] (x : α) : Finset α :=
  univ.filter (r x)

theorem degree_alignment (r : α → α → Prop) (s : β → β → Prop)
    [DecidableRel r] [DecidableRel s] (h : degreeProfile r = degreeProfile s) :
    ∃ e : α ≃ β, ∀ x, outDeg s (e x) = outDeg r x ∧ inDeg s (e x) = inDeg r x := by
  classical
  let a := fun x => (outDeg r x,inDeg r x)
  let b := fun y => (outDeg s y,inDeg s y)
  have cards (v : ℕ × ℕ) : Fintype.card {x // a x = v} = Fintype.card {y // b y = v} := by
    have eq := congrArg (Multiset.count v) h
    change ((univ : Finset α).val.map a).count v = ((univ : Finset β).val.map b).count v at eq
    simp only [Multiset.count,Multiset.countP_map,← Finset.filter_val,Finset.card_val] at eq
    simpa [Fintype.card_subtype,Function.comp_def,eq_comm] using eq
  let pieces (v : ℕ × ℕ) := Fintype.equivOfCardEq (cards v)
  refine ⟨Equiv.ofFiberEquiv pieces,fun x => ?_⟩
  have e := Equiv.ofFiberEquiv_map pieces x
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

/-- Incoming mass on the indicated columns attains the sum of the row
capacities. This predicate is determined by the directed degree data. -/
def Tight (r : α → α → Prop) [DecidableRel r] (U : Finset α) : Prop :=
  (∑ y ∈ U, inDeg r y) = ∑ x, min (outDeg r x) U.card

variable {r s : α → α → Prop} [DecidableRel r] [DecidableRel s]

private theorem hit_sub (U : Finset α) (x : α) : U.filter (r x) ⊆ future r x :=
  fun _ hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩

private theorem hit_bound (U : Finset α) (x : α) :
    (U.filter (r x)).card ≤ min (outDeg r x) U.card :=
  le_min (card_le_card (hit_sub U x)) (card_le_card (filter_subset _ _))

private theorem hit_sum (U : Finset α) :
    (∑ x, (U.filter (r x)).card) = ∑ y ∈ U, inDeg r y :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

private theorem tight_row (U : Finset α) (h : Tight r U) (x : α) :
    (U.filter (r x)).card = min (outDeg r x) U.card := by
  apply le_antisymm (hit_bound U x)
  by_contra! less
  have hsum := sum_lt_sum (fun a _ => hit_bound (r := r) U a) ⟨x,mem_univ _,less⟩
  exact hsum.ne ((hit_sum U).trans h)

theorem cut_forces (U : Finset α) (h : Tight r U) (x : α) :
    (U.card ≤ outDeg r x → ∀ y ∈ U, r x y) ∧
    (outDeg r x ≤ U.card → ∀ y, r x y → y ∈ U) := by
  have eq := tight_row U h x
  constructor
  · intro large y hy
    have all : U.filter (r x) = U :=
      eq_of_subset_of_card_le (filter_subset _ _) ((min_eq_right large) ▸ eq.ge)
    exact (mem_filter.mp (all ▸ hy)).2
  · intro small y hy
    have all : U.filter (r x) = future r x :=
      eq_of_subset_of_card_le (hit_sub U x) (show outDeg r x ≤ _ by simpa only [min_eq_left small] using eq.ge)
    have mem : y ∈ future r x := mem_filter.mpr ⟨mem_univ _,hy⟩
    exact (mem_filter.mp (all ▸ mem)).1

/-- Equality at a cut is equivalent to containment of every exterior
column in every interior column. -/
theorem tight_iff (U : Finset α) :
    Tight r U ↔ ∀ y ∈ U, ∀ z ∉ U, past r z ⊆ past r y := by
  constructor
  · intro h y hy z hz x hx
    have ab := cut_forces U h x
    obtain big | small := le_total U.card (outDeg r x)
    · exact mem_filter.mpr ⟨mem_univ _,ab.1 big y hy⟩
    · exact (hz (ab.2 small z (mem_filter.mp hx).2)).elim
  · intro ord
    unfold Tight
    rw [← hit_sum U]
    apply sum_congr rfl
    intro x _
    by_cases full : ∀ y ∈ U, r x y
    · have eq : U.filter (r x) = U := filter_true_of_mem full
      have le := (card_le_card (hit_sub (r := r) U x))
      rw [eq] at le ⊢
      exact (min_eq_right le).symm
    · push Not at full
      obtain ⟨y,hy,miss⟩ := full
      have sub : future r x ⊆ U := by
        intro z hz
        by_contra no
        have xz : x ∈ past r z := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
        exact miss (mem_filter.mp (ord y hy z no xz)).2
      have eq := Subset.antisymm (hit_sub (r := r) U x)
        (fun z hz => mem_filter.mpr ⟨sub hz,(mem_filter.mp hz).2⟩)
      rw [eq]
      exact (min_eq_left (card_le_card sub)).symm

theorem tight_congr (hout : ∀ x, outDeg s x = outDeg r x)
    (hin : ∀ x, inDeg s x = inDeg r x) (U : Finset α) : Tight s U ↔ Tight r U := by
  simp only [Tight,hout,hin]

private theorem sub_of_comp {a b : α} (h : past r a ⊆ past r b ∨ past r b ⊆ past r a)
    (le : inDeg r a ≤ inDeg r b) : past r a ⊆ past r b := by
  rcases h with h | h
  · exact h
  · exact (eq_of_subset_of_card_le h le).symm.subset

/-- A column comparable by inclusion with every other column is fixed
entry by entry by the two degree functions, with labels aligned. -/
theorem column_fixed (hout : ∀ x, outDeg s x=outDeg r x)
    (hin : ∀ x, inDeg s x=inDeg r x) (y : α)
    (comparable : ∀ z, past r z ⊆ past r y ∨ past r y ⊆ past r z) (x : α) :
    s x y ↔ r x y := by
  let U : Finset α := univ.filter fun z => inDeg r y ≤ inDeg r z
  let V : Finset α := univ.filter fun z => inDeg r y < inDeg r z
  have low (z) (le : inDeg r z ≤ inDeg r y) := sub_of_comp (comparable z) le
  have high (z) (le : inDeg r y ≤ inDeg r z) := sub_of_comp (comparable z).symm le
  have tU : Tight r U := (tight_iff U).2 (by
    intro a ha b hb
    have hle := (mem_filter.mp ha).2
    have hlt : inDeg r b < inDeg r y := lt_of_not_ge fun v => hb (mem_filter.mpr ⟨mem_univ _,v⟩)
    exact (low b hlt.le).trans (high a hle))
  have tV : Tight r V := (tight_iff V).2 (by
    intro a ha b hb
    have hlt := (mem_filter.mp ha).2
    have hle : inDeg r b ≤ inDeg r y := le_of_not_gt fun v => hb (mem_filter.mpr ⟨mem_univ _,v⟩)
    exact (low b hle).trans (high a hlt.le))
  by_cases rel : r x y
  · have inc : U ⊆ future r x := by
      intro z hz
      have mem := high z (mem_filter.mp hz).2 (mem_filter.mpr ⟨mem_univ _,rel⟩)
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩
    have row : U.card ≤ outDeg s x := (hout x).symm ▸ card_le_card inc
    exact iff_of_true ((cut_forces U ((tight_congr hout hin U).2 tU) x).1 row y
      (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)) rel
  · have inc : future r x ⊆ V := by
      intro z hz
      apply mem_filter.mpr
      refine ⟨mem_univ _,lt_of_not_ge fun le => ?_⟩
      have mem := low z le (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
      exact rel (mem_filter.mp mem).2
    have row : outDeg s x ≤ V.card := (hout x).symm ▸ card_le_card inc
    have no : ¬s x y := by
      intro hy
      have mem := (cut_forces V ((tight_congr hout hin V).2 tV) x).2 row y hy
      exact (lt_irrefl _) (mem_filter.mp mem).2
    exact iff_of_false no rel

#print axioms degree_alignment
#print axioms cut_forces
#print axioms column_fixed

end DeckLocal.Separation

