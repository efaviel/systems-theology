import FCSearch.PairCompletion
import FCSearch.PairExtras
import FCSearch.PairTypes
import FCSearch.Five

/-! A verified side certificate excludes every ten-point completion of its
listed marked blocks and every possible choice on the joint pair. -/

namespace ThreeProblems.FCSearch.PairSubject

open ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.Hyper ThreeProblems.FCSearch.PackedSupport
open ThreeProblems.FCSearch.Colors ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCNineCover.Moves (swapValid)
open ThreeProblems.FCSeedEight.Fast (Swap)
open ThreeProblems.FCSearch.Clique (Pattern)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 2000000

def entryOK (q : Batch) (e : Entry) := e.ids.all (· < Five.pool.size) &&
  PairCompletion.check q.anchor Five.pool q.degree e.marker e.ids e.tree

def entryAt (q : Batch) (i : Nat) : Bool := q.entries[i]?.any (entryOK q)

structure Done (q : Batch) : Prop where
  old : ∀ a ∈ q.anchor.anchor.base, a < 2^9
  all : ∀ e ∈ q.entries, entryOK q e = true
  incident : ∀ H : Blocks 10, (∀ a ∈ q.anchor.anchor.base, maskSet 10 a ∈ H) → HasDeficientExtension H →
    Support Five.pool q.anchor (fun i => maskSet 10 (vertex Five.pool i) ∈ H)

theorem by_packed {q : Batch} {table : Array Swap} {codes : Array Nat} {ws : Words} {db : Array Pattern}
    (valid : ∀ t ∈ table, swapValid 10 t) (lib : codes = library db) (bounds : bounded db)
    (tests : Tested table codes Five.pool q.anchor ws) (cohere : Fast.coherent q.anchor.anchor Five.pool.size)
    (old : q.anchor.anchor.base.all (· < 2^9)) (run : RangePasses (entryAt q) 0 q.entries.size)
    (pos : ∀ p ∈ db, ¬HasDeficientExtension (maskFamily p.n p.blocks)) : Done q := by
  refine ⟨fun a ha => of_decide_eq_true (List.all_eq_true.mp old a ha),?_,
    fun _ hs bad => witnesses valid (library_sound lib bounds pos) tests cohere hs bad⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp he
  simpa [entryAt,hi] using run i (Nat.zero_le i) hi

private theorem poolFacts : ∀ i : Fin Five.pool.size, vertex Five.pool i < 2^10 ∧
    (vertex Five.pool i).testBit 9 = true := by decide +kernel

private theorem poolInjective : Function.Injective (fun i : Fin Five.pool.size => vertex Five.pool i) := by
  unfold Function.Injective
  decide +kernel

theorem excludes {q : Batch} (done : Done q) {e : Entry} (mem : e ∈ q.entries)
    {y : Fin 9} (marker : e.marker = y.val) {H : Blocks 10} (uniform : FourUniform H)
    (degree : vertexDegree H (Fin.last 9) = q.degree)
    (base : deleteVertexFamily (Fin.last 9) H = maskFamily 9 q.anchor.anchor.base)
    (side : maskFamily 10 (e.ids.map (vertex Five.pool)) =
      ((incident (Fin.last 9) H).filter (y ∉ ·)).image markedBlock) : ¬HasDeficientExtension H := by
  intro bad
  obtain ⟨valid,run⟩ := Bool.and_eq_true_iff.mp (done.all e mem)
  have inRange (i) (hi : i ∈ e.ids) : i < Five.pool.size :=
    of_decide_eq_true (List.all_eq_true.mp valid i hi)
  have bound (a) (ha : a ∈ e.ids.map (vertex Five.pool)) : a < 2^10 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact (poolFacts ⟨i,inRange i hi⟩).1
  have recH := PairGeometry.last_reconstruct H
  rw [base] at recH
  have supplied := done.incident H (fun _ ha => by rw [recH]; exact old_in_restore done.old _ ha) bad
  obtain ⟨s,sub,len,present⟩ := choose_indices Five.pool Five.full
    (B := maskFamily 9 q.anchor.anchor.base) (incident_uniform (Fin.last 9) H uniform)
  rw [← recH] at present
  rw [card_incident,degree] at len
  have chosen (i : Nat) (hi : i ∈ s.toFinset) :=
    And.intro (List.mem_range.mp (sub.subset (List.mem_toFinset.mp hi))) (present i (List.mem_toFinset.mp hi))
  rw [marker] at run
  apply PairCompletion.sound supplied (fun i hi => ⟨inRange i hi,
    PairGeometry.extra_in_family side (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩)
    (by simpa [List.toFinset_card_of_nodup (List.nodup_range.sublist sub)] using len) chosen _ run
  intro i hi notFixed
  apply Bool.eq_true_of_ne_false
  intro away
  have lim := (chosen i hi).1
  have h := poolFacts ⟨i,lim⟩
  have inside := PairGeometry.avoids_in_extra side bound h.1 h.2 away (chosen i hi).2
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp inside
  have inj := poolInjective (a₁ := (⟨j,inRange j hj⟩ : Fin Five.pool.size)) (a₂ := ⟨i,lim⟩) eq
  have ji : j = i := congrArg (fun a : Fin Five.pool.size => a.val) inj
  exact notFixed (ji ▸ hj)

end ThreeProblems.FCSearch.PairSubject
