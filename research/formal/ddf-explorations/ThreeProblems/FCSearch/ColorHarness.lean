import FCSearch.Colors
import FCSearch.Residual

namespace ThreeProblems.FCSearch.Colors

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Screen ThreeProblems.FCSearch.Augment
open ThreeProblems.FCSearch.Clique ThreeProblems.FCSearch.Hyper
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 1500000

def Ready (db : Array Pattern) (n : Nat) (pool : Array Nat) (r : Record) : Bool :=
  checkSingles db n pool r.anchor && checkPairs db n pool r.anchor &&
    r.cuts.all (cutOK db n pool r.anchor.base)

private theorem opposite {C : Anchor} {s : List Nat}
    (h : s.Pairwise (fun i j => pair C i j = true)) {i j : Nat}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) : pair C i j = true := by
  induction s with
  | nil => simp at hi
  | cons z zs ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hi with hz | hi <;> rcases List.mem_cons.mp hj with hz' | hj
    · exact False.elim (ne (hz.trans hz'.symm))
    · exact hz ▸ head j hj
    · subst j
      simpa only [pair,max_comm i z,min_comm i z] using head i hi
    · exact ih tail hi hj

theorem sound {db : Array Pattern} {n d : Nat} {pool : Array Nat} {r : Record} {t : Tree}
    (positive : ∀ q ∈ db, ¬HasDeficientExtension (maskFamily q.n q.blocks))
    (inputs : Ready db n pool r = true) (cohere : Fast.coherent r.anchor pool.size)
    (checked : verify r.anchor r.cuts t d 0 r.anchor.allowed = true)
    {H : Family (Fin n)} (base : ∀ a ∈ r.anchor.base, maskSet n a ∈ H)
    {s : List Nat} (sub : s.Sublist (List.range pool.size)) (card : s.length = d)
    (chosen : ∀ i ∈ s, maskSet n (vertex pool i) ∈ H) : ¬ HasDeficientExtension H := by
  intro deficient
  simp only [Ready,Bool.and_eq_true] at inputs
  obtain ⟨⟨singles,pairs⟩,certs⟩ := inputs
  obtain ⟨valid,edges⟩ := subclique positive singles pairs base sub chosen deficient
  let P (i : Nat) := maskSet n (vertex pool i) ∈ H
  have deny : Denies r.cuts P := by
    intro Y id ok known
    unfold hit at ok
    cases eh : r.cuts[id]? with
    | none => simp [eh] at ok
    | some c =>
      simp only [eh,Option.any_some,beq_iff_eq] at ok
      have mem := Array.mem_of_getElem? eh
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
      have ⟨ks,wit⟩ := Bool.and_eq_true_iff.mp (Array.all_eq_true.mp certs i hi)
      apply packed_excludes positive wit (fun a ha => ?_) deficient
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
        exact known j (bit_and_subset ok (List.all_eq_true.mp ks j hj))
      · exact base a ha
  apply verify_sound deny t (s := s.toFinset) (by simp [Known,present]) (fun _ hi => chosen _ (List.mem_toFinset.mp hi))
    (fun i hi => (List.mem_filter.mp (valid.subset (List.mem_toFinset.mp hi))).2) _
    (by simpa [List.toFinset_card_of_nodup (List.nodup_range.sublist sub)] using card) checked
  intro i hi j hj ne
  have hI := List.mem_toFinset.mp hi
  have hJ := List.mem_toFinset.mp hj
  have eq := List.all_eq_true.mp (List.all_eq_true.mp cohere i (sub.subset hI)) j (sub.subset hJ)
  exact (beq_iff_eq.mp eq).trans (opposite edges hI hJ ne)

def Solved (db : Array Pattern) (n d : Nat) (pool : Array Nat) (r : Record) : Prop :=
  ∀ (_pos : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    (_bounds : ∀ a ∈ r.anchor.base, a < 2^n)
    (_full : ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t)
    (T : Family (Fin n)), T.card = d → (∀ v ∈ T, v.card = 3) →
      ¬ HasDeficientExtension (restore (maskFamily n r.anchor.base) T)

theorem of_tape {db : Array Pattern} {n d : Nat} {pool : Array Nat} {r : Record}
    (checked : Hyper.check db (n+1) d pool r = true) : Solved db n d pool r :=
  fun p bounds full _ h hu => Hyper.normalized p checked bounds full h hu

theorem of_colors {db : Array Pattern} {n d : Nat} {pool : Array Nat} {r : Record} {t : Tree}
    (inputs : Ready db (n+1) pool r) (cohere : Fast.coherent r.anchor pool.size)
    (checked : verify r.anchor r.cuts t d 0 r.anchor.allowed = true) : Solved db n d pool r := by
  intro p bounds full T h hu
  obtain ⟨s,hs,len,hit⟩ := choose_indices pool full hu
  exact sound p inputs cohere checked (fun _ ha => old_in_restore bounds T ha) hs (len.trans h) hit

theorem eliminate {n d : Nat} {db : Array Pattern} {pool : Array Nat} {records : List Record}
    (full : ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t)
    (run : ∀ r ∈ records, Solved db n d pool r)
    (old : (records.map (fun r => r.anchor.base)).all (fun a => a.all (fun b => decide (b < 2^n))) = true)
    (positive : ∀ q ∈ db, ¬HasDeficientExtension (maskFamily q.n q.blocks))
    {H : Family (Fin (n+1))} (uniform : FourUniform H) {x : Fin (n+1)}
    (degree : vertexDegree H x = d) (cov : Covered (deleteVertexFamily x H) (records.map (fun r => r.anchor.base))) :
    ¬ HasDeficientExtension H := by
  intro bad
  obtain ⟨row,hrow,e,he⟩ := cov
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨T,hT,ht,eq⟩ := normalized_augmentation x H uniform (maskFamily n r.anchor.base) e he
  have low := List.all_eq_true.mp old _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  apply run r hr positive (fun b hb => of_decide_eq_true (List.all_eq_true.mp low b hb)) full T (hT.trans degree) ht
  rw [← eq]
  exact deficient_rename _ bad

end ThreeProblems.FCSearch.Colors
