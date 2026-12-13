import FCRegular.CheckedRegular
import FCRegular.SieveRanks
import FCRegular.LayerMasks
import FCRegular.TailChecks

/-! The final 245 nine-point families all leave the cap-four sieve within two rounds. -/

namespace ThreeProblems.FCRegular.Tail

open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCRegular.Triangle
open ThreeProblems.FCRegular.Fingerprint

set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

def graphs (k : ℕ) := if k=0 then graph0 else graph1

def candidates : Sieve.Candidates := (rows.map (fun r => unpack 9 r.blocks)).toFinset

theorem removed (r : Row) (hr : r ∈ rows) :
    r.level < 2 ∧ (projectedLayers project graphs).Admitted (unpack 9 r.blocks) r.level := by
  have ok := List.all_eq_true.mp edges r hr
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.2,mask_admitted_at (List.all_eq_true.mp roots r hr) ?_⟩
  intro l hl
  have le := ok.2
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl|rfl
  · exact ok.1.1
  · exact ok.1.2

private theorem projected_roots (enc : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (B : Blocks 9) (i j : Fin 9) :
    (projectedLayers enc g).rooted B i j = enc (baseChart.rooted B i j) := rfl

private theorem two_steps (enc : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (rs : List Row)
    (cut : ∀ r ∈ rs,r.level<2 ∧ (projectedLayers enc g).Admitted (unpack 9 r.blocks) r.level) :
    Sieve.layer baseChart ((rs.map (fun r => unpack 9 r.blocks)).toFinset) 2 = ∅ := by
  refine Sieve.empty_of_projected baseChart (projectedLayers enc g) enc
    (projected_roots enc g) _ 2 ?_
  intro H hH
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hH)
  exact ⟨r.level,cut r hr⟩

theorem last_two : Sieve.layer baseChart candidates 2 = ∅ :=
  two_steps project graphs rows removed

theorem complete_of_first_ten (s : Sieve.Candidates)
    (checked : Sieve.layer baseChart s 10 ⊆ candidates) :
    Sieve.layer baseChart s 12 = ∅ := by
  change Sieve.layer baseChart s (10+2) = ∅
  rw [Sieve.layer_add]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  have mem := Sieve.layers_mono baseChart checked 2 hB
  rw [last_two] at mem
  exact Finset.notMem_empty B mem

theorem boundary_of_first_ten
    (base7 base8 ground : List (List ℕ)) (seven : Covers 8 7 base7) (eight : Covers 8 8 base8)
    (augment : SeedHash.Augmentations base7 base8 (ground++positiveRows))
    (early : Sieve.layer baseChart ((ground.map (unpack 9)).toFinset) 10 ⊆ candidates) :
    (checked_chart_from_eight ground).NineBoundary :=
  checked_boundary_from_eight base7 base8 ground seven eight augment (complete_of_first_ten _ early)

#print axioms last_two
#print axioms complete_of_first_ten
#print axioms boundary_of_first_ten

end ThreeProblems.FCRegular.Tail
