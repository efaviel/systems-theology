import FCRegular.Regular

/-!
# The block-incidence color used for the four-codegree chart

The arithmetic uses residues modulo two to the sixty-fourth power. Equal
invariants always get the same color. Any collision adds graph edges and
therefore weakens the elimination. The two omitted points are isolated in
the ten-point representation and each contributes the constant `mix 0`.
-/

namespace ThreeProblems.FCRegular.Fingerprint

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue

set_option maxHeartbeats 1600000

def modulus : ℕ := 2^64

def mix (x : ℕ) : ℕ :=
  let a := (x+0x9e3779b97f4a7c15)%modulus
  let b := ((a ^^^ (a >>> 30))*0xbf58476d1ce4e5b9)%modulus
  let c := ((b ^^^ (b >>> 27))*0x94d049bb133111eb)%modulus
  c ^^^ (c >>> 31)

def tag (B : Blocks 10) (z u : Fin 10) :=
  mix (2*(9*vertexDegree B u+codegree B u z)+(if u=z then 1 else 0))

def weight (B : Blocks 10) (z : Fin 10) (a : Finset (Fin 10)) :=
  mix (∑ u ∈ a, tag B z u)

def key (B : Blocks 10) (z : Fin 10) :=
  (mix (1024+vertexDegree B z) + (∑ u : Fin 10, tag B z u) +
    (∑ a ∈ B, weight B z a) + 2*(modulus-mix 0))%modulus

private theorem deg (e : Equiv.Perm (Fin 10)) (B : Blocks 10) (u : Fin 10) :
    vertexDegree (rename e B) (e u) = vertexDegree B u := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

private theorem tag_map (e : Equiv.Perm (Fin 10)) (B : Blocks 10) (z u : Fin 10) :
    tag (rename e B) (e z) (e u) = tag B z u := by
  simp [tag,deg,codegree_rename]

private theorem weight_map (e : Equiv.Perm (Fin 10)) (B : Blocks 10) (z : Fin 10)
    (a : Finset (Fin 10)) : weight (rename e B) (e z) (e.finsetCongr a) = weight B z a := by
  simp [weight,Equiv.finsetCongr_apply,tag_map]

theorem invariant (e : Equiv.Perm (Fin 10)) (B : Blocks 10) (z : Fin 10) :
    key (rename e B) (e z) = key B z := by
  have hpoint : (∑ u : Fin 10, tag (rename e B) (e z) u) = ∑ u : Fin 10, tag B z u := by
    symm
    apply Fintype.sum_equiv e
    intro u
    exact (tag_map e B z u).symm
  have hblock : (∑ a ∈ rename e B, weight (rename e B) (e z) a) = ∑ a ∈ B, weight B z a := by
    change (∑ a ∈ B.map e.finsetCongr.toEmbedding, weight (rename e B) (e z) a) = _
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun a _ => weight_map e B z a)
  simp only [key,deg,hpoint,hblock]

def chart (arcs : ℕ → ℕ → ℕ → Prop) : TriangleChart := ⟨key,invariant,arcs⟩

def DegreeRestrictedCover (rows : List (List ℕ)) : Prop :=
  ∀ B : Blocks 9, FourUniform B → B.card = 12 → HasDeficientExtension B →
    (∀ v, 4 ≤ vertexDegree B v ∧ vertexDegree B v ≤ 8) → Capped 4 B → Covered B rows

/-- A catalogue may retain extra positive rows. The remaining conditions
can be checked separately on each nine-point representative. -/
theorem boundary_of_rows (ch : TriangleChart) (rows : List (List ℕ))
    (cover : DegreeRestrictedCover rows)
    (checks : ∀ row ∈ rows, (¬ HasDeficientExtension (unpack 9 row)) ∨
      ∃ k, ch.Admitted (unpack 9 row) k) : ch.NineBoundary := by
  intro B hu hc bad hd hcap
  obtain ⟨r,hr,e,he⟩ := cover B hu hc bad hd hcap
  rcases checks r hr with red | ⟨k,hk⟩
  · exact (red (he ▸ deficient_rename e bad)).elim
  · exact ⟨e,k,he ▸ hk⟩

#print axioms invariant
#print axioms boundary_of_rows

end ThreeProblems.FCRegular.Fingerprint
