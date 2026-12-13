import FCRegular.NineSeed

/-!
# The eight-point fingerprint in the minimum-degree augmentation

Each vertex carries the multiset of degree and codegree data over all other
labels and itself. Each block contributes a mixed sum of its vertex tags.
Every covered deletion has the fingerprint of a capped seed in the catalogue.
-/

namespace ThreeProblems.FCRegular.SeedHash

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue

set_option maxHeartbeats 1700000

def modulus : ℕ := 2^64

def mix (x : ℕ) : ℕ :=
  let a := x%modulus
  let b := ((a ^^^ (a>>>30))*0xbf58476d1ce4e5b9)%modulus
  let c := ((b ^^^ (b>>>27))*0x94d049bb133111eb)%modulus
  c ^^^ (c>>>31)

def salt (v : ℕ) := mix (v+5)

def tag (B : Blocks 8) (v : Fin 8) :=
  mix (salt (vertexDegree B v) + ∑ u : Fin 8, salt (9*vertexDegree B u + codegree B u v))

def weight (B : Blocks 8) (a : Finset (Fin 8)) := mix (∑ u ∈ a, tag B u)

def key (B : Blocks 8) := ((∑ v : Fin 8, tag B v) + ∑ a ∈ B, weight B a)%modulus

private theorem degree_map (e : Equiv.Perm (Fin 8)) (B : Blocks 8) (v : Fin 8) :
    vertexDegree (rename e B) (e v) = vertexDegree B v := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

private theorem tag_map (e : Equiv.Perm (Fin 8)) (B : Blocks 8) (v : Fin 8) :
    tag (rename e B) (e v) = tag B v := by
  have hs : (∑ u : Fin 8, salt (9*vertexDegree (rename e B) u+codegree (rename e B) u (e v))) =
      ∑ u : Fin 8, salt (9*vertexDegree B u+codegree B u v) := by
    symm
    apply Fintype.sum_equiv e
    intro u
    rw [degree_map,codegree_rename]
  simp only [tag,degree_map,hs]

private theorem weight_map (e : Equiv.Perm (Fin 8)) (B : Blocks 8) (a : Finset (Fin 8)) :
    weight (rename e B) (e.finsetCongr a) = weight B a := by
  simp [weight,Equiv.finsetCongr_apply,tag_map]

theorem invariant (e : Equiv.Perm (Fin 8)) (B : Blocks 8) : key (rename e B) = key B := by
  have hv : (∑ v : Fin 8, tag (rename e B) v) = ∑ v : Fin 8, tag B v := by
    symm
    apply Fintype.sum_equiv e
    intro v
    exact (tag_map e B v).symm
  have hb : (∑ a ∈ rename e B, weight (rename e B) a) = ∑ a ∈ B, weight B a := by
    change (∑ a ∈ B.map e.finsetCongr.toEmbedding, weight (rename e B) a) = _
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun a _ => weight_map e B a)
  simp only [key,hv,hb]

def InTable (G : Blocks 8) (rows : List (List ℕ)) : Prop :=
  ∃ r ∈ rows, Capped 4 (unpack 8 r) ∧ key G = key (unpack 8 r)

theorem inTable_of_cover {G : Blocks 8} {rows : List (List ℕ)} (cover : Covered G rows)
    (cap : Capped 4 G) : InTable G rows := by
  obtain ⟨r,hr,e,he⟩ := cover
  exact ⟨r,hr,he ▸ capped_rename cap e,he ▸ (invariant e G).symm⟩

/-- A row-level finite condition using only two tables of eight-point fingerprints. -/
def Augmentations (base7 base8 rows : List (List ℕ)) : Prop :=
  ∀ (d : ℕ) (r : List ℕ), ((d=4 ∧ r∈base8) ∨ (d=5 ∧ r∈base7)) →
    ∀ T : Blocks 8, T.card=d → (∀ t∈T,t.card=3) →
    let H := restore (unpack 8 r) T
    (∀ v,d ≤ vertexDegree H v) → (∀ v,4 ≤ vertexDegree H v ∧ vertexDegree H v ≤ 8) → Capped 4 H →
    (∀ v,(vertexDegree H v=4 → InTable (deleteVertexFamily v H) base8) ∧
      (vertexDegree H v=5 → InTable (deleteVertexFamily v H) base7)) → Covered H rows

theorem sound {base7 base8 rows : List (List ℕ)} (h : Augmentations base7 base8 rows) :
    Seed.Augmentations base7 base8 rows := by
  intro d r hr T size uniform H low bounds cap deletions
  apply h d r hr T size uniform low bounds cap
  intro v
  exact ⟨fun hv => inTable_of_cover ((deletions v).1 hv) (capped_delete cap v),
    fun hv => inTable_of_cover ((deletions v).2 hv) (capped_delete cap v)⟩

#print axioms invariant
#print axioms sound

end ThreeProblems.FCRegular.SeedHash
