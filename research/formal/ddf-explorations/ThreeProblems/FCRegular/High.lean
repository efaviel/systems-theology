import FCRegular.CoreBoundary
import FCRegular.Stars

/-!
# Excluding maximum codegrees five, six and seven

Every admissible pair of codegree five would leave a full triple on its
eight-point complement. Repeating this for the three pairs of that triple
requires four disjoint triples on ten points.
-/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact.Eight

set_option maxHeartbeats 2000000

def HighBoundary : Prop :=
  Covers 8 9 keep9.toList ∧ Covers 8 10 keep10.toList ∧ Covers 8 11 keep11.toList

private theorem fan_lift (H : Blocks 10) (x : Point) (j : Fin 9) (T : Finset (Fin 8))
    (ht : CompleteTriple (deleteVertexFamily j (deleteVertexFamily x H)) T) :
    ∃ U : Points, FanAway H {x,x.succAbove j} U := by
  let e := j.succAboveEmb.trans x.succAboveEmb
  let U := T.map e
  have nx : x ∉ U := by
    rintro hh
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
    exact Fin.succAbove_ne _ _ hi
  have ny : x.succAbove j ∉ U := by
    rintro hh
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hh
    exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective hi)
  refine ⟨U,by simpa [U] using ht.1,by simp [(Fin.succAbove_ne x j).symm],?_,?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro u hu hup
    simp only [Finset.mem_insert,Finset.mem_singleton] at hup
    rcases hup with rfl|rfl
    · exact nx hu
    · exact ny hu
  · intro z hz hzT
    have hzx : z ≠ x := fun h => hz (by simp [h])
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hzx
    have hij : i ≠ j := fun h => hz (by simp [h])
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hij
    have hv : v ∉ T := fun h => hzT (Finset.mem_map.mpr ⟨v,h,rfl⟩)
    have h := embed_deleted x (embed_deleted j (ht.2 v hv))
    simpa [Finset.map_insert,Finset.map_map,U,e] using h

theorem pair_core (H : Blocks 10) (h20 : H.card = 20) (hU : FourUniform H)
    (bad : HasDeficientExtension H) (reg : ∀ z, vertexDegree H z = 8) (x : Point) (j : Fin 9) :
    let B := deleteVertexFamily j (deleteVertexFamily x H)
    FourUniform B ∧ B.card = 4 + codegree H x (x.succAbove j) ∧ HasDeficientExtension B := by
  have sep := (deficient_extension_iff_strict_separator H).mp bad
  obtain ⟨hc,hu,hs⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  obtain ⟨hd,hv,ht⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 j (deleteVertexFamily x H)
  have hdeg := degree_delete_add_codegree H x j
  rw [reg] at hdeg
  rw [reg,h20] at hc
  exact ⟨hv (hu hU),by omega,
    (deficient_extension_iff_strict_separator _).mpr (ht (hs sep))⟩

private theorem fan_unique {H : Blocks 10} (cap : Capped 5 H) {P Q S T : Points}
    (h : FanAway H P S) (k : FanAway H Q T) (hne : P ≠ Q) : S ≠ T := by
  rintro rfl
  exact hne ((fan_character cap h).2.symm.trans (fan_character cap k).2)

private theorem four_disjoint_impossible {H : Blocks 10} (reg : ∀ z, vertexDegree H z = 8)
    (hU : FourUniform H) {A B C D : Points} (ha : Saturated H A) (hb : Saturated H B)
    (hc : Saturated H C) (hd : Saturated H D) (hs : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D) : False := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hs
  have hAB := saturated_disjoint hU reg ha hb hab
  have hAC := saturated_disjoint hU reg ha hc hac
  have hAD := saturated_disjoint hU reg ha hd had
  have hBC := saturated_disjoint hU reg hb hc hbc
  have hBD := saturated_disjoint hU reg hb hd hbd
  have hCD := saturated_disjoint hU reg hc hd hcd
  have h1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩
  have h2 : Disjoint ((A ∪ B) ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD,hBD⟩,hCD⟩
  have h := Finset.card_le_univ (((A ∪ B) ∪ C) ∪ D)
  rw [Finset.card_union_of_disjoint h2,Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint hAB,ha.1,hb.1,hc.1,hd.1] at h
  norm_num at h

private theorem five_impossible (H : Blocks 10) (reg : ∀ z, vertexDegree H z = 8)
    (hU : FourUniform H) (cap : Capped 5 H)
    (gen : ∀ x y : Point, x ≠ y → codegree H x y = 5 → ∃ T, FanAway H {x,y} T)
    {u v : Point} (huv : u ≠ v) (h5 : codegree H u v = 5) : False := by
  obtain ⟨T,hT⟩ := gen u v huv h5
  have ht := (fan_character cap hT).1
  obtain ⟨x,y,z,hxy,hxz,hyz,hxyz⟩ := Finset.card_eq_three.mp ht.1
  have hit (a b : Point) (ha : a ∈ T) (hb : b ∈ T) (hn : a ≠ b) :
      ∃ S, FanAway H {a,b} S := by
    apply gen _ _ hn
    exact le_antisymm (cap _ _ hn) (ht.2.trans (star_le_codegree H ha hb))
  have hx : x ∈ T := by simp [hxyz]
  have hy : y ∈ T := by simp [hxyz]
  have hz : z ∈ T := by simp [hxyz]
  obtain ⟨A,ha⟩ := hit x y hx hy hxy
  obtain ⟨B,hb⟩ := hit x z hx hz hxz
  obtain ⟨C,hc⟩ := hit y z hy hz hyz
  have ne1 : ({x,y} : Points) ≠ {x,z} := by
    intro h
    have hm : y ∈ ({x,z} : Points) := h ▸ (by simp : y ∈ ({x,y} : Points))
    simp [hxy.symm,hyz] at hm
  have ne2 : ({x,y} : Points) ≠ {y,z} := by
    intro h
    have hm : x ∈ ({y,z} : Points) := h ▸ (by simp : x ∈ ({x,y} : Points))
    simp [hxy,hxz] at hm
  have ne3 : ({x,z} : Points) ≠ {y,z} := by
    intro h
    have hm : x ∈ ({y,z} : Points) := h ▸ (by simp : x ∈ ({x,z} : Points))
    simp [hxy,hxz] at hm
  have distinct {S : Points} {a b : Point} (h : FanAway H {a,b} S) (hm : a ∈ T) : T ≠ S := by
    rintro rfl
    exact Finset.disjoint_left.mp h.2.2.1 hm (by simp)
  exact four_disjoint_impossible reg hU ht (fan_character cap ha).1 (fan_character cap hb).1
    (fan_character cap hc).1 ⟨distinct ha hx,distinct hb hx,distinct hc hy,
      fan_unique cap ha hb ne1,fan_unique cap ha hc ne2,fan_unique cap hb hc ne3⟩

theorem capped_five_excluded (nine : Covers 8 9 keep9.toList) (H : Blocks 10)
    (hU : FourUniform H) (h20 : H.card = 20) (bad : HasDeficientExtension H)
    (reg : ∀ z, vertexDegree H z = 8) (cap : Capped 5 H)
    {u v : Point} (hne : u ≠ v) (h5 : codegree H u v = 5) : False := by
  apply five_impossible H reg hU cap _ hne h5
  intro x y hxy h
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hxy.symm
  obtain ⟨h8,hc8,hdef⟩ := pair_core H h20 hU bad reg x k
  obtain ⟨T,ht⟩ := core_nine_triple (nine _ h8 (by omega) hdef) (capped_delete (capped_delete cap x) k)
  exact fan_lift H x k T ht

theorem profile_at_most_four (boundary : HighBoundary) (H : Blocks 10) (hU : FourUniform H)
    (h20 : H.card = 20) (bad : HasDeficientExtension H) (x : Point) (j : Fin 9) (c : ℕ)
    (hp : PairProfile H x j c) : c ≤ 4 := by
  by_contra! hlo
  have hhi := hp.upper
  have core := pair_core H h20 hU bad hp.regular x j
  have cap := capped_delete (capped_delete hp.maximal x) j
  have hc := hp.core
  interval_cases c
  · exact capped_five_excluded boundary.1 H hU h20 bad hp.regular hp.maximal
      (Fin.succAbove_ne x j).symm hp.exact
  · exact core_ten_forbidden (boundary.2.1 _ core.1 hc core.2.2) cap
  · exact core_eleven_forbidden (boundary.2.2 _ core.1 hc core.2.2) cap

end ThreeProblems.FCRegular
