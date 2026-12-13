import FCSearch.PairSubject
import FCSearch.Compact
import FCPositive.PairTypes

namespace ThreeProblems.FCSearch.PairAssembly

open ThreeProblems.FCDual (maskFamily)
open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 2000000

def RootMember (d : Nat) (A : List Nat) : Prop :=
  (d=6 ∧ A∈Six.bases) ∨ (d=7 ∧ A∈Seven.bases)

def OrbitCover (sides : List FCPositive.PairSide) : Prop :=
  ∀ (d dy : Nat) (A B : List Nat) (y b : Fin 9) (e : Equiv.Perm (Fin 8)),
    RootMember d A → RootMember dy B → d ≤ dy → vertexDegree (maskFamily 9 A) y ≤ dy →
    d + vertexDegree (maskFamily 9 A) y = dy + vertexDegree (maskFamily 9 B) b →
    rename e (deleteVertexFamily b (maskFamily 9 B)) = deleteVertexFamily y (maskFamily 9 A) →
    ∃ p ∈ sides, p.base = A ∧ p.marker = y.val ∧ p.degree = dy ∧
      maskFamily 10 p.extra = (rename e (incident b (maskFamily 9 B))).image
        (fun v => markedBlock (v.map y.succAboveEmb))

def Classified : Prop := ∀ (d : Nat), (d=6 ∨ d=7) → ∀ H : Blocks 9,
  FourUniform H → H.card = 20-d → HasDeficientExtension H → ∃ A, RootMember d A ∧ UpTo H A

theorem classified (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c14 : Covers 9 14 FCNineCover.keep14.toList)
    (positive : ∀ f ∈ FCAnchors.directSources, ¬HasDeficientExtension (maskFamily 9 f)) : Classified := by
  intro d cases H hu hc bad
  rcases cases with rfl | rfl
  · have cov : Covered H Six.bases := Residual.covered_residual (c14 _ hu hc bad) bad (by
      intro a ha
      rw [six_deletions]
      exact FCAnchors.direct_fourteen_complement positive a (by simpa using ha))
    obtain ⟨a,ha,e⟩ := cov
    exact ⟨a,Or.inl ⟨rfl,ha⟩,e⟩
  · have cov : Covered H Seven.bases := Residual.covered_residual (c13 _ hu hc bad) bad (by
      intro a ha
      rw [seven_deletions]
      exact FCAnchors.direct_thirteen_complement positive a (by simpa using ha))
    obtain ⟨a,ha,e⟩ := cov
    exact ⟨a,Or.inr ⟨rfl,ha⟩,e⟩

private theorem root_length {d : Nat} {A : List Nat} (ha : RootMember d A) : d + A.length = 20 := by
  rcases ha with ⟨rfl,mem⟩ | ⟨rfl,mem⟩
  · have ok : Six.bases.all (fun a => decide (6+a.length=20)) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok A mem)
  · have ok : Seven.bases.all (fun a => decide (7+a.length=20)) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok A mem)

private theorem degree_rename {n : Nat} (e : Equiv.Perm (Fin n)) (H : Blocks n) (i : Fin n) :
    vertexDegree (rename e H) (e i) = vertexDegree H i := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

theorem low_branch {batches : List Batch} {sides : List FCPositive.PairSide}
    (orbit : OrbitCover sides) (route : Classified) (data : subjects batches = sides)
    (size : ∀ q ∈ batches, q.degree + q.anchor.anchor.base.length = 20)
    (done : ∀ q ∈ batches, Done q) (d : Nat) (cases : d=6 ∨ d=7) : LeastDegreeBranch d := by
  intro H x u h20 dx low U card D bad
  obtain ⟨A,ha,e,he⟩ := route d cases _ U card D
  let f := liftLabels x e
  let K := rename f H
  have marked : f x = Fin.last 9 := liftLabels_point x e
  have coord : ∀ i : Fin 9, (Fin.last 9).succAbove i = i.castSucc := by decide +kernel
  have old : deleteVertexFamily (Fin.last 9) K = maskFamily 9 A := by
    have eq := PairGeometry.relabel_fiber f e x (Fin.last 9) marked
      (fun i => (liftLabels_other x e i).trans (coord _).symm) H false
    simp only [PairGeometry.absent_fiber] at eq
    exact eq.symm.trans he
  have hK : FourUniform K := by
    intro s hs
    change s ∈ H.map f.finsetCongr.toEmbedding at hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hs
    simpa using u t ht
  have cK : K.card = 20 := by simpa [K,rename] using h20
  have dK : vertexDegree K (Fin.last 9) = d := by rw [← marked]; exact (degree_rename f H x).trans dx
  have lK (i : Fin 10) : d ≤ vertexDegree K i := by
    obtain ⟨j,rfl⟩ := f.surjective i
    exact (low j).trans_eq (degree_rename f H j).symm
  have badK := deficient_rename f bad
  have identity : UpTo (deleteVertexFamily (Fin.last 9) K) A := by
    exact ⟨Equiv.refl _,by simpa [rename] using old⟩
  have partner := TwoLow.six_or_seven_has_partner hK cK (Fin.last 9) (by
    rcases ha with ⟨eq,mem⟩ | ⟨eq,mem⟩
    · exact Or.inl ⟨dK.trans eq,⟨_,mem,identity⟩⟩
    · exact Or.inr ⟨dK.trans eq,⟨_,mem,identity⟩⟩)
  obtain ⟨z,ne,hz⟩ := partner
  obtain ⟨y,ey⟩ := Fin.exists_succAbove_eq ne
  have ey' : (Fin.last 9).succAbove y = y.castSucc := by fin_cases y <;> decide
  rw [ey'] at ey
  subst z
  let dy := vertexDegree K y.castSucc
  have range : dy = 6 ∨ dy = 7 := by have := lK y.castSucc; dsimp [dy]; omega
  obtain ⟨num,uniform,trace⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 y.castSucc K
  have bD := (deficient_extension_iff_strict_separator _).mpr (trace ((deficient_extension_iff_strict_separator K).mp badK))
  obtain ⟨B,hb,hup⟩ := route dy range _ (uniform hK) (by rw [num,cK]) bD
  obtain ⟨b,g,core,incidentEq,le,degrees⟩ := PairGeometry.paired_data y old hup
  rw [dK] at degrees
  obtain ⟨p,hp,baseEq,markEq,_,extraEq⟩ := orbit d dy A B y b g ha hb (lK _) le degrees core
  rw [← data] at hp
  obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  change q.anchor.anchor.base = A at baseEq
  change j.marker = y.val at markEq
  have rootsize := size q hq
  rw [baseEq] at rootsize
  have de : d = q.degree := by have := root_length ha; omega
  exact PairSubject.excludes (done q hq) (by simpa using hj) markEq hK (dK.trans de)
    (by simpa only [baseEq] using old) (PairGeometry.side_formula incidentEq extraEq) badK

end ThreeProblems.FCSearch.PairAssembly
