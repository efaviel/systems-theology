import FCRegular.TriGeometry

/-!
# Computing a rooted color from ordinary block masks

A block contributes exactly when its omitted bit is zero and each required
bit is one. Distinct masks below 512 decode to distinct subsets. Thus the
integer counts here equal the incidence counts of the decoded family.
-/

namespace ThreeProblems.FCRegular.Triangle

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

set_option maxHeartbeats 1800000

def rawDegree (s : List ℕ) (i v : ℕ) := s.countP (fun m => !m.testBit i && m.testBit v)
def rawPair (s : List ℕ) (i u v : ℕ) := s.countP (fun m => (!m.testBit i && m.testBit u) && m.testBit v)

def rawSignature (s : List ℕ) (i j : Fin 9) : ℕ :=
  rawDegree s i j * 2^180 +
    (∑ u : Fin 10, if u = j.castSucc then 0 else
      2^(4*(4*rawDegree s i u + rawPair s i u j))) - 2

private theorem image_card (s : List ℕ) (p : Finset (Fin 10) → Prop) [DecidablePred p]
    (hd : s.Nodup) (hs : ∀ a ∈ s, a < 512) :
    ((unpack 10 s).filter p).card = s.countP (fun m => decide (p (maskSet 10 m))) := by
  unfold unpack maskFamily
  rw [Finset.filter_image,Finset.card_image_of_injOn, hd.card_eq_countP]
  intro a ha b hb he
  have ha' := hs a (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
  have hb' := hs b (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
  have h := (maskSet_bijective 10).injective
    (a₁ := (⟨a,by omega⟩ : Fin (2^10))) (a₂ := (⟨b,by omega⟩ : Fin (2^10))) he
  exact congrArg Fin.val h

theorem raw_degree (s : List ℕ) (i v : Fin 10)
    (hd : s.Nodup) (hs : ∀ a ∈ s, a < 512) :
    vertexDegree (trim (unpack 10 s) i) v = rawDegree s i v := by
  simp only [vertexDegree,trim,Finset.filter_filter]
  rw [image_card _ _ hd hs]
  simp [rawDegree]

theorem raw_pair (s : List ℕ) (i u v : Fin 10)
    (hd : s.Nodup) (hs : ∀ a ∈ s, a < 512) :
    codegree (trim (unpack 10 s) i) u v = rawPair s i u v := by
  simp only [codegree,trim,Finset.filter_filter]
  rw [image_card _ _ hd hs]
  simp [rawPair,Bool.and_assoc]

theorem name_raw (s : List ℕ) (i j : Fin 9) (hd : s.Nodup) (hs : ∀ a ∈ s, a < 512) :
    name (trim (unpack 10 s) i.castSucc) j.castSucc - 2 = rawSignature s i j := by
  simp only [name,rawSignature,raw_degree _ _ _ hd hs,raw_pair _ _ _ _ hd hs,Fin.val_castSucc]

end ThreeProblems.FCRegular.Triangle
