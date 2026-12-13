import DeckLocal.SeventeenDisconnectedCone
import DeckLocal.SeventeenDisconnectedMirror

/-! Recovering the distribution of total indegree over cones of a
specified isomorphism type. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I : Type} [Fintype I] {n k : ℕ}

noncomputable def coneRoots (H : CausalSet I) [DecidableRel H.before] (i : I)
    (q : Fin n → Fin n → Prop) [DecidableRel q] := (coneMarks H i q).image (fun a => a i)

noncomputable def coneScore (q : Fin n → Fin n → Prop) [DecidableRel q] (x : Fin n) : ℕ :=
  ∑ w : coneSet q x,inDeg q w.val

theorem cone_sums (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    (q : Fin n → Fin n → Prop) [DecidableRel q] {a : I → Fin n} (ha : a∈coneMarks H i q) :
    (∑ j,inDeg q (a j))=coneScore q (a i) :=
  (coneIso H least ha (a i) rfl).toEquiv.sum_comp (fun w => inDeg q w.val)

theorem cone_sum_fibers (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    (q : Fin n → Fin n → Prop) [DecidableRel q] (w : ℕ → ℤ) :
    (∑ a∈coneMarks H i q,w (∑ j,inDeg q (a j))) =
      (Nat.card (H.before ≃r H.before):ℤ)*∑ x∈coneRoots H i q,w (coneScore q x) := by
  classical
  let M := coneMarks H i q
  let R := coneRoots H i q
  have inR (a) (ha : a∈M) : a i∈R := mem_image_of_mem _ ha
  rw [mul_sum]
  calc
    _ = ∑ a∈M,w (coneScore q (a i)) := sum_congr rfl (fun _ ha => congrArg w (cone_sums H least q ha))
    _ = ∑ x∈R,∑ a∈M.filter (fun a => a i=x),w (coneScore q (a i)) := (sum_fiberwise_of_maps_to inR _).symm
    _ = _ := by
      refine sum_congr rfl (fun x hx => ?_)
      obtain ⟨a,ma,rfl⟩ := mem_image.mp hx
      have flat : (∑ b∈M.filter (fun b => b i=a i),w (coneScore q (b i)))=
          ∑ _∈M.filter (fun b => b i=a i),w (coneScore q (a i)) := by
        apply sum_congr rfl
        intro b hb
        rw [(mem_filter.mp hb).2]
      rw [flat,sum_const,nsmul_eq_mul,cone_fiber_card H least ma]

private def past : Line := ⟨0,0,1⟩

theorem cone_powers (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : SameDeck r s k) (fit : k≤n) (L : List Line) (live : value L (Fintype.card I-1,0)≠0)
    (ar : ∀ a∈copies (Diagram H.before) r,color r (a i)≠(Fintype.card I-1,0) → value L (color r (a i))=0)
    (as' : ∀ a∈copies (Diagram H.before) s,color s (a i)≠(Fintype.card I-1,0) → value L (color s (a i))=0)
    (v : ℕ) (cost : Fintype.card I+L.length+v≤k) :
    (∑ x∈coneRoots H i r,(coneScore r x:ℤ)^v)=∑ y∈coneRoots H i s,(coneScore s y:ℤ)^v := by
  classical
  let term (q : Fin n → Fin n → Prop) [DecidableRel q] (T : List (I × Line)) (j : ℕ) (a : I → Fin n) :=
    factors T (fun u => color q (a u))*((∑ u,inDeg q (a u):ℕ):ℤ)^j
  have step (q : Fin n → Fin n → Prop) [DecidableRel q] (T : List (I × Line)) (j : ℕ) (a : I → Fin n) :
      term q T (j+1) a=∑ u,term q ((u,past)::T) j a := by
    simp only [term,factors,List.map_cons,List.prod_cons,past,Line.eval,color,zero_mul,one_mul,zero_add,
      pow_succ,Nat.cast_sum]
    rw [←sum_mul,←sum_mul]
    ring
  have full (j : ℕ) (T : List (I × Line)) (bj : Fintype.card I+L.length+T.length+j≤k) :
      (∑ a∈coneMarks H i r,term r T j a)=∑ b∈coneMarks H i s,term s T j b := by
    induction j generalizing T with
    | zero =>
      simpa [term] using marked_factors hd fit (Diagram H.before) i (Fintype.card I-1,0) L live ar as' T (by simpa using bj)
    | succ j ih =>
      simp_rw [step]
      rw [sum_comm,Finset.sum_comm (s:=coneMarks H i s)]
      exact sum_congr rfl fun u _ => ih ((u,past)::T) (by simp; omega)
  have eq : (∑ a∈coneMarks H i r,((∑ j,inDeg r (a j):ℕ):ℤ)^v)=∑ b∈coneMarks H i s,((∑ j,inDeg s (b j):ℕ):ℤ)^v := by
    simpa [term,factors] using full v [] (by simpa using cost)
  rw [cone_sum_fibers H least r (fun z => (z:ℤ)^v),cone_sum_fibers H least s (fun z => (z:ℤ)^v)] at eq
  have : Finite (H.before ≃r H.before) := Finite.of_injective (fun e : H.before ≃r H.before => (e : I → I))
    (fun _ _ he => RelIso.ext (congrFun he))
  have pos := Nat.card_pos_iff.mpr ⟨⟨RelIso.refl H.before⟩,this⟩
  exact mul_left_cancel₀ (by exact_mod_cast pos.ne') eq

theorem cone_histogram (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (hd : SameDeck P.before Q.before k) (fit : k≤n) (profile : degreeProfile P.before=degreeProfile Q.before)
    (non : 0<Fintype.card I-1) (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    (budget : Fintype.card I+((activePoints (color P.before) (Fintype.card I-1)).card+1)/2≤k) :
    (coneRoots H i P.before).val.map (coneScore P.before)=(coneRoots H i Q.before).val.map (coneScore Q.before) := by
  classical
  let d := Fintype.card I-1
  obtain ⟨L,len,live,clear⟩ := symmetric_active_tag P non sym
  have sep (R : CausalSet (Fin n)) [DecidableRel R.before] (eq : colors R.before=colors P.before)
      (a) (ha : a∈copies (Diagram H.before) R.before) (ne : color R.before (a i)≠(d,0)) : value L (color R.before (a i))=0 := by
    have el := eligible_of_embedding (copyEmbedding (mem_copies.mp ha)) i
    rw [least_color H least] at el
    apply clear _ _ el.1 ne
    rw [←eq]
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have bound : (coneRoots H i P.before).card≤frequency (color P.before) (d,0) := by
    apply card_le_card
    intro x hx
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ma).2⟩
  let D := (coneRoots H i P.before).image (coneScore P.before)∪(coneRoots H i Q.before).image (coneScore Q.before)
  have powers (j) (hj : j≤(coneRoots H i P.before).card) :=
    cone_powers H least hd fit L live (sep P rfl) (sep Q (colors_congr profile).symm) j (by dsimp [d] at bound; omega)
  have sizes := powers 0 (Nat.zero_le _)
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one] at sizes
  apply different_functions_bounded _ _ _ _ D (by exact_mod_cast sizes)
  · exact fun _ ha => mem_union_left _ (mem_image_of_mem _ ha)
  · exact fun _ ha => mem_union_right _ (mem_image_of_mem _ ha)
  · exact fun _ h => powers _ (h.trans (min_le_left ..))

#print axioms cone_histogram

end DeckLocal.Seventeen
