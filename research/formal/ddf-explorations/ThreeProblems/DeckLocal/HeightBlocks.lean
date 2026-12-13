import DeckLocal.HeightSpan
import DeckLocal.HeightSupport

/-! Span elimination determines the entire table of incidences between
joint-degree classes even when individual class blocks contain both
comparisons and noncomparisons. -/

namespace DeckLocal.Height

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ}

private noncomputable def block {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : Equiv.Perm (Fin n)) (t : Degree × Degree) : ℤ := by
  classical exact ∑ w∈(unresolved r).filter (fun w => key r w=t),bitDiff r s e w

private def edgeVal (r : Fin n → Fin n → Prop) [DecidableRel r] (w : Fin n × Fin n) : ℤ :=
  if r w.1 w.2 then 1 else 0

private theorem key_edges (r : Fin n → Fin n → Prop) [DecidableRel r] (t : Degree × Degree) :
    classEdges r t.1 t.2=∑ w,if key r w=t then edgeVal r w else 0 := by
  rcases t with ⟨p,q⟩
  unfold classEdges
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases a : label r x=p <;> by_cases b : label r y=q <;> simp [key,edgeVal,a,b]

private theorem eq_block (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (e : Equiv.Perm (Fin n)) (labels : ∀ x,label B.before (e x)=label A.before x) (v : Degree × Degree) :
    classEdges A.before v.1 v.2-classEdges B.before v.1 v.2=block (r:=A.before) (s:=B.before) e v := by
  classical
  let f (w : Fin n × Fin n) := if key B.before w=v then edgeVal B.before w else 0
  have aligned :
      (∑ w : Fin n × Fin n,if key A.before w=v then edgeVal B.before (e w.1,e w.2) else 0) = ∑ w,f w :=
    Fintype.sum_equiv (Equiv.prodCongr e e) _ f (fun w => by rcases w with ⟨x,y⟩; by_cases look : (label A.before x,label A.before y)=v <;> simp [f,key,labels,look])
  rw [key_edges,key_edges,← show (∑ w,f w)=_ from rfl,←aligned,←sum_sub_distrib]
  simp only [block,unresolved,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases h : Ambiguous A.before w.1 w.2
  · by_cases eqn : key A.before w=v <;> simp [h,eqn,edgeVal,bitDiff]
  · have same := known_iff A.irrefl A.trans B.irrefl B.trans e labels w.1 w.2 h
    by_cases eqn : key A.before w=v <;> simp [h,eqn,edgeVal,same]

private theorem block_balance (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (e : Equiv.Perm (Fin n))
    (labels : ∀ x,label B.before (e x)=label A.before x) {d : ℕ} (F : Fin d → Cut)
    (moment : edgeMoment A.before F=edgeMoment B.before F) :
    (∑ t∈unresolvedKeys A.before,block (r:=A.before) (s:=B.before) e t * weight F t.1 t.2)=0 := by
  classical
  let U := unresolved A.before
  let K := key A.before
  have fiber := Finset.sum_fiberwise_of_maps_to (s:=U) (t:=U.image K) (g:=K)
    (fun w hw => mem_image_of_mem K hw) (fun w => bitDiff A.before B.before e w * weight F (K w).1 (K w).2)
  have grouped : (∑ t∈unresolvedKeys A.before,block (r:=A.before) (s:=B.before) e t*weight F t.1 t.2) =
      ∑ w∈U,bitDiff A.before B.before e w * weight F (K w).1 (K w).2 := by
    rw [← fiber]
    apply sum_congr rfl
    intro t _
    simp only [block,Finset.sum_mul]
    apply sum_congr rfl
    intro w hw
    have eqn : K w=t := (mem_filter.mp hw).2
    rw [eqn]
  rw [grouped]
  apply Eq.trans _ (difference_sum e labels F moment)
  simp only [U,unresolved,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases amb : Ambiguous A.before w.1 w.2
  · by_cases a : A.before w.1 w.2 <;> by_cases b : B.before (e w.1) (e w.2) <;>
      simp [amb,a,b,K,key,bitDiff,difference]
  · have same := known_iff A.irrefl A.trans B.irrefl B.trans e labels w.1 w.2 amb
    simp [amb,difference,same]

theorem block_table_of_windows (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (mom : MomentData A.before B.before k)
    (S : Finset Degree) (score : Degree → ℕ)
    (keys : ∀ v∈unresolved A.before,(key A.before v).1∈S ∧ (key A.before v).2∈S)
    (sep : Set.InjOn score ↑S)
    (order : ∀ v∈unresolved A.before,score (key A.before v).1<score (key A.before v).2)
    (wins : ∀ v∈unresolved A.before,WindowCertificate S score k (key A.before v)) (p q : Degree) :
    classEdges A.before p q=classEdges B.before p q := by
  classical
  obtain ⟨e,labels⟩ := match_labels profile
  let K := unresolvedKeys A.before
  let D := block (r:=A.before) (s:=B.before) e
  let width (t : Degree × Degree) := score t.2-score t.1
  have facts {t : Degree × Degree} (ht : t∈K) : t.1∈S ∧ t.2∈S ∧ score t.1<score t.2 ∧ WindowCertificate S score k t := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact ⟨(keys w hw).1,(keys w hw).2,order w hw,wins w hw⟩
  have vanish (a : ℕ) : ∀ t∈K,width t=a → D t=0 := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro t ht size
      obtain ⟨tp,tq,lt,⟨d,hd,F,nz,zero⟩⟩ := facts ht
      have balance := block_balance A B e labels F (mom d hd F)
      change (∑ s∈K,D s*weight F s.1 s.2)=0 at balance
      have alone : (∑ s∈K,D s*weight F s.1 s.2)=D t*weight F t.1 t.2 := by
        apply Finset.sum_eq_single t
        · intro u hu different
          obtain ⟨up,uq,ul,_⟩ := facts hu
          by_cases ends : score u.1<score t.1 ∨ score t.2<score u.2
          · rw [zero _ up _ uq ends,mul_zero]
          have short : width u<a := by
            change score u.2-score u.1<a
            change score t.2-score t.1=a at size
            push Not at ends
            by_contra! long
            have left : score u.1=score t.1 := by omega
            have right : score u.2=score t.2 := by omega
            exact different (Prod.ext (sep up tp left) (sep uq tq right))
          rw [ih _ short u hu rfl,zero_mul]
        · intro miss
          exact (miss ht).elim
      exact (mul_eq_zero.mp (alone.symm.trans balance)).resolve_right nz
  apply sub_eq_zero.mp
  rw [eq_block A B e labels (p,q)]
  by_cases h : (p,q)∈K
  · exact vanish _ _ h rfl
  · apply sum_eq_zero
    intro w hw
    have mem := mem_filter.mp hw
    exact (h (mem.2 ▸ mem_image_of_mem (key A.before) mem.1)).elim

#print axioms block_table_of_windows

end DeckLocal.Height

