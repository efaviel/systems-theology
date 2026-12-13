import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.Reality.SilhouetteIdentifiability
import DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
import DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
import DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum
import DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery

/-!
Copyright (c) 2026 The PaperLib contributors (adapted PaperLib portions).
The rational elimination and denominator-clearing proofs adapt
PEqualNP/Outside/L_pcx_676.lean (pequalnp-proofs, Apache-2.0).
The compact separation argument adapts GlobalAttractorConley.lean and the
phase estimates use GibbsIsingPhase.lean and TreeIsing.lean (PaperLib,
Apache-2.0). The finite relative entropy calculation adapts mo-447765.lean
(open-math-agents, Apache-2.0).
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls

open scoped BigOperators
namespace FarkasSilhouetteEngine
namespace Elimination
section Rational

variable {I W : Type} [Fintype I] [Fintype W]

def lin (p : I→W→ℚ) (c : I→ℚ) (x : W) : ℚ := ∑ i, c i*p i x

def Certificate (p : I→W→ℚ) (T : W→Prop) : Prop :=
  ∃ c : I→ℚ, ∀ x, (T x→0<lin p c x) ∧ (¬T x→lin p c x=0)

def Failure (p : I→W→ℚ) (T : W→Prop) : Prop :=
  ∃ y : W→ℚ, (∀ x, T x → 0≤y x) ∧ (∃ x, T x ∧ 0<y x) ∧
    ∀ i, ∑ x, y x*p i x=0

theorem sumInterchange (p : I→W→ℚ) (c : I→ℚ) (f : W→ℚ) :
    (∑ x, f x*lin p c x) = ∑ i, c i*∑ x, f x*p i x := by
  unfold lin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem positiveWeighted (T : W→Prop) (a b : W→ℚ)
    (ha : ∀ x, T x→0≤a x) (hb : ∀ x, (T x→0<b x) ∧ (¬T x→b x=0))
    (hit : ∃ x, T x ∧ 0<a x) : 0 < ∑ x, a x*b x := by
  classical
  have ge (x : W) : 0≤a x*b x := by
    by_cases h : T x
    · exact mul_nonneg (ha x h) ((hb x).1 h).le
    · rw [(hb x).2 h,mul_zero]
  obtain ⟨x,hx,ax⟩ := hit
  exact (mul_pos ax ((hb x).1 hx)).trans_le
    (Finset.single_le_sum (fun y _ => ge y) (Finset.mem_univ x))

theorem failureExcludes (p : I→W→ℚ) (T : W→Prop) (f : Failure p T) :
    ¬Certificate p T := by
  obtain ⟨y,h,n,hz⟩ := f
  rintro ⟨c,hc⟩
  have q := positiveWeighted T y (lin p c) h hc n
  rw [sumInterchange] at q
  simp [hz] at q

structure Row (I : Type) where
  vec : I→ℚ
  rhs : ℚ

def dot (u v : I→ℚ) : ℚ := ∑ i, u i*v i

def Feasible (R : List (Row I)) : Prop :=
  ∃ c : I→ℚ, ∀ r∈R, r.rhs≤dot r.vec c

def Contradict (R : List (Row I)) : Prop :=
  ∃ S : List (ℚ×Row I), (∀ a∈S, 0≤a.1 ∧ a.2∈R) ∧
    (∀ i, (S.map (fun a => a.1*a.2.vec i)).sum=0) ∧
    0 < (S.map (fun a => a.1*a.2.rhs)).sum

theorem noVars [IsEmpty I] (R : List (Row I)) : Feasible R ∨ Contradict R := by
  classical
  by_cases h : ∀ r∈R, r.rhs≤0
  · exact Or.inl ⟨0,fun r hr => by simpa [dot] using h r hr⟩
  · push Not at h
    obtain ⟨r,hr,hpos⟩ := h
    exact Or.inr ⟨[(1,r)],by simp [hr],isEmptyElim,by simpa using hpos⟩

def restrict {n : Nat} (a : Row (Fin (n+1))) : Row (Fin n) :=
  ⟨a.vec ∘ Fin.succ,a.rhs⟩

def eliminate {n : Nat} (p q : Row (Fin (n+1))) : Row (Fin n) :=
  ⟨fun i => -(q.vec 0)*p.vec i.succ+p.vec 0*q.vec i.succ,
    -(q.vec 0)*p.rhs+p.vec 0*q.rhs⟩

def RowsNext {n : Nat} (R : List (Row (Fin (n+1)))) : List (Row (Fin n)) :=
  ((R.filter (fun a => decide (a.vec 0=0))).map restrict) ++
  R.flatMap (fun p => (R.filter (fun q => decide (0<p.vec 0 ∧ q.vec 0<0))).map (eliminate p))

theorem nextMem {n : Nat} {R : List (Row (Fin (n+1)))} {r : Row (Fin n)} :
    r∈RowsNext R ↔
      (∃ a∈R, a.vec 0=0 ∧ r=restrict a) ∨
      ∃ p∈R, ∃ q∈R, 0<p.vec 0 ∧ q.vec 0<0 ∧ r=eliminate p q := by
  simp only [RowsNext,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨a,⟨ha,h⟩,rfl⟩|⟨p,hp,q,⟨hq,hp',hq'⟩,rfl⟩)
    · exact Or.inl ⟨a,ha,h,rfl⟩
    · exact Or.inr ⟨p,hp,q,hq,hp',hq',rfl⟩
  · rintro (⟨a,ha,h,rfl⟩|⟨p,hp,q,hq,hp',hq',rfl⟩)
    · exact Or.inl ⟨a,⟨ha,h⟩,rfl⟩
    · exact Or.inr ⟨p,hp,q,⟨hq,hp',hq'⟩,rfl⟩

theorem elimDot {n : Nat} (p q : Row (Fin (n+1))) (c : Fin n→ℚ) :
    dot (eliminate p q).vec c = -(q.vec 0)*dot (restrict p).vec c+p.vec 0*dot (restrict q).vec c := by
  unfold dot eliminate restrict
  simp only [Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem finiteInterval (P Q : Finset ℚ) (ok : ∀ p∈P,∀ q∈Q,p≤q) :
    ∃ r : ℚ, (∀ p∈P,p≤r) ∧ (∀ q∈Q,r≤q) := by
  classical
  by_cases e : P.Nonempty
  · exact ⟨P.max' e,fun p hp=>Finset.le_max' _ _ hp,fun q hq=>ok _ (Finset.max'_mem _ _) q hq⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp e]
    by_cases f : Q.Nonempty
    · exact ⟨Q.min' f,by simp,fun q hq=>Finset.min'_le _ _ hq⟩
    · exact ⟨0,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp f]⟩

theorem feasibleLift {n : Nat} (R : List (Row (Fin (n+1)))) (ok : Feasible (RowsNext R)) :
    Feasible R := by
  classical
  obtain ⟨c,hc⟩ := ok
  let lower (a : Row (Fin (n+1))) := (a.rhs-dot (restrict a).vec c)/a.vec 0
  let P := ((R.filter (fun a => decide (0<a.vec 0))).map lower).toFinset
  let Q := ((R.filter (fun a => decide (a.vec 0<0))).map lower).toFinset
  have order (p : ℚ) (hp : p∈P) (q : ℚ) (hq : q∈Q) : p≤q := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    simp only [List.mem_filter,decide_eq_true_eq] at ha hb
    have h := hc _ (nextMem.mpr (Or.inr ⟨a,ha.1,b,hb.1,ha.2,hb.2,rfl⟩))
    rw [elimDot] at h
    change -(b.vec 0)*a.rhs+a.vec 0*b.rhs≤_ at h
    have hb' : 0< -(b.vec 0) := neg_pos.mpr hb.2
    unfold lower
    rw [show (b.rhs-dot (restrict b).vec c)/b.vec 0 =
      (-(b.rhs-dot (restrict b).vec c))/(-(b.vec 0)) from by
        rw [neg_div,div_neg,neg_neg]]
    apply (div_le_div_iff₀ ha.2 hb').mpr
    linarith
  obtain ⟨v,hp,hq⟩ := finiteInterval P Q order
  refine ⟨Fin.cases v c,fun r hr => ?_⟩
  have e : dot r.vec (Fin.cases v c) = r.vec 0*v+dot (restrict r).vec c := by
    unfold dot
    rw [Fin.sum_univ_succ]
    rfl
  rw [e]
  rcases lt_trichotomy (r.vec 0) 0 with lt|eq|gt
  · have h : lower r∈Q := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,by simp [hr,lt],rfl⟩)
    have dz := (le_div_iff_of_neg lt).mp (hq _ h)
    linarith
  · have h := hc _ (nextMem.mpr (Or.inl ⟨r,hr,eq,rfl⟩))
    rw [eq,zero_mul,zero_add]
    exact h
  · have h : lower r∈P := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,by simp [hr,gt],rfl⟩)
    have dz := (div_le_iff₀ gt).mp (hp _ h)
    linarith

theorem rowLift {n : Nat} {R : List (Row (Fin (n+1)))} {r : Row (Fin n)}
    (hr : r∈RowsNext R) (u : ℚ) (hu : 0≤u) :
    ∃ l : List (ℚ×Row (Fin (n+1))),
      (∀ a∈l,0≤a.1 ∧ a.2∈R) ∧
      (l.map (fun a=>a.1*a.2.vec 0)).sum=0 ∧
      (∀ i : Fin n,(l.map (fun a=>a.1*a.2.vec i.succ)).sum=u*r.vec i) ∧
      (l.map (fun a=>a.1*a.2.rhs)).sum=u*r.rhs := by
  rcases nextMem.mp hr with ⟨a,ha,h,rfl⟩|⟨p,hp,q,hq,hp',hq',rfl⟩
  · refine ⟨[(u,a)],by simp [hu,ha],by simp [h],?_,by simp [restrict]⟩
    intro i
    simp [restrict]
  · refine ⟨[(u*(-q.vec 0),p),(u*p.vec 0,q)],?_,?_,?_,?_⟩
    · intro a ha
      rw [List.mem_cons,List.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact ⟨mul_nonneg hu (neg_nonneg.mpr hq'.le),hp⟩
      · exact ⟨mul_nonneg hu hp'.le,hq⟩
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring
    · intro i
      simp only [eliminate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring
    · simp only [eliminate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring

theorem sumLift {n : Nat} (R : List (Row (Fin (n+1)))) (S : List (ℚ×Row (Fin n)))
    (mem : ∀ a∈S,0≤a.1 ∧ a.2∈RowsNext R) :
    ∃ l : List (ℚ×Row (Fin (n+1))),
      (∀ a∈l,0≤a.1 ∧ a.2∈R) ∧
      (l.map (fun a=>a.1*a.2.vec 0)).sum=0 ∧
      (∀ i : Fin n,(l.map (fun a=>a.1*a.2.vec i.succ)).sum=(S.map (fun a=>a.1*a.2.vec i)).sum) ∧
      (l.map (fun a=>a.1*a.2.rhs)).sum=(S.map (fun a=>a.1*a.2.rhs)).sum := by
  induction S with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons a S ih =>
    have h := mem a List.mem_cons_self
    obtain ⟨l,hl,l₀,l₁,l₂⟩ := rowLift h.2 a.1 h.1
    obtain ⟨k,hk,k₀,k₁,k₂⟩ := ih (fun a ha=>mem a (List.mem_cons_of_mem _ ha))
    refine ⟨l++k,fun r hr => (List.mem_append.mp hr).elim (hl r) (hk r),?_,?_,?_⟩
    · simp only [List.map_append,List.sum_append,l₀,k₀,add_zero]
    · intro i
      simp only [List.map_append,List.sum_append,l₁,k₁,List.map_cons,List.sum_cons]
    · simp only [List.map_append,List.sum_append,l₂,k₂,List.map_cons,List.sum_cons]

theorem impossibleLift {n : Nat} (R : List (Row (Fin (n+1)))) (no : Contradict (RowsNext R)) :
    Contradict R := by
  obtain ⟨S,hS,z,p⟩ := no
  obtain ⟨l,hl,l₀,l₁,l₂⟩ := sumLift R S hS
  refine ⟨l,hl,fun i => ?_,l₂.symm ▸ p⟩
  refine Fin.cases l₀ (fun i => (l₁ i).trans (z i)) i

theorem rationalDichotomy (n : Nat) (R : List (Row (Fin n))) : Feasible R ∨ Contradict R := by
  induction n with
  | zero => exact noVars R
  | succ n ih =>
    exact (ih (RowsNext R)).elim (fun h => Or.inl (feasibleLift R h)) (fun h => Or.inr (impossibleLift R h))

omit [Fintype W] in
theorem listLinear (S : List W) (f g : W→ℚ) :
    (S.map (fun x => f x+g x)).sum=(S.map f).sum+(S.map g).sum := by
  induction S with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih]; ring

omit [Fintype W] in
theorem listScale (S : List W) (f : W→ℚ) (c : ℚ) :
    (S.map (fun x => f x*c)).sum=(S.map f).sum*c := by
  induction S with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]

omit [Fintype W] in
theorem listSumNonneg (S : List W) (f : W→ℚ) (h : ∀ a∈S,0≤f a) :
    0≤(S.map f).sum := by
  induction S with
  | nil => simp
  | cons a t ih => exact add_nonneg (h a List.mem_cons_self) (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))

theorem listReindex [DecidableEq W] (S : List (ℚ×W)) (g : W→ℚ) :
    (S.map (fun a => a.1*g a.2)).sum =
      ∑ x, ((S.map (fun a => if a.2=x then a.1 else 0)).sum)*g x := by
  induction S with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,← ih]
    have eq (x : W) : (if a.2=x then a.1 else 0)*g x =
        if a.2=x then a.1*g x else 0 := by split <;> simp
    rw [show (∑ x, (if a.2=x then a.1 else 0)*g x) =
        ∑ x, if a.2=x then a.1*g x else 0 from Finset.sum_congr rfl fun x _ => eq x,
      Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]

def SignedRow (p : Fin n→W→ℚ) (T : W→Prop) (val : W×Bool)
    [DecidablePred T] : Row (Fin n) :=
  ⟨fun i => (if val.2 then 1 else -1)*p i val.1,if T val.1 then 1 else 0⟩

noncomputable def SystemRows (p : Fin n→W→ℚ) (T : W→Prop) : List (Row (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (W×Bool)).filter (fun a => a.2=true ∨ ¬T a.1)).toList.map
    (fun a => @SignedRow _ _ p T a (fun x => Classical.propDecidable (T x)))

theorem signedMem (p : Fin n→W→ℚ) (T : W→Prop) (r : Row (Fin n)) :
    r ∈ SystemRows p T ↔ ∃ a : W×Bool, (a.2=true ∨ ¬T a.1) ∧
      r=@SignedRow _ _ p T a (fun x => Classical.propDecidable (T x)) := by
  simp only [SystemRows,List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

theorem rowOK (p : Fin n→W→ℚ) (T : W→Prop) (yes : Feasible (SystemRows p T)) :
    Certificate p T := by
  obtain ⟨c,hc⟩ := yes
  have f (x : W) (v : Bool) (hx : v=true ∨ ¬T x) :=
    hc _ ((signedMem p T _).mpr ⟨(x,v),hx,rfl⟩)
  refine ⟨c,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have h := f x true (Or.inl rfl)
    have hs : (∑ i, p i x*c i) = lin p c x := by
      unfold lin
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [SignedRow,ite_eq_left hx,dot,ite_true,one_mul,hs] at h
    linarith
  · intro hx
    have h := f x true (Or.inl rfl)
    have h' := f x false (Or.inr hx)
    have hs : (∑ i, p i x*c i) = lin p c x := by
      unfold lin
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [SignedRow,ite_eq_right hx,dot,ite_true,one_mul,hs] at h
    have h'' : 0 ≤ -lin p c x := by
      unfold SignedRow at h'
      simp only [ite_eq_right hx,Bool.false_eq_true,ite_false] at h'
      change (0:ℚ)≤∑ i, ((-1:ℚ)*p i x)*c i at h'
      simpa only [neg_one_mul,neg_mul,Finset.sum_neg_distrib,one_mul,hs] using h'
    linarith [h'']

theorem rowBad (p : Fin n→W→ℚ) (T : W→Prop) (no : Contradict (SystemRows p T)) :
    Failure p T := by
  classical
  obtain ⟨S,hs,hz,hp⟩ := no
  have lift (S : List (ℚ×Row (Fin n)))
      (hs : ∀ a∈S,0≤a.1 ∧ a.2∈SystemRows p T) :
    ∃ B : List (ℚ×(W×Bool)), (∀ b∈B,0≤b.1 ∧ (b.2.2=true ∨ ¬T b.2.1)) ∧
      (∀ i, (B.map (fun z => z.1*((if z.2.2 then 1 else -1)*p i z.2.1))).sum =
        (S.map (fun a=>a.1*a.2.vec i)).sum) ∧
      (B.map (fun z => z.1*(if T z.2.1 then 1 else 0))).sum =
        (S.map (fun a=>a.1*a.2.rhs)).sum := by
    induction S with
    | nil => exact ⟨[],by simp,by simp,rfl⟩
    | cons a t ih =>
      have h := hs a List.mem_cons_self
      obtain ⟨b,hb,hb'⟩ := (signedMem p T a.2).mp h.2
      obtain ⟨B,hB,zB,pB⟩ := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      refine ⟨(a.1,b)::B,?_,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact ⟨h.1,hb⟩
        · exact hB w hw
      · intro i
        simp only [List.map_cons,List.sum_cons,zB,hb',SignedRow]
      · simp only [List.map_cons,List.sum_cons,pB,hb',SignedRow]
  obtain ⟨B,hB,zB,pB⟩ := lift S hs
  let S' := B.map (fun a => (a.1*(if a.2.2 then 1 else -1),a.2.1))
  let y (x : W) : ℚ := (S'.map (fun a => if a.2=x then a.1 else 0)).sum
  have hy (x : W) (h : T x) : 0≤y x := by
    apply listSumNonneg
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    by_cases q : b.2.1=x
    · have h' : b.2.2=true := (hB b hb).2.resolve_right (fun nt=>nt (q.symm ▸ h))
      simp [q,h',(hB b hb).1]
    · simp [q]
  have hline (i : Fin n) : ∑ x,y x*p i x=0 := by
    rw [← listReindex S' (p i)]
    have q := (zB i).trans (hz i)
    unfold S'
    rw [List.map_map]
    simpa [Function.comp_def,mul_assoc] using q
  have targetSum : (∑ x,y x*(if T x then 1 else 0))>0 := by
    rw [← listReindex S' (fun x => if T x then 1 else 0)]
    have eq : (S'.map (fun a => a.1*(if T a.2 then 1 else 0))).sum =
        (B.map (fun a => a.1*(if T a.2.1 then 1 else 0))).sum := by
      unfold S'
      simp only [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      by_cases h : T a.2.1
      · have ht := (hB a ha).2.resolve_right (not_not_intro h)
        simp [h,ht]
      · simp [h]
    rw [eq,pB]
    exact hp
  refine ⟨y,hy,?_,hline⟩
  by_contra! h
  have z : (∑ x,y x*(if T x then 1 else 0))=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_cases t : T x
    · simp [t,le_antisymm (h x t) (hy x t)]
    · simp [t]
  rw [z] at targetSum
  exact (lt_irrefl _ targetSum)

theorem failOfNoCert (p : Fin n→W→ℚ) (T : W→Prop) (no : ¬Certificate p T) :
    Failure p T :=
  (rationalDichotomy n (SystemRows p T)).elim
    (fun h => (no (rowOK p T h)).elim) (rowBad p T)

end Rational

section Integerize

variable {W : Type} [Fintype W]

noncomputable def denominator (x : W→ℚ) : ℕ := ∏ w, (x w).den

theorem denominatorPos (x : W→ℚ) : 0<denominator x :=
  Finset.prod_pos fun w _ => (x w).den_pos

noncomputable def integral (x : W→ℚ) (w : W) : ℤ :=
  (x w).num * ((denominator x/(x w).den : Nat):ℤ)

theorem integralEq (x : W→ℚ) (w : W) :
    (integral x w : ℚ) = (denominator x:ℚ)*x w := by
  have d : (x w).den ∣ denominator x := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have dh : (x w).den≠0 := (x w).den_pos.ne'
  have z : ((x w).den:ℚ)≠0 := by exact_mod_cast dh
  unfold integral
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_div d z]
  nth_rw 3 [← Rat.num_div_den (x w)]
  ring

def posPart (z : ℤ) := z.toNat
def negPart (z : ℤ) := (-z).toNat

theorem intParts (z : ℤ) : (posPart z:ℤ)-(negPart z:ℤ)=z := by
  unfold posPart negPart
  omega

theorem integerFailure {I : Type} [Fintype I] (p : I→W→ℚ) (T : W→Prop) (h : Failure p T) :
    ∃ G H : W→Nat, (∀ i, ∑ x, (G x:ℚ)*p i x = ∑ x, (H x:ℚ)*p i x) ∧
      (∃ x, T x ∧ 0<G x) ∧ ∀ x,T x→H x=0 := by
  obtain ⟨y,y0,⟨w,tw,yw⟩,orth⟩ := h
  let a := integral y
  have hd : (0:ℚ)<(denominator y:ℚ) := by exact_mod_cast denominatorPos y
  have wpos : 0<a w := by
    have hq : (0:ℚ)<(a w:ℚ) := by rw [integralEq]; exact mul_pos hd yw
    exact_mod_cast hq
  have all (x : W) (hx : T x) : 0≤a x := by
    have hq : (0:ℚ)≤(a x:ℚ) := by rw [integralEq]; exact mul_nonneg hd.le (y0 x hx)
    exact_mod_cast hq
  refine ⟨posPart ∘ a,negPart ∘ a,fun i => ?_,⟨w,tw,by change 0<(a w).toNat; omega⟩,fun x hx=>?_⟩
  · apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    have h (x : W) : ((posPart (a x):Nat):ℚ)-((negPart (a x):Nat):ℚ) =
        (denominator y:ℚ)*y x := by
      have h := congrArg (fun z : ℤ => (z:ℚ)) (intParts (a x))
      push_cast at h
      rwa [integralEq] at h
    calc
      _ = ∑ x, (denominator y:ℚ)*(y x*p i x) := by
        apply Finset.sum_congr rfl
        intro j hj
        change (posPart (a j):ℚ)*p i j - (negPart (a j):ℚ)*p i j = _
        rw [← sub_mul,h]
        ring
      _ = 0 := by rw [← Finset.mul_sum,orth,mul_zero]
  · change (-a x).toNat=0
    have h := all x hx
    omega

end Integerize

end Elimination

open Elimination

variable {W : Type} [Fintype W] {q : ℕ}

def Separates (p : Fin q → W → ℚ) (T : W → Prop) (c : Fin q → ℚ) (t : ℚ) :=
  ∀ w, (T w → t < lin p c w) ∧ (¬T w → lin p c w ≤ t)

structure Twins (p : Fin q → W → ℚ) (T : W → Prop) (μ ν : W → ℕ) : Prop where
  left : ∀ w, ¬T w → μ w = 0
  right : ∀ w, T w → ν w = 0
  positive : 0 < ∑ w, μ w
  mass : ∑ w, μ w = ∑ w, ν w
  moments : ∀ j, ∑ w, (μ w : ℚ) * p j w = ∑ w, (ν w : ℚ) * p j w

def MinimalTwins (p : Fin q → W → ℚ) (T : W → Prop) (μ ν : W → ℕ) :=
  Twins p T μ ν ∧ ∀ a b, Twins p T a b → ∑ w, μ w ≤ ∑ w, a w

private theorem minimize {p : Fin q → W → ℚ} {T : W → Prop}
    (h : ∃ a b, Twins p T a b) : ∃ a b, MinimalTwins p T a b := by
  classical
  let P (n : ℕ) := ∃ a b, Twins p T a b ∧ (∑ w, a w) = n
  have hex : ∃ n, P n := by obtain ⟨a,b,hab⟩ := h; exact ⟨_,a,b,hab,rfl⟩
  obtain ⟨a,b,hab,hm⟩ := Nat.find_spec hex
  exact ⟨a,b,hab,fun u v huv => hm ▸ Nat.find_min' hex ⟨u,v,huv,rfl⟩⟩

/-- Fourier-Motzkin elimination on signed affine observations. The mass
coordinate is the intercept of the separating functional. -/
theorem silhouette_dichotomy (p : Fin q → W → ℚ) (T : W → Prop) :
    (∃ c t, Separates p T c t) ∨ ∃ μ ν, MinimalTwins p T μ ν := by
  classical
  let signed (j : Fin (q+1)) (w : W) : ℚ :=
    if T w then Fin.cases 1 (fun i => p i w) j else -Fin.cases 1 (fun i => p i w) j
  by_cases h : Certificate signed (fun _ => True)
  · obtain ⟨c,hc⟩ := h
    refine Or.inl ⟨c ∘ Fin.succ,-c 0,fun w => ?_⟩
    have hp := (hc w).1 trivial
    unfold lin at hp
    rw [Fin.sum_univ_succ] at hp
    constructor
    · intro hw
      simpa [signed,hw,lin,Function.comp_def,neg_lt_iff_pos_add,add_comm] using hp
    · intro hw
      simp [signed,hw,Finset.sum_neg_distrib] at hp
      change (∑ i, c i.succ * p i w) ≤ -c 0
      linarith
  · obtain ⟨a,b,eq,⟨w,_,hw⟩,hb⟩ := integerFailure signed _ (failOfNoCert signed _ h)
    have hz (x) := hb x trivial
    let μ x := if T x then a x else 0
    let ν x := if T x then 0 else a x
    have bal (j : Fin (q+1)) :
        ∑ x, (μ x : ℚ) * Fin.cases 1 (fun i => p i x) j =
        ∑ x, (ν x : ℚ) * Fin.cases 1 (fun i => p i x) j := by
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      convert eq j using 1
      · apply Finset.sum_congr rfl
        intro x _
        by_cases ht : T x <;> simp [μ,ν,signed,ht]
      · simp [hz]
    have mass : ∑ x, μ x = ∑ x, ν x := by exact_mod_cast (by simpa using bal 0 :
      (∑ x, (μ x : ℚ)) = ∑ x, (ν x : ℚ))
    have pos : 0 < ∑ x, μ x := by
      by_cases ht : T w
      · exact (show 0 < μ w by simpa [μ,ht] using hw).trans_le
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
      · rw [mass]
        exact (show 0 < ν w by simpa [ν,ht] using hw).trans_le
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
    exact Or.inr (minimize ⟨μ,ν,fun x hx => by simp [μ,hx],fun x hx => by simp [ν,hx],
      pos,mass,fun j => by simpa using bal j.succ⟩)

theorem twins_exclude_separator {p : Fin q → W → ℚ} {T : W → Prop} {μ ν : W → ℕ}
    (h : Twins p T μ ν) : ¬ ∃ c t, Separates p T c t := by
  classical
  rintro ⟨c,t,sep⟩
  obtain ⟨w,_,hw⟩ := Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp h.positive
  have lower (x) : (μ x : ℚ)*t ≤ μ x * lin p c x := by
    by_cases hx : T x
    · exact mul_le_mul_of_nonneg_left ((sep x).1 hx).le (by positivity)
    · simp [h.left x hx]
  have upper (x) : (ν x : ℚ)*lin p c x ≤ ν x * t := by
    by_cases hx : T x
    · simp [h.right x hx]
    · exact mul_le_mul_of_nonneg_left ((sep x).2 hx) (by positivity)
  have ht : T w := by by_contra hn; simp [h.left w hn] at hw
  have strict := Finset.sum_lt_sum (fun x _ => lower x)
    ⟨w,Finset.mem_univ w,mul_lt_mul_of_pos_left ((sep w).1 ht) (by exact_mod_cast hw)⟩
  have weak := Finset.sum_le_sum (s := Finset.univ) (fun x _ => upper x)
  rw [sumInterchange] at strict weak
  simp only [h.moments] at strict
  rw [← Finset.sum_mul] at strict weak
  have mass : ∑ x, (μ x : ℚ) = ∑ x, (ν x : ℚ) := by exact_mod_cast h.mass
  linarith [mass ▸ strict]

open DDF.Reality.SilhouetteIdentifiability

abbrev Rival := Fin 3 × Bool

def rivalState (w : Rival) : ℚ × ℚ × ℚ :=
  (w.1.val, 1, if w.2 then 1 else 0)

def roomProbe (j : Fin 2) (w : Rival) : ℚ :=
  Fin.cases (linearRoom.read .chairDeskSum (rivalState w))
    (fun _ => linearRoom.read .bedHandleDiff (rivalState w)) j

def countRival {V : Type} [DecidableEq V] (v w : V) : ℕ := if w = v then 1 else 0

theorem room_height_certificate :
    Separates roomProbe (fun w => 0 < w.1.val) (fun _ => 1/2) 0 := by
  rintro ⟨i,b⟩
  have score : lin roomProbe (fun _ => 1/2) (i,b) = (i.val : ℚ) := by
    rw [lin,Fin.sum_univ_two]
    change 1/2 * ((i.val : ℚ)+1) + 1/2 * ((i.val : ℚ)-1) = _
    ring
  rw [score]
  simp

theorem room_residual_twins :
    MinimalTwins roomProbe (fun w => w.2 = true) (countRival (0,true)) (countRival (0,false)) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rintro w hw
    simp [countRival, show w ≠ (0,true) by rintro rfl; exact hw rfl]
  · rintro w hw
    simp [countRival, show w ≠ (0,false) by rintro rfl; contradiction]
  · simp [countRival]
  · simp [countRival]
  · intro j
    simp [countRival,ite_mul,roomProbe,rivalState,linearRoom]
  · intro a b hab
    simp [countRival]
    exact hab.positive

theorem room_residual_unseparable :
    ¬ ∃ c t, Separates roomProbe (fun w => w.2 = true) c t :=
  twins_exclude_separator room_residual_twins.1


/-- A finite test for minimality. Any strictly smaller pair has every
multiplicity bounded by the mass of the proposed left twin. -/
private def boundedMinimal (p : Fin q → W → ℚ) (T : W → Prop) (μ ν : W → ℕ) :=
  Twins p T μ ν ∧
    ∀ a b : W → Fin ((∑ w, μ w) + 1),
      Twins p T (fun w => (a w).val) (fun w => (b w).val) → ∑ w, μ w ≤ ∑ w, (a w).val

private theorem bounded_iff (p : Fin q → W → ℚ) (T : W → Prop) (μ ν : W → ℕ) :
    boundedMinimal p T μ ν ↔ MinimalTwins p T μ ν := by
  constructor
  · rintro ⟨ht,hmin⟩
    refine ⟨ht,fun a b twins => ?_⟩
    by_contra! lighter
    have ha (w) : a w < (∑ i, μ i) + 1 :=
      Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)).trans lighter.le)
    have hb (w) : b w < (∑ i, μ i) + 1 := by
      apply Nat.lt_succ_of_le
      apply (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)).trans
      exact twins.mass ▸ lighter.le
    exact lighter.not_ge (hmin (fun w => ⟨a w,ha w⟩) (fun w => ⟨b w,hb w⟩) twins)
  · exact fun ⟨ht,hmin⟩ => ⟨ht,fun _ _ => hmin _ _⟩

private instance twinsDecidable (p : Fin q → W → ℚ) (T : W → Prop) [DecidablePred T]
    (μ ν : W → ℕ) : Decidable (Twins p T μ ν) :=
  decidable_of_iff _ ((Iff.intro (fun ⟨a,b,c,d,e⟩ => Twins.mk a b c d e)
    (fun h => ⟨h.left,h.right,h.positive,h.mass,h.moments⟩)) :
    ((∀ w, ¬T w → μ w = 0) ∧ (∀ w, T w → ν w = 0) ∧ 0 < ∑ w, μ w ∧
    (∑ w, μ w) = ∑ w, ν w ∧
    ∀ j, ∑ w, (μ w : ℚ)*p j w = ∑ w, (ν w : ℚ)*p j w) ↔ Twins p T μ ν)

abbrev Output (W : Type) (q : ℕ) := ((Fin q → ℚ) × ℚ) ⊕ ((W → ℕ) × (W → ℕ))

def Valid (p : Fin q → W → ℚ) (T : W → Prop) : Output W q → Prop
  | .inl (c,t) => Separates p T c t
  | .inr (μ,ν) => MinimalTwins p T μ ν

private instance validDecidable [DecidableEq W] (p : Fin q → W → ℚ) (T : W → Prop)
    [DecidablePred T] (o : Output W q) : Decidable (Valid p T o) := by
  cases o with
  | inl v => unfold Valid Separates; infer_instance
  | inr v =>
    letI : Decidable (boundedMinimal p T v.1 v.2) := by
      unfold boundedMinimal
      infer_instance
    exact decidable_of_iff _ (bounded_iff p T v.1 v.2)

private theorem singleton_twins [DecidableEq W] (p : Fin q → W → ℚ) (T : W → Prop)
    {u v : W} (hu : T u) (hv : ¬ T v) (same : ∀ j, p j u = p j v) :
    MinimalTwins p T (countRival u) (countRival v) := by
  refine ⟨⟨?_,?_,by simp [countRival],by simp [countRival],?_⟩,?_⟩
  · intro w hw
    simp [countRival,show w ≠ u from fun e => hw (e ▸ hu)]
  · intro w hw
    simp [countRival,show w ≠ v from fun e => hv (e ▸ hw)]
  · intro j
    simpa [countRival,ite_mul] using same j
  · intro a b h
    simp [countRival]
    exact h.positive

/-- Executable on encoded finite tables. Two fast paths run first: a
`meanWeight` check tests whether uniform weights with threshold `0`
separate `T`, and `matchPair` scans `Encodable.sortedUniv W` for an
identical-reading singleton twin pair of minimal mass `1`. Otherwise,
fair enumeration (`Encodable.choose`) searches both kinds of
certificates, with termination guaranteed by `silhouette_dichotomy` and
validity (including least mass on twin answers) enforced by `Valid`. -/
def solve [Encodable W] [DecidableEq W] (p : Fin q → W → ℚ) (T : W → Prop)
    [DecidablePred T] : {o : Output W q // Valid p T o} := by
  have existsValid : ∃ o, Valid p T o := by
    rcases silhouette_dichotomy p T with ⟨c,t,h⟩ | ⟨μ,ν,h⟩
    · exact ⟨.inl (c,t),h⟩
    · exact ⟨.inr (μ,ν),h⟩
  let meanWeight (_ : Fin q) : ℚ := (q : ℚ)⁻¹
  letI : Decidable (Separates p T meanWeight 0) := by unfold Separates; infer_instance
  if cut : Separates p T meanWeight 0 then
    exact ⟨.inl (meanWeight,0),cut⟩
  else
    let rows := Encodable.sortedUniv W
    let matchPair (u v : W) : Option {o : Output W q // Valid p T o} :=
      if h : T u ∧ ¬ T v ∧ ∀ j, p j u = p j v then
        some ⟨.inr (countRival u,countRival v),singleton_twins p T h.1 h.2.1 h.2.2⟩
      else none
    match rows.findSome? (fun u => rows.findSome? (matchPair u)) with
    | some result => exact result
    | none => exact ⟨Encodable.choose existsValid,Encodable.choose_spec existsValid⟩

theorem room_engine_branches :
    (∃ v, (solve roomProbe (fun w => 0 < w.1.val)).val = .inl v) ∧
    (∃ v, (solve roomProbe (fun w => w.2 = true)).val = .inr v ∧
      (∑ w, v.1 w) = 1) := by
  constructor
  · obtain ⟨o,valid⟩ := solve roomProbe (fun w => 0 < w.1.val)
    cases o with
    | inl v => exact ⟨v,rfl⟩
    | inr v => exact (twins_exclude_separator valid.1 ⟨_,_,room_height_certificate⟩).elim
  · obtain ⟨o,valid⟩ := solve roomProbe (fun w => w.2 = true)
    cases o with
    | inl v => exact (twins_exclude_separator room_residual_twins.1 ⟨_,_,valid⟩).elim
    | inr v =>
      have upper := valid.2 _ _ room_residual_twins.1
      exact ⟨v,rfl,le_antisymm (by simpa [countRival] using upper) valid.1.positive⟩

-- Evaluate both solver branches on the six rows at compile time only
-- (inline `#guard` avoids hoisting an eager `Encodable.choose` C-runtime CAF
-- into downstream executables such as `ddf_audit` and `ddf_compile`).
#guard
  match (solve roomProbe (fun w => 0 < w.1.val)).val,
      (solve roomProbe (fun w => w.2 = true)).val with
  | .inl (c,t), .inr (a,b) =>
    c 0 == 1/2 && c 1 == 1/2 && t == 0 && a (0,true) == 1 && b (0,false) == 1
  | _, _ => false

#ddf_witness twins_exclude_separator :
    ¬ ∃ c t, Separates roomProbe (fun w => w.2 = true) c t :=
  twins_exclude_separator room_residual_twins.1

end FarkasSilhouetteEngine


noncomputable section

namespace Conley
open Set Metric
open DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- Finite approximate orbits, including a zero-step prefix. -/
inductive IsEpsChain (f : X → X) (radius : ℝ) (s : X) : X → Prop
  | start : IsEpsChain f radius s s
  | step {x y} : IsEpsChain f radius s x → dist (f x) y < radius → IsEpsChain f radius s y

def IsTrappingRegion (f : X → X) (U : Set X) := f '' closure U ⊆ interior U

private theorem confined {f : X → X} {radius : ℝ} {s p : X} {K : Set X} (hs : s ∈ K)
    (step : ∀ x ∈ K, ∀ y, dist (f x) y < radius → y ∈ K) (h : IsEpsChain f radius s p) : p ∈ K := by
  induction h with
  | start => exact hs
  | step _ hj ih => exact step _ ih _ hj

theorem conley_jump_floor [CompactSpace X] {f : X → X} {U : Set X}
    (hf : ContinuousOn f (closure U)) (hU : IsTrappingRegion f U) :
    ∃ radius > 0, ∀ s ∈ closure U, ∀ p ∉ closure U, ¬ IsEpsChain f radius s p := by
  obtain ⟨radius,hradius,h⟩ := (isClosed_closure.isCompact.image_of_continuousOn hf
    ).exists_thickening_subset_open isOpen_interior hU
  refine ⟨radius,hradius,fun s hs p hp ch => hp (confined hs (fun x hx y hy => ?_) ch)⟩
  exact subset_closure (interior_subset (h (mem_thickening_iff.mpr
    ⟨f x,⟨x,hx,rfl⟩,dist_comm (f x) y ▸ hy⟩)))

/-- When a start and an exterior target are given, the distance to the
complement of the interior attains a strictly positive minimum on the
image of the block. This minimum itself is an admissible jump radius. -/
theorem conley_distance_radius [CompactSpace X] {f : X → X} {U : Set X}
    (hf : ContinuousOn f (closure U)) (hU : IsTrappingRegion f U)
    {s p : X} (hs : s ∈ U) (hp : p ∉ closure U) :
    ∃ z ∈ f '' closure U,
      IsMinOn (fun y => infDist y (interior U)ᶜ) (f '' closure U) z ∧
      0 < infDist z (interior U)ᶜ ∧ ¬ IsEpsChain f (infDist z (interior U)ᶜ) s p := by
  have hK := isClosed_closure.isCompact.image_of_continuousOn hf
  obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn ⟨f s,s,subset_closure hs,rfl⟩
    (continuous_infDist_pt (interior U)ᶜ).continuousOn
  have outside : p ∈ (interior U)ᶜ := fun h => hp (subset_closure (interior_subset h))
  have pos := (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos ⟨p,outside⟩).1
    (show z ∉ (interior U)ᶜ from fun hn => hn (hU hz))
  refine ⟨z,hz,hm,pos,fun ch => hp (confined (subset_closure hs) (fun x hx y hxy => ?_) ch)⟩
  apply subset_closure
  apply interior_subset
  by_contra hy
  exact hxy.not_ge ((hm (show f x ∈ f '' closure U from ⟨x,hx,rfl⟩)).trans
    (infDist_le_dist_of_mem hy))

private theorem transport_chain {f : X → X} {g : Y → Y} {h : X → Y}
    (comm : ∀ x, h (f x) = g (h x)) {radius ε : ℝ}
    (control : ∀ a b, dist a b < radius → dist (h a) (h b) < ε) {s p : X}
    (chain : IsEpsChain f radius s p) : IsEpsChain g ε (h s) (h p) := by
  induction chain with
  | start => exact .start
  | step _ hj ih => exact .step ih ((comm _ ▸ control _ _ hj))

theorem conjugate_jump_floor [CompactSpace X] [CompactSpace Y] (e : X ≃ₜ Y)
    {f : X → X} {g : Y → Y} (comm : ∀ x, e (f x) = g (e x)) (s p : X) :
    (∃ radius > 0, ¬ IsEpsChain f radius s p) ↔ ∃ ε > 0, ¬ IsEpsChain g ε (e s) (e p) := by
  constructor
  · rintro ⟨radius,hradius,h⟩
    obtain ⟨ε,hε,hc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) radius hradius
    have inv (y : Y) : e.symm (g y) = f (e.symm y) := by
      apply e.injective
      simp [comm]
    exact ⟨ε,hε,fun ch => h (by simpa using transport_chain inv (fun a b hdist => @hc a b hdist) ch)⟩
  · rintro ⟨ε,hε,h⟩
    obtain ⟨radius,hradius,hc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous e.continuous) ε hε
    exact ⟨radius,hradius,fun ch => h (transport_chain comm (fun a b hdist => @hc a b hdist) ch)⟩

theorem conjugate_trapping_jump_floor [CompactSpace X] [CompactSpace Y] (e : X ≃ₜ Y)
    {f : X → X} {g : Y → Y} {U : Set X}
    (hf : ContinuousOn f (closure U)) (hU : IsTrappingRegion f U)
    (comm : ∀ x, e (f x) = g (e x)) :
    ∀ s ∈ closure U, ∀ p ∉ closure U, ∃ ε > 0, ¬ IsEpsChain g ε (e s) (e p) := by
  obtain ⟨radius, hradius, hfloor⟩ := conley_jump_floor hf hU
  intro s hs p hp
  exact (conjugate_jump_floor e comm s p).mp ⟨radius, hradius, hfloor s hs p hp⟩

abbrev Rate := Icc (0 : ℝ) 1

def training (x : Rate) : Rate :=
  ⟨retrainingTrap.pressureStep x, by
    obtain ⟨a,b⟩ := x.property
    change 0 ≤ x.val + 1/4*x.val*(1-x.val) ∧ x.val + 1/4*x.val*(1-x.val) ≤ 1
    constructor <;> nlinarith [mul_nonneg a (sub_nonneg.mpr b),sq_nonneg (1-x.val)]⟩

private theorem training_step (x y : Rate) (hx : retrainingTrap.InTrap x.val)
    (hj : dist (training x) y < 1/16) : retrainingTrap.InTrap y.val := by
  change |retrainingTrap.pressureStep x.val - y.val| < 1/16 at hj
  have jump := (abs_lt.mp hj).2
  change x.val + 1/4*x.val*(1-x.val) - y.val < 1/16 at jump
  refine ⟨?_,y.property.2⟩
  have a := hx.1
  have b := hx.2
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 9/2-x.val by linarith)]

theorem retraining_chain_barrier {s p : Rate} (hs : retrainingTrap.InTrap s.val)
    (hp : ¬retrainingTrap.InTrap p.val) : ¬ IsEpsChain training (1/16) s p :=
  fun ch => hp (confined (K := {x | retrainingTrap.InTrap x.val}) hs (fun x hx y => training_step x y hx) ch)

#ddf_witness retraining_chain_barrier :
    ¬ IsEpsChain training (1/16) ⟨1, by norm_num⟩ ⟨1/4, by norm_num⟩ :=
  retraining_chain_barrier (by norm_num [retrainingTrap]) (by norm_num [retrainingTrap])

def trainingRegion : Set Rate := {x | (1:ℝ)/2 ≤ x.val}

theorem retraining_strict_region : IsTrappingRegion training trainingRegion := by
  have closed : IsClosed trainingRegion := isClosed_le continuous_const continuous_subtype_val
  rintro _ ⟨x,hx,rfl⟩
  rw [closed.closure_eq] at hx
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨1/16,by norm_num,fun y hy => ?_⟩
  exact (training_step x y ⟨hx,x.property.2⟩ (dist_comm y _ ▸ hy)).1

/-- The forward limit core lies inside the closed block. The dual repeller
consists of states whose exact forward orbits never enter it. The same
positive floor separates every pair across the two sets. -/
theorem attractor_repeller_floor [CompactSpace X] {f : X → X} {U : Set X}
    (hf : ContinuousOn f (closure U)) (hU : IsTrappingRegion f U) :
    ∃ radius > 0, ∀ s ∈ (⋂ n : ℕ, f^[n] '' closure U),
      ∀ p ∈ (⋂ n : ℕ, f^[n] ⁻¹' (closure U)ᶜ), ¬ IsEpsChain f radius s p := by
  obtain ⟨radius,hr,h⟩ := conley_jump_floor hf hU
  refine ⟨radius,hr,fun s hs p hp => h s ?_ p ?_⟩
  · simpa using mem_iInter.mp hs 0
  · simpa using mem_iInter.mp hp 0

end Conley


namespace PhaseHeat
open Finset Filter Topology
open DDF.Foundations.InformationAndCoding
open DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat

private theorem entropy_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    binaryEntropy a ≤ binaryEntropy b := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.binEntropy_strictMonoOn.monotoneOn _ _ hab
  · exact ⟨ha,by simpa [one_div] using hab.trans hb⟩
  · exact ⟨ha.trans hab,by simpa [one_div] using hb⟩

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- An integer-power comparison certifies the entropy threshold without
floating point logarithms. -/
theorem peierls_capacity : (37/100 : ℝ) < 1 - binaryEntropy (5/32) := by
  have bound : (2 : ℝ)^979 < 5^35 * 27^189 := by
    exact_mod_cast (by decide : (2 : ℕ)^979 < 5^35 * 27^189)
  have h := Real.log_lt_log (pow_pos (by norm_num : (0:ℝ) < 2) _) bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 5 using 1
    norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binaryEntropy Real.binEntropy
  rw [show (1:ℝ)-5/32 = 27/32 by norm_num, Real.log_inv, Real.log_inv,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),h32]
  apply (lt_sub_iff_add_lt).mpr
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ h2]
  push_cast at h
  linarith

variable {k : ℕ} {p : Bool × (Fin k → Bool) → ℝ}
variable {Bath : Fin k → Type} [∀ i, Fintype (Bath i)] [∀ i, Nonempty (Bath i)]

theorem phase_volume_heat (hp : IsProbabilityOn univ p) (hf : firstMarginal p = fairBit)
    (L : ∀ i, LocalReset (Bath i)) {β η ε : ℝ} (hβ : 0 < β)
    (hη : η < 1/2) (hε : ε ≤ 1/2)
    (spin : ∀ i, (∑ z, if z.2 i = z.1 then 0 else p z) ≤ η)
    (reset : ∀ i, (L i).nonblank (recordMass p i) β ∈ Set.Icc 0 ε) :
    k * Real.log 2 * (1 - binaryEntropy η - binaryEntropy ε) ≤
      β * ∑ i, (L i).heat (recordMass p i) β := by
  have site (i : Fin k) : binaryEntropy (reportError p i) ≤ binaryEntropy η := by
    rw [reportError_eq_sum hp i]
    apply entropy_mono _ (spin i) hη.le
    exact sum_nonneg fun z _ => by split <;> first | exact le_rfl | exact hp.1 z (mem_univ _)
  have bound := sum_le_sum (s := (univ : Finset (Fin k))) fun i _ =>
    sub_le_sub (sub_le_sub_left (site i) 1) (entropy_mono (reset i).1 (reset i).2 hε)
  refine le_trans ?_ (local_reset_heat_of_redundant_reports hp hf L hβ)
  convert mul_le_mul_of_nonneg_left bound (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) using 1
  simp
  ring

/-- Using the standard square-lattice contour bound (m+4)4^(m+3) as input,
the geometric tail telescopes exactly at activity 1/8. -/
theorem peierls_contour_sum (N : ℕ) {activity : ℝ} (ha : 0 ≤ activity)
    (cold : activity ≤ 1/8) :
    ∑ m ∈ range N, (((m:ℝ)+4) * 4^(m+3)) * activity^(m+4) ≤ 5/32 := by
  let tail (n : ℕ) : ℝ := ((n:ℝ)+5)/32 * (1/2)^n
  have step (m : ℕ) : (((m:ℝ)+4)*4^(m+3)) * activity^(m+4) ≤ tail m - tail (m+1) := by
    calc
      _ ≤ (((m:ℝ)+4)*4^(m+3)) * (1/8:ℝ)^(m+4) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha cold _) (by positivity)
      _ = _ := by
        simp only [tail,Nat.cast_succ,pow_succ]
        have he : (4:ℝ)^m * (1/8:ℝ)^m = (1/2:ℝ)^m := by rw [← mul_pow]; norm_num
        linear_combination (((m:ℝ)+4)/64) * he
  have telescopes : ∀ n, (∑ m ∈ range n, (tail m - tail (m+1))) = tail 0 - tail n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  refine (sum_le_sum (fun m _ => step m)).trans ?_
  rw [telescopes]
  have pos : 0 ≤ tail N := by dsimp [tail]; positivity
  norm_num [tail] at pos ⊢
  linarith

/-- Each spin disagreement is covered by a finite list of contours.
Their events may overlap and the sites may be arbitrarily correlated.
The two geometric inputs are counting and the contour probability bound. -/
theorem peierls_box_reset_heat {C : Type} [DecidableEq C] (N : ℕ)
    (events : Fin k → ℕ → Finset C)
    (bad : Fin k → C → Bool × (Fin k → Bool) → Prop)
    [∀ i e, DecidablePred (bad i e)]
    (hp : IsProbabilityOn univ p) (hf : firstMarginal p = fairBit)
    (cover : ∀ i z, z.2 i ≠ z.1 → ∃ m ∈ range N, ∃ e ∈ events i m, bad i e z)
    (count : ∀ i m, (events i m).card ≤ (m+4)*4^(m+3))
    {b : ℝ} (cold : 7/8 ≤ 1 - Real.exp (-2*b))
    (cost : ∀ i m e, e ∈ events i m →
      (∑ z, if bad i e z then p z else 0) ≤ Real.exp (-2*b)^(m+4))
    (L : ∀ i, LocalReset (Bath i)) {β ε : ℝ} (hβ : 0 < β) (hε : ε ≤ 1/2)
    (reset : ∀ i, (L i).nonblank (recordMass p i) β ∈ Set.Icc 0 ε) :
    k * Real.log 2 * (1 - binaryEntropy (5/32) - binaryEntropy ε) ≤
      β * ∑ i, (L i).heat (recordMass p i) β := by
  apply phase_volume_heat hp hf L hβ (by norm_num) hε _ reset
  intro i
  let weight (z : Bool × (Fin k → Bool)) (e : C) := if bad i e z then p z else 0
  have nn z e : 0 ≤ weight z e := by dsimp [weight]; split <;> first | exact hp.1 _ (mem_univ _) | rfl
  calc
    _ ≤ ∑ z, ∑ m ∈ range N, ∑ e ∈ events i m, weight z e := by
      apply sum_le_sum
      intro z _
      split
      · exact sum_nonneg fun _ _ => sum_nonneg fun e _ => nn z e
      · rename_i diff
        obtain ⟨m,hm,e,he,hbad⟩ := cover i z diff
        calc
          _ = weight z e := by simp [weight,hbad]
          _ ≤ _ := (single_le_sum (fun e _ => nn z e) he).trans
            (single_le_sum (fun m _ => sum_nonneg (fun e (_ : e ∈ events i m) => nn z e)) hm)
    _ = ∑ m ∈ range N, ∑ e ∈ events i m, ∑ z, weight z e := by
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_comm
    _ ≤ ∑ m ∈ range N, (((m:ℝ)+4)*4^(m+3)) * Real.exp (-2*b)^(m+4) := by
      apply sum_le_sum
      intro m _
      refine (sum_le_sum (fun e he => cost i m e he)).trans ?_
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast count i m
    _ ≤ _ := peierls_contour_sum N (Real.exp_pos _).le (by linarith)

/-- This formulation includes ideal erasure as the limit of attainable
positive-error protocols. The heat budget may bound an entire sequence. -/
theorem peierls_zero_error_heat {k : ℕ} (hk : 0 < k) {Q : ℝ} {ε : ℕ → ℝ}
    (hz : Tendsto ε atTop (𝓝 0))
    (budget : ∀ n, k * Real.log 2 * (1 - binaryEntropy (5/32) - binaryEntropy (ε n)) ≤ Q) :
    37/100 * k * Real.log 2 < Q := by
  have cont : Continuous binaryEntropy := Real.binEntropy_continuous.div_const _
  have lim : Tendsto (fun n => k * Real.log 2 * (1 - binaryEntropy (5/32) - binaryEntropy (ε n)))
      atTop (𝓝 (k * Real.log 2 * (1 - binaryEntropy (5/32) - binaryEntropy 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (cont.continuousAt.tendsto.comp hz))
  have h := le_of_tendsto lim (Eventually.of_forall budget)
  simp [binaryEntropy] at h
  have hp : 0 < (k:ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hk) (Real.log_pos (by norm_num))
  have strict := mul_lt_mul_of_pos_left peierls_capacity hp
  unfold binaryEntropy at strict
  linarith

/-- At every sufficiently small positive reset tolerance, the strict
numerical price already holds for the actual finite-bath protocol. -/
theorem peierls_positive_tolerance (hk : 0 < k) (hp : IsProbabilityOn univ p)
    (hf : firstMarginal p = fairBit) {β : ℝ} (hβ : 0 < β)
    (spin : ∀ i, (∑ z, if z.2 i = z.1 then 0 else p z) ≤ 5/32) :
    ∃ τ > 0, ∀ ε ∈ Set.Icc 0 τ, ∀ L : ∀ i, LocalReset (Bath i),
      (∀ i, (L i).nonblank (recordMass p i) β ∈ Set.Icc 0 ε) →
      37/100 * k * Real.log 2 < β * ∑ i, (L i).heat (recordMass p i) β := by
  have h0 : binaryEntropy 0 < 1 - binaryEntropy (5/32) - 37/100 := by
    rw [show binaryEntropy 0 = 0 by simp [binaryEntropy]]
    linarith [peierls_capacity]
  have cont : Continuous binaryEntropy := Real.binEntropy_continuous.div_const _
  obtain ⟨a,ha,small⟩ := Metric.mem_nhds_iff.mp
    (cont.continuousAt (Iio_mem_nhds h0))
  refine ⟨min (a/2) (1/2),lt_min (by linarith) (by norm_num),fun ε hε L reset => ?_⟩
  have hεa := hε.2.trans (min_le_left _ _)
  have good : binaryEntropy ε < 1 - binaryEntropy (5/32) - 37/100 := small (show ε ∈ Metric.ball (0:ℝ) a by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hε.1]; linarith)
  refine lt_of_lt_of_le ?_ (phase_volume_heat hp hf L hβ (by norm_num) (hε.2.trans (min_le_right _ _)) spin reset)
  rw [show 37/100 * (k:ℝ) * Real.log 2 = (k * Real.log 2) * (37/100) by ring]
  exact mul_lt_mul_of_pos_left (by linarith : (37/100:ℝ) < 1-binaryEntropy (5/32)-binaryEntropy ε)
    (mul_pos (by exact_mod_cast hk) (Real.log_pos (by norm_num)))

open DDF.DeepReality.NonEquilibriumFluctuationTheorems (gibbsMass partition)

/-- A two-level Gibbs bath realizes every strictly positive prescribed
error below one half by swapping its spin with the record at unit beta. -/
def swapBath (ε : ℝ) : LocalReset Bool :=
  ⟨fun b => if b then Real.log ((1-ε)/ε) else 0,Equiv.prodComm Bool Bool⟩

theorem swapBath_error {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) (m : Bool → ℝ)
    (hm : IsProbabilityOn univ m) : (swapBath ε).nonblank m 1 = ε := by
  have he : 0 < 1-ε := by linarith
  change (∑ b : Bool, m b * gibbsMass (swapBath ε).energy 1 true) = ε
  rw [← sum_mul,hm.2,one_mul]
  simp [gibbsMass,partition,swapBath,Real.exp_neg,Real.exp_log (div_pos he hε)]
  field_simp
  ring

/-- The zero-error price of a limiting protocol. Bath sizes, energies and
permutations may vary with the approximation index. -/
theorem peierls_exact_reset_price (hk : 0 < k) (hp : IsProbabilityOn univ p)
    (hf : firstMarginal p = fairBit) {β : ℝ} (hβ : 0 < β)
    (spin : ∀ i, (∑ z, if z.2 i = z.1 then 0 else p z) ≤ 5/32)
    {B : ℕ → Fin k → Type} [∀ n i, Fintype (B n i)] [∀ n i, Nonempty (B n i)]
    (L : ∀ n i, LocalReset (B n i)) {ε : ℕ → ℝ} {Q : ℝ}
    (small : ∀ n, ε n ≤ 1/2) (vanishes : Tendsto ε atTop (𝓝 0))
    (reset : ∀ n i, (L n i).nonblank (recordMass p i) β ∈ Set.Icc 0 (ε n))
    (heat : Tendsto (fun n => β * ∑ i, (L n i).heat (recordMass p i) β) atTop (𝓝 Q)) :
    37/100 * k * Real.log 2 < Q := by
  have cont : Continuous binaryEntropy := Real.binEntropy_continuous.div_const _
  have cost : Tendsto (fun n => k * Real.log 2 * (1 - binaryEntropy (5/32) - binaryEntropy (ε n)))
      atTop (𝓝 (k * Real.log 2 * (1 - binaryEntropy (5/32) - binaryEntropy 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (cont.continuousAt.tendsto.comp vanishes))
  have le := le_of_tendsto_of_tendsto' cost heat (fun n =>
    phase_volume_heat hp hf (L n) hβ (by norm_num) (small n) spin (reset n))
  exact peierls_zero_error_heat hk (ε := fun _ => 0) tendsto_const_nhds (fun _ => le)

def copies (k : ℕ) (z : Bool × (Fin k → Bool)) : ℝ :=
  if z.2 = (fun _ => z.1) then 1/2 else 0

private theorem copies_fair : firstMarginal (copies k) = fairBit := by
  funext b
  simp [firstMarginal,copies,fairBit]

private theorem copies_law : IsProbabilityOn univ (copies k) := by
  refine ⟨fun z _ => ?_,?_⟩
  · unfold copies
    split <;> norm_num
  · rw [Fintype.sum_prod_type]
    change (∑ b, firstMarginal (copies k) b) = 1
    rw [copies_fair]
    norm_num [fairBit]

private theorem copy_marginal (i : Fin k) : recordMass (copies k) i = fairBit := by
  funext b
  classical
  simp only [recordMass,secondMarginal,reportPair,fiberSum,fairBit]
  have reduce (a : Bool) : (∑ v : Fin k → Bool, if v i = b then copies k (a,v) else 0) =
      if a = b then 1/2 else 0 := by
    rw [sum_eq_single (fun _ => a)]
    · simp [copies]
    · intro v _ ne
      simp [copies,ne]
    · simp
  simp_rw [reduce]
  simp

theorem attainable_peierls_price (k : ℕ) (hk : 0 < k) :
    ∃ τ > 0, ∀ ε ∈ Set.Ioo 0 τ,
      (∀ i : Fin k, (swapBath ε).nonblank (recordMass (copies k) i) 1 = ε) ∧
      37/100 * k * Real.log 2 < ∑ i : Fin k, (swapBath ε).heat (recordMass (copies k) i) 1 := by
  have spin (i : Fin k) : (∑ z, if z.2 i = z.1 then 0 else copies k z) ≤ 5/32 := by
    rw [sum_eq_zero]
    · norm_num
    · intro z _
      by_cases h : z.2 = fun _ => z.1
      · simp [h]
      · simp [copies,h]
  obtain ⟨a,ha,price⟩ := peierls_positive_tolerance (Bath := fun _ => Bool) hk copies_law
    copies_fair zero_lt_one spin
  refine ⟨min a (1/2),lt_min ha (by norm_num),fun ε hε => ?_⟩
  have err (i : Fin k) : (swapBath ε).nonblank (recordMass (copies k) i) 1 = ε := by
    rw [copy_marginal]
    exact swapBath_error hε.1 (hε.2.trans_le (min_le_right _ _)) _ fairBit_isProbabilityOn
  refine ⟨err,?_⟩
  simpa using price ε ⟨hε.1.le,hε.2.le.trans (min_le_left _ _)⟩ (fun _ => swapBath ε)
    (fun i => ⟨(err i).symm ▸ hε.1.le,(err i).le⟩)

/-- Independent edge increments along the unique path of a free,
zero-field tree. Agreement and disagreement have Boltzmann weights
exp(theta) and exp(-theta), respectively. -/
def bond (θ : ℝ) (s : Bool) : ℝ :=
  (if s then Real.exp θ else Real.exp (-θ)) / (Real.exp θ + Real.exp (-θ))

def pathCorrelation (θ : ℝ) (d : ℕ) : ℝ :=
  ∑ σ : Fin d → Bool, (∏ i, bond θ (σ i)) * ∏ i, (if σ i then (1:ℝ) else -1)

theorem tree_path_decay (θ : ℝ) :
    (∀ d, pathCorrelation θ d = Real.tanh θ ^ d) ∧
    Tendsto (pathCorrelation θ) atTop (𝓝 0) := by
  have eqn (d : ℕ) : pathCorrelation θ d = Real.tanh θ ^ d := by
    unfold pathCorrelation
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (f := fun (_ : Fin d) (s : Bool) => bond θ s * (if s then (1:ℝ) else -1))]
    simp [bond, Real.tanh_eq, sub_div]
    congr 1
  exact ⟨eqn,(funext eqn) ▸ tendsto_pow_atTop_nhds_zero_of_abs_lt_one (Real.abs_tanh_lt_one θ)⟩

/-- Product of the normalized edge Boltzmann weights times the endpoint
spin product in bond coordinates. Off-path bonds are integrated out. -/
def bondMoment {E : Type} [Fintype E] [DecidableEq E] (θ : ℝ) (path : Finset E) :=
  ∑ σ : E → Bool, ∏ e, bond θ (σ e) * (if e ∈ path then (if σ e then (1:ℝ) else -1) else 1)

private theorem bondMoment_eq {E : Type} [Fintype E] [DecidableEq E] (θ : ℝ) (S : Finset E) :
    bondMoment θ S = Real.tanh θ ^ S.card := by
  unfold bondMoment
  rw [← Fintype.prod_sum (f := fun e (b : Bool) =>
    bond θ b * (if e ∈ S then (if b then (1:ℝ) else -1) else 1))]
  have den : 0 < Real.exp θ + Real.exp (-θ) := by positivity
  have localMean (e : E) : (∑ b, bond θ b *
      (if e ∈ S then (if b then (1:ℝ) else -1) else 1)) = if e ∈ S then Real.tanh θ else 1 := by
    by_cases he : e ∈ S
    · simp [he,bond,Real.tanh_eq,sub_div]; ring
    · simp [he,bond,← add_div,den.ne']
  simp_rw [localMean]
  simp

theorem finite_tree_ising_distance {V : Type} [Fintype V] [DecidableEq V]
    (θ : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (tree : G.IsTree) {s p : V} (walk : G.Path s p) :
    bondMoment θ (walk.val.edges.toFinset.subtype (· ∈ G.edgeFinset)) = Real.tanh θ ^ G.dist s p := by
  obtain ⟨geo,hgeo⟩ := tree.connected.exists_walk_length_eq_dist s p
  have eqpath : walk = ⟨geo,geo.isPath_of_length_eq_dist hgeo⟩ := (tree.isAcyclic.subsingleton_path s p).allEq _ _
  rw [bondMoment_eq,Finset.card_subtype,filter_eq_self.mpr (fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (walk.val.edges_subset_edgeSet (List.mem_toFinset.mp he))),
    List.toFinset_card_of_nodup walk.property.isTrail.edges_nodup,SimpleGraph.Walk.length_edges,eqpath]
  exact congrArg (Real.tanh θ ^ ·) hgeo

/-- Odd bond parity is exactly disagreement with the root spin.
Consequently a free tree cannot retain the Peierls error ceiling at
arbitrarily large distances, even at very large finite coupling. -/
def treeFlip (θ : ℝ) (d : ℕ) : ℝ :=
  ∑ σ : Fin d → Bool, if (∏ i, (if σ i then (1:ℝ) else -1)) = -1
    then ∏ i, bond θ (σ i) else 0

theorem tree_loses_peierls_fidelity (θ : ℝ) :
    (∀ d, treeFlip θ d = (1 - Real.tanh θ ^ d)/2) ∧
    ∀ᶠ d in atTop, 5/32 < treeFlip θ d := by
  have formula (d : ℕ) : treeFlip θ d = (1 - Real.tanh θ ^ d)/2 := by
    have total : (∑ σ : Fin d → Bool, ∏ i, bond θ (σ i)) = 1 := by
      rw [← Fintype.prod_sum (f := fun (_ : Fin d) (s : Bool) => bond θ s)]
      have den : 0 < Real.exp θ + Real.exp (-θ) := by positivity
      simp [bond,← add_div,den.ne']
    rw [← (tree_path_decay θ).1,← total,treeFlip,pathCorrelation,← sum_sub_distrib]
    rw [eq_div_iff (by norm_num),sum_mul]
    apply sum_congr rfl
    intro σ _
    let sign := ∏ i, (if σ i then (1:ℝ) else -1)
    have mag : |sign| = 1 := by
      simp [sign,Finset.abs_prod,apply_ite abs]
    have casesSign : sign = 1 ∨ sign = -1 := abs_eq_abs.mp (by simpa using mag : |sign| = |1|)
    change (if sign = -1 then _ else _) * 2 = _ - _ * sign
    rcases casesSign with h | h <;> rw [h] <;> norm_num
    ring
  refine ⟨formula,?_⟩
  have lim : Tendsto (treeFlip θ) atTop (𝓝 ((1-0)/2)) := by
    rw [funext formula]
    exact (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (Real.abs_tanh_lt_one θ))).div_const 2
  exact lim.eventually_const_lt (by norm_num)

end PhaseHeat


namespace ReferenceBridge
open Finset
open DDF.Foundations.InformationAndCoding
open DDF.DeepReality.ActiveInferenceAndFreeEnergyBound
open DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum
open DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum.Law

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
variable (c : X → Y)

def referenceLift (r : X → ℝ) (q : Y → ℝ) (x : X) : ℝ :=
  q (c x) * (r x / push c r (c x))

def conditionalKL (p r : X → ℝ) (y : Y) : ℝ :=
  ∑ x ∈ fiber c y, p x / push c p y *
    Real.log ((p x / push c p y) / (r x / push c r y))

omit [Fintype Y] in
private theorem atom_le_push {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (x : X) :
    p x ≤ push c p (c x) := single_le_sum (fun z _ => hp z) (mem_fiber.mpr rfl)

omit [Fintype Y] in
theorem push_referenceLift {r : X → ℝ} {q : Y → ℝ}
    (compatible : ∀ y, push c r y = 0 → q y = 0) :
    push c (referenceLift c r q) = q := by
  funext y
  unfold push
  calc
    _ = ∑ x ∈ fiber c y, (q y / push c r y) * r x := by
      apply sum_congr rfl
      intro x hx
      rw [referenceLift,mem_fiber.mp hx]
      ring
    _ = q y := by
      rw [← mul_sum]
      change q y / push c r y * push c r y = q y
      by_cases h : push c r y = 0
      · simp [h, compatible y h]
      · exact div_mul_cancel₀ _ h

omit [Fintype Y] in
private theorem support_lift {p r : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hs : SupportIncluded univ p r) : SupportIncluded univ p (referenceLift c r (push c p)) := by
  intro x hx h
  have pr := hs x hx h
  exact mul_pos (h.trans_le (atom_le_push c hp x))
    (div_pos pr (pr.trans_le (atom_le_push c hr x)))

/-- The excess over macro KL is precisely the cost of changing the
conditional reference distribution while keeping the pushforward fixed. -/
theorem reference_gap (p r : Law X) (hs : SupportIncluded univ p.mass r.mass) :
    klNats p.mass r.mass = klNats (push c p.mass) (push c r.mass) +
      klNats p.mass (referenceLift c r.mass (push c p.mass)) := by
  let lp := referenceLift c r.mass (push c p.mass)
  have supp := support_lift c p.nonneg r.nonneg hs
  unfold klNats
  rw [← sum_push c (fun x => p.mass x * Real.log (p.mass x / r.mass x)),
    ← sum_push c (fun x => p.mass x * Real.log (p.mass x / referenceLift c r.mass (push c p.mass) x)),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change (∑ x ∈ fiber c y, _) = (∑ x ∈ fiber c y, p.mass x) * _ + ∑ x ∈ fiber c y, _
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have e := mem_fiber.mp hx
  by_cases z : p.mass x = 0
  · simp [z]
  have a := lt_of_le_of_ne (p.nonneg x) (Ne.symm z)
  have b := hs x (mem_univ _) a
  have u := e ▸ a.trans_le (atom_le_push c p.nonneg x)
  have v := e ▸ b.trans_le (atom_le_push c r.nonneg x)
  rw [← mul_add, ← Real.log_mul (div_pos u v).ne' (div_pos a (supp x (mem_univ _) a)).ne']
  congr 2
  rw [referenceLift,e]
  field_simp

theorem reference_disintegration (p r : Law X) (hs : SupportIncluded univ p.mass r.mass) :
    klNats p.mass r.mass = klNats (push c p.mass) (push c r.mass) +
      ∑ y, push c p.mass y * conditionalKL c p.mass r.mass y := by
  rw [reference_gap c p r hs]
  congr 1
  unfold klNats
  rw [← sum_push c]
  apply sum_congr rfl
  intro y _
  change (∑ x ∈ fiber c y, p.mass x * Real.log (p.mass x / referenceLift c r.mass (push c p.mass) x)) = _
  unfold conditionalKL
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  have e := mem_fiber.mp hx
  rw [referenceLift,e]
  by_cases z : p.mass x = 0
  · simp [z]
  have a := lt_of_le_of_ne (p.nonneg x) (Ne.symm z)
  have u := e ▸ a.trans_le (atom_le_push c p.nonneg x)
  rw [← mul_assoc,show push c p.mass y * (p.mass x / push c p.mass y) = p.mass x by field_simp,div_div]

/-- Directed entropy in nats, with infinite cost for a support violation. -/
def extendedKL {I : Type} [Fintype I] (p r : I → ℝ) : ENNReal := by
  classical
  exact if SupportIncluded univ p r then ENNReal.ofReal (klNats p r) else ⊤

def conditional (p : X → ℝ) (y : Y) (x : X) :=
  if c x = y then p x / push c p y else 0

omit [Fintype Y] in
private theorem conditional_law (p : Law X) {y : Y} (h : 0 < push c p.mass y) :
    IsProbabilityOn univ (conditional c p.mass y) := by
  refine ⟨fun x _ => ?_,?_⟩
  · unfold conditional
    split <;> first | exact div_nonneg (p.nonneg x) h.le | rfl
  · simp only [conditional,← sum_filter,← sum_div]
    exact div_self h.ne'

omit [Fintype Y] in
private theorem conditional_cost (p r : X → ℝ) (y : Y) :
    klNats (conditional c p y) (conditional c r y) = conditionalKL c p r y := by
  unfold klNats conditionalKL conditional fiber
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : c x = y <;> simp [h]

private theorem push_support (p r : Law X) (hs : SupportIncluded univ p.mass r.mass) :
    SupportIncluded univ (push c p.mass) (push c r.mass) := by
  intro y _ hy
  obtain ⟨x,hx,hp⟩ := (sum_pos_iff_of_nonneg (fun x (_ : x ∈ fiber c y) => p.nonneg x)).mp hy
  exact mem_fiber.mp hx ▸ (hs x (mem_univ _) hp).trans_le (atom_le_push c r.nonneg x)

private theorem conditional_support (p r : Law X) (hs : SupportIncluded univ p.mass r.mass)
    (y : Y) : SupportIncluded univ (conditional c p.mass y) (conditional c r.mass y) := by
  intro x _ hx
  unfold conditional at hx ⊢
  split at hx
  · rename_i h
    rw [ite_eq_left h]
    have pr := hs x (mem_univ _) (pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hx)
      (inv_nonneg.mpr ((push_law c p.prob).1 y (mem_univ _))))
    exact div_pos pr (h ▸ pr.trans_le (atom_le_push c r.nonneg x))
  · exact hx.false.elim

/-- The chain rule also holds for singular priors. On a null conditioning
fiber the kernel is set to zero, and zero macro mass annihilates its cost. -/
theorem extended_disintegration (p r : Law X) :
    extendedKL p.mass r.mass = extendedKL (push c p.mass) (push c r.mass) +
      ∑ y, ENNReal.ofReal (push c p.mass y) *
        extendedKL (conditional c p.mass y) (conditional c r.mass y) := by
  classical
  by_cases hs : SupportIncluded univ p.mass r.mass
  · have hm := push_support c p r hs
    have hcond := conditional_support c p r hs
    have positive (y) : 0 ≤ conditionalKL c p.mass r.mass y := by
      by_cases z : push c p.mass y = 0
      · simp [conditionalKL,z]
      have a := lt_of_le_of_ne ((push_law c p.prob).1 y (mem_univ _)) (Ne.symm z)
      rw [← conditional_cost]
      exact klNats_nonneg (conditional_law c p a) (conditional_law c r (hm y (mem_univ _) a)) (hcond y)
    simp only [extendedKL,ite_eq_left hs,ite_eq_left hm,ite_eq_left (hcond _),conditional_cost]
    rw [reference_disintegration c p r hs,ENNReal.ofReal_add
      (klNats_nonneg (push_law c p.prob) (push_law c r.prob) hm)
      (sum_nonneg fun y _ => mul_nonneg ((push_law c p.prob).1 _ (mem_univ _)) (positive y)),
      ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg ((push_law c p.prob).1 _ (mem_univ _)) (positive y))]
    simp_rw [ENNReal.ofReal_mul ((push_law c p.prob).1 _ (mem_univ _))]
  · obtain ⟨x,px,rx⟩ : ∃ x, 0 < p.mass x ∧ r.mass x = 0 := by
      by_contra! no
      exact hs (fun x _ hp => lt_of_le_of_ne (r.nonneg x) (Ne.symm (no x hp)))
    have a := px.trans_le (atom_le_push c p.nonneg x)
    have bad : ¬ SupportIncluded univ (conditional c p.mass (c x)) (conditional c r.mass (c x)) := by
      intro h
      have hp : 0 < conditional c p.mass (c x) x := by simpa [conditional] using div_pos px a
      simpa [conditional,rx] using h x (mem_univ _) hp
    have infinite : (∑ y, ENNReal.ofReal (push c p.mass y) *
        extendedKL (conditional c p.mass y) (conditional c r.mass y)) = ⊤ := by
      apply ENNReal.sum_eq_top.mpr
      exact ⟨c x,mem_univ _,by simp [extendedKL,bad,ENNReal.ofReal_pos.mpr a |>.ne']⟩
    rw [infinite,add_top]
    simp [extendedKL,hs]

private theorem lift_law_of_push (p r : Law X) (hs : SupportIncluded univ p.mass r.mass) :
    IsProbabilityOn univ (referenceLift c r.mass (push c p.mass)) := by
  have nz (y) (h : push c r.mass y = 0) : push c p.mass y = 0 := by
    apply sum_eq_zero
    intro x hx
    by_contra ne
    have pr := hs x (mem_univ _) (lt_of_le_of_ne (p.nonneg x) (Ne.symm ne))
    have g := pr.trans_le (atom_le_push c r.nonneg x)
    rw [mem_fiber.mp hx,h] at g
    exact g.false
  refine ⟨fun x _ => mul_nonneg ((push_law c p.prob).1 _ (mem_univ _))
    (div_nonneg (r.nonneg x) ((push_law c r.prob).1 _ (mem_univ _))),?_⟩
  rw [← sum_push c,push_referenceLift c nz,sum_push,p.total]

theorem unique_reference_minimum (p r : Law X) (hs : SupportIncluded univ p.mass r.mass) :
    klNats (push c p.mass) (push c r.mass) ≤ klNats p.mass r.mass ∧
    (klNats p.mass r.mass = klNats (push c p.mass) (push c r.mass) ↔
      p.mass = referenceLift c r.mass (push c p.mass)) := by
  rw [reference_gap c p r hs]
  have law := lift_law_of_push c p r hs
  have supp := support_lift c p.nonneg r.nonneg hs
  simpa [klNats_eq_zero_iff p.prob law supp] using
    And.intro (klNats_nonneg p.prob law supp) (klNats_eq_zero_iff p.prob law supp)

/-- For any compatible prescribed macro law, including one with zero
mass on entire fibers, the optimal microscopic law exists. -/
theorem reference_optimal_lift (r : Law X) (q : Law Y)
    (compatible : ∀ y, push c r.mass y = 0 → q.mass y = 0) :
    ∃ opt : Law X, opt.mass = referenceLift c r.mass q.mass ∧ opt.project c = q ∧
      klNats opt.mass r.mass = klNats q.mass (push c r.mass) ∧
      ∀ p : Law X, p.project c = q → SupportIncluded univ p.mass r.mass →
        klNats opt.mass r.mass ≤ klNats p.mass r.mass ∧
        (klNats p.mass r.mass = klNats opt.mass r.mass ↔ p = opt) := by
  have proj := push_referenceLift c compatible
  let opt : Law X := ⟨referenceLift c r.mass q.mass,
    fun x _ => mul_nonneg (q.nonneg _) (div_nonneg (r.nonneg _) ((push_law c r.prob).1 _ (mem_univ _))),
    by rw [← sum_push c,proj,q.total]⟩
  have hs : SupportIncluded univ opt.mass r.mass := by
    intro x _ hx
    apply lt_of_le_of_ne (r.nonneg x)
    intro h
    change 0 < q.mass (c x) * (r.mass x / _) at hx
    simp [← h] at hx
  have val := (unique_reference_minimum c opt r hs).2
  have optProj : push c opt.mass = q.mass := proj
  rw [optProj] at val
  have eqval := val.mpr (show opt.mass = _ from rfl)
  refine ⟨opt,rfl,Law.ext optProj,eqval,fun p hproj hsupp => ?_⟩
  have hm : push c p.mass = q.mass := congrArg Law.mass hproj
  have h := unique_reference_minimum c p r hsupp
  rw [hm,← eqval] at h
  exact ⟨h.1,h.2.trans ⟨fun he => Law.ext he,fun he => congrArg Law.mass he⟩⟩

theorem uniform_strictly_costlier (r : Law X) (hr : ∀ x, 0 < r.mass x) (q : Law Y)
    (hc : Function.Surjective c) {x z : X} (same : c x = c z)
    (active : 0 < q.mass (c x)) (unequal : r.mass x ≠ r.mass z) :
    klNats (referenceLift c r.mass q.mass) r.mass < klNats (lift c q.mass) r.mass := by
  let uniform : Law X := ⟨lift c q.mass,lift_law c hc q.prob⟩
  have hu : push c uniform.mass = q.mass := push_lift c hc _
  have ref := lift_law_of_push c uniform r (fun x _ _ => hr x)
  rw [hu] at ref
  let opt : Law X := ⟨_,ref⟩
  have hm (y) : 0 < push c r.mass y := by
    obtain ⟨w,rfl⟩ := hc y
    exact (hr w).trans_le (atom_le_push c r.nonneg w)
  have ho : push c opt.mass = q.mass :=
    push_referenceLift c (fun y h => ((hm y).ne' h).elim)
  have cost := unique_reference_minimum c uniform r (fun w _ _ => hr w)
  have optimal := (unique_reference_minimum c opt r (fun w _ _ => hr w)).2
  rw [hu] at cost
  rw [ho] at optimal
  rw [show klNats (referenceLift c r.mass q.mass) r.mass =
    klNats q.mass (push c r.mass) from optimal.mpr rfl]
  refine lt_of_le_of_ne cost.1 (fun eq => ?_)
  have eqmass := cost.2.mp eq.symm
  have a := congrFun eqmass x
  have b := congrFun eqmass z
  change lift c q.mass x = referenceLift c r.mass q.mass x at a
  change lift c q.mass z = referenceLift c r.mass q.mass z at b
  simp only [lift, referenceLift, ← same] at a b
  exact unequal ((div_left_inj₀ (hm (c x)).ne').mp
    (mul_left_cancel₀ active.ne' (a.symm.trans b)))

/-- A positive target fiber with unequal reference weights makes uniform
lifting strictly suboptimal, even if uniform lifting has infinite cost. -/
theorem uniform_strict_extended (r : Law X) (q : Law Y) (hc : Function.Surjective c)
    (compatible : ∀ y, push c r.mass y = 0 → q.mass y = 0)
    {x z : X} (same : c x = c z) (active : 0 < q.mass (c x)) (unequal : r.mass x ≠ r.mass z) :
    extendedKL (referenceLift c r.mass q.mass) r.mass < extendedKL (lift c q.mass) r.mass := by
  classical
  obtain ⟨opt,he,_,_,best⟩ := reference_optimal_lift c r q compatible
  have optSupport : SupportIncluded univ opt.mass r.mass := by
    intro w _ hw
    apply lt_of_le_of_ne (r.nonneg w)
    intro zero
    simp [he,referenceLift,← zero] at hw
  let flat : Law X := ⟨lift c q.mass,lift_law c hc q.prob⟩
  have flatProj : flat.project c = q := Law.ext (push_lift c hc _)
  have diff : flat ≠ opt := by
    intro eq
    have a := congrFun (congrArg Law.mass eq) x
    have b := congrFun (congrArg Law.mass eq) z
    simp only [flat,lift,he,referenceLift,← same] at a b
    have nz : push c r.mass (c x) ≠ 0 := fun h => active.ne' (compatible _ h)
    exact unequal ((div_left_inj₀ nz).mp (mul_left_cancel₀ active.ne' (a.symm.trans b)))
  rw [← he]
  change extendedKL opt.mass r.mass < extendedKL flat.mass r.mass
  by_cases hs : SupportIncluded univ flat.mass r.mass
  · have finite := best flat flatProj hs
    have lt := lt_of_le_of_ne finite.1 (fun e => diff (finite.2.mp e.symm))
    simp only [extendedKL,ite_eq_left optSupport,ite_eq_left hs]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (klNats_nonneg opt.prob r.prob optSupport)).mpr lt
  · simp [extendedKL,optSupport,hs]

theorem projected_kl_trace {U : Type} [Fintype U] (K : U → X → Law X)
    (L : U → Y → Law Y) (π : Policy Y U) (p : Law X) {κ : ℝ}
    (bound : κ ≤ 2) (hs : ∀ u x, SupportIncluded univ ((K u x).project c).mass (L u (c x)).mass)
    (step : ∀ u x, klNats ((K u x).project c).mass (L u (c x)).mass ≤ κ) (t : ℕ) :
    tv (traceLaw c K π p t) (traceLaw id L π (p.project c) t) ≤
      1 - (1 - Real.sqrt (κ/2))^t := by
  apply adaptive_macro_trace_tv_le _ _ _ _ _ _ rfl
  · exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  · intro u x
    have h := DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery.finite_pinsker
      ((K u x).project c).prob (L u (c x)).prob (hs u x)
    change 2 * (tv ((K u x).project c) (L u (c x)))^2 ≤ klNats _ _ at h
    exact Real.le_sqrt_of_sq_le (by linarith [step u x])

/-- A microscopic KL budget pays for trace error only after subtracting
the within-fiber change. The reference kernel may depend on the hidden
state as long as its projected law is the stated macro transition. -/
theorem fiber_adjusted_trace {U : Type} [Fintype U] (K R : U → X → Law X)
    (L : U → Y → Law Y) (π : Policy Y U) (p : Law X) {κ : ℝ} (bound : κ ≤ 2)
    (consistent : ∀ u x, (R u x).project c = L u (c x))
    (support : ∀ u x, SupportIncluded univ (K u x).mass (R u x).mass)
    (budget : ∀ u x, klNats (K u x).mass (R u x).mass -
      (∑ y, push c (K u x).mass y * conditionalKL c (K u x).mass (R u x).mass y) ≤ κ)
    (t : ℕ) :
    tv (traceLaw c K π p t) (traceLaw id L π (p.project c) t) ≤
      1 - (1 - Real.sqrt (κ/2))^t := by
  apply projected_kl_trace c K L π p bound
  · intro u x
    rw [← consistent u x]
    exact push_support c _ _ (support u x)
  · intro u x
    rw [← consistent u x]
    have b := budget u x
    rw [reference_disintegration c _ _ (support u x),add_sub_cancel_right] at b
    exact b

end ReferenceBridge


open DDF.Reality.TypedBridgeConstitution

def wave7FarkasConleyPeierlsTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W7FCP.SEPARATE"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``FarkasSilhouetteEngine.room_height_certificate).toString
      targetConsequenceName := (``FarkasSilhouetteEngine.room_engine_branches).toString
      kind := .shapes
      eliminates := ["An unclassified finite rational observation table"]
      pricesOrShapes := "Affine scores identify the height cut in the six-row room."
      leavesOpen := "Other probe families can expose other attributes."
      regime := "Finite rational tables." }
  , { bridgeId := "XFER.W7FCP.TWINS"
      sourceNode := .r2_causalRole
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``FarkasSilhouetteEngine.twins_exclude_separator).toString
      targetConsequenceName := (``FarkasSilhouetteEngine.room_residual_unseparable).toString
      kind := .leavesOpen
      eliminates := ["Separating the residual coordinate by any affine threshold on these two readings"]
      pricesOrShapes := "Equal positive mass and equal moments obstruct every threshold."
      leavesOpen := "Either residual value is consistent with the same readings."
      regime := "Integer multisets in the rational room." }
  , { bridgeId := "XFER.W7FCP.TRAP"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``Conley.conley_jump_floor).toString
      targetConsequenceName := (``Conley.conjugate_trapping_jump_floor).toString
      kind := .forbids
      eliminates := ["Escape by arbitrarily small pressure errors"]
      pricesOrShapes := "Compact separation persists under conjugacy."
      leavesOpen := "An external intervention can leave the trap."
      regime := "Continuous dynamics on the trapping closure under compact metric conjugacy." }
  , { bridgeId := "XFER.W7FCP.HEAT"
      sourceNode := .r1_disposition
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``PhaseHeat.phase_volume_heat).toString
      targetConsequenceName := (``PhaseHeat.peierls_exact_reset_price).toString
      kind := .prices
      eliminates := ["A sublinear heat budget for ideal local resets at fixed fidelity"]
      pricesOrShapes := "Each reliable site contributes a marginal entropy cost."
      leavesOpen := "Collective erasure requires a different protocol."
      regime := "Fair source and separate local Gibbs baths." }
  , { bridgeId := "XFER.W7FCP.FIBER"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``ReferenceBridge.unique_reference_minimum).toString
      targetConsequenceName := (``ReferenceBridge.uniform_strict_extended).toString
      kind := .forbids
      eliminates := ["Optimal uniform lifting on an active fiber with unequal reference weights"]
      pricesOrShapes := "Reference conditionals uniquely minimize the microscopic entropy cost."
      leavesOpen := "Macro targets can redistribute mass between fibers."
      regime := "Finite laws with compatible supports and a surjective coarse-graining map c." }
  , { bridgeId := "XFER.W7FCP.TRACE"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``ReferenceBridge.reference_disintegration).toString
      targetConsequenceName := (``ReferenceBridge.fiber_adjusted_trace).toString
      kind := .shapes
      eliminates := ["A non-vanishing finite-horizon trace TV discrepancy as projected KL vanishes"]
      pricesOrShapes := "Pinsker bounds one-step mismatch under adaptive feedback."
      leavesOpen := "Within-fiber discrepancies may persist."
      regime := "Matched initial laws and a uniform one-step KL bound." } ]

theorem wave7FarkasConleyPeierlsTransfers_verified :
    (wave7FarkasConleyPeierlsTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave7FarkasConleyPeierlsTransfers.length = 6 ∧
    wave7FarkasConleyPeierlsTransfers.map ConstraintTransfer.bridgeId =
      ["SEPARATE", "TWINS", "TRAP", "HEAT", "FIBER", "TRACE"].map ("XFER.W7FCP." ++ ·) ∧
    ∀ k : TransferKind, (wave7FarkasConleyPeierlsTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide

structure FrontierResults : Prop where
  retraining_strict_region : type_of% (@Conley.retraining_strict_region)
  attractor_repeller_floor : type_of% (@Conley.attractor_repeller_floor)
  conley_distance_radius : type_of% (@Conley.conley_distance_radius)
  peierls_contour_sum : type_of% (@PhaseHeat.peierls_contour_sum)
  peierls_box_reset_heat : type_of% (@PhaseHeat.peierls_box_reset_heat)
  peierls_positive_tolerance : type_of% (@PhaseHeat.peierls_positive_tolerance)
  attainable_peierls_price : type_of% (@PhaseHeat.attainable_peierls_price)
  swapBath_error : type_of% (@PhaseHeat.swapBath_error)
  peierls_exact_reset_price : type_of% (@PhaseHeat.peierls_exact_reset_price)
  tree_loses_peierls_fidelity : type_of% (@PhaseHeat.tree_loses_peierls_fidelity)
  reference_optimal_lift : type_of% (@ReferenceBridge.reference_optimal_lift)
  silhouette_dichotomy : type_of% (@FarkasSilhouetteEngine.silhouette_dichotomy)
  twins_exclude_separator : type_of% (@FarkasSilhouetteEngine.twins_exclude_separator)
  room_height_certificate : type_of% (@FarkasSilhouetteEngine.room_height_certificate)
  room_residual_twins : type_of% (@FarkasSilhouetteEngine.room_residual_twins)
  room_engine_branches : type_of% (@FarkasSilhouetteEngine.room_engine_branches)
  conley_jump_floor : type_of% (@Conley.conley_jump_floor)
  conjugate_jump_floor : type_of% (@Conley.conjugate_jump_floor)
  retraining_chain_barrier : type_of% (@Conley.retraining_chain_barrier)
  peierls_capacity : type_of% (@PhaseHeat.peierls_capacity)
  phase_volume_heat : type_of% (@PhaseHeat.phase_volume_heat)
  peierls_zero_error_heat : type_of% (@PhaseHeat.peierls_zero_error_heat)
  finite_tree_ising_distance : type_of% (@PhaseHeat.finite_tree_ising_distance)
  tree_path_decay : type_of% (@PhaseHeat.tree_path_decay)
  push_referenceLift : type_of% (@ReferenceBridge.push_referenceLift)
  reference_gap : type_of% (@ReferenceBridge.reference_gap)
  extended_disintegration : type_of% (@ReferenceBridge.extended_disintegration)
  reference_disintegration : type_of% (@ReferenceBridge.reference_disintegration)
  unique_reference_minimum : type_of% (@ReferenceBridge.unique_reference_minimum)
  uniform_strict_extended : type_of% (@ReferenceBridge.uniform_strict_extended)
  uniform_strictly_costlier : type_of% (@ReferenceBridge.uniform_strictly_costlier)
  fiber_adjusted_trace : type_of% (@ReferenceBridge.fiber_adjusted_trace)
  projected_kl_trace : type_of% (@ReferenceBridge.projected_kl_trace)
  wave7FarkasConleyPeierlsTransfers_verified : type_of% (@wave7FarkasConleyPeierlsTransfers_verified)

theorem wave7_farkas_silhouette_conley_peierls_master : FrontierResults where
  retraining_strict_region := @Conley.retraining_strict_region
  attractor_repeller_floor := @Conley.attractor_repeller_floor
  conley_distance_radius := @Conley.conley_distance_radius
  peierls_contour_sum := @PhaseHeat.peierls_contour_sum
  peierls_box_reset_heat := @PhaseHeat.peierls_box_reset_heat
  peierls_positive_tolerance := @PhaseHeat.peierls_positive_tolerance
  attainable_peierls_price := @PhaseHeat.attainable_peierls_price
  swapBath_error := @PhaseHeat.swapBath_error
  peierls_exact_reset_price := @PhaseHeat.peierls_exact_reset_price
  tree_loses_peierls_fidelity := @PhaseHeat.tree_loses_peierls_fidelity
  reference_optimal_lift := @ReferenceBridge.reference_optimal_lift
  silhouette_dichotomy := @FarkasSilhouetteEngine.silhouette_dichotomy
  twins_exclude_separator := @FarkasSilhouetteEngine.twins_exclude_separator
  room_height_certificate := @FarkasSilhouetteEngine.room_height_certificate
  room_residual_twins := @FarkasSilhouetteEngine.room_residual_twins
  room_engine_branches := @FarkasSilhouetteEngine.room_engine_branches
  conley_jump_floor := @Conley.conley_jump_floor
  conjugate_jump_floor := @Conley.conjugate_jump_floor
  retraining_chain_barrier := @Conley.retraining_chain_barrier
  peierls_capacity := @PhaseHeat.peierls_capacity
  phase_volume_heat := @PhaseHeat.phase_volume_heat
  peierls_zero_error_heat := @PhaseHeat.peierls_zero_error_heat
  finite_tree_ising_distance := @PhaseHeat.finite_tree_ising_distance
  tree_path_decay := @PhaseHeat.tree_path_decay
  push_referenceLift := @ReferenceBridge.push_referenceLift
  reference_gap := @ReferenceBridge.reference_gap
  extended_disintegration := @ReferenceBridge.extended_disintegration
  reference_disintegration := @ReferenceBridge.reference_disintegration
  unique_reference_minimum := @ReferenceBridge.unique_reference_minimum
  uniform_strict_extended := @ReferenceBridge.uniform_strict_extended
  uniform_strictly_costlier := @ReferenceBridge.uniform_strictly_costlier
  fiber_adjusted_trace := @ReferenceBridge.fiber_adjusted_trace
  projected_kl_trace := @ReferenceBridge.projected_kl_trace
  wave7FarkasConleyPeierlsTransfers_verified := @wave7FarkasConleyPeierlsTransfers_verified

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Farkas Silhouette Engine, Conley Index, and Peierls Contour"
  master := some ``wave7_farkas_silhouette_conley_peierls_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave7FarkasConleyPeierlsTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W7FCP."
  -- Standalone pure-math targets (`room_engine_branches`, `room_residual_unseparable`, `conjugate_trapping_jump_floor`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end
end DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls

