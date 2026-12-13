import Mathlib

namespace FourSets.Separation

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
end FarkasSilhouetteEngine
end FourSets.Separation
