import DeckLocal.HeightBudget

/-! Two unwanted degree points can be removed by a single affine factor
whenever the distinguished degree point is off the line they determine. -/

namespace DeckLocal.Height

open Finset

structure DegreeLine where
  offset : ℤ
  a : ℤ
  b : ℤ

def DegreeLine.atPoint (l : DegreeLine) (p : Degree) : ℤ := l.offset+l.a*p.1+l.b*p.2

def joiningLine (p q : Degree) : DegreeLine :=
  ⟨(p.1:ℤ)*q.2-(q.1:ℤ)*p.2,(p.2:ℤ)-q.2,(q.1:ℤ)-p.1⟩

def NoThreeCollinear (S : Finset Degree) : Prop :=
  ∀ p∈S,∀ a∈S,∀ b∈S,p≠a → p≠b → a≠b → (joiningLine a b).atPoint p≠0

private theorem one_line {p a : Degree} (ne : p≠a) :
    ∃ f : DegreeLine,f.atPoint p≠0 ∧ f.atPoint a=0 := by
  by_cases x : p.1=a.1
  · have y : p.2≠a.2 := fun h => ne (Prod.ext x h)
    exact ⟨⟨-(a.2:ℤ),0,1⟩,by simp [DegreeLine.atPoint]; omega,by simp [DegreeLine.atPoint]⟩
  · exact ⟨⟨-(a.1:ℤ),1,0⟩,by simp [DegreeLine.atPoint]; omega,by simp [DegreeLine.atPoint]⟩

private theorem line_cover_aux {p : Degree} {S : Finset Degree} (hp : p∈S) (gp : NoThreeCollinear S) :
    ∀ L : List Degree,L.Nodup → (∀ z∈L,z∈S ∧ p≠z) →
    ∃ F : List DegreeLine,F.length≤(L.length+1)/2 ∧
      (∀ f∈F,f.atPoint p≠0) ∧ ∀ z∈L,∃ f∈F,f.atPoint z=0
  | [],_,_ => ⟨[],by decide,by simp,by simp⟩
  | [a],_,hs => by
    obtain ⟨f,nz,cz⟩ := one_line (hs a (by simp)).2
    exact ⟨[f],by simp,by simpa using nz,by simpa using cz⟩
  | a::b::tail,nd,hs => by
    have sub : ∀ z∈tail,z∈S ∧ p≠z := fun z hz => hs z (by simp [hz])
    obtain ⟨F,size,last,kill⟩ := line_cover_aux hp gp tail nd.of_cons.of_cons sub
    have ab : a≠b := fun eq => nd.notMem (eq ▸ List.mem_cons_self)
    let l := joiningLine a b
    have good : l.atPoint p≠0 := gp p hp a (hs _ (by simp)).1 b (hs _ (by simp)).1
      (hs _ (by simp)).2 (hs _ (by simp)).2 ab
    have first : l.atPoint a=0 := by dsimp [l,joiningLine,DegreeLine.atPoint]; ring
    have second : l.atPoint b=0 := by dsimp [l,joiningLine,DegreeLine.atPoint]; ring
    refine ⟨l::F,by simp only [List.length_cons]; omega,?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|ht
      · exact good
      · exact last _ ht
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|ht
      · exact ⟨l,List.mem_cons_self,first⟩
      rcases List.mem_cons.mp ht with rfl|htt
      · exact ⟨l,List.mem_cons_self,second⟩
      obtain ⟨f,hf,zero⟩ := kill z htt
      exact ⟨f,List.mem_cons_of_mem _ hf,zero⟩

theorem line_cover (S T : Finset Degree) (p : Degree) (hp : p∈S) (hT : T⊆S) (out : p∉T)
    (gp : NoThreeCollinear S) :
    ∃ F : List DegreeLine,F.length≤(T.card+1)/2 ∧ (∀ f∈F,f.atPoint p≠0) ∧
      ∀ z∈T,∃ f∈F,f.atPoint z=0 := by
  classical
  simpa using line_cover_aux hp gp T.toList T.nodup_toList
    (fun z hz => ⟨hT (mem_toList.mp hz),fun e => out (e ▸ mem_toList.mp hz)⟩)

def DegreeLine.onSource (l : DegreeLine) : Cut := ⟨l.offset,l.a,l.b,0,0⟩
def DegreeLine.onTarget (l : DegreeLine) : Cut := ⟨l.offset,0,0,l.a,l.b⟩

@[simp] theorem DegreeLine.eval_source (l : DegreeLine) (p q : Degree) : l.onSource.eval p q=l.atPoint p := by
  simp [DegreeLine.onSource,Cut.eval,DegreeLine.atPoint]
@[simp] theorem DegreeLine.eval_target (l : DegreeLine) (p q : Degree) : l.onTarget.eval p q=l.atPoint q := by
  simp [DegreeLine.onTarget,Cut.eval,DegreeLine.atPoint]

theorem cut_cover (S A B : Finset Degree) (p q : Degree) (hp : p∈S) (hq : q∈S)
    (left : A⊆S) (right : B⊆S) (np : p∉A) (nq : q∉B) (gp : NoThreeCollinear S) :
    ∃ d,d≤(A.card+1)/2+(B.card+1)/2 ∧ ∃ F : Fin d → Cut,weight F p q≠0 ∧
      ∀ u v,u∈A ∨ v∈B → weight F u v=0 := by
  classical
  obtain ⟨X,sx,pos,zeroX⟩ := line_cover S A p hp left np gp
  obtain ⟨Y,sy,neg,zeroY⟩ := line_cover S B q hq right nq gp
  let L := X.map DegreeLine.onSource ++ Y.map DegreeLine.onTarget
  refine ⟨L.length,by simpa [L] using Nat.add_le_add sx sy,L.get,?_,?_⟩
  · apply prod_ne_zero_iff.mpr
    intro i _
    have mem : L.get i∈L := List.get_mem L i
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨f,hf,eqn⟩ := List.mem_map.mp h
      change (L.get i).eval p q≠0
      rw [← eqn, DegreeLine.eval_source]
      exact pos f hf
    · obtain ⟨f,hf,eqn⟩ := List.mem_map.mp h
      change (L.get i).eval p q≠0
      rw [← eqn, DegreeLine.eval_target]
      exact neg f hf
  · intro u v either
    have kill : ∃ f∈L,f.eval u v=0 := by
      rcases either with hu|hv
      · obtain ⟨f,mem,zero⟩ := zeroX u hu
        exact ⟨f.onSource,List.mem_append_left _ (List.mem_map.mpr ⟨f,mem,rfl⟩),by simpa using zero⟩
      · obtain ⟨f,mem,zero⟩ := zeroY v hv
        exact ⟨f.onTarget,List.mem_append_right _ (List.mem_map.mpr ⟨f,mem,rfl⟩),by simpa using zero⟩
    obtain ⟨f,mem,zero⟩ := kill
    obtain ⟨j,eqn⟩ := List.mem_iff_get.mp mem
    exact prod_eq_zero (mem_univ j) (by simpa only [eqn] using zero)

#print axioms cut_cover

end DeckLocal.Height

