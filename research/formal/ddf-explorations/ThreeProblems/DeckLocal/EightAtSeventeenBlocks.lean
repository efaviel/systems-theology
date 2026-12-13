import DeckLocal.EightAtSeventeenReconstruct

/-! Independent simultaneous permutations of several blocks of quotient
classes. Each block is aligned by its own marginal marked moments. -/

namespace DeckLocal.EightAtSeventeen

open Finset MvPolynomial DeckLocal.RigidCore

variable {I U D T J G : Type*} [Fintype I] [Fintype U] [Fintype D] [Fintype T] [Fintype J] [Fintype G]

theorem moments_pull {b : ℕ} (outer : G → I → I) (inner : G → U → U) (port : U → I)
    (law : ∀ g j, outer g (port j) = port (inner g j))
    (w v : I → ℕ) (mom : HasMoments outer w v b) : HasMoments inner (w ∘ port) (v ∘ port) b := by
  classical
  intro d hd
  let p := ∏ i : U, (X (port i) : MvPolynomial I ℤ)^d i
  have deg : p.totalDegree ≤ b := by
    apply (totalDegree_finsetProd _ _).trans
    apply le_trans _ hd
    exact sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by simp)
  have h := eval_moments outer w v b mom p deg
  simp only [p,map_prod,map_pow,eval_X,law] at h
  exact_mod_cast h

structure IndependentBlocks (H : I → I → Prop) (role : D → T → J → I) : Prop where
  covered : ∀ i, ∃ d t j, role d t j = i
  distinct : ∀ d j l, (∀ t, role d t j = role d t l) → j = l
  preserves : ∀ g : H ≃r H, ∃ e : D → J ≃ J, ∀ d t j, g (role d t j) = role d t (e d j)
  full : ∀ e : D → J ≃ J, ∃ g : H ≃r H, ∀ d t j, g (role d t j) = role d t (e d j)

noncomputable def IndependentBlocks.motion {H : I → I → Prop} {role : D → T → J → I}
    (blocks : IndependentBlocks H role) (g : H ≃r H) : D → J ≃ J := (blocks.preserves g).choose

omit [Fintype I] [Fintype D] [Fintype T] [Fintype J] in
theorem IndependentBlocks.law {H : I → I → Prop} {role : D → T → J → I}
    (blocks : IndependentBlocks H role) (g : H ≃r H) (d : D) (t : T) (j : J) :
    g (role d t j) = role d t (blocks.motion g d j) := (blocks.preserves g).choose_spec d t j

omit [Fintype I] [Fintype D] [Fintype T] [Fintype J] in
theorem IndependentBlocks.realizes {H : I → I → Prop} {role : D → T → J → I}
    (blocks : IndependentBlocks H role) (e : D → J ≃ J) :
    ∃ g : H ≃r H, ∀ d j, blocks.motion g d j = e d j := by
  obtain ⟨g,act⟩ := blocks.full e
  exact ⟨g,fun d j => blocks.distinct d _ _ fun t => (blocks.law g d t j).symm.trans (act d t j)⟩

def pairedPort (role : D → T → J → I) (d : D) (x : T × J) := role d x.1 x.2

noncomputable def blockMove {H : I → I → Prop} {role : D → T → J → I}
    (blocks : IndependentBlocks H role) (d : D) (g : H ≃r H) : T × J ≃ T × J :=
  Equiv.prodCongr (Equiv.refl T) (blocks.motion g d)

omit [Fintype D] in
theorem IndependentBlocks.align_local {H : I → I → Prop} {role : D → T → J → I}
    (blocks : IndependentBlocks H role) (w v : I → ℕ)
    (marginals : ∀ d, HasMoments (fun g x => blockMove blocks d g x)
      (w ∘ pairedPort role d) (v ∘ pairedPort role d) (Fintype.card J)) :
    ∃ g : H ≃r H, ∀ i, w i = v (g i) := by
  classical
  have atBlock (d : D) : ∃ f : H ≃r H, ∀ t j, w (role d t j) = v (role d t (blocks.motion f d j)) := by
    have whole (e : J ≃ J) : ∃ g : H ≃r H, ∀ t j, blockMove blocks d g (t,j) = (t,e j) := by
      obtain ⟨g,he⟩ := blocks.realizes (fun _ => e)
      exact ⟨g,fun t j => Prod.ext rfl (he d j)⟩
    obtain ⟨g,hg⟩ := block_action_alignment (blockMove blocks d) (RelIso.refl H) Prod.mk
      (fun x => ⟨x.1,x.2,rfl⟩) (fun g => ⟨blocks.motion g d,fun _ _ => rfl⟩) whole _ _ (marginals d)
    exact ⟨g,fun t j => hg (t,j)⟩
  choose f hf using atBlock
  obtain ⟨g,hg⟩ := blocks.realizes (fun d => blocks.motion (f d) d)
  refine ⟨g,fun i => ?_⟩
  obtain ⟨d,t,j,rfl⟩ := blocks.covered i
  rw [blocks.law,hg,hf d t j]

omit [Fintype D] in
theorem IndependentBlocks.separator {H : I → I → Prop} {role : D → T → J → I}
    (blocks : IndependentBlocks H role) (w v : I → ℕ)
    (mom : HasMoments (fun (g : H ≃r H) i => g i) w v (Fintype.card J)) :
    ∃ g : H ≃r H, ∀ i, w i = v (g i) :=
  blocks.align_local w v (fun d => moments_pull _ _ (pairedPort role d) (fun g z => blocks.law g d z.1 z.2) w v mom)

#print axioms IndependentBlocks.align_local
#print axioms IndependentBlocks.separator

end DeckLocal.EightAtSeventeen
