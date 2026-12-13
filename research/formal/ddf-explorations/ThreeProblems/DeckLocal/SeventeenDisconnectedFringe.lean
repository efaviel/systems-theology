import DeckLocal.SeventeenDisconnectedTwelve

/-! Three points outside the future of a large minimal event. Two remaining
minimal events with one successor each force a component of size two or three. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

def TripleMinProfile {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] := ∃ x u v,u≠v ∧
  color P.before x=(n-4,0) ∧ color P.before u=(1,0) ∧ color P.before v=(1,0) ∧
  ∀ z,inDeg P.before z=0 → z=x ∨ z=u ∨ z=v

theorem tripleMin_congr {n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (prof : degreeProfile P.before=degreeProfile Q.before) (h : TripleMinProfile P) : TripleMinProfile Q := by
  obtain ⟨x,u,v,uv,cx,cu,cv,all⟩ := h
  obtain ⟨e,m⟩ := Separation.degree_alignment P.before Q.before prof
  have c (z) : color Q.before (e z)=color P.before z := Prod.ext (m z).1 (m z).2
  refine ⟨e x,e u,e v,fun eq => uv (e.injective eq),(c _).trans cx,(c _).trans cu,(c _).trans cv,?_⟩
  intro y zero
  obtain ⟨z,rfl⟩ := e.surjective y
  rcases all z ((m z).2.symm.trans zero) with rfl|rfl|rfl <;> simp

theorem three_point_fringe {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] (room : 6≤n)
    (h : TripleMinProfile P) : LeafEdge P.before ∨ ∃ S,IsComponent P.before S ∧ S.ncard=3 := by
  classical
  obtain ⟨x,u,v,uv,cx,cu,cv,all⟩ := h
  let F := univ.filter (P.before x)
  let T := (insert x F)ᶜ
  have nx : x∉F := by simp [F,P.irrefl]
  have outX : F.card=n-4 := (filter_card_irrel ..).trans (show outDeg P.before x=n-4 from congrArg Prod.fst cx)
  have card : T.card=3 := by
    change (insert x F)ᶜ.card=3
    rw [card_compl,card_insert_of_notMem nx,Fintype.card_fin,outX]
    omega
  have tmem (z : Fin n) : z∈T ↔ z≠x ∧ ¬P.before x z := by simp [T,F]
  have uin {z : Fin n} (cl : color P.before z=(1,0)) : z∈T := by
    apply (tmem _).mpr
    refine ⟨fun eq => ?_,fun rel => ?_⟩
    · rw [eq,cx] at cl
      have eq' := congrArg Prod.fst cl
      change n-4=1 at eq'
      omega
    · have pos := degree_in_pos rel
      rw [cl] at pos
      exact Nat.lt_irrefl _ pos
  have us := uin cu
  have vs := uin cv
  have pair : ({u,v}:Finset _)⊆T := by
    intro z hz
    rcases (show z=u ∨ z=v by simpa using hz) with rfl|rfl
    · exact us
    · exact vs
  have rest := card_sdiff_add_card_eq_card pair
  rw [card_pair uv,card] at rest
  obtain ⟨y,sy⟩ := card_eq_one.mp (show (T\{u,v}).card=1 by omega)
  have ymem : y∈T\{u,v} := by rw [sy]; simp
  have ys := (mem_sdiff.mp ymem).1
  have yu : y≠u := fun eq => (mem_sdiff.mp ymem).2 (by simp [eq])
  have yv : y≠v := fun eq => (mem_sdiff.mp ymem).2 (by simp [eq])
  have parts (z : Fin n) (hz : z∈T) : z=u ∨ z=v ∨ z=y := by
    by_cases a : z=u
    · exact .inl a
    by_cases b : z=v
    · exact .inr (.inl b)
    have m : z∈T\{u,v} := mem_sdiff.mpr ⟨hz,by simp [a,b]⟩
    rw [sy,mem_singleton] at m
    exact .inr (.inr m)
  have lowers {w : Fin n} (rel : P.before w y) : w=u ∨ w=v := by
    have wT : w∈T := (tmem _).mpr ⟨fun eq => (tmem y).mp ys |>.2 (eq ▸ rel),
      fun xw => ((tmem y).mp ys).2 (P.trans xw rel)⟩
    rcases parts w wT with a|b|c
    · exact .inl a
    · exact .inr b
    · exact False.elim (P.irrefl y (c ▸ rel))
  have below : P.before u y ∨ P.before v y := by
    have pos : 0 < inDeg P.before y := by
      apply Nat.pos_of_ne_zero
      intro zero
      exact (all y zero).elim ((tmem y).mp ys).1 (fun p => p.elim yu yv)
    obtain ⟨w,hw⟩ := card_pos.mp pos
    have wy := (mem_filter.mp hw).2
    exact (lowers wy).elim (fun eq => .inl (eq ▸ wy)) (fun eq => .inr (eq ▸ wy))
  have leaf {p q : Fin n} (pairing : ∀ z,P.before z y → z=p ∨ z=q) (cl : color P.before p=(1,0))
      (py : P.before p y) (no : ¬P.before q y) : LeafEdge P.before := by
    have preds : (univ.filter (fun z => P.before z y))={p} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro zy
        exact (pairing z zy).resolve_right (fun eq => no (eq ▸ zy))
      · exact fun eq => eq ▸ py
    exact ⟨p,y,py,cl,Prod.ext (maximal_neighbor P py (congrArg Prod.fst cl))
      ((filter_card_irrel ..).trans ((congrArg Finset.card preds).trans (card_singleton _)))⟩
  by_cases uy : P.before u y
  · by_cases vy : P.before v y
    · refine .inr ⟨(T : Set (Fin n)),⟨?_,?_⟩,by simpa using card⟩
      · let root : (T : Set (Fin n)) := ⟨y,ys⟩
        have walks (z : (T : Set (Fin n))) : Relation.EqvGen (restrict P.before (T : Set (Fin n))) z root := by
          rcases parts z.val z.2 with eq|eq|eq
          · exact .rel _ _ (show P.before z.val y from eq.symm ▸ uy)
          · exact .rel _ _ (show P.before z.val y from eq.symm ▸ vy)
          · rw [show z=root from Subtype.ext eq]
            exact .refl _
        exact ⟨⟨root⟩,fun a b => .trans _ _ _ (walks a) (.symm _ _ (walks b))⟩
      · intro z hz w nw
        have lo {p : Fin n} (cl : color P.before p=(1,0)) (py : P.before p y) :
            (P.before p w ↔ False) ∧ (P.before w p ↔ False) := by
          refine ⟨iff_false_intro (fun h => nw (show w∈T from (unique_above h py (congrArg Prod.fst cl)).symm ▸ ys)),
            iff_false_intro fun h => ?_⟩
          have hpos := degree_in_pos h
          rw [cl] at hpos
          exact Nat.lt_irrefl _ hpos
        rcases parts z hz with rfl|rfl|rfl
        · exact lo cu uy
        · exact lo cv vy
        · refine ⟨iff_false_intro fun yw => P.irrefl _ ((unique_above uy (P.trans uy yw) (congrArg Prod.fst cu)) ▸ yw),
            iff_false_intro fun wy => ?_⟩
          exact (lowers wy).elim (fun e => nw (e.symm ▸ us)) (fun e => nw (e.symm ▸ vs))
    · exact .inl (leaf (fun _ h => lowers h) cu uy vy)
  · exact .inl (leaf (fun _ h => (lowers h).symm) cv (below.resolve_left uy) uy)

#print axioms three_point_fringe

end DeckLocal.Seventeen
