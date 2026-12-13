import DeckSeparation.Graph

/-! Recovering the branch faces and their ordinary links in the unmarked graph. -/

namespace DeckSeparation

open DeckParity Finset

variable {t L : ℕ} {ε : Bit}

private def downEdge (x : V t ε) (i : Fin t) (hi : i ∈ x.val.1)
    (h : 2 ≤ x.val.1.card) : E t ε := by
  let y : V t ε := ⟨eraseAt x.val i, by
    refine ⟨card_pos.mp ?_,fun eq => ?_⟩
    · change 0 < (x.val.1.erase i).card
      rw [card_erase_of_mem hi]
      omega
    · have mem : i ∈ (eraseAt x.val i).1 := eq ▸ mem_univ _
      exact (notMem_erase _ _ mem).elim⟩
  exact ⟨(x,y),i,hi,rfl⟩

private def upEdge (x : V t ε) (i : Fin t) (hi : i ∉ x.val.1)
    (h : x.val.1.card+1 < t) : E t ε := by
  let y : V t ε := ⟨(insert i x.val.1,x.val.2 + rankBit (insert i x.val.1) i),
    insert_nonempty _ _,by
      intro eq
      have sz := congrArg Finset.card eq
      change (insert i x.val.1).card = univ.card at sz
      rw [card_insert_of_notMem hi,card_univ,Fintype.card_fin] at sz
      omega⟩
  refine ⟨(y,x),i,mem_insert_self _ _,?_⟩
  apply Prod.ext
  · exact (erase_insert hi).symm
  · change _ = (x.val.2 + _) + _
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

private theorem down_ne (x : V t ε) {i j} (hi : i ∈ x.val.1) (hj : j ∈ x.val.1)
    (ne : i ≠ j) (h : 2 ≤ x.val.1.card) :
    (inc (downEdge x i hi h) : I t L ε) ≠ inc (downEdge x j hj h) := by
  intro eq
  have e := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj eq))
  have same : x.val.1.erase i = x.val.1.erase j := congrArg (fun q : E t ε => q.val.2.val.1) e
  exact notMem_erase _ _ (same ▸ mem_erase.mpr ⟨ne,hi⟩)

private theorem up_ne (x : V t ε) {i j} (hi : i ∉ x.val.1) (hj : j ∉ x.val.1)
    (ne : i ≠ j) (h : x.val.1.card+1 < t) :
    (inc (upEdge x i hi h) : I t L ε) ≠ inc (upEdge x j hj h) := by
  intro eq
  have e := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj eq))
  have same : insert i x.val.1 = insert j x.val.1 := congrArg (fun q : E t ε => q.val.1.val.1) e
  exact (mem_insert.mp (same ▸ mem_insert_self i x.val.1)).elim ne hi

private theorem opposite_ne (x : V t ε) {i j} (hi : i ∈ x.val.1) (hj : j ∉ x.val.1)
    (hd : 2 ≤ x.val.1.card) (hu : x.val.1.card+1 < t) :
    (inc (downEdge x i hi hd) : I t L ε) ≠ inc (upEdge x j hj hu) := by
  intro eq
  have e := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj eq))
  have same : x.val.1 = insert j x.val.1 := congrArg (fun q : E t ε => q.val.1.val.1) e
  exact hj (same ▸ mem_insert_self j x.val.1)

theorem br_tri (ht : 4 ≤ t) (x : V t ε) : Tri (br x : I t L ε) := by
  have take_down i hi h : Adj (br x : I t L ε) (inc (downEdge x i hi h)) := .inl rfl
  have take_up i hi h : Adj (br x : I t L ε) (inc (upEdge x i hi h)) := .inr rfl
  by_cases big : 3 ≤ x.val.1.card
  · obtain ⟨S,sub,sz⟩ := exists_subset_card_eq big
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
    have ha := sub (show a ∈ ({a,b,c} : Finset (Fin t)) by simp)
    have hb := sub (show b ∈ ({a,b,c} : Finset (Fin t)) by simp)
    have hc := sub (show c ∈ ({a,b,c} : Finset (Fin t)) by simp)
    have h : 2 ≤ x.val.1.card := by omega
    exact ⟨_,_,_,take_down a ha h,take_down b hb h,take_down c hc h,
      down_ne x ha hb ab h,down_ne x ha hc ac h,down_ne x hb hc bc h⟩
  have outside : 2 ≤ x.val.1ᶜ.card := by
    have := Finset.card_add_card_compl x.val.1
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp outside
  have na := mem_compl.mp ha
  have nb := mem_compl.mp hb
  have hu : x.val.1.card+1 < t := by omega
  by_cases two : 2 ≤ x.val.1.card
  · obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp two
    exact ⟨_,_,_,take_down d hd two,take_down e he two,take_up a na hu,
      down_ne x hd he de two,opposite_ne x hd na two hu,opposite_ne x he na two hu⟩
  have pos := card_pos.mpr x.property.1
  obtain ⟨v,hv⟩ := card_eq_one.mp (show x.val.1.card = 1 by omega)
  have hs : Adj (br x : I t L ε) (side v x.val.2) := Prod.ext hv rfl
  exact ⟨_,_,_,take_up a na hu,take_up b nb hu,hs,up_ne x na nb ab hu,
    (by simp),(by simp)⟩

theorem common_link {x y : V t ε} (ne : x ≠ y) {q : I t L ε}
    (a : Adj (br x) q) (b : Adj (br y) q) : Link x.val y.val := by
  rcases q with ((z | i) | (e | ⟨i,c⟩)) | p
  · exact a.elim
  · exact a.elim
  · change x = e.val.1 ∨ x = e.val.2 at a
    change y = e.val.1 ∨ y = e.val.2 at b
    rcases a with rfl | rfl <;> rcases b with b | b
    · exact (ne b.symm).elim
    · exact b ▸ .inl e.property
    · exact b ▸ .inr e.property
    · exact (ne b.symm).elim
  · exact (ne (Subtype.ext (a.trans b.symm))).elim
  · exact (ne (Subtype.ext (a.2.trans b.2.symm))).elim

theorem link_common {x y : V t ε} (h : Link x.val y.val) :
    ∃ q : I t L ε, Adj (br x) q ∧ Adj (br y) q := by
  rcases h with h | h
  · exact ⟨inc ⟨(x,y),h⟩,.inl rfl,.inr rfl⟩
  · exact ⟨inc ⟨(y,x),h⟩,.inr rfl,.inl rfl⟩

#print axioms br_tri

end DeckSeparation

/-! The unique leaf paths recover the singleton labels from their lengths. -/

namespace DeckSeparation

open DeckParity

variable {t L : ℕ} {ε other : Bit}

private theorem not_tip_of_tri {x : I t L ε} (h : Tri x) : ¬Tip x := by
  obtain ⟨a,b,_,ha,hb,_,ne,_⟩ := h
  exact fun tip => ne (tip a b ha hb)

private theorem pred_ne_succ (ht : 2 ≤ t) (p q : Tail t L)
    (h : q.val.1 = p.val.1+1) : predNode (ε := ε) ht p ≠ arm q := by
  unfold predNode
  split
  · simp
  · intro eq
    have he := congrArg (fun r : Tail t L => r.val.1) (Sum.inr.inj eq)
    dsimp at he
    omega

theorem tip_arm (ht : 2 ≤ t) (p : Tail t L) :
    Tip (arm p : I t L ε) ↔ p.val.1+1 = L+p.val.2.val := by
  have pbound := p.property
  constructor
  · intro tip
    by_contra miss
    let q : Tail t L := ⟨(p.val.1+1,p.val.2),by dsimp; omega⟩
    have ha : Adj (arm p : I t L ε) (predNode ht p) := (arm_adj ht _ _).2 (.inl rfl)
    have hb : Adj (arm p : I t L ε) (arm q) := (arm_adj ht _ _).2 (.inr ⟨q,rfl,rfl,rfl⟩)
    exact pred_ne_succ ht p q rfl (tip _ _ ha hb)
  · intro endPos a b ha hb
    have pred (x : I t L ε) (hx : Adj (arm p) x) : x = predNode ht p := by
      rcases (arm_adj ht _ _).1 hx with h | ⟨q,rfl,ql,qp⟩
      · exact h
      · have bnd := q.property
        rw [ql,qp,endPos] at bnd
        exact (lt_irrefl _ bnd).elim
    exact (pred a ha).trans (pred b hb).symm

private theorem tip_is_arm (ht : 4 ≤ t) {x : I t L ε} (tip : Tip x) :
    ∃ p, x = arm p ∧ p.val.1+1 = L+p.val.2.val := by
  rcases x with ((b | i) | (e | ⟨i,c⟩)) | p
  · exact (not_tip_of_tri (br_tri ht b) tip).elim
  · have h := tip (side i 0) (side i 1) (by simp [Adj,Missing]) (by simp [Adj,Missing])
    simp at h
  · have h := tip (br e.val.1) (br e.val.2) (Or.inl rfl) (Or.inr rfl)
    have eqa := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
    have card := e.property.card
    rw [eqa] at card
    omega
  · have h := tip (br (single (by omega) i c)) (mid i) rfl rfl
    simp at h
  · exact ⟨p,rfl,(tip_arm (by omega) p).mp tip⟩

/-- Starting from the leaf of arm i, recover its port after exactly L+i steps. -/
def back (ht : 2 ≤ t) (i : Fin t) (k : ℕ) : I t L ε :=
  if h : k < L+i.val then arm ⟨(L+i.val-1-k,i),by dsimp; omega⟩
  else br (single ht i 0)

private theorem back_tip (ht : 2 ≤ t) (hL : 1 ≤ L) (i : Fin t) :
    Tip (back (ε := ε) ht i 0 : I t L ε) := by
  rw [back, dite_eq_left (show 0 < L+i.val by omega), tip_arm ht]
  dsimp
  omega

private theorem next (ht : 2 ≤ t) (i : Fin t) {k : ℕ} (h : k < L+i.val) :
    Adj (back (ε := ε) ht i k : I t L ε) (back ht i (k+1)) := by
  rw [back,dite_eq_left h,back]
  split
  · change (_ ∨ _) ∧ i = i
    exact ⟨.inr (by dsimp; omega),rfl⟩
  · exact ⟨by dsimp; omega,rfl⟩

private theorem separated (ht : 2 ≤ t) (i : Fin t) {j k : ℕ} (hj : j < k) (hk : k ≤ L+i.val) :
    (back (ε := ε) ht i j : I t L ε) ≠ back ht i k := by
  rw [back,dite_eq_left (hj.trans_le hk),back]
  split
  · intro eq
    have he := congrArg (fun p : Tail t L => p.val.1) (Sum.inr.inj eq)
    dsimp at he
    omega
  · simp

private theorem next_forced {p q r z : I t L ε} (h : ¬Tri q)
    (hp : Adj q p) (hr : Adj q r) (hz : Adj q z) (ne : p ≠ r) (nz : p ≠ z) : z = r := by
  by_contra miss
  exact h ⟨p,r,z,hp,hr,hz,ne,nz,(Ne.symm miss)⟩

private theorem match_prefix (ht : 4 ≤ t) (hL : 1 ≤ L) (f : I t L ε ≃ I t L other)
    (h : Tr f) {i j : Fin t}
    (start : f (back (by omega) i 0) = back (by omega) j 0)
    (k : ℕ) (hi : k ≤ L+i.val) (hj : k ≤ L+j.val) :
    f (back (by omega) i k) = back (by omega) j k := by
  let h₂ : 2 ≤ t := by omega
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact start
    | succ r =>
      have ai : r < L+i.val := by omega
      have aj : r < L+j.val := by omega
      have here := ih r (by omega) ai.le aj.le
      have hn := (h _ _).2 (next h₂ i ai)
      rw [here] at hn
      cases r with
      | zero => exact (back_tip h₂ hL j) _ _ hn (next h₂ j aj)
      | succ m =>
        have mi : m < L+i.val := by omega
        have mj : m < L+j.val := by omega
        have before := ih m (by omega) mi.le mj.le
        have nz : back h₂ j m ≠ f (back h₂ i (m+1+1)) := by
          rw [← before]
          exact f.injective.ne (separated h₂ i (by omega) hi)
        apply next_forced _ ((adj_comm _ _).mp (next h₂ j mj)) (next h₂ j aj) hn
          (separated h₂ j (by omega) hj) nz
        rw [back,dite_eq_left aj]
        exact arm_not_tri h₂ _

private theorem recover (ht : 4 ≤ t) (hL : 1 ≤ L) (f : I t L ε ≃ I t L other) (h : Tr f)
    (i : Fin t) : ∀ k ≤ L+i.val, f (back (by omega) i k) = back (by omega) i k := by
  let h₂ : 2 ≤ t := by omega
  obtain ⟨p,start,ep⟩ := tip_is_arm ht (h.tip (back_tip h₂ hL i))
  let j := p.val.2
  have pos := p.property
  have target : (arm p : I t L other) = back h₂ j 0 := by
    rw [back,dite_eq_left (show 0 < L+j.val by dsimp [j]; omega)]
    apply congrArg Sum.inr
    apply Subtype.ext
    exact Prod.ext (by dsimp [j]; omega) rfl
  have common := match_prefix ht hL f h (start.trans target)
  have lens : L+i.val = L+j.val := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have eq := common (L+i.val) le_rfl lt.le
      rw [back,dite_eq_right (lt_irrefl _),back,dite_eq_left lt] at eq
      have tri := h.tri (br_tri (L := L) ht (single (ε := ε) h₂ i 0))
      rw [eq] at tri
      exact arm_not_tri h₂ _ tri
    · have eq := common (L+j.val) lt.le le_rfl
      rw [back,dite_eq_left lt,back,dite_eq_right (lt_irrefl _)] at eq
      have tri := h.symm.tri (br_tri (L := L) ht (single (ε := other) h₂ j 0))
      rw [← eq,Equiv.symm_apply_apply] at tri
      exact arm_not_tri h₂ _ tri
  have ij : i = j := Fin.ext (Nat.add_left_cancel lens)
  exact fun k hk => ij ▸ common k hk (lens ▸ hk)

theorem fixed_port (ht : 4 ≤ t) (hL : 1 ≤ L) (f : I t L ε ≃ I t L other) (h : Tr f)
    (i : Fin t) : f (br (single (by omega) i 0)) = br (single (by omega) i 0) := by
  simpa [back] using recover ht hL f h i (L+i.val) le_rfl

theorem fixed_arm (ht : 4 ≤ t) (hL : 1 ≤ L) (f : I t L ε ≃ I t L other) (h : Tr f)
    (p : Tail t L) : f (arm p) = arm p := by
  let i := p.val.2
  let k := L+i.val-1-p.val.1
  have b := p.property
  have lt : k < L+i.val := by dsimp [k,i]; omega
  have e := recover ht hL f h i k lt.le
  simp only [back,dite_eq_left lt] at e
  have ep : (⟨(L+i.val-1-k,i),by dsimp; omega⟩ : Tail t L) = p := by
    apply Subtype.ext
    exact Prod.ext (by dsimp [i,k]; omega) rfl
  simpa only [ep] using e

#print axioms fixed_port

end DeckSeparation

/-! Recovering the singleton pair links and forcing the top sign. -/

namespace DeckSeparation

open DeckParity Finset

variable {t L : ℕ} {ε other : Bit}

private def Aux (x : I t L ε) : Prop :=
  (∀ z : V t ε, x ≠ br z) ∧ ∀ p : Tail t L, x ≠ arm p

private theorem aux_side (i : Fin t) (c : Bit) : Aux (side i c : I t L ε) := by simp [Aux]
private theorem aux_mid (i : Fin t) : Aux (mid i : I t L ε) := by simp [Aux]

private theorem map_aux (ht : 4 ≤ t) (hL : 1 ≤ L) {f : I t L ε ≃ I t L other}
    (h : Tr f) {x : I t L ε} (hx : Aux x) : Aux (f x) := by
  constructor
  · intro z eq
    have tri := h.symm.tri (br_tri (L := L) ht z)
    rw [← eq,Equiv.symm_apply_apply] at tri
    obtain ⟨b,hb⟩ := tri_branch (by omega) tri
    exact hx.1 b hb
  · intro p eq
    exact hx.2 p (f.injective (eq.trans (fixed_arm ht hL f h p).symm))

private theorem starts_side (ht : 2 ≤ t) {x : V t ε} {u v : I t L ε}
    (hu : Aux u) (hv : Aux v) (ax : Adj (br x) u) (uv : Adj u v) :
    ∃ i c, u = side i c ∧ v = mid i ∧ x.val = ({i},c) := by
  rcases u with ((b | i) | (e | ⟨i,c⟩)) | p
  · exact ax.elim
  · exact ax.elim
  · rcases (inc_adj e v).mp uv with a | a
    · exact (hv.1 _ a).elim
    · exact (hv.1 _ a).elim
  · rcases (side_adj ht i c v).mp uv with a | a
    · exact (hv.1 _ a).elim
    · exact ⟨i,c,rfl,a,ax⟩
  · exact (hu.2 p rfl).elim

private theorem path_pair (ht : 2 ≤ t) {x y : V t ε} (ne : x ≠ y) {u v w : I t L ε}
    (hu : Aux u) (hv : Aux v) (hw : Aux w)
    (a : Adj (br x) u) (b : Adj u v) (c : Adj v w) (d : Adj w (br y)) : Pair x.val y.val := by
  obtain ⟨i,s,_,hi,hx⟩ := starts_side ht hu hv a b
  obtain ⟨j,r,_,hj,hy⟩ := starts_side ht hw hv ((adj_comm _ _).mp d) ((adj_comm _ _).mp c)
  have ij : i = j := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (hi.symm.trans hj)))
  subst j
  have bits : s ≠ r := fun e => ne (Subtype.ext (hx.trans ((e ▸ hy).symm)))
  rw [hx,hy]
  exact ⟨card_singleton _,rfl,(by decide : ∀ a b : Bit, a ≠ b → b = a+1) s r bits⟩

private noncomputable def faces (ht : 4 ≤ t) {f : I t L ε ≃ I t L other} (h : Tr f)
    (b : V t ε) : V t other := (tri_branch (by omega) (h.tri (br_tri ht b))).choose

private theorem face_map (ht : 4 ≤ t) {f : I t L ε ≃ I t L other} (h : Tr f)
    (b : V t ε) : f (br b) = br (faces ht h b) :=
  (tri_branch (by omega) (h.tri (br_tri ht b))).choose_spec

private theorem face_inj (ht : 4 ≤ t) {f : I t L ε ≃ I t L other} (h : Tr f) :
    Function.Injective (faces ht h) := by
  intro x y eq
  have a := (face_map ht h x).trans ((congrArg (fun v : V t other => (br v : I t L other)) eq).trans
    (face_map ht h y).symm)
  exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (f.injective a)))

theorem no_graph (ht : 4 ≤ t) (hL : 1 ≤ L) (f : I t L ε ≃ I t L (ε+1)) (h : Tr f) : False := by
  let _ : Nonempty (Fin t) := ⟨⟨0,by omega⟩⟩
  let h₂ : 2 ≤ t := by omega
  apply no_marked_core_swap ε (by simpa using (show 1 < t by omega)) (faces ht h) (face_inj ht h)
  · intro x y e
    have ne : x ≠ y := by
      rintro rfl
      rcases e with e | e <;> have q := e.card <;> omega
    obtain ⟨q,a,b⟩ := link_common (L := L) e
    have ma := (h _ _).2 a
    have mb := (h _ _).2 b
    rw [face_map ht h] at ma mb
    exact common_link ((face_inj ht h).ne ne) ma mb
  · intro x y p
    have ne : x ≠ y := by
      rintro rfl
      have e := p.2.2
      have b : ∀ a : Bit, a ≠ a+1 := by decide
      exact b _ e
    obtain ⟨i,hi⟩ := card_eq_one.mp p.1
    have hy := p.2.1.symm.trans hi
    let u : I t L ε := side i x.val.2
    let v : I t L ε := mid i
    let w : I t L ε := side i y.val.2
    have a : Adj (br x) u := Prod.ext hi rfl
    have b : Adj u v := rfl
    have c : Adj v w := rfl
    have d : Adj w (br y) := Prod.ext hy rfl
    have ma := (h _ _).2 a
    have md := (h _ _).2 d
    rw [face_map ht h] at ma md
    exact path_pair h₂ ((face_inj ht h).ne ne)
      (map_aux ht hL h (aux_side _ _)) (map_aux ht hL h (aux_mid _))
      (map_aux ht hL h (aux_side _ _)) ma ((h _ _).2 b) ((h _ _).2 c) md
  · intro x sz sign
    obtain ⟨i,hi⟩ := card_eq_one.mp sz
    have xx : x = single h₂ i 0 := Subtype.ext (Prod.ext hi sign)
    subst x
    have eq := (face_map ht h (single h₂ i 0)).symm.trans (fixed_port ht hL f h i)
    exact congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj eq)))

#print axioms no_graph

end DeckSeparation

