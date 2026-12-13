import DeckLocal.RigidCoreCoprimeOrbits
import DeckLocal.RigidCoreTripleLevels

/-! Deleting the fixed class in an orbit partition of sizes three, three,
and one leaves exactly two predecessor-count levels, each of size three. -/

namespace DeckLocal.RigidCore

open Finset

variable {I : Type*} [Fintype I]

def deletedRel (H : I → I → Prop) (q : I) (u v : {z // z ≠ q}) := H u.val v.val

theorem triple_orbit_levels [DecidableEq I] (H : I → I → Prop) (free : TwinFree H) (irr : ∀ i, ¬ H i i)
    (tr : ∀ {i j z}, H i j → H j z → H i z) (seven : Fintype.card I = 7) {x y : I}
    (dis : Disjoint (autoOrbit H x) (autoOrbit H y)) (cx : (autoOrbit H x).card = 3)
    (cy : (autoOrbit H y).card = 3) :
    ∃ (q : I) (a b : ℕ), a < b ∧ TwinFree (deletedRel H q) ∧
      Fintype.card {i // predNumber (deletedRel H q) i = a} = 3 ∧
      Fintype.card {i // predNumber (deletedRel H q) i = b} = 3 ∧
      (∀ i, predNumber (deletedRel H q) i = a ∨ predNumber (deletedRel H q) i = b) ∧
      ∀ u v, predNumber (deletedRel H q) u = predNumber (deletedRel H q) v →
        profile H q u.val = profile H q v.val := by
  classical
  let A := autoOrbit H x
  let B := autoOrbit H y
  have comp : (A ∪ B)ᶜ.card = 1 := by
    rw [card_compl,card_union_of_disjoint dis,seven,cx,cy]
  obtain ⟨q,hq⟩ := card_eq_one.mp comp
  have out (z : I) : z ∉ A ∪ B ↔ z = q := by rw [← mem_compl,hq,mem_singleton]
  have qA : q ∉ A := fun h => (out q).mpr rfl (mem_union_left _ h)
  have qB : q ∉ B := fun h => (out q).mpr rfl (mem_union_right _ h)
  have fixes (g : H ≃r H) : g q = q := by
    apply (out _).mp
    rw [mem_union,not_or]
    exact ⟨fun h => qA ((move_mem H g x q).mp h),fun h => qB ((move_mem H g y q).mp h)⟩
  let C := {z : I // z ≠ q}
  let P := deletedRel H q
  have parts (u : C) : u.val ∈ A ∨ u.val ∈ B := by
    apply mem_union.mp
    by_contra no
    exact u.property ((out _).mp no)
  have xmem : x ∈ A := self_mem_autoOrbit H x
  have ymem : y ∈ B := self_mem_autoOrbit H y
  let u₀ : C := ⟨x,fun e => qA (e ▸ xmem)⟩
  let v₀ : C := ⟨y,fun e => qB (e ▸ ymem)⟩
  let idx := predNumber P
  let α := idx u₀
  let β := idx v₀
  have action (g : H ≃r H) : ∃ f : P ≃r P, ∀ u : C, (f u).val = g u.val := by
    have keep (z : I) : z ≠ q ↔ g z ≠ q := (not_congr g.injective.eq_iff.symm).trans (by rw [fixes g])
    exact ⟨{toEquiv := g.toEquiv.subtypeEquiv keep, map_rel_iff' := g.map_rel_iff},fun _ => rfl⟩
  have transport (u v : C) (h : v.val ∈ autoOrbit H u.val) :
      idx v = idx u ∧ profile H q v.val = profile H q u.val := by
    obtain ⟨g,hg⟩ := (mem_autoOrbit H _ _).mp h
    obtain ⟨f,hf⟩ := action g
    have hit : f u = v := Subtype.ext ((hf u).trans hg)
    refine ⟨hit ▸ pred_invariant P f u,?_⟩
    have first : H (g q) (g u.val) ↔ H q u.val := g.map_rel_iff
    have second : H (g u.val) (g q) ↔ H u.val q := g.map_rel_iff
    rw [fixes g,hg] at first second
    exact Prod.ext (propext first) (propext second)
  have atA (u : C) (h : u.val ∈ A) := transport u₀ u h
  have atB (u : C) (h : u.val ∈ B) := transport v₀ u h
  have covers (u : C) : idx u = α ∨ idx u = β := (parts u).imp (fun z => (atA u z).1) (fun z => (atB u z).1)
  have prop : ∀ {u v : C}, P u v → idx u < idx v :=
    @fun u v z => pred_strict P (fun t => irr t.val) (fun e f => tr e f) z
  have distinguish (u v : C) (rows : ∀ z : C, profile P u z = profile P v z)
      (last : profile H q u.val = profile H q v.val) : u = v := by
    apply Subtype.ext
    apply free
    funext z
    by_cases isq : z = q
    · subst z
      exact Prod.ext (congrArg Prod.snd last) (congrArg Prod.fst last)
    · exact rows ⟨z,isq⟩
  have diff : α ≠ β := by
    intro eq
    have same (u : C) : idx u = α := (covers u).elim id (fun h => h.trans eq.symm)
    have flat (u v : C) : ¬ P u v := fun h => (prop h).ne ((same u).trans (same v).symm)
    obtain ⟨z,hz,nz⟩ := exists_mem_ne (s := A) (by change 1 < (autoOrbit H x).card; omega) x
    let v : C := ⟨z,fun e => qA (e ▸ hz)⟩
    have e : v = u₀ := distinguish v u₀ (fun t =>
      Prod.ext (propext (iff_of_false (flat v t) (flat u₀ t)))
        (propext (iff_of_false (flat t v) (flat t u₀)))) (atA v hz).2
    exact nz (congrArg Subtype.val e)
  have uniform (u v : C) (eq : idx u = idx v) : profile H q u.val = profile H q v.val := by
    rcases parts u with a|b <;> rcases parts v with c|d
    · exact (atA u a).2.trans (atA v c).2.symm
    · exact False.elim (diff ((atA u a).1.symm.trans (eq.trans (atB v d).1)))
    · exact False.elim (diff ((atA v c).1.symm.trans (eq.symm.trans (atB u b).1)))
    · exact (atB u b).2.trans (atB v d).2.symm
  have pfree : TwinFree P := by
    intro u v rows
    have predEq : preds P u = preds P v := by
      ext z
      simp only [preds,mem_filter,mem_univ,true_and]
      exact Iff.of_eq (congrArg Prod.snd (congrFun rows z))
    exact distinguish u v (congrFun rows) (uniform u v (congrArg Finset.card predEq))
  have inA (z : C) : idx z = α ↔ z.val ∈ A := by
    constructor
    · intro h
      exact (parts z).resolve_right (fun hz => diff (h.symm.trans (atB z hz).1))
    · exact fun h => (atA z h).1
  have inB (z : C) : idx z = β ↔ z.val ∈ B := by
    constructor
    · intro h
      exact (parts z).resolve_left (fun hz => diff ((atA z hz).1.symm.trans h))
    · exact fun h => (atB z h).1
  have fiber (T : Finset I) (a : ℕ) (qT : q ∉ T) (mem : ∀ z : C, idx z = a ↔ z.val ∈ T) :
      Fintype.card {i // idx i = a} = T.card := by
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun u _ => u.val)
    · exact fun u h => (mem u).mp (mem_filter.mp h).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro z hz
      let u : C := ⟨z,fun e => qT (e ▸ hz)⟩
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,(mem _).mpr hz⟩,rfl⟩
  have cardA := (fiber A α qA inA).trans cx
  have cardB := (fiber B β qB inB).trans cy
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact ⟨q,α,β,lt,pfree,cardA,cardB,covers,uniform⟩
  · exact ⟨q,β,α,gt,pfree,cardB,cardA,fun z => (covers z).symm,uniform⟩

#print axioms triple_orbit_levels

end DeckLocal.RigidCore

