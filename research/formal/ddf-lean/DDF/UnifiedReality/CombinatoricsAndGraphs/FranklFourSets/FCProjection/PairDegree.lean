import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.LightPeeling
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.EveryCore

/-!
# A linear bound for the blocks of bounded pair degree

The minimal-extension argument is motivated by C. D. Long, *Frankl-completeness
of linear set systems*, Section 2 (https://hexagonmath.org/pdf/2612.01186v1).
Here one forced point at each receiving row suffices. This gives a coarse
constant by elementary counting without solving the weighted program.
-/

namespace FCProjection.PairDegree

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration
open Sunflower FCHeavyAudit

variable {n D : ℕ}
abbrev Bill (n : ℕ) := Σ _ : Fin n, Finset (Fin n) × Finset (Fin n)

/-- A row missing v that cannot be extended by v alone, and a generator through v. -/
def bills (G B : Family (Fin n)) : Finset (Bill n) :=
  univ.sigma fun v => low B {v} ×ˢ G.filter (v ∈ ·)

/-- At Y, every available subrow missing j also misses v. -/
def Forces (B : Family (Fin n)) (Y : Finset (Fin n)) (j v : Fin n) : Prop :=
  v ≠ j ∧ v ∈ Y ∧ ∀ Z ∈ B, Z ⊆ Y → j ∉ Z → v ∉ Z

def Incoming (B : Family (Fin n)) (Y : Finset (Fin n)) (j : Fin n) (z : Bill n) : Prop :=
  Forces B Y j z.1 ∧ z.2.1 ⊆ Y ∧ j ∉ z.2.1 ∧ Y ⊆ z.2.1 ∪ z.2.2

private theorem receives {G B : Family (Fin n)} (st : StableTest G B) (z : Bill n)
    (hz : z ∈ bills G B) : ∃ j, ∃ Y ∈ high B {j}, Incoming B Y j z := by
  obtain ⟨v,X,g⟩ := z
  obtain ⟨hl,hg⟩ := mem_product.mp (mem_sigma.mp hz).2
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
  have xb := (mem_filter.mp h₁).1
  have miss : insert v X ∉ B := by simpa using h₂
  obtain ⟨gb,vg⟩ := mem_filter.mp hg
  let F := B.filter fun Y => insert v X ⊆ Y ∧ Y ⊆ X ∪ g
  have ne : F.Nonempty := ⟨X ∪ g,mem_filter.mpr
    ⟨st.2 _ xb _ gb,insert_subset (mem_union_right _ vg) subset_union_left,Subset.rfl⟩⟩
  obtain ⟨Y,hy,least⟩ := exists_min_image F Finset.card ne
  obtain ⟨yb,sub,top⟩ := mem_filter.mp hy
  have xy : X ⊆ Y := (subset_insert _ _).trans sub
  have vy := sub (mem_insert_self _ _)
  obtain ⟨j,jy,out⟩ := not_subset.mp (show ¬ Y ⊆ insert v X from
    fun le => miss (Subset.antisymm le sub ▸ yb))
  have jx : j ∉ X := fun m => out (mem_insert_of_mem m)
  have vj : v ≠ j := fun eq => out (mem_insert.mpr (.inl eq.symm))
  have force : Forces B Y j v := by
    refine ⟨vj,vy,?_⟩
    intro Z zb zy jz vz
    have m : X ∪ Z ∈ F := mem_filter.mpr ⟨st.1 _ xb _ zb,
      insert_subset (mem_union_right _ vz) subset_union_left, (union_subset xy zy).trans top⟩
    have eq := eq_of_subset_of_card_le (union_subset xy zy) (least _ m)
    exact (mem_union.mp (show j ∈ X ∪ Z from eq.symm ▸ jy)).elim jx jz
  refine ⟨j,Y,mem_filter.mpr ⟨mem_filter.mpr ⟨yb,singleton_subset_iff.mpr jy⟩,?_⟩,
    force,xy,jx,top⟩
  intro bad
  exact force.2.2 _ bad sdiff_subset (by simp) (mem_sdiff.mpr ⟨vy,by simpa using vj⟩)

/-- At most D generators contain the forced pair. Each allows three choices
for the billed vertex and four choices for the two remaining bits. -/
private theorem incoming_bound {G B : Family (Fin n)} (hu : FourUniform G)
    (cap : ∀ x y : Fin n, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D)
    (j : Fin n) (Y : Finset (Fin n)) (hy : Y ∈ high B {j}) :
    letI := Classical.propDecidable
    ((bills G B).filter (Incoming B Y j)).card ≤ 12*D := by
  classical
  let A := (bills G B).filter (Incoming B Y j)
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with em|⟨z,hz⟩
  · simp [em]
  let v := z.1
  have f : Forces B Y j v := (mem_filter.mp hz).2.1
  have jy : j ∈ Y := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hy).1).2
  let S := G.filter fun g => v ∈ g ∧ j ∈ g
  let options (g : Finset (Fin n)) := ((g.erase j) ×ˢ ((g.erase j).erase v).powerset).image
    (fun p => (⟨p.1,(Y \ g ∪ p.2,g)⟩ : Bill n))
  have sub : A ⊆ S.biUnion options := by
    rintro ⟨w,X,g⟩ ha
    obtain ⟨h,hf,xy,jx,top⟩ := mem_filter.mp ha
    obtain ⟨hl,hg⟩ := mem_product.mp (mem_sigma.mp h).2
    obtain ⟨gb,wg⟩ := mem_filter.mp hg
    have xb : X ∈ B := (mem_filter.mp (mem_filter.mp hl).1).1
    have vx := f.2.2 X xb xy jx
    have vg : v ∈ g := (mem_union.mp (top f.2.1)).resolve_left vx
    have jg : j ∈ g := (mem_union.mp (top jy)).resolve_left jx
    refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨gb,vg,jg⟩,mem_image.mpr
      ⟨(w,X ∩ g),mem_product.mpr ⟨mem_erase.mpr ⟨hf.1,wg⟩,mem_powerset.mpr ?_⟩,?_⟩⟩
    · intro i hi
      obtain ⟨ix,ig⟩ := mem_inter.mp hi
      exact mem_erase.mpr ⟨fun e => vx (e ▸ ix),mem_erase.mpr ⟨fun e => jx (e ▸ ix),ig⟩⟩
    · have eq : Y \ g ∪ X ∩ g = X := by
        ext i
        simp only [mem_union,mem_sdiff,mem_inter]
        constructor
        · rintro (⟨iy,ig⟩|⟨ix,_⟩)
          · exact (mem_union.mp (top iy)).resolve_right ig
          · exact ix
        · intro ix
          exact (em (i ∈ g)).elim (fun ig => .inr ⟨ix,ig⟩) (fun ig => .inl ⟨xy ix,ig⟩)
      dsimp only
      rw [eq]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _g ∈ S, 12 := by
      apply sum_le_sum
      intro g hg
      obtain ⟨m,vg,jg⟩ := mem_filter.mp hg
      apply card_image_le.trans
      rw [card_product,card_powerset,card_erase_of_mem (mem_erase.mpr ⟨f.1,vg⟩),
        card_erase_of_mem jg,hu g m]
      decide
    _ ≤ 12*D := by simpa [mul_comm] using Nat.mul_le_mul_right 12 (cap v j f.1)

theorem charge {G B : Family (Fin n)} (hu : FourUniform G)
    (cap : ∀ x y : Fin n, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D)
    (st : StableTest G B) :
    (∑ v, (low B {v}).card * vertexDegree G v) ≤ 12*D * ∑ j, (high B {j}).card := by
  classical
  have count : (∑ v, (low B {v}).card * vertexDegree G v) = (bills G B).card := by
    simp [bills,card_sigma,vertexDegree]
  rw [count]
  let rows := univ.sigma fun j => high B {j}
  let R (p : Σ _ : Fin n, Finset (Fin n)) := (bills G B).filter (Incoming B p.2 p.1)
  have sub : bills G B ⊆ rows.biUnion R := by
    intro z hz
    obtain ⟨j,Y,hy,inc⟩ := receives st z hz
    exact mem_biUnion.mpr ⟨⟨j,Y⟩,mem_sigma.mpr ⟨mem_univ _,hy⟩,mem_filter.mpr ⟨hz,inc⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _p ∈ rows, 12*D := sum_le_sum fun p hp =>
      incoming_bound hu cap p.1 p.2 (mem_sigma.mp hp).2
    _ = _ := by simp [rows,card_sigma,mul_comm]

theorem small_degree (G : Family (Fin n)) (hn : 0 < n) (hu : FourUniform G)
    (nf : PoonenNonFC G)
    (cap : ∀ x y : Fin n, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D) :
    ∃ x, vertexDegree G x ≤ 12*D := by
  by_contra! big
  have pos : 0 < 12*D := by
    have p := big ⟨0,hn⟩
    by_contra! small
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (G.filter ((⟨0,hn⟩ : Fin n) ∈ ·)).card from
      (Nat.zero_le _).trans_lt p)
    have sz := hu g (mem_filter.mp hg).1
    have h : ¬ g ⊆ {(⟨0,hn⟩ : Fin n)} := by
      intro s
      have := card_le_card s
      simp [sz] at this
    obtain ⟨y,yg,ne⟩ := not_subset.mp h
    have lim := cap y ⟨0,hn⟩ (by simpa using ne)
    have nz := card_pos.mpr (show (G.filter fun u => y ∈ u ∧ (⟨0,hn⟩ : Fin n) ∈ u).Nonempty
      from ⟨g,mem_filter.mpr ⟨(mem_filter.mp hg).1,yg,(mem_filter.mp hg).2⟩⟩)
    omega
  apply nf
  refine ⟨fun _ => 1,fun _ => zero_le_one,⟨⟨0,hn⟩,zero_lt_one⟩,?_⟩
  intro B st
  have bound := charge hu cap st
  have le : (∑ j, (low B {j}).card) ≤ ∑ j, (high B {j}).card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [mul_sum]
    exact le_trans (sum_le_sum fun x _ => by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (big x).le) bound
  simp_rw [one_mul, single_row]
  exact_mod_cast (show (0 : ℤ) ≤ ∑ j, (((high B {j}).card : ℤ) - (low B {j}).card) by
    rw [sum_sub_distrib]; exact sub_nonneg.mpr (by exact_mod_cast le))

private theorem delete_pair_degrees {n D : ℕ} (G : Family (Fin (n+1))) (v : Fin (n+1))
    (cap : ∀ x y : Fin (n+1), x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D)
    (x y : Fin n) (xy : x ≠ y) :
    ((deleteVertexFamily v G).filter (fun g => x ∈ g ∧ y ∈ g)).card ≤ D := by
  let H := G.filter fun g => v.succAbove x ∈ g ∧ v.succAbove y ∈ g
  have sub : (deleteVertexFamily v G).filter (fun g => x ∈ g ∧ y ∈ g) ⊆ H.image (pullbackSet v) := by
    intro s hs
    obtain ⟨hd,hx,hy⟩ := mem_filter.mp hs
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨g,mem_filter.mpr
      ⟨(mem_filter.mp hg).1,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans
    (cap _ _ (fun e => xy (v.succAbove_right_injective e))))


theorem linear_bound (G : Family (Fin n)) (hu : FourUniform G) (nf : PoonenNonFC G)
    (cap : ∀ x y : Fin n, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D) :
    G.card ≤ 12*D*n := by
  induction n with
  | zero =>
    have empty : G = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro g hg
      have gt := hu g hg
      have le : g.card ≤ 0 := g.card_le_univ.trans_eq (by decide)
      omega)
    simp [empty]
  | succ n ih =>
    obtain ⟨v,degree⟩ := small_degree G (Nat.succ_pos _) hu nf cap
    obtain ⟨size,uniform,hered⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v G
    have subNonFC := (poonen_nonFC_iff_strict_separator _).mpr (hered
      ((poonen_nonFC_iff_strict_separator _).mp nf))
    have bound := ih (deleteVertexFamily v G) (uniform hu) subNonFC (delete_pair_degrees G v cap)
    rw [size] at bound
    rw [Nat.mul_succ]
    omega

theorem light_linear {G : Family (Fin n)} (hu : FourUniform G) (nf : PoonenNonFC G)
    (L : ℕ) : (light G L).card ≤ 12*(8*L+32)*n := by
  have sub : light G L ⊆ G := fun _ hg => (mem_light.mp hg).1
  have hn : PoonenNonFC (light G L) :=
    (poonen_nonFC_iff_strict_separator _).mpr
      (subfamily_and_vertex_deletion_preserve_nonFC.1 sub
        ((poonen_nonFC_iff_strict_separator _).mp nf))
  exact linear_bound (light G L) (fun g hg => hu g (sub hg)) hn (fun _ _ xy =>
    light_pair_bound hu nf L xy)

end FCProjection.PairDegree
