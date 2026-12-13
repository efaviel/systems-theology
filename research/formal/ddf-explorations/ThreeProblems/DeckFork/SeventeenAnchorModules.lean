import DeckFork.SeventeenAnchorBasis
import DeckFork.SeventeenAnchorHole

/-! An orbit of anchors transfers every small rooted occurrence backwards
to any specified source anchor. One large signature module can then be
recovered from the original, unrooted deck. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {M : Type} [Fintype M] {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s]

def oneOrbit (H : M → M → Bool) (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n) :=
  ∀ z,IsCopy H r z → ∃ e : r ≃r r,z=e ∘ a

omit [Fintype M] in
/-- Each suborder of the mate containing the named root and fitting on a
card embeds in the source while sending the whole root to a prescribed copy. -/
theorem orbit_local (deck : SameDeck r s k) (hk : k≤n) {H : M → M → Bool} {a b : M → Fin n}
    (orbit : oneOrbit H r a) (hb : IsCopy H s b) (S : Finset (Fin n))
    (includes : ∀ i,b i∈S) (budget : S.card≤k) :
    ∃ e : Equiv.Perm (Fin n), e ∘ b=a ∧ ∀ x∈S,∀ y∈S,r (e x) (e y) ↔ s x y := by
  obtain ⟨f,hf⟩ := DeckLocal.local_perm (DeckLocal.sameDeck_symm deck) hk S budget
  have copy : IsCopy H r (f ∘ b) := ⟨f.injective.comp hb.1,fun i j =>
    (decide_eq_decide.2 (hf _ (includes i) _ (includes j))).trans (hb.2 i j)⟩
  obtain ⟨e,he⟩ := orbit (f ∘ b) copy
  refine ⟨f.trans e.symm.toEquiv,?_,?_⟩
  · funext i
    exact (congrArg e.symm (congrFun he i)).trans (e.symm_apply_apply _)
  · intro x hx y hy
    exact e.symm.map_rel_iff.trans (hf x hx y hy)

omit [Fintype M] in
theorem transported_signature {a b : M → Fin n} {S : Finset (Fin n)} (f : Equiv.Perm (Fin n))
    (align : f ∘ b=a) (includes : ∀i,b i∈S) (loc : ∀ x∈S,∀ y∈S,r (f x) (f y) ↔ s x y)
    {x : Fin n} (hx : x∈S) : signature r a (f x)=signature s b x := by
  funext i
  have label : a i=f (b i) := (congrFun align i).symm
  simp only [signature,label,f.injective.eq_iff,loc _ (includes i) x hx,loc x hx _ (includes i)]

theorem orbit_cross (deck : SameDeck r s k) (hk : k≤n) {H : M → M → Bool} {a b : M → Fin n}
    (orbit : oneOrbit H r a) (hb : IsCopy H s b) {T : Tag M → Tag M → Bool}
    (old : CrossRule r a T) (budget : Fintype.card M+2≤k) : CrossRule s b T := by
  classical
  intro x y ne
  let S := insert x (insert y (univ.image b))
  have incl (i) : b i∈S := by simp [S]
  have room : S.card≤k := calc
    _ ≤ (insert y (univ.image b)).card+1 := card_insert_le ..
    _ ≤ ((univ.image b).card+1)+1 := by gcongr; exact card_insert_le ..
    _ ≤ k := by
      have base : (univ.image b).card≤Fintype.card M := by simpa using card_image_le (f:=b) (s:=(univ:Finset M))
      omega
  obtain ⟨f,align,loc⟩ := orbit_local deck hk orbit hb S incl room
  have tx := transported_signature f align incl loc (x:=x) (by simp [S])
  have ty := transported_signature f align incl loc (x:=y) (by simp [S])
  have cmp := old (f x) (f y) (by rwa [tx,ty])
  rw [tx,ty] at cmp
  exact (decide_eq_decide.2 (loc x (by simp [S]) y (by simp [S]))).symm.trans cmp

theorem orbit_histogram (deck : SameDeck r s k) (hk : k≤n) {H : M → M → Bool} {a b : M → Fin n}
    (orbit : oneOrbit H r a) (hb : IsCopy H s b) (budget : Fintype.card M+2≤k) (t : Tag M) :
    population r a t=population s b t := by
  have old (z) (hz : IsCopy H r z) : rooted r (populationTest t) z=population r a t := by
    obtain ⟨e,rfl⟩ := orbit z hz
    rw [rooted_iso, populationTest_value]
  have h := conditional_constant deck hk H (populationTest t) (population r a t) old (by simpa using budget) b hb
  rw [populationTest_value] at h
  exact_mod_cast h.symm

theorem orbit_small_cell (deck : SameDeck r s k) (hk : k≤n) {H : M → M → Bool} {a b : M → Fin n}
    (orbit : oneOrbit H r a) (hb : IsCopy H s b) (t : Tag M) (hist : population r a t=population s b t)
    (budget : Fintype.card M+population r a t≤k) : Nonempty (cellRel r a t ≃r cellRel s b t) := by
  classical
  let U := univ.filter (fun x => signature s b x=t)
  let S := univ.image b ∪ U
  have incl (i) : b i∈S := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have inS (x : Cell s b t) : x.val∈S := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x.property⟩)
  have count : U.card=population s b t := by
    unfold U population
    congr 1
    ext x
    simp
  have base (f : M → Fin n) : (univ.image f).card≤Fintype.card M := by
    simpa using card_image_le (f:=f) (s:=(univ:Finset M))
  have room : S.card≤k := calc
    _ ≤ (univ.image b).card+U.card := card_union_le ..
    _ ≤ Fintype.card M+population r a t := by rw [count,←hist]; gcongr; exact base b
    _ ≤ k := budget
  obtain ⟨f,align,loc⟩ := orbit_local deck hk orbit hb S incl room
  let em : cellRel s b t ↪r cellRel r a t :=
    {toFun := fun x => ⟨f x.val,(transported_signature f align incl loc (inS x)).trans x.property⟩
     inj' := fun _ _ eq => Subtype.ext (f.injective (congrArg Subtype.val eq))
     map_rel_iff' := fun {x y} => loc _ (inS x) _ (inS y)}
  have card := (nat_size_cell s b t).trans (hist.symm.trans (nat_size_cell r a t).symm)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at card
  have bij := (Fintype.bijective_iff_injective_and_card em).2 ⟨em.injective,card⟩
  exact ⟨(RelIso.ofSurjective em bij.2).symm⟩

/-- The source root may have any positive number of copies in one orbit. The
large child can be recognized by its original unmarked deck up to size k. -/
theorem orbit_one_large (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool) (a : M → Fin n)
    (ha : IsCopy H r a) (orbit : oneOrbit H r a) {T : Tag M → Tag M → Bool} (cross : CrossRule r a T)
    (budget : Fintype.card M+2≤k) (last : Tag M) (smallLast : population r a last≤k)
    (others : ∀ t,t≠last → Fintype.card M+population r a t≤k) : Nonempty (r ≃r s) := by
  have present : (copies H s).Nonempty := by
    rw [←card_pos,←copy_count_eq deck hk H (by omega)]
    exact card_pos.2 ⟨a,mem_copies.2 ha⟩
  obtain ⟨b,h⟩ := present
  have hb := mem_copies.1 h
  have hist := orbit_histogram deck hk orbit hb budget
  exact one_hole_iso cross (orbit_cross deck hk orbit hb cross budget) hist last smallLast
    (fun t ne => orbit_small_cell deck hk orbit hb t (hist t) (others t ne)) deck hk

#print axioms orbit_local
#print axioms orbit_one_large
end
end DeckFork.SeventeenAnchor

