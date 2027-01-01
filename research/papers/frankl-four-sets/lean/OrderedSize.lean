import OrderedClasses

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section
namespace Paper7Threshold.Ordered

set_option maxHeartbeats 1500000
variable {n : ℕ}

def tags (p : Prefix n) := (tips p) ×ˢ ((support p)ᶜ)
def arm (p : Prefix n) (z : Fin n × Fin n) := insert z.2 (insert z.1 (anchors p))

private theorem inside {p : Prefix n} {b : Fin n} (hb : b ∈ tips p) :
    insert b (anchors p) ⊆ support p :=
  Finset.insert_subset (Finset.mem_union_right _ hb) Finset.subset_union_left

theorem allArms (p : Prefix n) :
    front p = insert (support p) ((tags p).image (arm p)) := by
  ext s
  rw [frontMem,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro ⟨c,a,b,hb,hs⟩
    have sub : insert b (anchors p) ⊆ s := Finset.insert_subset hs a
    have cc : (insert b (anchors p)).card = 3 := by
      rw [Finset.card_insert_of_notMem (away p hb),anchorCard]
    have extra : ∃ x ∈ s, x ∉ insert b (anchors p) := by
      by_contra! no
      have small : s ⊆ insert b (anchors p) := fun x hx => no x hx
      have := Finset.card_le_card small
      omega
    obtain ⟨x,hx,fresh⟩ := extra
    have eq : insert x (insert b (anchors p)) = s := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hx sub)
      rw [Finset.card_insert_of_notMem fresh,cc,c]
    by_cases hit : x ∈ support p
    · left
      rw [←eq]
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hit (inside hb))
      rw [supportCard,Finset.card_insert_of_notMem fresh,cc]
    · exact Or.inr ⟨(b,x),Finset.mem_product.mpr ⟨hb,Finset.mem_compl.mpr hit⟩,eq⟩
  · rintro (rfl|⟨⟨b,x⟩,hz,rfl⟩)
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (tips p).card by rw [tipCard]; decide)
      exact ⟨supportCard p,Finset.subset_union_left,b,hb,Finset.mem_union_right _ hb⟩
    · obtain ⟨hb,hx⟩ := Finset.mem_product.mp hz
      have no : x ∉ insert b (anchors p) := fun h => Finset.mem_compl.mp hx (inside hb h)
      change crossing p (insert x (insert b (anchors p)))
      refine ⟨?_,(Finset.subset_insert _ _).trans (Finset.subset_insert _ _),b,hb,by simp⟩
      rw [Finset.card_insert_of_notMem no,Finset.card_insert_of_notMem (away p hb),anchorCard]

theorem frontSize (p : Prefix n) : (front p).card = 2*(n-4)+1 := by
  have missing : support p ∉ (tags p).image (arm p) := by
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    have no := Finset.mem_compl.mp (Finset.mem_product.mp hz).2
    apply no
    rw [←he]
    exact Finset.mem_insert_self _ _
  have inj : Set.InjOn (arm p) (tags p) := by
    rintro ⟨b,x⟩ h1 ⟨c,y⟩ h2 e
    obtain ⟨hb,hx⟩ := Finset.mem_product.mp h1
    obtain ⟨hc,hy⟩ := Finset.mem_product.mp h2
    change insert x (insert b (anchors p)) = insert y (insert c (anchors p)) at e
    have hxx : x ∈ insert y (insert c (anchors p)) := e ▸ Finset.mem_insert_self _ _
    have same : x = y := (Finset.mem_insert.mp hxx).resolve_right
      (fun m => Finset.mem_compl.mp hx (inside hc m))
    subst y
    have hbb : b ∈ insert x (insert c (anchors p)) := by rw [←e]; simp
    have diff : b ≠ x := fun eq => Finset.mem_compl.mp hx
      (eq ▸ (show b ∈ support p from Finset.mem_union_right _ hb))
    have bc := (Finset.mem_insert.mp ((Finset.mem_insert.mp hbb).resolve_left diff)).resolve_right
      (away p hb)
    rw [bc]
  rw [allArms,Finset.card_insert_of_notMem missing,Finset.card_image_of_injOn inj,tags,
      Finset.card_product,tipCard,Finset.card_compl,Fintype.card_fin,supportCard]

theorem makeSize (p : Prefix n) (G : Families (n-4)) :
    (make p G).card = G.card + 2*(n-4)+1 := by
  have dis : Disjoint (front p) (G.map (tailSet p)) := by
    apply Finset.disjoint_left.mpr
    intro s hf ht
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨b,hb,hs⟩ := (frontMem.mp hf).2.2
    exact Finset.disjoint_left.mp (tailAway p t) hs (Finset.mem_union_right _ hb)
  rw [make,Finset.card_union_of_disjoint dis,frontSize,Finset.card_map]
  omega

theorem exactOfClassification (hn : 4 ≤ n) (h : Classified n) : ExactStep (n-4) := by
  obtain ⟨G,u⟩ : ∃ G : Families n, extremal G := by
    obtain ⟨w⟩ := hasWinner n
    exact ⟨w.val,w.property⟩
  obtain ⟨p,H,v,rfl⟩ := (h G).mp u
  have lo := v.2.2
  have hi := u.2.2
  rw [makeSize] at hi
  unfold ExactStep
  rw [Nat.sub_add_cancel hn]
  omega

/-- Only the individual classified orders in the arithmetic progression
    are required. This includes shorter proposed classifications. -/
theorem fromBase {b : ℕ} (hb : 4 ≤ b)
    (steps : ∀ k, Classified (b+4*k+4)) (k : ℕ) :
    numClasses (b+4*k) = numClasses b ∧
    (OneClass (b+4*k) ↔ OneClass b) ∧
    4^k * b.factorial * count (b+4*k) = (b+4*k).factorial * count b := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := b+4*k
    change numClasses m = _ ∧ (OneClass m ↔ _) ∧
      4^k * b.factorial * count m = m.factorial * count b at ih
    have big : 8 ≤ m+4 := by unfold m; omega
    have c := countClasses big (steps k)
    have u := uniqueness big (steps k)
    have j := factorial big (steps k)
    rw [Nat.add_sub_cancel] at c u j
    rw [show b+4*(k+1) = m+4 by unfold m; omega]
    refine ⟨c.trans ih.1,u.trans ih.2.1,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
    calc
      _ = 4^k * b.factorial * (4 * m.factorial * count (m+4)) := by ring
      _ = (m+4).factorial * (4^k * b.factorial * count m) := by rw [j]; ring
      _ = m.factorial * ((m+4).factorial * count b) := by rw [ih.2.2]; ring

theorem shorter {N b : ℕ} (lo : 8 ≤ N) (h : ∀ n ≥ N, Classified n)
    (hb : N-4 ≤ b) (k : ℕ) :
    numClasses (b+4*k) = numClasses b ∧
    (OneClass (b+4*k) ↔ OneClass b) ∧
    4^k * b.factorial * count (b+4*k) = (b+4*k).factorial * count b :=
  fromBase (by omega) (fun _ => h _ (by omega)) k

#print axioms allArms
#print axioms frontSize
#print axioms makeSize
#print axioms exactOfClassification
#print axioms fromBase
#print axioms shorter

end Paper7Threshold.Ordered
