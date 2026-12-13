import Core.SeventeenIndecomposable

/-! A smallest chiral obstruction admits neither an ordinal split nor
a nonempty self-dual parallel factor. If its comparability graph is
disconnected, its small side has exactly three or four points. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private theorem dual_small_fin {n : ℕ} (r : Fin n → Fin n → Prop) (irr : ∀ x,¬r x x)
    (cap : n ≤ 2) : Nonempty (r ≃r flipRel r) := by
  interval_cases n
  · exact ⟨RelIso.relIsoOfIsEmpty _ _⟩
  · refine ⟨⟨Equiv.refl _,?_⟩⟩
    intro x y
    obtain rfl := Subsingleton.elim x y
    rfl
  · let swap := Equiv.swap (0 : Fin 2) 1
    refine ⟨⟨swap,?_⟩⟩
    intro x y
    fin_cases x <;> fin_cases y <;> simp [swap,flipRel,irr]

theorem dual_small {V : Type} [Fintype V] (r : V → V → Prop) (irr : ∀ x,¬r x x)
    (cap : Fintype.card V ≤ 2) : Nonempty (r ≃r flipRel r) := by
  let f := (Fintype.equivFin V).symm
  let g : (fun x y => r (f x) (f y)) ≃r r := ⟨f,Iff.rfl⟩
  obtain ⟨e⟩ := dual_small_fin (fun x y => r (f x) (f y)) (fun x => irr (f x)) cap
  exact ⟨g.symm.trans (e.trans (relIsoFlip g))⟩

private theorem reverse_parallel {V : Type} {r : V → V → Prop} {S : Set V}
    (cut : matchesCut False False r S) : matchesCut False False r Sᶜ := by
  intro x hx y hy
  have h := cut y (Classical.byContradiction hy) x hx
  exact ⟨h.2,h.1⟩

/-- Cancellation does not require recognizing the parallel factor in a
different order. The competitor is the time reverse of this very order. -/
theorem peel_parallel {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before]
    (room : 9 ≤ m) (deck : SameDeck P.before (flipRel P.before) 9)
    (ne : ¬Nonempty (P.before ≃r flipRel P.before)) {S : Set (Fin m)}
    (non : S.Nonempty) (cut : matchesCut False False P.before S)
    (self : Nonempty (restrict P.before S ≃r flipRel (restrict P.before S))) :
    ∃ d,9 ≤ d ∧ d < m ∧ ChiralNine d := by
  classical
  have other : matchesCut False False (flipRel P.before) S := fun x hx y hy =>
    ⟨(cut x hx y hy).2,(cut x hx y hy).1⟩
  let d := Sᶜ.ncard
  let f : Fin d ≃ ↥(Sᶜ : Set _) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Set.fintypeCard_eq_ncard])
  let R := reindexRestriction P f
  let g : R.before ≃r restrict P.before Sᶜ := ⟨f,Iff.rfl⟩
  have counts := counts_congr g.symm (relIsoFlip g.symm) (strip_common cut other self.some (counts_of_raw_deck deck room))
  have no : ¬Nonempty (R.before ≃r flipRel R.before) := by
    rintro ⟨q⟩
    exact ne (glue_iso cut other self.some (g.symm.trans (q.trans (relIsoFlip g))))
  have full : 9 < d := by
    by_contra! le
    exact no (reconstruct_full counts (by simpa using le) rfl)
  have total := S.ncard_add_ncard_compl
  rw [Nat.card_fin] at total
  have pos := (Set.ncard_pos (Set.toFinite _)).mpr non
  exact ⟨d,full.le,by dsimp [d]; omega,R,inferInstance,raw_deck_of_counts counts le_rfl,no⟩

private theorem inner_parallel {A : Type} {r : A → A → Prop} {S : Set A} {T : Set S}
    (cut : matchesCut False False r S) (h : matchesCut False False (restrict r S) T) :
    matchesCut False False r (Subtype.val '' T) := by
  rintro _ ⟨x,hx,rfl⟩ y hy
  by_cases ys : y∈S
  · exact h x hx ⟨y,ys⟩ (fun e => hy ⟨⟨y,ys⟩,e,rfl⟩)
  · exact cut x.1 x.2 y ys

/-- The definition retains the raw directed deck, so a witness produces
an actual bounded collision through the connected construction. -/
def ReducedChiral (m : ℕ) : Prop := ∃ (P : CausalSet (Fin m)) (_ : DecidableRel P.before),
  SameDeck P.before (flipRel P.before) 9 ∧ ¬Nonempty (P.before ≃r flipRel P.before) ∧
  Connected (incomparable P.before) ∧
  (∀ S : Set (Fin m), S.Nonempty → matchesCut False False P.before S →
    ¬Nonempty (restrict P.before S ≃r flipRel (restrict P.before S))) ∧
  (Connected P.before ∨ ∃ S,IsComponent P.before S ∧ IsComponent P.before Sᶜ ∧
    10 ≤ S.ncard ∧ 3 ≤ Sᶜ.ncard ∧ Sᶜ.ncard ≤ 4)

theorem minimal_chiral {m : ℕ} (room : 9 ≤ m) (limit : m ≤ 14) (w : ChiralNine m)
    (least : ∀ d,9 ≤ d → d < m → ¬ChiralNine d) : ReducedChiral m := by
  classical
  obtain ⟨t,lo,hi,P,dp,deck,ne,ord⟩ := chiral_reduction room limit w
  have eq : t=m := hi.eq_of_not_lt (fun h => least t lo h ⟨P,dp,deck,ne⟩)
  subst t
  have ruled (S : Set (Fin m)) (non : S.Nonempty) (cut : matchesCut False False P.before S) :
      ¬Nonempty (restrict P.before S ≃r flipRel (restrict P.before S)) := by
    intro self
    obtain ⟨d,h,lt,rest⟩ := peel_parallel P room deck ne non cut self
    exact least d h lt rest
  refine ⟨P,dp,deck,ne,ord,ruled,?_⟩
  by_cases connected : Connected P.before
  · exact .inl connected
  right
  have big : ∃ S, IsComponent P.before S ∧ 9 < S.ncard := by
    by_contra! small
    exact ne (reconstruct_half (counts_of_raw_deck deck room) rfl (by rw [Nat.card_fin]; omega) small)
  obtain ⟨S,cs,large⟩ := big
  have proper : S ≠ Set.univ := by
    rintro rfl
    exact connected (connected_iso (show restrict P.before Set.univ ≃r P.before from ⟨Equiv.Set.univ _,Iff.rfl⟩) cs.1)
  have non := Set.nonempty_compl.mpr proper
  have cut := reverse_parallel cs.2
  have sizeable (T : Set (Fin m)) (nt : T.Nonempty) (ct : matchesCut False False P.before T) : 3 ≤ T.ncard := by
    by_contra! tiny
    apply ruled T nt ct
    exact dual_small _ (fun x => P.irrefl x.1) (by rw [Set.fintypeCard_eq_ncard]; omega)
  have lower := sizeable _ non cut
  have total := S.ncard_add_ncard_compl
  rw [Nat.card_fin] at total
  refine ⟨S,cs,⟨?_,cut⟩,large,lower,by omega⟩
  let : Nonempty ↥(Sᶜ : Set _) := non.to_subtype
  obtain ⟨U,cu,mx⟩ := exists_largest (restrict P.before Sᶜ)
  by_cases whole : U=Set.univ
  · subst U
    exact connected_iso (show restrict (restrict P.before Sᶜ) Set.univ ≃r restrict P.before Sᶜ from ⟨Equiv.Set.univ _,Iff.rfl⟩) cu
  have within (T : Set ↥(Sᶜ : Set _)) (nt : T.Nonempty) (ct : matchesCut False False (restrict P.before Sᶜ) T) : 3 ≤ T.ncard := by
    have h := sizeable _ (nt.image Subtype.val) (inner_parallel cut ct)
    rwa [Set.ncard_image_of_injective T Subtype.val_injective] at h
  have hc := largest_cut cu mx
  have lh := within U (Set.nonempty_coe_sort.mp cu.1) hc
  have rh := within Uᶜ (Set.nonempty_compl.mpr whole) (reverse_parallel hc)
  have sum := U.ncard_add_ncard_compl
  change U.ncard+Uᶜ.ncard=Sᶜ.ncard at sum
  omega

theorem reduced_seventeen_iff :
    17∈CollisionSizes 9 ↔
    (∃ n,12 ≤ n ∧ n ≤ 17 ∧ IndecomposablePair n) ∨ (∃ d,10 ≤ d ∧ d ≤ 14 ∧ ReducedChiral d) := by
  rw [seventeen_iff]
  apply or_congr_right
  constructor
  · rintro ⟨m,lo,hi,w⟩
    let E := {t : ℕ | 9 ≤ t ∧ ChiralNine t}
    have existsE : E.Nonempty := ⟨m,lo,w⟩
    have here := Nat.sInf_mem existsE
    obtain ⟨room,chiral⟩ := here
    have lim : sInf E ≤ m := Nat.sInf_le (show m∈E from ⟨lo,w⟩)
    have lower : 9 < sInf E := by
      by_contra! le
      obtain ⟨P,dp,deck,ne⟩ := chiral
      exact ne (reconstruct_full (counts_of_raw_deck deck room) (by simpa using le) rfl)
    refine ⟨_,lower,lim.trans hi,minimal_chiral room (lim.trans hi) chiral ?_⟩
    intro d hd lt wd
    exact (not_lt_of_ge (Nat.sInf_le (show d∈E from ⟨hd,wd⟩))) lt
  · rintro ⟨d,lo,hi,P,dp,deck,ne,_⟩
    exact ⟨d,by omega,hi,P,dp,deck,ne⟩

#print axioms peel_parallel
#print axioms minimal_chiral
#print axioms reduced_seventeen_iff

end
end ThreeProblems.Core.OrdinalBlocks
