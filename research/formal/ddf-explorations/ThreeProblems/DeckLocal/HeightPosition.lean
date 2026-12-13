import DeckLocal.HeightSpan

/-! Joint degree points in general position give a nine-event reconstruction
criterion at both orders 16 and 17. -/

namespace DeckLocal.Height

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def middle {n : ℕ} (P : BoundedCausalSet (Fin n)) : Finset (Fin n) := (univ.erase P.bot).erase P.top
def middleColors {n : ℕ} (P : BoundedCausalSet (Fin n)) [DecidableRel P.before] : Finset Degree :=
  (middle P).image (label P.before)

private theorem old_ends {n : ℕ} (P : BoundedCausalSet (Fin n)) [DecidableRel P.before] (v : Fin n × Fin n)
    (h : v∈unresolved P.before) : v.1∈middle P ∧ v.2∈middle P := by
  classical
  have amb := (mem_unresolved _).mp h
  have fullBot : FullFuture P.before P.bot := (fullFuture_iff P.irrefl P.trans).mpr (fun x hx =>
    P.bot_before x (fun eqn => (lt_irrefl _) (eqn ▸ hx.1)))
  have fullTop : FullPast P.before P.top := (fullPast_iff P.irrefl P.trans).mpr (fun x hx =>
    P.before_top x (fun eqn => (lt_irrefl _) (eqn ▸ hx.1)))
  have noAfter (x : Fin n) : ¬P.before P.top x := by
    by_cases eqn : x=P.top
    · exact eqn ▸ P.irrefl P.top
    · exact fun h => P.asymm h (P.before_top x eqn)
  have noBefore (x : Fin n) : ¬P.before x P.bot := by
    by_cases eqn : x=P.bot
    · exact eqn ▸ P.irrefl P.bot
    · exact fun h => P.asymm h (P.bot_before x eqn)
  have botZero : inDeg P.before P.bot=0 := by simp [inDeg,noBefore]
  have topZero : outDeg P.before P.top=0 := by simp [outDeg,noAfter]
  have out := amb.1.1
  have ins := amb.1.2
  change outDeg P.before v.2<outDeg P.before v.1 at out
  change inDeg P.before v.1 < inDeg P.before v.2 at ins
  have xt : v.1≠P.top := fun eqn => by rw [eqn,topZero] at out; omega
  have xb : v.1≠P.bot := fun eqn => amb.2.1 (eqn ▸ fullBot)
  have yt : v.2≠P.top := fun eqn => amb.2.2.1 (eqn ▸ fullTop)
  have yb : v.2≠P.bot := fun eqn => by rw [eqn,botZero] at ins; omega
  simp [middle,xt,xb,yt,yb]

theorem palette_size {n : ℕ} (P : BoundedCausalSet (Fin n)) [DecidableRel P.before]
    (hn : 2≤n) : (middleColors P).card+2≤n := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have ne := P.bot_ne_top_of_nontrivial (exists_ne P.bot)
  have top : P.top∈univ.erase P.bot := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have z := card_image_le (s:=middle P) (f:=label P.before)
  have one := card_erase_add_one top
  have two := card_erase_add_one (mem_univ P.bot)
  change (middleColors P).card≤(univ.erase P.bot |>.erase P.top).card at z
  simp only [card_univ,Fintype.card_fin] at two
  omega

def orderedCode (n : ℕ) (p : Degree) := p.1+(n+1)*p.2

theorem ordered_metadata {n : ℕ} (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] :
    (∀ v∈unresolved A.before,(key A.before v).1∈middleColors A ∧ (key A.before v).2∈middleColors A) ∧
    Set.InjOn (orderedCode n) ↑(middleColors A) ∧
    ∀ v∈unresolved A.before,orderedCode n (key A.before v).1<orderedCode n (key A.before v).2 := by
  classical
  let S := middleColors A
  have keys (v : Fin n × Fin n) (hv : v∈unresolved A.before) :
      (key A.before v).1∈S ∧ (key A.before v).2∈S :=
    ⟨mem_image_of_mem _ (old_ends A v hv).1,mem_image_of_mem _ (old_ends A v hv).2⟩
  have small (p : Degree) (hp : p∈S) : p.1<n+1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    have h := card_le_univ (univ.filter (A.before x))
    simpa only [Fintype.card_fin,label,outDeg,Nat.lt_succ_iff] using h
  have inject : Set.InjOn (orderedCode n) ↑S := by
    intro u hu v hv eqn
    change u.1+(n+1)*u.2=v.1+(n+1)*v.2 at eqn
    have first := congrArg (·%(n+1)) eqn
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small _ hu),Nat.mod_eq_of_lt (small _ hv)] at first
    rw [first] at eqn
    exact Prod.ext first (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (Nat.add_left_cancel eqn))
  have ord (v : Fin n × Fin n) (hv : v∈unresolved A.before) :
      orderedCode n (key A.before v).1<orderedCode n (key A.before v).2 := by
    let p := (key A.before v).1
    let q := (key A.before v).2
    have h : p.2<q.2 := ((mem_unresolved _).mp hv).1.2
    have left := small p (keys v hv).1
    change p.1+(n+1)*p.2<q.1+(n+1)*q.2
    calc
      _ < (n+1)+(n+1)*p.2 := Nat.add_lt_add_right left _
      _ = (n+1)*(p.2+1) := by ring
      _ ≤ (n+1)*q.2 := Nat.mul_le_mul_left _ h
      _ ≤ _ := Nat.le_add_left _ _
  exact ⟨keys,inject,ord⟩

theorem position_from_windows {n k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (deck : SameDeck A.before B.before k)
    (hkn : k≤n) (hn : 0<n) (one : UniformClasses A.before)
    (windows : ∀ v∈unresolved A.before,
      ∀ (_ : (key A.before v).1∈middleColors A) (_ : (key A.before v).2∈middleColors A),
      orderedCode n (key A.before v).1<orderedCode n (key A.before v).2 →
        WindowCertificate (middleColors A) (orderedCode n) k (key A.before v)) :
    Nonempty (A.before ≃r B.before) := by
  let S := middleColors A
  obtain ⟨keys,inject,ord⟩ := ordered_metadata A
  exact reconstruct_by_windows A B profile (momentData_of_sameDeck deck hkn hn) one S
    (orderedCode n) keys inject ord (fun v hv => windows v hv (keys v hv).1 (keys v hv).2 (ord v hv))
theorem position_reconstruct {n k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (deck : SameDeck A.before B.before k)
    (hkn : k≤n) (hn : 2≤n) (room : n+1≤2*k)
    (gp : NoThreeCollinear (middleColors A)) (one : UniformClasses A.before) : Nonempty (A.before ≃r B.before) := by
  apply position_from_windows A B profile deck hkn (by omega) one
  intro v hv hp hq ord
  have budget := palette_size A hn
  exact no_three_window (middleColors A) (orderedCode n) k _ _ hp hq ord gp (by omega)

theorem nine_general_position {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n) (upper : n≤17)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (gp : NoThreeCollinear (middleColors A)) (one : UniformClasses A.before) : Nonempty (A.before ≃r B.before) :=
  position_reconstruct A B five.2.2.2.1 deck hn (by omega) (by omega) gp one

theorem nine_injective_position {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n) (upper : n≤17)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (gp : NoThreeCollinear (middleColors A)) (distinct : Set.InjOn (label A.before) ↑(middle A)) :
    Nonempty (A.before ≃r B.before) := by
  apply nine_general_position A B hn upper five deck gp
  intro v hv w hw eqn
  obtain ⟨vx,vy⟩ := old_ends A v hv
  obtain ⟨wx,wy⟩ := old_ends A w hw
  have eq : v=w := Prod.ext (distinct vx wx (congrArg Prod.fst eqn)) (distinct vy wy (congrArg Prod.snd eqn))
  rw [eq]

#print axioms position_reconstruct
#print axioms nine_general_position
#print axioms nine_injective_position

end DeckLocal.Height

