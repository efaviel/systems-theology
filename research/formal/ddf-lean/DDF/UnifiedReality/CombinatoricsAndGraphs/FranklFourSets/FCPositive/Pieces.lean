import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Branching

/-! Checked boundaries allow a large flow proof to be replayed in bounded
pieces. A boundary stores its exact decisions, group and machine state. -/

namespace FCPositive

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

structure Machine (σ U L : Type) where
  N : Nat
  action : Nat → Nat → Nat
  change : Decisions → σ → U → Option σ
  leaf : Decisions → σ → L → Bool
  inside : Nat → σ → σ
  outside : List Nat → σ → σ

def Machine.accept {σ U L} (m : Machine σ U L) :=
  verifyTree m.N m.action m.change m.leaf m.inside m.outside

inductive Piece {σ U L : Type} (m : Machine σ U L) where
  | leaf (l : L)
  | update (u : U) (next : Piece m)
  | split (s : Nat) (inside outside : Piece m)
  | boundary (tree : ProofTree U L) (ctx : Decisions) (group : List Nat) (st : σ)
      (ok : m.accept tree ctx group st = true)

def Piece.full {σ U L} {m : Machine σ U L} : Piece m → ProofTree U L
  | .leaf l => .leaf l
  | .update u t => .update u t.full
  | .split s x y => .split s x.full y.full
  | .boundary t _ _ _ _ => t

def Piece.run {σ U L} [DecidableEq σ] {m : Machine σ U L} :
    Piece m → Decisions → List Nat → σ → Bool
  | .leaf l, ctx, _, st => m.leaf ctx st l
  | .update u t, ctx, group, st =>
    match m.change ctx st u with
    | none => false
    | some st' => t.run ctx group st'
  | .split s x y, ctx, group, st =>
    let o := orbit m.action group s
    decide (s < m.N) &&
      x.run (plus ctx s) (group.filter (fun p => m.action p s == s)) (m.inside s st) &&
      y.run (minus ctx o) (group.filter (keeps m.action o)) (m.outside o st)
  | .boundary _ wantCtx wantGroup wantState _, ctx, group, st =>
    decide (ctx.yes = wantCtx.yes ∧ ctx.no = wantCtx.no ∧ group = wantGroup ∧ st = wantState)

theorem Piece.sound {σ U L} [DecidableEq σ] {m : Machine σ U L}
    (p : Piece m) {ctx : Decisions} {group : List Nat} {st : σ}
    (ok : p.run ctx group st = true) :
    m.accept p.full ctx group st = true := by
  induction p generalizing ctx group st with
  | leaf l => exact ok
  | update u t ih =>
    cases eq : m.change ctx st u with
    | none => simp [Piece.run,eq] at ok
    | some next =>
      simpa [Machine.accept,Piece.full,verifyTree,eq] using
        ih (ctx := ctx) (group := group) (st := next) (by simpa [Piece.run,eq] using ok)
  | split s x y hx hy =>
    simp only [Piece.run, Bool.and_eq_true] at ok
    obtain ⟨⟨hs,hi⟩,ho⟩ := ok
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hs,hx hi⟩,hy ho⟩
  | boundary t c g v proof =>
    obtain ⟨hY,hN,rfl,rfl⟩ :
        ctx.yes=c.yes ∧ ctx.no=c.no ∧ group=g ∧ st=v := of_decide_eq_true ok
    have he : ctx=c := by cases ctx; cases c; simp_all
    exact he ▸ proof

end FCPositive

