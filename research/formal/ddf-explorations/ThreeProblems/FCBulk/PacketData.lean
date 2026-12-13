import FCBulk.Packets

/-! Expand compact input data into natural-number literals during elaboration.
The kernel checks the resulting ordinary packets and their integer balance. -/

open Lean Meta Elab Term
namespace ThreeProblems.FCBulk

elab "amounts% " n:num k:num data:num : term => do
  let bits := n.getNat
  let mut raw := data.getNat
  let mut result := 0
  for _ in [:k.getNat] do
    let address := raw % (2^bits)
    let quantity := (raw >>> bits) % 65536
    result := result + (quantity <<< (40*address))
    raw := raw >>> (bits+16)
  if raw != 0 then
    throwError "trailing transfer amounts"
  return mkNatLit result

elab "transfers% " n:num k:num data:num : term => do
  let width := n.getNat
  let mut raw := data.getNat
  let mut moves := #[]
  for _ in [:k.getNat] do
    moves := moves.push (mkNatLit (raw % 2^width))
    raw := raw >>> width
  if raw != 0 then
    throwError "trailing scalar transfers"
  return ← mkListLit (mkConst ``Nat) moves.toList

/-- Store closed mask tables directly as numerals. The metadata equality
checks the masks against their arithmetic definitions. -/
elab "generatorMasks% " n:num m:num data:num : term => do
  let bits := n.getNat
  let rows := m.getNat
  let N := 2^bits
  let mut out := #[]
  for j in [:bits] do
    let mut column := 0
    for a in [:N] do
      if !a.testBit j then
        column := column ||| ((2^40-1) <<< (40*a))
    let mut mask := 0
    let mut gs := data.getNat
    for q in [:rows] do
      if gs.testBit j then
        mask := mask ||| (column <<< (40*N*q))
      gs := gs >>> bits
    out := out.push (mkNatLit mask)
  return ← mkArrayLit (mkConst ``Nat) out.toList

elab "rowAmounts% " n:num m:num bits:num k:num data:num : term => do
  let width := n.getNat
  let slots := m.getNat
  let addressWidth := bits.getNat
  let mut raw := data.getNat
  let mut out := Array.replicate slots 0
  for _ in [:k.getNat] do
    let address := raw % (2^addressWidth)
    let amount := (raw >>> addressWidth) % 65536
    let q := address >>> width
    if q ≥ slots then
      throwError "matrix row outside the generator table"
    out := out.modify q fun s => s + (amount <<< (40*(address % (2^width))))
    raw := raw >>> (addressWidth+16)
  if raw != 0 then
    throwError "trailing row amounts"
  return ← mkArrayLit (mkConst ``Nat) (out.map mkNatLit).toList

end ThreeProblems.FCBulk
