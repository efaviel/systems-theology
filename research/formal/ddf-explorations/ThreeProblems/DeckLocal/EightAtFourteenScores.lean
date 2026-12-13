import DeckLocal.EightAtFourteenTable

namespace DeckLocal.EightAtFourteen.Cycle14

open DeckLocal.EightAtSeventeen.Cubic DeckLocal.EightAtSeventeen.Evidence
open DeckLocal.EightAtSeventeen.Cycle (Alias validated group fastStat fast_eq)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def rowMatch (i : ℕ) : Bool := (fastStat (repAt (word i)) == score i) && (decode (score i) == word i)

private theorem row0 : DeckFour.upto 16 (fun j => rowMatch (0+j)) = true := by decide +kernel
private theorem row16 : DeckFour.upto 16 (fun j => rowMatch (16+j)) = true := by decide +kernel
private theorem row32 : DeckFour.upto 16 (fun j => rowMatch (32+j)) = true := by decide +kernel
private theorem row48 : DeckFour.upto 16 (fun j => rowMatch (48+j)) = true := by decide +kernel
private theorem row64 : DeckFour.upto 16 (fun j => rowMatch (64+j)) = true := by decide +kernel
private theorem row80 : DeckFour.upto 16 (fun j => rowMatch (80+j)) = true := by decide +kernel
private theorem row96 : DeckFour.upto 16 (fun j => rowMatch (96+j)) = true := by decide +kernel
private theorem row112 : DeckFour.upto 16 (fun j => rowMatch (112+j)) = true := by decide +kernel
private theorem row128 : DeckFour.upto 16 (fun j => rowMatch (128+j)) = true := by decide +kernel
private theorem row144 : DeckFour.upto 16 (fun j => rowMatch (144+j)) = true := by decide +kernel
private theorem row160 : DeckFour.upto 16 (fun j => rowMatch (160+j)) = true := by decide +kernel
private theorem row176 : DeckFour.upto 16 (fun j => rowMatch (176+j)) = true := by decide +kernel
private theorem row192 : DeckFour.upto 16 (fun j => rowMatch (192+j)) = true := by decide +kernel
private theorem row208 : DeckFour.upto 16 (fun j => rowMatch (208+j)) = true := by decide +kernel
private theorem row224 : DeckFour.upto 16 (fun j => rowMatch (224+j)) = true := by decide +kernel
private theorem row240 : DeckFour.upto 16 (fun j => rowMatch (240+j)) = true := by decide +kernel
private theorem row256 : DeckFour.upto 16 (fun j => rowMatch (256+j)) = true := by decide +kernel
private theorem row272 : DeckFour.upto 16 (fun j => rowMatch (272+j)) = true := by decide +kernel
private theorem row288 : DeckFour.upto 16 (fun j => rowMatch (288+j)) = true := by decide +kernel
private theorem row304 : DeckFour.upto 16 (fun j => rowMatch (304+j)) = true := by decide +kernel
private theorem row320 : DeckFour.upto 16 (fun j => rowMatch (320+j)) = true := by decide +kernel
private theorem row336 : DeckFour.upto 16 (fun j => rowMatch (336+j)) = true := by decide +kernel
private theorem row352 : DeckFour.upto 16 (fun j => rowMatch (352+j)) = true := by decide +kernel
private theorem row368 : DeckFour.upto 16 (fun j => rowMatch (368+j)) = true := by decide +kernel
private theorem row384 : DeckFour.upto 16 (fun j => rowMatch (384+j)) = true := by decide +kernel
private theorem row400 : DeckFour.upto 16 (fun j => rowMatch (400+j)) = true := by decide +kernel
private theorem row416 : DeckFour.upto 16 (fun j => rowMatch (416+j)) = true := by decide +kernel
private theorem row432 : DeckFour.upto 16 (fun j => rowMatch (432+j)) = true := by decide +kernel
private theorem row448 : DeckFour.upto 16 (fun j => rowMatch (448+j)) = true := by decide +kernel

theorem all_words (i : Fin 464) : fastStat (repAt (word i.val)) = score i.val ∧ decode (score i.val) = word i.val := by
  have cap := i.isLt
  have get {lo : ℕ} (cert : DeckFour.upto 16 (fun j => rowMatch (lo+j)) = true) (lb : lo ≤ i.val) (ub : i.val < lo+16) : rowMatch i.val = true := by
    simpa only [Nat.add_sub_of_le lb] using DeckFour.upto_sound cert (⟨i.val-lo,by omega⟩ : Fin 16)
  have ok : rowMatch i.val = true := by
    by_cases h4 : i.val < 224
    · by_cases h6 : i.val < 112
      · by_cases h8 : i.val < 48
        · by_cases h10 : i.val < 16
          · exact get row0 (by omega) (by omega)
          · by_cases h12 : i.val < 32
            · exact get row16 (by omega) (by omega)
            · exact get row32 (by omega) (by omega)
        · by_cases h10 : i.val < 80
          · by_cases h12 : i.val < 64
            · exact get row48 (by omega) (by omega)
            · exact get row64 (by omega) (by omega)
          · by_cases h12 : i.val < 96
            · exact get row80 (by omega) (by omega)
            · exact get row96 (by omega) (by omega)
      · by_cases h8 : i.val < 160
        · by_cases h10 : i.val < 128
          · exact get row112 (by omega) (by omega)
          · by_cases h12 : i.val < 144
            · exact get row128 (by omega) (by omega)
            · exact get row144 (by omega) (by omega)
        · by_cases h10 : i.val < 192
          · by_cases h12 : i.val < 176
            · exact get row160 (by omega) (by omega)
            · exact get row176 (by omega) (by omega)
          · by_cases h12 : i.val < 208
            · exact get row192 (by omega) (by omega)
            · exact get row208 (by omega) (by omega)
    · by_cases h6 : i.val < 336
      · by_cases h8 : i.val < 272
        · by_cases h10 : i.val < 240
          · exact get row224 (by omega) (by omega)
          · by_cases h12 : i.val < 256
            · exact get row240 (by omega) (by omega)
            · exact get row256 (by omega) (by omega)
        · by_cases h10 : i.val < 304
          · by_cases h12 : i.val < 288
            · exact get row272 (by omega) (by omega)
            · exact get row288 (by omega) (by omega)
          · by_cases h12 : i.val < 320
            · exact get row304 (by omega) (by omega)
            · exact get row320 (by omega) (by omega)
      · by_cases h8 : i.val < 400
        · by_cases h10 : i.val < 368
          · by_cases h12 : i.val < 352
            · exact get row336 (by omega) (by omega)
            · exact get row352 (by omega) (by omega)
          · by_cases h12 : i.val < 384
            · exact get row368 (by omega) (by omega)
            · exact get row384 (by omega) (by omega)
        · by_cases h10 : i.val < 432
          · by_cases h12 : i.val < 416
            · exact get row400 (by omega) (by omega)
            · exact get row416 (by omega) (by omega)
          · by_cases h12 : i.val < 448
            · exact get row432 (by omega) (by omega)
            · exact get row448 (by omega) (by omega)
  exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp ok).1,eq_of_beq (Bool.and_eq_true_iff.mp ok).2⟩

#print axioms all_words


end DeckLocal.EightAtFourteen.Cycle14
