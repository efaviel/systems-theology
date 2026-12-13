import FCNineCover.CutData
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private def activeCodes : Array Nat := #[0,64,80,96,112,128,144,160,176,192,208,224,240,256,336,352,368,400,416,432,720,736,1024,1040,1104,1120,1136,1184,3712,3728,4624,4640,4672,5328,5344,5408,5424,5440,5456,5552,5568,5584,5600,7168,7232,7248,7264,7280,7888,8800,8880,8896,8912,8928,8944,8960,8976,8992,9008,9024,9040,9056,9072,9104,9120,9136,9152,9168,9184,9200,9216,9232,9248,9504,9520,9536,9552,9632,9648,9712,9728,9744,9792,12544,12560,12576,12624,12640,12688,14480,16560,16576,16672,16688,16704,16720,18128,18176,18640,18656,18672,18720,18864,18912,31088,31104,31120,31136,31392,31408,31424,31440,51200,51248,51264,51744,51760,51776,51792,51808,51824,51840,52112,52160,52176,52192,52224,52256,52288,52320,52560,52576,52592,52896,52912,52992,82384,82496,82512,82528,82544,82560,83072,83104,83136,83152,83488,83504,83552,83568,83616,83632,83872,83888,83904,84208,84272,84288,85552,85584,85600,85616,85632,85712,85728,85744,85776,85808,85824,85840,85856,85952,86208,86912,86928,86944,86960,87232,87248,87264,90976,90992,91296,91328,91360,91392,91536,91552,91600,91616,91664,91696,91712,91856,91872,93056,93088,93104,93136,93168,93184,93200,93216,93312,93328,93392,93408,93424,93440,93488,93536,93792,94048,94096,94720,94768,94816,95056,111408,113040,113056,113072,113136,113152,113168,113184,113200,113264,113280,113456,113472,113488,113536,122960,122976,122992,123056,123072,123088,123104,123120,123136,123216,123232,123248,123264,123824,123840,123856,123872,123904,123920,123936,125136,125152,125776,126592,127024,127040]

def activeIndices : List Nat := activeCodes.toList.map (fun z => z/16)

private def accounted (i : Nat) : Bool :=
  (cutWords i).isEmpty || (findCut activeCodes i 16 0 activeCodes.size).isSome

private theorem page0 : NumRange (fun i => accounted i=true) 0 128 := range_of_check (by decide +kernel)

private theorem page1 : NumRange (fun i => accounted i=true) 128 128 := range_of_check (by decide +kernel)

private theorem page2 : NumRange (fun i => accounted i=true) 256 128 := range_of_check (by decide +kernel)

private theorem page3 : NumRange (fun i => accounted i=true) 384 128 := range_of_check (by decide +kernel)

private theorem page4 : NumRange (fun i => accounted i=true) 512 128 := range_of_check (by decide +kernel)

private theorem page5 : NumRange (fun i => accounted i=true) 640 128 := range_of_check (by decide +kernel)

private theorem page6 : NumRange (fun i => accounted i=true) 768 128 := range_of_check (by decide +kernel)

private theorem page7 : NumRange (fun i => accounted i=true) 896 128 := range_of_check (by decide +kernel)

private theorem page8 : NumRange (fun i => accounted i=true) 1024 128 := range_of_check (by decide +kernel)

private theorem page9 : NumRange (fun i => accounted i=true) 1152 128 := range_of_check (by decide +kernel)

private theorem page10 : NumRange (fun i => accounted i=true) 1280 128 := range_of_check (by decide +kernel)

private theorem page11 : NumRange (fun i => accounted i=true) 1408 128 := range_of_check (by decide +kernel)

private theorem page12 : NumRange (fun i => accounted i=true) 1536 128 := range_of_check (by decide +kernel)

private theorem page13 : NumRange (fun i => accounted i=true) 1664 128 := range_of_check (by decide +kernel)

private theorem page14 : NumRange (fun i => accounted i=true) 1792 128 := range_of_check (by decide +kernel)

private theorem page15 : NumRange (fun i => accounted i=true) 1920 128 := range_of_check (by decide +kernel)

private theorem page16 : NumRange (fun i => accounted i=true) 2048 128 := range_of_check (by decide +kernel)

private theorem page17 : NumRange (fun i => accounted i=true) 2176 128 := range_of_check (by decide +kernel)

private theorem page18 : NumRange (fun i => accounted i=true) 2304 128 := range_of_check (by decide +kernel)

private theorem page19 : NumRange (fun i => accounted i=true) 2432 128 := range_of_check (by decide +kernel)

private theorem page20 : NumRange (fun i => accounted i=true) 2560 128 := range_of_check (by decide +kernel)

private theorem page21 : NumRange (fun i => accounted i=true) 2688 128 := range_of_check (by decide +kernel)

private theorem page22 : NumRange (fun i => accounted i=true) 2816 128 := range_of_check (by decide +kernel)

private theorem page23 : NumRange (fun i => accounted i=true) 2944 128 := range_of_check (by decide +kernel)

private theorem page24 : NumRange (fun i => accounted i=true) 3072 128 := range_of_check (by decide +kernel)

private theorem page25 : NumRange (fun i => accounted i=true) 3200 128 := range_of_check (by decide +kernel)

private theorem page26 : NumRange (fun i => accounted i=true) 3328 128 := range_of_check (by decide +kernel)

private theorem page27 : NumRange (fun i => accounted i=true) 3456 128 := range_of_check (by decide +kernel)

private theorem page28 : NumRange (fun i => accounted i=true) 3584 128 := range_of_check (by decide +kernel)

private theorem page29 : NumRange (fun i => accounted i=true) 3712 128 := range_of_check (by decide +kernel)

private theorem page30 : NumRange (fun i => accounted i=true) 3840 128 := range_of_check (by decide +kernel)

private theorem page31 : NumRange (fun i => accounted i=true) 3968 128 := range_of_check (by decide +kernel)

private theorem page32 : NumRange (fun i => accounted i=true) 4096 128 := range_of_check (by decide +kernel)

private theorem page33 : NumRange (fun i => accounted i=true) 4224 128 := range_of_check (by decide +kernel)

private theorem page34 : NumRange (fun i => accounted i=true) 4352 128 := range_of_check (by decide +kernel)

private theorem page35 : NumRange (fun i => accounted i=true) 4480 128 := range_of_check (by decide +kernel)

private theorem page36 : NumRange (fun i => accounted i=true) 4608 128 := range_of_check (by decide +kernel)

private theorem page37 : NumRange (fun i => accounted i=true) 4736 128 := range_of_check (by decide +kernel)

private theorem page38 : NumRange (fun i => accounted i=true) 4864 128 := range_of_check (by decide +kernel)

private theorem page39 : NumRange (fun i => accounted i=true) 4992 128 := range_of_check (by decide +kernel)

private theorem page40 : NumRange (fun i => accounted i=true) 5120 128 := range_of_check (by decide +kernel)

private theorem page41 : NumRange (fun i => accounted i=true) 5248 128 := range_of_check (by decide +kernel)

private theorem page42 : NumRange (fun i => accounted i=true) 5376 128 := range_of_check (by decide +kernel)

private theorem page43 : NumRange (fun i => accounted i=true) 5504 128 := range_of_check (by decide +kernel)

private theorem page44 : NumRange (fun i => accounted i=true) 5632 128 := range_of_check (by decide +kernel)

private theorem page45 : NumRange (fun i => accounted i=true) 5760 128 := range_of_check (by decide +kernel)

private theorem page46 : NumRange (fun i => accounted i=true) 5888 128 := range_of_check (by decide +kernel)

private theorem page47 : NumRange (fun i => accounted i=true) 6016 128 := range_of_check (by decide +kernel)

private theorem page48 : NumRange (fun i => accounted i=true) 6144 128 := range_of_check (by decide +kernel)

private theorem page49 : NumRange (fun i => accounted i=true) 6272 128 := range_of_check (by decide +kernel)

private theorem page50 : NumRange (fun i => accounted i=true) 6400 128 := range_of_check (by decide +kernel)

private theorem page51 : NumRange (fun i => accounted i=true) 6528 128 := range_of_check (by decide +kernel)

private theorem page52 : NumRange (fun i => accounted i=true) 6656 128 := range_of_check (by decide +kernel)

private theorem page53 : NumRange (fun i => accounted i=true) 6784 128 := range_of_check (by decide +kernel)

private theorem page54 : NumRange (fun i => accounted i=true) 6912 128 := range_of_check (by decide +kernel)

private theorem page55 : NumRange (fun i => accounted i=true) 7040 128 := range_of_check (by decide +kernel)

private theorem page56 : NumRange (fun i => accounted i=true) 7168 128 := range_of_check (by decide +kernel)

private theorem page57 : NumRange (fun i => accounted i=true) 7296 128 := range_of_check (by decide +kernel)

private theorem page58 : NumRange (fun i => accounted i=true) 7424 128 := range_of_check (by decide +kernel)

private theorem page59 : NumRange (fun i => accounted i=true) 7552 128 := range_of_check (by decide +kernel)

private theorem page60 : NumRange (fun i => accounted i=true) 7680 128 := range_of_check (by decide +kernel)

private theorem page61 : NumRange (fun i => accounted i=true) 7808 128 := range_of_check (by decide +kernel)

private theorem page62 : NumRange (fun i => accounted i=true) 7936 19 := range_of_check (by decide +kernel)

private theorem allAccounted : NumRange (fun i => accounted i=true) 0 7955 :=
  (((((page0.join (page1.join page2)).join ((page3.join page4).join (page5.join page6))).join (((page7.join page8).join (page9.join page10)).join ((page11.join page12).join (page13.join page14)))).join ((((page15.join page16).join (page17.join page18)).join ((page19.join page20).join (page21.join page22))).join (((page23.join page24).join (page25.join page26)).join ((page27.join page28).join (page29.join page30))))).join (((((page31.join page32).join (page33.join page34)).join ((page35.join page36).join (page37.join page38))).join (((page39.join page40).join (page41.join page42)).join ((page43.join page44).join (page45.join page46)))).join ((((page47.join page48).join (page49.join page50)).join ((page51.join page52).join (page53.join page54))).join (((page55.join page56).join (page57.join page58)).join ((page59.join page60).join (page61.join page62))))))

theorem active_of_word {i w : Nat} (bound : i<7955) (hw : w∈cutWords i) : i∈activeIndices := by
  have h := allAccounted i (by omega) bound
  have ne : (cutWords i).isEmpty=false := Array.isEmpty_eq_false_iff_exists_mem.mpr ⟨w,hw⟩
  simp only [accounted,ne,Bool.false_or] at h
  cases hn : findCut activeCodes i 16 0 activeCodes.size with
  | none => simp [hn] at h
  | some v =>
    obtain ⟨hv,eq⟩ := findCut_mem hn
    exact List.mem_map.mpr ⟨v,by simpa using hv,eq⟩

end ThreeProblems.FCNineCover.Double
