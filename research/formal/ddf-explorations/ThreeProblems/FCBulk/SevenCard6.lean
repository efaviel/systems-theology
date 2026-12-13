import FCBulk.SevenRows04
import FCBulk.SevenRows05
import FCBulk.SevenRows06
import FCBulk.SevenRows07
import FCBulk.SevenRows08
import FCBulk.SevenRows09
import FCBulk.SevenRows10
import FCBulk.SevenRows11
import FCBulk.SevenRows12
import FCBulk.SevenRows13
import FCBulk.SevenRows14
import FCBulk.SevenRows15
import FCDual.WeightCase0001
import FCBulk.Subject0002
import FCExact.SevenData

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def part0 : List (List Nat) := [_root_.FCDual.WeightCase0001.generators,_root_.FCBulk.Subject0002.generators,_root_.FCBulk.Checked0004.generators,_root_.FCBulk.Checked0005.generators,_root_.FCBulk.Checked0009.generators,_root_.FCBulk.Checked0010.generators,_root_.FCBulk.Checked0011.generators,_root_.FCBulk.Checked0012.generators,_root_.FCBulk.Checked0015.generators,_root_.FCBulk.Checked0017.generators,_root_.FCBulk.Checked0018.generators,_root_.FCBulk.Checked0019.generators,_root_.FCBulk.Checked0020.generators,_root_.FCBulk.Checked0021.generators,_root_.FCBulk.Checked0022.generators,_root_.FCBulk.Checked0023.generators]

private theorem part0_ok (A : List Nat) (h : A ∈ part0) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCDual.WeightCase0001.positive
  · exact _root_.FCBulk.Subject0002.positive
  · exact _root_.FCBulk.Checked0004.positive
  · exact _root_.FCBulk.Checked0005.positive
  · exact _root_.FCBulk.Checked0009.positive
  · exact _root_.FCBulk.Checked0010.positive
  · exact _root_.FCBulk.Checked0011.positive
  · exact _root_.FCBulk.Checked0012.positive
  · exact _root_.FCBulk.Checked0015.positive
  · exact _root_.FCBulk.Checked0017.positive
  · exact _root_.FCBulk.Checked0018.positive
  · exact _root_.FCBulk.Checked0019.positive
  · exact _root_.FCBulk.Checked0020.positive
  · exact _root_.FCBulk.Checked0021.positive
  · exact _root_.FCBulk.Checked0022.positive
  · exact _root_.FCBulk.Checked0023.positive

private def part1 : List (List Nat) := [_root_.FCBulk.Checked0024.generators,_root_.FCBulk.Checked0025.generators,_root_.FCBulk.Checked0027.generators,_root_.FCBulk.Checked0030.generators,_root_.FCBulk.Checked0031.generators,_root_.FCBulk.Checked0032.generators,_root_.FCBulk.Checked0033.generators,_root_.FCBulk.Checked0034.generators,_root_.FCBulk.Checked0035.generators,_root_.FCBulk.Checked0036.generators,_root_.FCBulk.Checked0037.generators,_root_.FCBulk.Checked0038.generators,_root_.FCBulk.Checked0039.generators,_root_.FCBulk.Checked0040.generators,_root_.FCBulk.Checked0041.generators,_root_.FCBulk.Checked0043.generators]

private theorem part1_ok (A : List Nat) (h : A ∈ part1) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0024.positive
  · exact _root_.FCBulk.Checked0025.positive
  · exact _root_.FCBulk.Checked0027.positive
  · exact _root_.FCBulk.Checked0030.positive
  · exact _root_.FCBulk.Checked0031.positive
  · exact _root_.FCBulk.Checked0032.positive
  · exact _root_.FCBulk.Checked0033.positive
  · exact _root_.FCBulk.Checked0034.positive
  · exact _root_.FCBulk.Checked0035.positive
  · exact _root_.FCBulk.Checked0036.positive
  · exact _root_.FCBulk.Checked0037.positive
  · exact _root_.FCBulk.Checked0038.positive
  · exact _root_.FCBulk.Checked0039.positive
  · exact _root_.FCBulk.Checked0040.positive
  · exact _root_.FCBulk.Checked0041.positive
  · exact _root_.FCBulk.Checked0043.positive

private def part2 : List (List Nat) := [_root_.FCBulk.Checked0044.generators,_root_.FCBulk.Checked0045.generators,_root_.FCBulk.Checked0046.generators,_root_.FCBulk.Checked0047.generators,_root_.FCBulk.Checked0048.generators,_root_.FCBulk.Checked0050.generators,_root_.FCBulk.Checked0051.generators,_root_.FCBulk.Checked0052.generators,_root_.FCBulk.Checked0053.generators,_root_.FCBulk.Checked0054.generators,_root_.FCBulk.Checked0055.generators,_root_.FCBulk.Checked0056.generators,_root_.FCBulk.Checked0057.generators,_root_.FCBulk.Checked0058.generators,_root_.FCBulk.Checked0059.generators,_root_.FCBulk.Checked0061.generators]

private theorem part2_ok (A : List Nat) (h : A ∈ part2) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0044.positive
  · exact _root_.FCBulk.Checked0045.positive
  · exact _root_.FCBulk.Checked0046.positive
  · exact _root_.FCBulk.Checked0047.positive
  · exact _root_.FCBulk.Checked0048.positive
  · exact _root_.FCBulk.Checked0050.positive
  · exact _root_.FCBulk.Checked0051.positive
  · exact _root_.FCBulk.Checked0052.positive
  · exact _root_.FCBulk.Checked0053.positive
  · exact _root_.FCBulk.Checked0054.positive
  · exact _root_.FCBulk.Checked0055.positive
  · exact _root_.FCBulk.Checked0056.positive
  · exact _root_.FCBulk.Checked0057.positive
  · exact _root_.FCBulk.Checked0058.positive
  · exact _root_.FCBulk.Checked0059.positive
  · exact _root_.FCBulk.Checked0061.positive

private def part3 : List (List Nat) := [_root_.FCBulk.Checked0062.generators,_root_.FCBulk.Checked0063.generators,_root_.FCBulk.Checked0064.generators,_root_.FCBulk.Checked0065.generators,_root_.FCBulk.Checked0066.generators,_root_.FCBulk.Checked0067.generators,_root_.FCBulk.Checked0068.generators,_root_.FCBulk.Checked0069.generators,_root_.FCBulk.Checked0070.generators,_root_.FCBulk.Checked0071.generators,_root_.FCBulk.Checked0072.generators,_root_.FCBulk.Checked0073.generators,_root_.FCBulk.Checked0074.generators,_root_.FCBulk.Checked0075.generators,_root_.FCBulk.Checked0076.generators,_root_.FCBulk.Checked0077.generators]

private theorem part3_ok (A : List Nat) (h : A ∈ part3) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0062.positive
  · exact _root_.FCBulk.Checked0063.positive
  · exact _root_.FCBulk.Checked0064.positive
  · exact _root_.FCBulk.Checked0065.positive
  · exact _root_.FCBulk.Checked0066.positive
  · exact _root_.FCBulk.Checked0067.positive
  · exact _root_.FCBulk.Checked0068.positive
  · exact _root_.FCBulk.Checked0069.positive
  · exact _root_.FCBulk.Checked0070.positive
  · exact _root_.FCBulk.Checked0071.positive
  · exact _root_.FCBulk.Checked0072.positive
  · exact _root_.FCBulk.Checked0073.positive
  · exact _root_.FCBulk.Checked0074.positive
  · exact _root_.FCBulk.Checked0075.positive
  · exact _root_.FCBulk.Checked0076.positive
  · exact _root_.FCBulk.Checked0077.positive

private def part4 : List (List Nat) := [_root_.FCBulk.Checked0078.generators,_root_.FCBulk.Checked0079.generators,_root_.FCBulk.Checked0080.generators,_root_.FCBulk.Checked0081.generators,_root_.FCBulk.Checked0082.generators,_root_.FCBulk.Checked0083.generators,_root_.FCBulk.Checked0084.generators,_root_.FCBulk.Checked0085.generators,_root_.FCBulk.Checked0086.generators,_root_.FCBulk.Checked0087.generators,_root_.FCBulk.Checked0088.generators,_root_.FCBulk.Checked0089.generators,_root_.FCBulk.Checked0090.generators,_root_.FCBulk.Checked0091.generators,_root_.FCBulk.Checked0092.generators,_root_.FCBulk.Checked0093.generators]

private theorem part4_ok (A : List Nat) (h : A ∈ part4) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0078.positive
  · exact _root_.FCBulk.Checked0079.positive
  · exact _root_.FCBulk.Checked0080.positive
  · exact _root_.FCBulk.Checked0081.positive
  · exact _root_.FCBulk.Checked0082.positive
  · exact _root_.FCBulk.Checked0083.positive
  · exact _root_.FCBulk.Checked0084.positive
  · exact _root_.FCBulk.Checked0085.positive
  · exact _root_.FCBulk.Checked0086.positive
  · exact _root_.FCBulk.Checked0087.positive
  · exact _root_.FCBulk.Checked0088.positive
  · exact _root_.FCBulk.Checked0089.positive
  · exact _root_.FCBulk.Checked0090.positive
  · exact _root_.FCBulk.Checked0091.positive
  · exact _root_.FCBulk.Checked0092.positive
  · exact _root_.FCBulk.Checked0093.positive

private def part5 : List (List Nat) := [_root_.FCBulk.Checked0094.generators,_root_.FCBulk.Checked0095.generators,_root_.FCBulk.Checked0096.generators,_root_.FCBulk.Checked0097.generators,_root_.FCBulk.Checked0098.generators,_root_.FCBulk.Checked0099.generators,_root_.FCBulk.Checked0100.generators,_root_.FCBulk.Checked0101.generators,_root_.FCBulk.Checked0102.generators,_root_.FCBulk.Checked0103.generators,_root_.FCBulk.Checked0104.generators,_root_.FCBulk.Checked0105.generators,_root_.FCBulk.Checked0106.generators,_root_.FCBulk.Checked0107.generators,_root_.FCBulk.Checked0108.generators,_root_.FCBulk.Checked0109.generators]

private theorem part5_ok (A : List Nat) (h : A ∈ part5) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0094.positive
  · exact _root_.FCBulk.Checked0095.positive
  · exact _root_.FCBulk.Checked0096.positive
  · exact _root_.FCBulk.Checked0097.positive
  · exact _root_.FCBulk.Checked0098.positive
  · exact _root_.FCBulk.Checked0099.positive
  · exact _root_.FCBulk.Checked0100.positive
  · exact _root_.FCBulk.Checked0101.positive
  · exact _root_.FCBulk.Checked0102.positive
  · exact _root_.FCBulk.Checked0103.positive
  · exact _root_.FCBulk.Checked0104.positive
  · exact _root_.FCBulk.Checked0105.positive
  · exact _root_.FCBulk.Checked0106.positive
  · exact _root_.FCBulk.Checked0107.positive
  · exact _root_.FCBulk.Checked0108.positive
  · exact _root_.FCBulk.Checked0109.positive

private def part6 : List (List Nat) := [_root_.FCBulk.Checked0110.generators,_root_.FCBulk.Checked0111.generators,_root_.FCBulk.Checked0112.generators,_root_.FCBulk.Checked0114.generators,_root_.FCBulk.Checked0115.generators,_root_.FCBulk.Checked0116.generators,_root_.FCBulk.Checked0117.generators,_root_.FCBulk.Checked0118.generators,_root_.FCBulk.Checked0119.generators,_root_.FCBulk.Checked0120.generators,_root_.FCBulk.Checked0121.generators,_root_.FCBulk.Checked0122.generators,_root_.FCBulk.Checked0123.generators,_root_.FCBulk.Checked0124.generators,_root_.FCBulk.Checked0125.generators,_root_.FCBulk.Checked0126.generators]

private theorem part6_ok (A : List Nat) (h : A ∈ part6) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0110.positive
  · exact _root_.FCBulk.Checked0111.positive
  · exact _root_.FCBulk.Checked0112.positive
  · exact _root_.FCBulk.Checked0114.positive
  · exact _root_.FCBulk.Checked0115.positive
  · exact _root_.FCBulk.Checked0116.positive
  · exact _root_.FCBulk.Checked0117.positive
  · exact _root_.FCBulk.Checked0118.positive
  · exact _root_.FCBulk.Checked0119.positive
  · exact _root_.FCBulk.Checked0120.positive
  · exact _root_.FCBulk.Checked0121.positive
  · exact _root_.FCBulk.Checked0122.positive
  · exact _root_.FCBulk.Checked0123.positive
  · exact _root_.FCBulk.Checked0124.positive
  · exact _root_.FCBulk.Checked0125.positive
  · exact _root_.FCBulk.Checked0126.positive

private def part7 : List (List Nat) := [_root_.FCBulk.Checked0127.generators,_root_.FCBulk.Checked0128.generators,_root_.FCBulk.Checked0129.generators,_root_.FCBulk.Checked0130.generators,_root_.FCBulk.Checked0131.generators,_root_.FCBulk.Checked0132.generators,_root_.FCBulk.Checked0134.generators,_root_.FCBulk.Checked0135.generators,_root_.FCBulk.Checked0137.generators,_root_.FCBulk.Checked0138.generators,_root_.FCBulk.Checked0139.generators,_root_.FCBulk.Checked0140.generators,_root_.FCBulk.Checked0141.generators,_root_.FCBulk.Checked0142.generators,_root_.FCBulk.Checked0143.generators,_root_.FCBulk.Checked0144.generators]

private theorem part7_ok (A : List Nat) (h : A ∈ part7) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0127.positive
  · exact _root_.FCBulk.Checked0128.positive
  · exact _root_.FCBulk.Checked0129.positive
  · exact _root_.FCBulk.Checked0130.positive
  · exact _root_.FCBulk.Checked0131.positive
  · exact _root_.FCBulk.Checked0132.positive
  · exact _root_.FCBulk.Checked0134.positive
  · exact _root_.FCBulk.Checked0135.positive
  · exact _root_.FCBulk.Checked0137.positive
  · exact _root_.FCBulk.Checked0138.positive
  · exact _root_.FCBulk.Checked0139.positive
  · exact _root_.FCBulk.Checked0140.positive
  · exact _root_.FCBulk.Checked0141.positive
  · exact _root_.FCBulk.Checked0142.positive
  · exact _root_.FCBulk.Checked0143.positive
  · exact _root_.FCBulk.Checked0144.positive

private def part8 : List (List Nat) := [_root_.FCBulk.Checked0145.generators,_root_.FCBulk.Checked0146.generators,_root_.FCBulk.Checked0147.generators,_root_.FCBulk.Checked0148.generators,_root_.FCBulk.Checked0150.generators,_root_.FCBulk.Checked0152.generators,_root_.FCBulk.Checked0153.generators,_root_.FCBulk.Checked0154.generators,_root_.FCBulk.Checked0155.generators,_root_.FCBulk.Checked0156.generators,_root_.FCBulk.Checked0157.generators,_root_.FCBulk.Checked0158.generators,_root_.FCBulk.Checked0159.generators,_root_.FCBulk.Checked0160.generators,_root_.FCBulk.Checked0162.generators,_root_.FCBulk.Checked0163.generators]

private theorem part8_ok (A : List Nat) (h : A ∈ part8) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0145.positive
  · exact _root_.FCBulk.Checked0146.positive
  · exact _root_.FCBulk.Checked0147.positive
  · exact _root_.FCBulk.Checked0148.positive
  · exact _root_.FCBulk.Checked0150.positive
  · exact _root_.FCBulk.Checked0152.positive
  · exact _root_.FCBulk.Checked0153.positive
  · exact _root_.FCBulk.Checked0154.positive
  · exact _root_.FCBulk.Checked0155.positive
  · exact _root_.FCBulk.Checked0156.positive
  · exact _root_.FCBulk.Checked0157.positive
  · exact _root_.FCBulk.Checked0158.positive
  · exact _root_.FCBulk.Checked0159.positive
  · exact _root_.FCBulk.Checked0160.positive
  · exact _root_.FCBulk.Checked0162.positive
  · exact _root_.FCBulk.Checked0163.positive

private def part9 : List (List Nat) := [_root_.FCBulk.Checked0164.generators,_root_.FCBulk.Checked0165.generators,_root_.FCBulk.Checked0166.generators,_root_.FCBulk.Checked0167.generators,_root_.FCBulk.Checked0168.generators,_root_.FCBulk.Checked0169.generators,_root_.FCBulk.Checked0170.generators,_root_.FCBulk.Checked0171.generators,_root_.FCBulk.Checked0172.generators,_root_.FCBulk.Checked0173.generators,_root_.FCBulk.Checked0174.generators,_root_.FCBulk.Checked0175.generators,_root_.FCBulk.Checked0176.generators,_root_.FCBulk.Checked0177.generators,_root_.FCBulk.Checked0178.generators,_root_.FCBulk.Checked0179.generators]

private theorem part9_ok (A : List Nat) (h : A ∈ part9) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0164.positive
  · exact _root_.FCBulk.Checked0165.positive
  · exact _root_.FCBulk.Checked0166.positive
  · exact _root_.FCBulk.Checked0167.positive
  · exact _root_.FCBulk.Checked0168.positive
  · exact _root_.FCBulk.Checked0169.positive
  · exact _root_.FCBulk.Checked0170.positive
  · exact _root_.FCBulk.Checked0171.positive
  · exact _root_.FCBulk.Checked0172.positive
  · exact _root_.FCBulk.Checked0173.positive
  · exact _root_.FCBulk.Checked0174.positive
  · exact _root_.FCBulk.Checked0175.positive
  · exact _root_.FCBulk.Checked0176.positive
  · exact _root_.FCBulk.Checked0177.positive
  · exact _root_.FCBulk.Checked0178.positive
  · exact _root_.FCBulk.Checked0179.positive

private def part10 : List (List Nat) := [_root_.FCBulk.Checked0180.generators,_root_.FCBulk.Checked0181.generators,_root_.FCBulk.Checked0183.generators,_root_.FCBulk.Checked0184.generators,_root_.FCBulk.Checked0185.generators,_root_.FCBulk.Checked0186.generators,_root_.FCBulk.Checked0187.generators,_root_.FCBulk.Checked0188.generators,_root_.FCBulk.Checked0189.generators,_root_.FCBulk.Checked0190.generators,_root_.FCBulk.Checked0191.generators,_root_.FCBulk.Checked0192.generators,_root_.FCBulk.Checked0193.generators,_root_.FCBulk.Checked0194.generators,_root_.FCBulk.Checked0195.generators,_root_.FCBulk.Checked0196.generators]

private theorem part10_ok (A : List Nat) (h : A ∈ part10) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0180.positive
  · exact _root_.FCBulk.Checked0181.positive
  · exact _root_.FCBulk.Checked0183.positive
  · exact _root_.FCBulk.Checked0184.positive
  · exact _root_.FCBulk.Checked0185.positive
  · exact _root_.FCBulk.Checked0186.positive
  · exact _root_.FCBulk.Checked0187.positive
  · exact _root_.FCBulk.Checked0188.positive
  · exact _root_.FCBulk.Checked0189.positive
  · exact _root_.FCBulk.Checked0190.positive
  · exact _root_.FCBulk.Checked0191.positive
  · exact _root_.FCBulk.Checked0192.positive
  · exact _root_.FCBulk.Checked0193.positive
  · exact _root_.FCBulk.Checked0194.positive
  · exact _root_.FCBulk.Checked0195.positive
  · exact _root_.FCBulk.Checked0196.positive

private def part11 : List (List Nat) := [_root_.FCBulk.Checked0197.generators,_root_.FCBulk.Checked0198.generators,_root_.FCBulk.Checked0200.generators,_root_.FCBulk.Checked0201.generators,_root_.FCBulk.Checked0202.generators,_root_.FCBulk.Checked0203.generators,_root_.FCBulk.Checked0204.generators,_root_.FCBulk.Checked0205.generators,_root_.FCBulk.Checked0206.generators,_root_.FCBulk.Checked0208.generators,_root_.FCBulk.Checked0209.generators,_root_.FCBulk.Checked0210.generators,_root_.FCBulk.Checked0211.generators,_root_.FCBulk.Checked0212.generators,_root_.FCBulk.Checked0213.generators,_root_.FCBulk.Checked0214.generators]

private theorem part11_ok (A : List Nat) (h : A ∈ part11) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0197.positive
  · exact _root_.FCBulk.Checked0198.positive
  · exact _root_.FCBulk.Checked0200.positive
  · exact _root_.FCBulk.Checked0201.positive
  · exact _root_.FCBulk.Checked0202.positive
  · exact _root_.FCBulk.Checked0203.positive
  · exact _root_.FCBulk.Checked0204.positive
  · exact _root_.FCBulk.Checked0205.positive
  · exact _root_.FCBulk.Checked0206.positive
  · exact _root_.FCBulk.Checked0208.positive
  · exact _root_.FCBulk.Checked0209.positive
  · exact _root_.FCBulk.Checked0210.positive
  · exact _root_.FCBulk.Checked0211.positive
  · exact _root_.FCBulk.Checked0212.positive
  · exact _root_.FCBulk.Checked0213.positive
  · exact _root_.FCBulk.Checked0214.positive

private def part12 : List (List Nat) := [_root_.FCBulk.Checked0215.generators,_root_.FCBulk.Checked0216.generators,_root_.FCBulk.Checked0217.generators,_root_.FCBulk.Checked0218.generators,_root_.FCBulk.Checked0219.generators,_root_.FCBulk.Checked0220.generators,_root_.FCBulk.Checked0221.generators,_root_.FCBulk.Checked0222.generators,_root_.FCBulk.Checked0223.generators,_root_.FCBulk.Checked0224.generators,_root_.FCBulk.Checked0225.generators,_root_.FCBulk.Checked0226.generators,_root_.FCBulk.Checked0227.generators,_root_.FCBulk.Checked0228.generators,_root_.FCBulk.Checked0229.generators,_root_.FCBulk.Checked0230.generators]

private theorem part12_ok (A : List Nat) (h : A ∈ part12) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0215.positive
  · exact _root_.FCBulk.Checked0216.positive
  · exact _root_.FCBulk.Checked0217.positive
  · exact _root_.FCBulk.Checked0218.positive
  · exact _root_.FCBulk.Checked0219.positive
  · exact _root_.FCBulk.Checked0220.positive
  · exact _root_.FCBulk.Checked0221.positive
  · exact _root_.FCBulk.Checked0222.positive
  · exact _root_.FCBulk.Checked0223.positive
  · exact _root_.FCBulk.Checked0224.positive
  · exact _root_.FCBulk.Checked0225.positive
  · exact _root_.FCBulk.Checked0226.positive
  · exact _root_.FCBulk.Checked0227.positive
  · exact _root_.FCBulk.Checked0228.positive
  · exact _root_.FCBulk.Checked0229.positive
  · exact _root_.FCBulk.Checked0230.positive

private def part13 : List (List Nat) := [_root_.FCBulk.Checked0231.generators,_root_.FCBulk.Checked0232.generators,_root_.FCBulk.Checked0233.generators,_root_.FCBulk.Checked0234.generators,_root_.FCBulk.Checked0235.generators,_root_.FCBulk.Checked0236.generators,_root_.FCBulk.Checked0237.generators,_root_.FCBulk.Checked0238.generators,_root_.FCBulk.Checked0239.generators,_root_.FCBulk.Checked0240.generators,_root_.FCBulk.Checked0241.generators,_root_.FCBulk.Checked0242.generators,_root_.FCBulk.Checked0243.generators,_root_.FCBulk.Checked0244.generators,_root_.FCBulk.Checked0245.generators,_root_.FCBulk.Checked0246.generators]

private theorem part13_ok (A : List Nat) (h : A ∈ part13) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0231.positive
  · exact _root_.FCBulk.Checked0232.positive
  · exact _root_.FCBulk.Checked0233.positive
  · exact _root_.FCBulk.Checked0234.positive
  · exact _root_.FCBulk.Checked0235.positive
  · exact _root_.FCBulk.Checked0236.positive
  · exact _root_.FCBulk.Checked0237.positive
  · exact _root_.FCBulk.Checked0238.positive
  · exact _root_.FCBulk.Checked0239.positive
  · exact _root_.FCBulk.Checked0240.positive
  · exact _root_.FCBulk.Checked0241.positive
  · exact _root_.FCBulk.Checked0242.positive
  · exact _root_.FCBulk.Checked0243.positive
  · exact _root_.FCBulk.Checked0244.positive
  · exact _root_.FCBulk.Checked0245.positive
  · exact _root_.FCBulk.Checked0246.positive

private def part14 : List (List Nat) := [_root_.FCBulk.Checked0247.generators,_root_.FCBulk.Checked0248.generators,_root_.FCBulk.Checked0249.generators,_root_.FCBulk.Checked0252.generators,_root_.FCBulk.Checked0253.generators,_root_.FCBulk.Checked0254.generators,_root_.FCBulk.Checked0255.generators,_root_.FCBulk.Checked0256.generators,_root_.FCBulk.Checked0257.generators,_root_.FCBulk.Checked0258.generators,_root_.FCBulk.Checked0259.generators,_root_.FCBulk.Checked0260.generators,_root_.FCBulk.Checked0261.generators,_root_.FCBulk.Checked0262.generators,_root_.FCBulk.Checked0263.generators,_root_.FCBulk.Checked0264.generators]

private theorem part14_ok (A : List Nat) (h : A ∈ part14) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0247.positive
  · exact _root_.FCBulk.Checked0248.positive
  · exact _root_.FCBulk.Checked0249.positive
  · exact _root_.FCBulk.Checked0252.positive
  · exact _root_.FCBulk.Checked0253.positive
  · exact _root_.FCBulk.Checked0254.positive
  · exact _root_.FCBulk.Checked0255.positive
  · exact _root_.FCBulk.Checked0256.positive
  · exact _root_.FCBulk.Checked0257.positive
  · exact _root_.FCBulk.Checked0258.positive
  · exact _root_.FCBulk.Checked0259.positive
  · exact _root_.FCBulk.Checked0260.positive
  · exact _root_.FCBulk.Checked0261.positive
  · exact _root_.FCBulk.Checked0262.positive
  · exact _root_.FCBulk.Checked0263.positive
  · exact _root_.FCBulk.Checked0264.positive

private def part15 : List (List Nat) := [_root_.FCBulk.Checked0265.generators,_root_.FCBulk.Checked0267.generators,_root_.FCBulk.Checked0268.generators,_root_.FCBulk.Checked0269.generators,_root_.FCBulk.Checked0270.generators,_root_.FCBulk.Checked0271.generators,_root_.FCBulk.Checked0274.generators,_root_.FCBulk.Checked0275.generators,_root_.FCBulk.Checked0276.generators,_root_.FCBulk.Checked0277.generators,_root_.FCBulk.Checked0278.generators,_root_.FCBulk.Checked0279.generators,_root_.FCBulk.Checked0285.generators,_root_.FCBulk.Checked0286.generators,_root_.FCBulk.Checked0287.generators,_root_.FCBulk.Checked0290.generators]

private theorem part15_ok (A : List Nat) (h : A ∈ part15) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0265.positive
  · exact _root_.FCBulk.Checked0267.positive
  · exact _root_.FCBulk.Checked0268.positive
  · exact _root_.FCBulk.Checked0269.positive
  · exact _root_.FCBulk.Checked0270.positive
  · exact _root_.FCBulk.Checked0271.positive
  · exact _root_.FCBulk.Checked0274.positive
  · exact _root_.FCBulk.Checked0275.positive
  · exact _root_.FCBulk.Checked0276.positive
  · exact _root_.FCBulk.Checked0277.positive
  · exact _root_.FCBulk.Checked0278.positive
  · exact _root_.FCBulk.Checked0279.positive
  · exact _root_.FCBulk.Checked0285.positive
  · exact _root_.FCBulk.Checked0286.positive
  · exact _root_.FCBulk.Checked0287.positive
  · exact _root_.FCBulk.Checked0290.positive

private def part16 : List (List Nat) := [_root_.FCBulk.Checked0291.generators,_root_.FCBulk.Checked0292.generators,_root_.FCBulk.Checked0293.generators,_root_.FCBulk.Checked0294.generators,_root_.FCBulk.Checked0295.generators,_root_.FCBulk.Checked0309.generators,_root_.FCBulk.Checked0317.generators,_root_.FCBulk.Checked0318.generators,_root_.FCBulk.Checked0319.generators,_root_.FCBulk.Checked0321.generators,_root_.FCBulk.Checked0323.generators,_root_.FCBulk.Checked0324.generators,_root_.FCBulk.Checked0325.generators,_root_.FCBulk.Checked0327.generators,_root_.FCBulk.Checked0328.generators,_root_.FCBulk.Checked0329.generators]

private theorem part16_ok (A : List Nat) (h : A ∈ part16) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0291.positive
  · exact _root_.FCBulk.Checked0292.positive
  · exact _root_.FCBulk.Checked0293.positive
  · exact _root_.FCBulk.Checked0294.positive
  · exact _root_.FCBulk.Checked0295.positive
  · exact _root_.FCBulk.Checked0309.positive
  · exact _root_.FCBulk.Checked0317.positive
  · exact _root_.FCBulk.Checked0318.positive
  · exact _root_.FCBulk.Checked0319.positive
  · exact _root_.FCBulk.Checked0321.positive
  · exact _root_.FCBulk.Checked0323.positive
  · exact _root_.FCBulk.Checked0324.positive
  · exact _root_.FCBulk.Checked0325.positive
  · exact _root_.FCBulk.Checked0327.positive
  · exact _root_.FCBulk.Checked0328.positive
  · exact _root_.FCBulk.Checked0329.positive

private def part17 : List (List Nat) := [_root_.FCBulk.Checked0330.generators,_root_.FCBulk.Checked0331.generators,_root_.FCBulk.Checked0334.generators,_root_.FCBulk.Checked0336.generators,_root_.FCBulk.Checked0337.generators,_root_.FCBulk.Checked0338.generators,_root_.FCBulk.Checked0339.generators,_root_.FCBulk.Checked0343.generators]

private theorem part17_ok (A : List Nat) (h : A ∈ part17) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0330.positive
  · exact _root_.FCBulk.Checked0331.positive
  · exact _root_.FCBulk.Checked0334.positive
  · exact _root_.FCBulk.Checked0336.positive
  · exact _root_.FCBulk.Checked0337.positive
  · exact _root_.FCBulk.Checked0338.positive
  · exact _root_.FCBulk.Checked0339.positive
  · exact _root_.FCBulk.Checked0343.positive

private def segments : List (List (List Nat)) := [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17]

private theorem covered : FCExact.Seven.positive.toList.filter (fun l => l.length == 6) = segments.flatten := by decide +kernel

theorem seven_6_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) (hsize : A.length = 6) :
    ¬HasDeficientExtension (unpack 7 A) := by
  have h : A ∈ segments.flatten := by
    rw [←covered,List.mem_filter]
    exact ⟨by simpa using hm, by simp [hsize]⟩
  obtain ⟨s,hs,ha⟩ := List.mem_flatten.mp h
  simp only [segments,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok A ha
  · exact part1_ok A ha
  · exact part2_ok A ha
  · exact part3_ok A ha
  · exact part4_ok A ha
  · exact part5_ok A ha
  · exact part6_ok A ha
  · exact part7_ok A ha
  · exact part8_ok A ha
  · exact part9_ok A ha
  · exact part10_ok A ha
  · exact part11_ok A ha
  · exact part12_ok A ha
  · exact part13_ok A ha
  · exact part14_ok A ha
  · exact part15_ok A ha
  · exact part16_ok A ha
  · exact part17_ok A ha

#print axioms seven_6_checked

end ThreeProblems.FCBulk
