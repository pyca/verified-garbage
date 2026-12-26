module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Tbl
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Math
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6TMath
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
import Mathlib.Tactic.Ring

-- separate module: the table's values, built in parallel with the table's runs

/-!
# P-521's six-base comb: the table's values are the points `P_5 ± … ± P_0`

The table phase's atoms (`envO I tO`, `tO` the parts' products) follow the steps of `P384C6TMath` lane by lane, as
P-384's do (`P384C6TVal`), up to constant factors: some products of P-521's code leave out a factor 3, 6 or 18 that
P-384's take, so P-384's equations (`TPr`) hold of the atoms rescaled (`rsc`). The products' equations (`tP0`, …), the
plane exits and their common scale (`tC`), and three levels of chords (`t1`, `t2`, `t3*`), each with its cofactors'
identities. Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384Chain
open Fin.CommRing
open VG.Proof.Fe48.X86_64.P384C6 (scl tent exitCom exitZ sc_hne lvlG lvlGM cof4 caL cbL)

variable {C : Curve}

private theorem ofNat_litC (c : Nat) : Fin.ofNat C.p c = (c : Fe C) := Fin.ofNat_eq_cast C.p c

/-- A nonzero multiple below `BB` in size is no multiple of `n`. -/
theorem nd (hn : BB < C.n) {x : Int} (hx : x ≠ 0 ∧ -BB ≤ x ∧ x ≤ BB) : ¬ (C.n : Int) ∣ x := by
  rintro ⟨q, rfl⟩
  obtain ⟨h0, hl, hu⟩ := hx
  have hq : q ≠ 0 := by rintro rfl; simp at h0
  rcases Int.lt_or_gt_of_ne hq with h | h
  · have : (C.n : Int) * q ≤ -(C.n : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (Int.natCast_nonneg C.n); simpa using this
    omega
  · have : (C.n : Int) ≤ (C.n : Int) * q := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (Int.natCast_nonneg C.n); simpa using this
    omega

/-- The atoms P-521's products take a factor 3, 6 or 18 off. -/
def rsc3 : List Nat := [32, 33, 34, 35, 56, 57, 58, 59, 76, 77, 78, 79, 100, 101, 102, 103]
def rsc6 : List Nat := [64, 65, 66, 67, 108, 109, 110, 111, 148, 149, 150, 151, 160, 161, 162, 163, 172, 173, 174, 175, 184, 185, 186, 187]
def rsc18 : List Nat := [164, 165, 166, 167, 188, 189, 190, 191]

/-- The atoms as P-384's table computes them. -/
def rsc (E : Nat → Fe C) (k : Nat) : Fe C :=
  if k ∈ rsc3 then 3 * E k else if k ∈ rsc6 then 6 * E k else if k ∈ rsc18 then 18 * E k else E k

/-- `F` is `E` rescaled. -/
structure RscOk (E F : Nat → Fe C) : Prop where
  f1 : ∀ k, k ∉ rsc3 → k ∉ rsc6 → k ∉ rsc18 → F k = E k
  f3 : ∀ k, k ∈ rsc3 → F k = 3 * E k
  f6 : ∀ k, k ∉ rsc3 → k ∈ rsc6 → F k = 6 * E k
  f18 : ∀ k, k ∉ rsc3 → k ∉ rsc6 → k ∈ rsc18 → F k = 18 * E k

theorem rscOk (E : Nat → Fe C) : RscOk E (rsc E) where
  f1 k a b c := by simp only [rsc, a, b, c, ↓reduceIte]
  f3 k a := by simp only [rsc, a, ↓reduceIte]
  f6 k a b := by simp only [rsc, a, b, ↓reduceIte]
  f18 k a b c := by simp only [rsc, a, b, c, ↓reduceIte]

/-- The table phase's products, as equations between its atoms. -/
structure TPr (E : Nat → Fe C) : Prop where
  p0_0 : E 32 = (3 * E 2) * (E 3)
  p0_1 : E 33 = (3 * E 10) * (E 11)
  p0_2 : E 34 = (3 * E 14) * (E 15)
  p0_3 : E 35 = (3 * E 18) * (E 19)
  p1_0 : E 36 = (E 3 + E 2) * (E 3 + E 2)
  p1_1 : E 37 = (E 11 + E 10) * (E 11 + E 10)
  p1_2 : E 38 = (E 15 + E 14) * (E 15 + E 14)
  p1_3 : E 39 = (E 19 + E 18) * (E 19 + E 18)
  p2_0 : E 40 = (E 0) * (E 2)
  p2_1 : E 41 = (E 8) * (E 10)
  p2_2 : E 42 = (E 12) * (E 14)
  p2_3 : E 43 = (E 16) * (E 18)
  p3_0 : E 44 = (E 1) * (E 1)
  p3_1 : E 45 = (E 9) * (E 9)
  p3_2 : E 46 = (E 13) * (E 13)
  p3_3 : E 47 = (E 17) * (E 17)
  p4_0 : E 48 = (E 44) * (E 1)
  p4_1 : E 49 = (E 45) * (E 9)
  p4_2 : E 50 = (E 46) * (E 13)
  p4_3 : E 51 = (E 47) * (E 17)
  p5_0 : E 52 = (E 48) * (E 0)
  p5_1 : E 53 = (E 49) * (E 8)
  p5_2 : E 54 = (E 50) * (E 12)
  p5_3 : E 55 = (E 51) * (E 16)
  p6_0 : E 56 = (E 32) * (E 0)
  p6_1 : E 57 = (E 33) * (E 8)
  p6_2 : E 58 = (E 34) * (E 12)
  p6_3 : E 59 = (E 35) * (E 16)
  p7_0 : E 60 = (E 36 + 4 * E 40) * (E 36 + 4 * E 40)
  p7_1 : E 61 = (E 37 + 4 * E 41) * (E 37 + 4 * E 41)
  p7_2 : E 62 = (E 38 + 4 * E 42) * (E 38 + 4 * E 42)
  p7_3 : E 63 = (E 39 + 4 * E 43) * (E 39 + 4 * E 43)
  p8_0 : E 64 = (2 * E 3 + 2 * E 2) * (E 56)
  p8_1 : E 65 = (2 * E 11 + 2 * E 10) * (E 57)
  p8_2 : E 66 = (2 * E 15 + 2 * E 14) * (E 58)
  p8_3 : E 67 = (2 * E 19 + 2 * E 18) * (E 59)
  p9_0 : E 68 = (E 52) * (E 52)
  p9_1 : E 69 = (E 53) * (E 53)
  p9_2 : E 70 = (E 54) * (E 54)
  p9_3 : E 71 = (E 55) * (E 55)
  p10_0 : E 72 = (E 68) * (E 52)
  p10_1 : E 73 = (E 69) * (E 53)
  p10_2 : E 74 = (E 70) * (E 54)
  p10_3 : E 75 = (E 71) * (E 55)
  p11_0 : E 76 = (3 * E 22) * (E 23)
  p11_1 : E 77 = (3 * E 26) * (E 27)
  p11_2 : E 78 = (3 * E 6) * (E 7)
  p11_3 : E 79 = (3 * E 6) * (E 7)
  p12_0 : E 80 = (E 23 + E 22) * (E 23 + E 22)
  p12_1 : E 81 = (E 27 + E 26) * (E 27 + E 26)
  p12_2 : E 82 = (E 7 + E 6) * (E 7 + E 6)
  p12_3 : E 83 = (E 7 + E 6) * (E 7 + E 6)
  p13_0 : E 84 = (E 20) * (E 22)
  p13_1 : E 85 = (E 24) * (E 26)
  p13_2 : E 86 = (E 4) * (E 6)
  p13_3 : E 87 = (E 4) * (E 6)
  p14_0 : E 88 = (E 21) * (E 21)
  p14_1 : E 89 = (E 25) * (E 25)
  p14_2 : E 90 = (E 5) * (E 5)
  p14_3 : E 91 = (E 5) * (E 5)
  p15_0 : E 92 = (E 88) * (E 21)
  p15_1 : E 93 = (E 89) * (E 25)
  p15_2 : E 94 = (E 90) * (E 5)
  p15_3 : E 95 = (E 91) * (E 5)
  p16_0 : E 96 = (E 92) * (E 20)
  p16_1 : E 97 = (E 93) * (E 24)
  p16_2 : E 98 = (E 94) * (E 4)
  p16_3 : E 99 = (E 95) * (E 4)
  p17_0 : E 100 = (E 76) * (E 20)
  p17_1 : E 101 = (E 77) * (E 24)
  p17_2 : E 102 = (E 78) * (E 4)
  p17_3 : E 103 = (E 79) * (E 4)
  p18_0 : E 104 = (E 80 + 4 * E 84) * (E 80 + 4 * E 84)
  p18_1 : E 105 = (E 81 + 4 * E 85) * (E 81 + 4 * E 85)
  p18_2 : E 106 = (E 82 + 4 * E 86) * (E 82 + 4 * E 86)
  p18_3 : E 107 = (E 83 + 4 * E 87) * (E 83 + 4 * E 87)
  p19_0 : E 108 = (2 * E 23 + 2 * E 22) * (E 100)
  p19_1 : E 109 = (2 * E 27 + 2 * E 26) * (E 101)
  p19_2 : E 110 = (2 * E 7 + 2 * E 6) * (E 102)
  p19_3 : E 111 = (2 * E 7 + 2 * E 6) * (E 103)
  p20_0 : E 112 = (E 96) * (E 96)
  p20_1 : E 113 = (E 97) * (E 97)
  p20_2 : E 114 = (E 98) * (E 98)
  p20_3 : E 115 = (E 99) * (E 99)
  p21_0 : E 116 = (E 112) * (E 96)
  p21_1 : E 117 = (E 113) * (E 97)
  p21_2 : E 118 = (E 114) * (E 98)
  p21_3 : E 119 = (E 115) * (E 99)
  p22_0 : E 120 = (E 60 - 4 * E 64) * (E 104 - 4 * E 108)
  p22_1 : E 121 = (E 61 - 4 * E 65) * (E 105 - 4 * E 109)
  p22_2 : E 122 = (E 62 - 4 * E 66) * (E 106 - 4 * E 110)
  p22_3 : E 123 = (E 63 - 4 * E 67) * (E 107 - 4 * E 111)
  p23_0 : E 124 = (E 120) * (E 121)
  p23_1 : E 125 = (E 121) * (E 120)
  p23_2 : E 126 = (E 122) * (E 123)
  p23_3 : E 127 = (E 123) * (E 122)
  p24_0 : E 128 = (E 121) * (E 126)
  p24_1 : E 129 = (E 120) * (E 127)
  p24_2 : E 130 = (E 123) * (E 124)
  p24_3 : E 131 = (E 122) * (E 125)
  p25_0 : E 132 = (E 120) * (E 128)
  p25_1 : E 133 = (E 121) * (E 129)
  p25_2 : E 134 = (E 122) * (E 130)
  p25_3 : E 135 = (E 123) * (E 131)
  p26_0 : E 136 = (E 104 - 4 * E 108) * (E 128)
  p26_1 : E 137 = (E 105 - 4 * E 109) * (E 129)
  p26_2 : E 138 = (E 106 - 4 * E 110) * (E 130)
  p26_3 : E 139 = (E 107 - 4 * E 111) * (E 131)
  p27_0 : E 140 = (E 60 - 4 * E 64) * (E 128)
  p27_1 : E 141 = (E 61 - 4 * E 65) * (E 129)
  p27_2 : E 142 = (E 62 - 4 * E 66) * (E 130)
  p27_3 : E 143 = (E 63 - 4 * E 67) * (E 131)
  p28_0 : E 144 = (E 136) * (E 136)
  p28_1 : E 145 = (E 137) * (E 137)
  p28_2 : E 146 = (E 138) * (E 138)
  p28_3 : E 147 = (E 139) * (E 139)
  p29_0 : E 148 = (E 144) * (6 * E 136)
  p29_1 : E 149 = (E 145) * (6 * E 137)
  p29_2 : E 150 = (E 146) * (6 * E 138)
  p29_3 : E 151 = (E 147) * (6 * E 139)
  p30_0 : E 152 = (E 68) * (E 144)
  p30_1 : E 153 = (E 69) * (E 145)
  p30_2 : E 154 = (E 70) * (E 146)
  p30_3 : E 155 = (E 71) * (E 147)
  p31_0 : E 156 = (E 36 + 4 * E 40) * (E 152)
  p31_1 : E 157 = (E 37 + 4 * E 41) * (E 153)
  p31_2 : E 158 = (E 38 + 4 * E 42) * (E 154)
  p31_3 : E 159 = (E 39 + 4 * E 43) * (E 155)
  p32_0 : E 160 = (E 72) * (E 148)
  p32_1 : E 161 = (E 73) * (E 149)
  p32_2 : E 162 = (E 74) * (E 150)
  p32_3 : E 163 = (E 75) * (E 151)
  p33_0 : E 164 = (E 56) * (E 160)
  p33_1 : E 165 = (E 57) * (E 161)
  p33_2 : E 166 = (E 58) * (E 162)
  p33_3 : E 167 = (E 59) * (E 163)
  p34_0 : E 168 = (E 140) * (E 140)
  p34_1 : E 169 = (E 141) * (E 141)
  p34_2 : E 170 = (E 142) * (E 142)
  p34_3 : E 171 = (E 143) * (E 143)
  p35_0 : E 172 = (E 168) * (6 * E 140)
  p35_1 : E 173 = (E 169) * (6 * E 141)
  p35_2 : E 174 = (E 170) * (6 * E 142)
  p35_3 : E 175 = (E 171) * (6 * E 143)
  p36_0 : E 176 = (E 112) * (E 168)
  p36_1 : E 177 = (E 113) * (E 169)
  p36_2 : E 178 = (E 114) * (E 170)
  p36_3 : E 179 = (E 115) * (E 171)
  p37_0 : E 180 = (E 80 + 4 * E 84) * (E 176)
  p37_1 : E 181 = (E 81 + 4 * E 85) * (E 177)
  p37_2 : E 182 = (E 82 + 4 * E 86) * (E 178)
  p37_3 : E 183 = (E 83 + 4 * E 87) * (E 179)
  p38_0 : E 184 = (E 116) * (E 172)
  p38_1 : E 185 = (E 117) * (E 173)
  p38_2 : E 186 = (E 118) * (E 174)
  p38_3 : E 187 = (E 119) * (E 175)
  p39_0 : E 188 = (E 100) * (E 184)
  p39_1 : E 189 = (E 101) * (E 185)
  p39_2 : E 190 = (E 102) * (E 186)
  p39_3 : E 191 = (E 103) * (E 187)
  p40_0 : E 192 = (3 * E 180 - 3 * E 181) * (3 * E 157 - 3 * E 158)
  p40_1 : E 193 = (3 * E 157 - 3 * E 158) * (3 * E 180 - 3 * E 181)
  p40_2 : E 194 = (3 * E 180 - 3 * E 181) * (3 * E 157 - 3 * E 158)
  p40_3 : E 195 = (3 * E 157 - 3 * E 158) * (3 * E 180 - 3 * E 181)
  p41_0 : E 196 = (3 * E 157 - 3 * E 158) * (E 194)
  p41_1 : E 197 = (3 * E 180 - 3 * E 181) * (E 195)
  p41_2 : E 198 = (3 * E 157 - 3 * E 158) * (E 192)
  p41_3 : E 199 = (3 * E 180 - 3 * E 181) * (E 193)
  p42_0 : E 200 = (3 * E 180 - 3 * E 181) * (E 196)
  p42_1 : E 201 = (3 * E 157 - 3 * E 158) * (E 197)
  p42_2 : E 202 = (3 * E 180 - 3 * E 181) * (E 198)
  p42_3 : E 203 = (3 * E 157 - 3 * E 158) * (E 199)
  p43_0 : E 204 = (E 200) * (E 200)
  p43_1 : E 205 = (E 201) * (E 201)
  p43_2 : E 206 = (E 202) * (E 202)
  p43_3 : E 207 = (E 203) * (E 203)
  p44_0 : E 208 = (E 204) * (E 200)
  p44_1 : E 209 = (E 205) * (E 201)
  p44_2 : E 210 = (E 206) * (E 202)
  p44_3 : E 211 = (E 207) * (E 203)
  p45_0 : E 212 = (E 204) * (3 * E 181)
  p45_1 : E 213 = (E 205) * (3 * E 158)
  p45_2 : E 214 = (E 206) * (3 * E 181)
  p45_3 : E 215 = (E 207) * (3 * E 158)
  p46_0 : E 216 = (E 204) * (3 * E 180)
  p46_1 : E 217 = (E 205) * (3 * E 157)
  p46_2 : E 218 = (E 206) * (3 * E 180)
  p46_3 : E 219 = (E 207) * (3 * E 157)
  p47_0 : E 220 = (E 208) * (6 * E 189)
  p47_1 : E 221 = (E 209) * (6 * E 166)
  p47_2 : E 222 = (E 210) * (6 * E 189)
  p47_3 : E 223 = (E 211) * (6 * E 166)
  p48_0 : E 224 = (6 * E 188 - 6 * E 189) * (E 196)
  p48_1 : E 225 = (6 * E 165 - 6 * E 166) * (E 197)
  p48_2 : E 226 = (6 * E 188 - 6 * E 189) * (E 198)
  p48_3 : E 227 = (6 * E 165 - 6 * E 166) * (E 199)
  p49_0 : E 228 = (E 224) * (E 224)
  p49_1 : E 229 = (E 225) * (E 225)
  p49_2 : E 230 = (E 226) * (E 226)
  p49_3 : E 231 = (E 227) * (E 227)
  p50_0 : E 232 = (E 224) * (2 * E 212 + E 216 - E 228)
  p50_1 : E 233 = (E 225) * (2 * E 213 + E 217 - E 229)
  p50_2 : E 234 = (E 226) * (2 * E 214 + E 218 - E 230)
  p50_3 : E 235 = (E 227) * (2 * E 215 + E 219 - E 231)
  p51_0 : E 236 = (-(6 * E 188) - 6 * E 189) * (E 196)
  p51_1 : E 237 = (-(6 * E 165) - 6 * E 166) * (E 197)
  p51_2 : E 238 = (-(6 * E 188) - 6 * E 189) * (E 198)
  p51_3 : E 239 = (-(6 * E 165) - 6 * E 166) * (E 199)
  p52_0 : E 240 = (E 236) * (E 236)
  p52_1 : E 241 = (E 237) * (E 237)
  p52_2 : E 242 = (E 238) * (E 238)
  p52_3 : E 243 = (E 239) * (E 239)
  p53_0 : E 244 = (E 236) * (2 * E 212 + E 216 - E 240)
  p53_1 : E 245 = (E 237) * (2 * E 213 + E 217 - E 241)
  p53_2 : E 246 = (E 238) * (2 * E 214 + E 218 - E 242)
  p53_3 : E 247 = (E 239) * (2 * E 215 + E 219 - E 243)
  p54_0 : E 248 = (3 * E 159) * (E 204)
  p54_1 : E 249 = (3 * E 156) * (E 205)
  p54_2 : E 250 = (3 * E 182) * (E 206)
  p54_3 : E 251 = (3 * E 182) * (E 207)
  p55_0 : E 252 = (6 * E 167) * (E 208)
  p55_1 : E 253 = (6 * E 164) * (E 209)
  p55_2 : E 254 = (6 * E 190) * (E 210)
  p55_3 : E 255 = (6 * E 190) * (E 211)
  p56_0 : E 256 = (E 132) * (E 200)
  p56_1 : E 257 = (E 133) * (E 201)
  p56_2 : E 258 = (E 134) * (E 202)
  p56_3 : E 259 = (E 135) * (E 203)
  p57_0 : E 260 = (E 248 - E 228 + E 212 + E 216) * (E 248 - E 240 + E 212 + E 216)
  p57_1 : E 261 = (E 248 - E 240 + E 212 + E 216) * (E 248 - E 228 + E 212 + E 216)
  p57_2 : E 262 = (E 249 - E 229 + E 213 + E 217) * (E 249 - E 241 + E 213 + E 217)
  p57_3 : E 263 = (E 249 - E 241 + E 213 + E 217) * (E 249 - E 229 + E 213 + E 217)
  p58_0 : E 264 = (E 248 - E 240 + E 212 + E 216) * (E 262)
  p58_1 : E 265 = (E 248 - E 228 + E 212 + E 216) * (E 263)
  p58_2 : E 266 = (E 249 - E 241 + E 213 + E 217) * (E 260)
  p58_3 : E 267 = (E 249 - E 229 + E 213 + E 217) * (E 261)
  p59_0 : E 268 = (E 248 - E 228 + E 212 + E 216) * (E 264)
  p59_1 : E 269 = (E 248 - E 240 + E 212 + E 216) * (E 265)
  p59_2 : E 270 = (E 249 - E 229 + E 213 + E 217) * (E 266)
  p59_3 : E 271 = (E 249 - E 241 + E 213 + E 217) * (E 267)
  p60_0 : E 272 = (E 268) * (E 268)
  p60_1 : E 273 = (E 269) * (E 269)
  p60_2 : E 274 = (E 270) * (E 270)
  p60_3 : E 275 = (E 271) * (E 271)
  p61_0 : E 276 = (E 272) * (E 268)
  p61_1 : E 277 = (E 273) * (E 269)
  p61_2 : E 278 = (E 274) * (E 270)
  p61_3 : E 279 = (E 275) * (E 271)
  p62_0 : E 280 = (E 272) * (E 228 - E 212 - E 216)
  p62_1 : E 281 = (E 273) * (E 240 - E 212 - E 216)
  p62_2 : E 282 = (E 274) * (E 229 - E 213 - E 217)
  p62_3 : E 283 = (E 275) * (E 241 - E 213 - E 217)
  p63_0 : E 284 = (E 272) * (E 248)
  p63_1 : E 285 = (E 273) * (E 248)
  p63_2 : E 286 = (E 274) * (E 249)
  p63_3 : E 287 = (E 275) * (E 249)
  p64_0 : E 288 = (E 276) * (E 232 - E 220)
  p64_1 : E 289 = (E 277) * (E 244 - E 220)
  p64_2 : E 290 = (E 278) * (E 233 - E 221)
  p64_3 : E 291 = (E 279) * (E 245 - E 221)
  p65_0 : E 292 = (E 252 - E 232 + E 220) * (E 264)
  p65_1 : E 293 = (E 252 - E 244 + E 220) * (E 265)
  p65_2 : E 294 = (E 253 - E 233 + E 221) * (E 266)
  p65_3 : E 295 = (E 253 - E 245 + E 221) * (E 267)
  p66_0 : E 296 = (E 292) * (E 292)
  p66_1 : E 297 = (E 293) * (E 293)
  p66_2 : E 298 = (E 294) * (E 294)
  p66_3 : E 299 = (E 295) * (E 295)
  p67_0 : E 300 = (E 292) * (2 * E 280 + E 284 - E 296)
  p67_1 : E 301 = (E 293) * (2 * E 281 + E 285 - E 297)
  p67_2 : E 302 = (E 294) * (2 * E 282 + E 286 - E 298)
  p67_3 : E 303 = (E 295) * (2 * E 283 + E 287 - E 299)
  p68_0 : E 304 = (-(E 252) - E 232 + E 220) * (E 264)
  p68_1 : E 305 = (-(E 252) - E 244 + E 220) * (E 265)
  p68_2 : E 306 = (-(E 253) - E 233 + E 221) * (E 266)
  p68_3 : E 307 = (-(E 253) - E 245 + E 221) * (E 267)
  p69_0 : E 308 = (E 304) * (E 304)
  p69_1 : E 309 = (E 305) * (E 305)
  p69_2 : E 310 = (E 306) * (E 306)
  p69_3 : E 311 = (E 307) * (E 307)
  p70_0 : E 312 = (E 304) * (2 * E 280 + E 284 - E 308)
  p70_1 : E 313 = (E 305) * (2 * E 281 + E 285 - E 309)
  p70_2 : E 314 = (E 306) * (2 * E 282 + E 286 - E 310)
  p70_3 : E 315 = (E 307) * (2 * E 283 + E 287 - E 311)
  p71_0 : E 316 = (E 250) * (E 272)
  p71_1 : E 317 = (E 250) * (E 273)
  p71_2 : E 318 = (E 250) * (E 274)
  p71_3 : E 319 = (E 250) * (E 275)
  p72_0 : E 320 = (E 254) * (E 276)
  p72_1 : E 321 = (E 254) * (E 277)
  p72_2 : E 322 = (E 254) * (E 278)
  p72_3 : E 323 = (E 254) * (E 279)
  p73_0 : E 324 = (E 256) * (E 268)
  p73_1 : E 325 = (E 257) * (E 269)
  p73_2 : E 326 = (E 258) * (E 270)
  p73_3 : E 327 = (E 259) * (E 271)
  p74_0 : E 328 = (E 298 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 298 - E 282 - E 286 - E 308 + E 280 + E 284)
  p74_1 : E 329 = (E 310 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 310 - E 282 - E 286 - E 308 + E 280 + E 284)
  p74_2 : E 330 = (E 299 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 299 - E 283 - E 287 - E 308 + E 280 + E 284)
  p74_3 : E 331 = (E 311 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 311 - E 283 - E 287 - E 308 + E 280 + E 284)
  p75_0 : E 332 = (E 298 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 298 - E 282 - E 286 - E 309 + E 281 + E 285)
  p75_1 : E 333 = (E 310 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 310 - E 282 - E 286 - E 309 + E 281 + E 285)
  p75_2 : E 334 = (E 299 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 299 - E 283 - E 287 - E 309 + E 281 + E 285)
  p75_3 : E 335 = (E 311 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 311 - E 283 - E 287 - E 309 + E 281 + E 285)
  p76_0 : E 336 = (E 328) * (E 332)
  p76_1 : E 337 = (E 329) * (E 333)
  p76_2 : E 338 = (E 330) * (E 334)
  p76_3 : E 339 = (E 331) * (E 335)
  p77_0 : E 340 = (E 336) * (E 337)
  p77_1 : E 341 = (E 337) * (E 336)
  p77_2 : E 342 = (E 338) * (E 339)
  p77_3 : E 343 = (E 339) * (E 338)
  p78_0 : E 344 = (E 337) * (E 342)
  p78_1 : E 345 = (E 336) * (E 343)
  p78_2 : E 346 = (E 339) * (E 340)
  p78_3 : E 347 = (E 338) * (E 341)
  p79_0 : E 348 = (E 336) * (E 344)
  p79_1 : E 349 = (E 337) * (E 345)
  p79_2 : E 350 = (E 338) * (E 346)
  p79_3 : E 351 = (E 339) * (E 347)
  p80_0 : E 352 = (E 332) * (E 344)
  p80_1 : E 353 = (E 333) * (E 345)
  p80_2 : E 354 = (E 334) * (E 346)
  p80_3 : E 355 = (E 335) * (E 347)
  p81_0 : E 356 = (E 328) * (E 344)
  p81_1 : E 357 = (E 329) * (E 345)
  p81_2 : E 358 = (E 330) * (E 346)
  p81_3 : E 359 = (E 331) * (E 347)
  p82_0 : E 360 = (E 298 - E 282 - E 286 - E 308 + E 280 + E 284) * (E 352)
  p82_1 : E 361 = (E 310 - E 282 - E 286 - E 308 + E 280 + E 284) * (E 353)
  p82_2 : E 362 = (E 299 - E 283 - E 287 - E 308 + E 280 + E 284) * (E 354)
  p82_3 : E 363 = (E 311 - E 283 - E 287 - E 308 + E 280 + E 284) * (E 355)
  p83_0 : E 364 = (E 298 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 352)
  p83_1 : E 365 = (E 310 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 353)
  p83_2 : E 366 = (E 299 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 354)
  p83_3 : E 367 = (E 311 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 355)
  p84_0 : E 368 = (E 298 - E 282 - E 286 - E 309 + E 281 + E 285) * (E 356)
  p84_1 : E 369 = (E 310 - E 282 - E 286 - E 309 + E 281 + E 285) * (E 357)
  p84_2 : E 370 = (E 299 - E 283 - E 287 - E 309 + E 281 + E 285) * (E 358)
  p84_3 : E 371 = (E 311 - E 283 - E 287 - E 309 + E 281 + E 285) * (E 359)
  p85_0 : E 372 = (E 298 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 356)
  p85_1 : E 373 = (E 310 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 357)
  p85_2 : E 374 = (E 299 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 358)
  p85_3 : E 375 = (E 311 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 359)
  p86_0 : E 376 = (E 348) * (E 348)
  p86_1 : E 377 = (E 349) * (E 349)
  p86_2 : E 378 = (E 350) * (E 350)
  p86_3 : E 379 = (E 351) * (E 351)
  p87_0 : E 380 = (E 376) * (E 348)
  p87_1 : E 381 = (E 377) * (E 349)
  p87_2 : E 382 = (E 378) * (E 350)
  p87_3 : E 383 = (E 379) * (E 351)
  p88_0 : E 384 = (E 324) * (E 348)
  p88_1 : E 385 = (E 325) * (E 349)
  p88_2 : E 386 = (E 326) * (E 350)
  p88_3 : E 387 = (E 327) * (E 351)
  p89_0 : E 388 = (E 376) * (E 298 - E 282 - E 286)
  p89_1 : E 389 = (E 377) * (E 310 - E 282 - E 286)
  p89_2 : E 390 = (E 378) * (E 299 - E 283 - E 287)
  p89_3 : E 391 = (E 379) * (E 311 - E 283 - E 287)
  p90_0 : E 392 = (E 376) * (E 296 - E 280 - E 284)
  p90_1 : E 393 = (E 377) * (E 308 - E 280 - E 284)
  p90_2 : E 394 = (E 378) * (E 297 - E 281 - E 285)
  p90_3 : E 395 = (E 379) * (E 309 - E 281 - E 285)
  p91_0 : E 396 = (E 316) * (E 376)
  p91_1 : E 397 = (E 317) * (E 377)
  p91_2 : E 398 = (E 318) * (E 378)
  p91_3 : E 399 = (E 319) * (E 379)
  p92_0 : E 400 = (E 320) * (E 380)
  p92_1 : E 401 = (E 321) * (E 381)
  p92_2 : E 402 = (E 322) * (E 382)
  p92_3 : E 403 = (E 323) * (E 383)
  p93_0 : E 404 = (E 380) * (E 300 - E 288)
  p93_1 : E 405 = (E 381) * (E 312 - E 288)
  p93_2 : E 406 = (E 382) * (E 301 - E 289)
  p93_3 : E 407 = (E 383) * (E 313 - E 289)
  p94_0 : E 408 = (E 384) * (E 31)
  p94_1 : E 409 = (E 385) * (E 31)
  p94_2 : E 410 = (E 386) * (E 31)
  p94_3 : E 411 = (E 387) * (E 31)
  p95_0 : E 412 = (E 408) * (E 408)
  p95_1 : E 413 = (E 409) * (E 409)
  p95_2 : E 414 = (E 410) * (E 410)
  p95_3 : E 415 = (E 411) * (E 411)
  p96_0 : E 416 = (E 412) * (E 408)
  p96_1 : E 417 = (E 413) * (E 409)
  p96_2 : E 418 = (E 414) * (E 410)
  p96_3 : E 419 = (E 415) * (E 411)
  p97_0 : E 420 = (E 302 - E 290 - E 300 + E 288) * (E 360)
  p97_1 : E 421 = (E 314 - E 290 - E 300 + E 288) * (E 361)
  p97_2 : E 422 = (E 303 - E 291 - E 300 + E 288) * (E 362)
  p97_3 : E 423 = (E 315 - E 291 - E 300 + E 288) * (E 363)
  p98_0 : E 424 = (E 420) * (E 420)
  p98_1 : E 425 = (E 421) * (E 421)
  p98_2 : E 426 = (E 422) * (E 422)
  p98_3 : E 427 = (E 423) * (E 423)
  p99_0 : E 428 = (E 420) * (2 * E 392 + E 388 - E 424)
  p99_1 : E 429 = (E 421) * (2 * E 392 + E 389 - E 425)
  p99_2 : E 430 = (E 422) * (2 * E 392 + E 390 - E 426)
  p99_3 : E 431 = (E 423) * (2 * E 392 + E 391 - E 427)
  p100_0 : E 432 = (-(E 302) + E 290 - E 300 + E 288) * (E 360)
  p100_1 : E 433 = (-(E 314) + E 290 - E 300 + E 288) * (E 361)
  p100_2 : E 434 = (-(E 303) + E 291 - E 300 + E 288) * (E 362)
  p100_3 : E 435 = (-(E 315) + E 291 - E 300 + E 288) * (E 363)
  p101_0 : E 436 = (E 432) * (E 432)
  p101_1 : E 437 = (E 433) * (E 433)
  p101_2 : E 438 = (E 434) * (E 434)
  p101_3 : E 439 = (E 435) * (E 435)
  p102_0 : E 440 = (E 432) * (2 * E 392 + E 388 - E 436)
  p102_1 : E 441 = (E 433) * (2 * E 392 + E 389 - E 437)
  p102_2 : E 442 = (E 434) * (2 * E 392 + E 390 - E 438)
  p102_3 : E 443 = (E 435) * (2 * E 392 + E 391 - E 439)
  p103_0 : E 444 = (E 302 - E 290 - E 312 + E 288) * (E 364)
  p103_1 : E 445 = (E 314 - E 290 - E 312 + E 288) * (E 365)
  p103_2 : E 446 = (E 303 - E 291 - E 312 + E 288) * (E 366)
  p103_3 : E 447 = (E 315 - E 291 - E 312 + E 288) * (E 367)
  p104_0 : E 448 = (E 444) * (E 444)
  p104_1 : E 449 = (E 445) * (E 445)
  p104_2 : E 450 = (E 446) * (E 446)
  p104_3 : E 451 = (E 447) * (E 447)
  p105_0 : E 452 = (E 444) * (2 * E 393 + E 388 - E 448)
  p105_1 : E 453 = (E 445) * (2 * E 393 + E 389 - E 449)
  p105_2 : E 454 = (E 446) * (2 * E 393 + E 390 - E 450)
  p105_3 : E 455 = (E 447) * (2 * E 393 + E 391 - E 451)
  p106_0 : E 456 = (-(E 302) + E 290 - E 312 + E 288) * (E 364)
  p106_1 : E 457 = (-(E 314) + E 290 - E 312 + E 288) * (E 365)
  p106_2 : E 458 = (-(E 303) + E 291 - E 312 + E 288) * (E 366)
  p106_3 : E 459 = (-(E 315) + E 291 - E 312 + E 288) * (E 367)
  p107_0 : E 460 = (E 456) * (E 456)
  p107_1 : E 461 = (E 457) * (E 457)
  p107_2 : E 462 = (E 458) * (E 458)
  p107_3 : E 463 = (E 459) * (E 459)
  p108_0 : E 464 = (E 456) * (2 * E 393 + E 388 - E 460)
  p108_1 : E 465 = (E 457) * (2 * E 393 + E 389 - E 461)
  p108_2 : E 466 = (E 458) * (2 * E 393 + E 390 - E 462)
  p108_3 : E 467 = (E 459) * (2 * E 393 + E 391 - E 463)
  p109_0 : E 468 = (E 302 - E 290 - E 301 + E 289) * (E 368)
  p109_1 : E 469 = (E 314 - E 290 - E 301 + E 289) * (E 369)
  p109_2 : E 470 = (E 303 - E 291 - E 301 + E 289) * (E 370)
  p109_3 : E 471 = (E 315 - E 291 - E 301 + E 289) * (E 371)
  p110_0 : E 472 = (E 468) * (E 468)
  p110_1 : E 473 = (E 469) * (E 469)
  p110_2 : E 474 = (E 470) * (E 470)
  p110_3 : E 475 = (E 471) * (E 471)
  p111_0 : E 476 = (E 468) * (2 * E 394 + E 388 - E 472)
  p111_1 : E 477 = (E 469) * (2 * E 394 + E 389 - E 473)
  p111_2 : E 478 = (E 470) * (2 * E 394 + E 390 - E 474)
  p111_3 : E 479 = (E 471) * (2 * E 394 + E 391 - E 475)
  p112_0 : E 480 = (-(E 302) + E 290 - E 301 + E 289) * (E 368)
  p112_1 : E 481 = (-(E 314) + E 290 - E 301 + E 289) * (E 369)
  p112_2 : E 482 = (-(E 303) + E 291 - E 301 + E 289) * (E 370)
  p112_3 : E 483 = (-(E 315) + E 291 - E 301 + E 289) * (E 371)
  p113_0 : E 484 = (E 480) * (E 480)
  p113_1 : E 485 = (E 481) * (E 481)
  p113_2 : E 486 = (E 482) * (E 482)
  p113_3 : E 487 = (E 483) * (E 483)
  p114_0 : E 488 = (E 480) * (2 * E 394 + E 388 - E 484)
  p114_1 : E 489 = (E 481) * (2 * E 394 + E 389 - E 485)
  p114_2 : E 490 = (E 482) * (2 * E 394 + E 390 - E 486)
  p114_3 : E 491 = (E 483) * (2 * E 394 + E 391 - E 487)
  p115_0 : E 492 = (E 302 - E 290 - E 313 + E 289) * (E 372)
  p115_1 : E 493 = (E 314 - E 290 - E 313 + E 289) * (E 373)
  p115_2 : E 494 = (E 303 - E 291 - E 313 + E 289) * (E 374)
  p115_3 : E 495 = (E 315 - E 291 - E 313 + E 289) * (E 375)
  p116_0 : E 496 = (E 492) * (E 492)
  p116_1 : E 497 = (E 493) * (E 493)
  p116_2 : E 498 = (E 494) * (E 494)
  p116_3 : E 499 = (E 495) * (E 495)
  p117_0 : E 500 = (E 492) * (2 * E 395 + E 388 - E 496)
  p117_1 : E 501 = (E 493) * (2 * E 395 + E 389 - E 497)
  p117_2 : E 502 = (E 494) * (2 * E 395 + E 390 - E 498)
  p117_3 : E 503 = (E 495) * (2 * E 395 + E 391 - E 499)
  p118_0 : E 504 = (-(E 302) + E 290 - E 313 + E 289) * (E 372)
  p118_1 : E 505 = (-(E 314) + E 290 - E 313 + E 289) * (E 373)
  p118_2 : E 506 = (-(E 303) + E 291 - E 313 + E 289) * (E 374)
  p118_3 : E 507 = (-(E 315) + E 291 - E 313 + E 289) * (E 375)
  p119_0 : E 508 = (E 504) * (E 504)
  p119_1 : E 509 = (E 505) * (E 505)
  p119_2 : E 510 = (E 506) * (E 506)
  p119_3 : E 511 = (E 507) * (E 507)
  p120_0 : E 512 = (E 504) * (2 * E 395 + E 388 - E 508)
  p120_1 : E 513 = (E 505) * (2 * E 395 + E 389 - E 509)
  p120_2 : E 514 = (E 506) * (2 * E 395 + E 390 - E 510)
  p120_3 : E 515 = (E 507) * (2 * E 395 + E 391 - E 511)
theorem tP0 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO0, E q.1 = evF E q.2.1 * evF E q.2.2) :
    F 32 = (3 * F 2) * (F 3) ∧
    F 33 = (3 * F 10) * (F 11) ∧
    F 34 = (3 * F 14) * (F 15) ∧
    F 35 = (3 * F 18) * (F 19) ∧
    F 36 = (F 3 + F 2) * (F 3 + F 2) ∧
    F 37 = (F 11 + F 10) * (F 11 + F 10) ∧
    F 38 = (F 15 + F 14) * (F 15 + F 14) ∧
    F 39 = (F 19 + F 18) * (F 19 + F 18) ∧
    F 40 = (F 0) * (F 2) ∧
    F 41 = (F 8) * (F 10) ∧
    F 42 = (F 12) * (F 14) ∧
    F 43 = (F 16) * (F 18) ∧
    F 44 = (F 1) * (F 1) ∧
    F 45 = (F 9) * (F 9) ∧
    F 46 = (F 13) * (F 13) ∧
    F 47 = (F 17) * (F 17) ∧
    F 48 = (F 44) * (F 1) ∧
    F 49 = (F 45) * (F 9) ∧
    F 50 = (F 46) * (F 13) ∧
    F 51 = (F 47) * (F 17) ∧
    F 52 = (F 48) * (F 0) ∧
    F 53 = (F 49) * (F 8) ∧
    F 54 = (F 50) * (F 12) ∧
    F 55 = (F 51) * (F 16) ∧
    F 56 = (F 32) * (F 0) ∧
    F 57 = (F 33) * (F 8) ∧
    F 58 = (F 34) * (F 12) ∧
    F 59 = (F 35) * (F 16) ∧
    F 60 = (F 36 + 4 * F 40) * (F 36 + 4 * F 40) ∧
    F 61 = (F 37 + 4 * F 41) * (F 37 + 4 * F 41) ∧
    F 62 = (F 38 + 4 * F 42) * (F 38 + 4 * F 42) ∧
    F 63 = (F 39 + 4 * F 43) * (F 39 + 4 * F 43) := by
  simp only [tO0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f3]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o24]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o25]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o26]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP1 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO1, E q.1 = evF E q.2.1 * evF E q.2.2) :
    F 64 = (2 * F 3 + 2 * F 2) * (F 56) ∧
    F 65 = (2 * F 11 + 2 * F 10) * (F 57) ∧
    F 66 = (2 * F 15 + 2 * F 14) * (F 58) ∧
    F 67 = (2 * F 19 + 2 * F 18) * (F 59) ∧
    F 68 = (F 52) * (F 52) ∧
    F 69 = (F 53) * (F 53) ∧
    F 70 = (F 54) * (F 54) ∧
    F 71 = (F 55) * (F 55) ∧
    F 72 = (F 68) * (F 52) ∧
    F 73 = (F 69) * (F 53) ∧
    F 74 = (F 70) * (F 54) ∧
    F 75 = (F 71) * (F 55) ∧
    F 76 = (3 * F 22) * (F 23) ∧
    F 77 = (3 * F 26) * (F 27) ∧
    F 78 = (3 * F 6) * (F 7) ∧
    F 79 = (3 * F 6) * (F 7) ∧
    F 80 = (F 23 + F 22) * (F 23 + F 22) ∧
    F 81 = (F 27 + F 26) * (F 27 + F 26) ∧
    F 82 = (F 7 + F 6) * (F 7 + F 6) ∧
    F 83 = (F 7 + F 6) * (F 7 + F 6) ∧
    F 84 = (F 20) * (F 22) ∧
    F 85 = (F 24) * (F 26) ∧
    F 86 = (F 4) * (F 6) ∧
    F 87 = (F 4) * (F 6) ∧
    F 88 = (F 21) * (F 21) ∧
    F 89 = (F 25) * (F 25) ∧
    F 90 = (F 5) * (F 5) ∧
    F 91 = (F 5) * (F 5) ∧
    F 92 = (F 88) * (F 21) ∧
    F 93 = (F 89) * (F 25) ∧
    F 94 = (F 90) * (F 5) ∧
    F 95 = (F 91) * (F 5) := by
  simp only [tO1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP2 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO2, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    F 96 = (F 92) * (F 20) ∧
    F 97 = (F 93) * (F 24) ∧
    F 98 = (F 94) * (F 4) ∧
    F 99 = (F 95) * (F 4) ∧
    F 100 = (F 76) * (F 20) ∧
    F 101 = (F 77) * (F 24) ∧
    F 102 = (F 78) * (F 4) ∧
    F 103 = (F 79) * (F 4) ∧
    F 104 = (F 80 + 4 * F 84) * (F 80 + 4 * F 84) ∧
    F 105 = (F 81 + 4 * F 85) * (F 81 + 4 * F 85) ∧
    F 106 = (F 82 + 4 * F 86) * (F 82 + 4 * F 86) ∧
    F 107 = (F 83 + 4 * F 87) * (F 83 + 4 * F 87) ∧
    F 108 = (2 * F 23 + 2 * F 22) * (F 100) ∧
    F 109 = (2 * F 27 + 2 * F 26) * (F 101) ∧
    F 110 = (2 * F 7 + 2 * F 6) * (F 102) ∧
    F 111 = (2 * F 7 + 2 * F 6) * (F 103) ∧
    F 112 = (F 96) * (F 96) ∧
    F 113 = (F 97) * (F 97) ∧
    F 114 = (F 98) * (F 98) ∧
    F 115 = (F 99) * (F 99) ∧
    F 116 = (F 112) * (F 96) ∧
    F 117 = (F 113) * (F 97) ∧
    F 118 = (F 114) * (F 98) ∧
    F 119 = (F 115) * (F 99) ∧
    F 120 = (F 60 - 4 * F 64) * (F 104 - 4 * F 108) ∧
    F 121 = (F 61 - 4 * F 65) * (F 105 - 4 * F 109) ∧
    F 122 = (F 62 - 4 * F 66) * (F 106 - 4 * F 110) ∧
    F 123 = (F 63 - 4 * F 67) * (F 107 - 4 * F 111) ∧
    F 124 = (F 120) * (F 121) ∧
    F 125 = (F 121) * (F 120) ∧
    F 126 = (F 122) * (F 123) ∧
    F 127 = (F 123) * (F 122) := by
  simp only [tO2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o4]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o5]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o6]; ring, by simp (disch := decide) only [hF.f1, hF.f3]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f3, hF.f6]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o24]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o25]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o26]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP3 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO3, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    F 128 = (F 121) * (F 126) ∧
    F 129 = (F 120) * (F 127) ∧
    F 130 = (F 123) * (F 124) ∧
    F 131 = (F 122) * (F 125) ∧
    F 132 = (F 120) * (F 128) ∧
    F 133 = (F 121) * (F 129) ∧
    F 134 = (F 122) * (F 130) ∧
    F 135 = (F 123) * (F 131) ∧
    F 136 = (F 104 - 4 * F 108) * (F 128) ∧
    F 137 = (F 105 - 4 * F 109) * (F 129) ∧
    F 138 = (F 106 - 4 * F 110) * (F 130) ∧
    F 139 = (F 107 - 4 * F 111) * (F 131) ∧
    F 140 = (F 60 - 4 * F 64) * (F 128) ∧
    F 141 = (F 61 - 4 * F 65) * (F 129) ∧
    F 142 = (F 62 - 4 * F 66) * (F 130) ∧
    F 143 = (F 63 - 4 * F 67) * (F 131) ∧
    F 144 = (F 136) * (F 136) ∧
    F 145 = (F 137) * (F 137) ∧
    F 146 = (F 138) * (F 138) ∧
    F 147 = (F 139) * (F 139) ∧
    F 148 = (F 144) * (6 * F 136) ∧
    F 149 = (F 145) * (6 * F 137) ∧
    F 150 = (F 146) * (6 * F 138) ∧
    F 151 = (F 147) * (6 * F 139) ∧
    F 152 = (F 68) * (F 144) ∧
    F 153 = (F 69) * (F 145) ∧
    F 154 = (F 70) * (F 146) ∧
    F 155 = (F 71) * (F 147) ∧
    F 156 = (F 36 + 4 * F 40) * (F 152) ∧
    F 157 = (F 37 + 4 * F 41) * (F 153) ∧
    F 158 = (F 38 + 4 * F 42) * (F 154) ∧
    F 159 = (F 39 + 4 * F 43) * (F 155) := by
  simp only [tO3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o8]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o9]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o10]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o20]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o21]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o22]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP4 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO4, E q.1 = evF E q.2.1 * evF E q.2.2) :
    F 160 = (F 72) * (F 148) ∧
    F 161 = (F 73) * (F 149) ∧
    F 162 = (F 74) * (F 150) ∧
    F 163 = (F 75) * (F 151) ∧
    F 164 = (F 56) * (F 160) ∧
    F 165 = (F 57) * (F 161) ∧
    F 166 = (F 58) * (F 162) ∧
    F 167 = (F 59) * (F 163) ∧
    F 168 = (F 140) * (F 140) ∧
    F 169 = (F 141) * (F 141) ∧
    F 170 = (F 142) * (F 142) ∧
    F 171 = (F 143) * (F 143) ∧
    F 172 = (F 168) * (6 * F 140) ∧
    F 173 = (F 169) * (6 * F 141) ∧
    F 174 = (F 170) * (6 * F 142) ∧
    F 175 = (F 171) * (6 * F 143) ∧
    F 176 = (F 112) * (F 168) ∧
    F 177 = (F 113) * (F 169) ∧
    F 178 = (F 114) * (F 170) ∧
    F 179 = (F 115) * (F 171) ∧
    F 180 = (F 80 + 4 * F 84) * (F 176) ∧
    F 181 = (F 81 + 4 * F 85) * (F 177) ∧
    F 182 = (F 82 + 4 * F 86) * (F 178) ∧
    F 183 = (F 83 + 4 * F 87) * (F 179) ∧
    F 184 = (F 116) * (F 172) ∧
    F 185 = (F 117) * (F 173) ∧
    F 186 = (F 118) * (F 174) ∧
    F 187 = (F 119) * (F 175) ∧
    F 188 = (F 100) * (F 184) ∧
    F 189 = (F 101) * (F 185) ∧
    F 190 = (F 102) * (F 186) ∧
    F 191 = (F 103) * (F 187) := by
  simp only [tO4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f6]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o3]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o4]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o5]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o6]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o24]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o25]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o26]; ring, by simp (disch := decide) only [hF.f1, hF.f6]; rw [o27]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o28]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o29]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o30]; ring, by simp (disch := decide) only [hF.f3, hF.f6, hF.f18]; rw [o31]; ring⟩
theorem tP5 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO5, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 192 = (3 * F 180 - 3 * F 181) * (3 * F 157 - 3 * F 158) ∧
    F 193 = (3 * F 157 - 3 * F 158) * (3 * F 180 - 3 * F 181) ∧
    F 194 = (3 * F 180 - 3 * F 181) * (3 * F 157 - 3 * F 158) ∧
    F 195 = (3 * F 157 - 3 * F 158) * (3 * F 180 - 3 * F 181) ∧
    F 196 = (3 * F 157 - 3 * F 158) * (F 194) ∧
    F 197 = (3 * F 180 - 3 * F 181) * (F 195) ∧
    F 198 = (3 * F 157 - 3 * F 158) * (F 192) ∧
    F 199 = (3 * F 180 - 3 * F 181) * (F 193) ∧
    F 200 = (3 * F 180 - 3 * F 181) * (F 196) ∧
    F 201 = (3 * F 157 - 3 * F 158) * (F 197) ∧
    F 202 = (3 * F 180 - 3 * F 181) * (F 198) ∧
    F 203 = (3 * F 157 - 3 * F 158) * (F 199) ∧
    F 204 = (F 200) * (F 200) ∧
    F 205 = (F 201) * (F 201) ∧
    F 206 = (F 202) * (F 202) ∧
    F 207 = (F 203) * (F 203) ∧
    F 208 = (F 204) * (F 200) ∧
    F 209 = (F 205) * (F 201) ∧
    F 210 = (F 206) * (F 202) ∧
    F 211 = (F 207) * (F 203) ∧
    F 212 = (F 204) * (3 * F 181) ∧
    F 213 = (F 205) * (3 * F 158) ∧
    F 214 = (F 206) * (3 * F 181) ∧
    F 215 = (F 207) * (3 * F 158) ∧
    F 216 = (F 204) * (3 * F 180) ∧
    F 217 = (F 205) * (3 * F 157) ∧
    F 218 = (F 206) * (3 * F 180) ∧
    F 219 = (F 207) * (3 * F 157) ∧
    F 220 = (F 208) * (6 * F 189) ∧
    F 221 = (F 209) * (6 * F 166) ∧
    F 222 = (F 210) * (6 * F 189) ∧
    F 223 = (F 211) * (6 * F 166) := by
  simp only [tO5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o28]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o29]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o30]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o31]; ring⟩
theorem tP6 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO6, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) (h30 : E 30 = 0) :
    F 224 = (6 * F 188 - 6 * F 189) * (F 196) ∧
    F 225 = (6 * F 165 - 6 * F 166) * (F 197) ∧
    F 226 = (6 * F 188 - 6 * F 189) * (F 198) ∧
    F 227 = (6 * F 165 - 6 * F 166) * (F 199) ∧
    F 228 = (F 224) * (F 224) ∧
    F 229 = (F 225) * (F 225) ∧
    F 230 = (F 226) * (F 226) ∧
    F 231 = (F 227) * (F 227) ∧
    F 232 = (F 224) * (2 * F 212 + F 216 - F 228) ∧
    F 233 = (F 225) * (2 * F 213 + F 217 - F 229) ∧
    F 234 = (F 226) * (2 * F 214 + F 218 - F 230) ∧
    F 235 = (F 227) * (2 * F 215 + F 219 - F 231) ∧
    F 236 = (-(6 * F 188) - 6 * F 189) * (F 196) ∧
    F 237 = (-(6 * F 165) - 6 * F 166) * (F 197) ∧
    F 238 = (-(6 * F 188) - 6 * F 189) * (F 198) ∧
    F 239 = (-(6 * F 165) - 6 * F 166) * (F 199) ∧
    F 240 = (F 236) * (F 236) ∧
    F 241 = (F 237) * (F 237) ∧
    F 242 = (F 238) * (F 238) ∧
    F 243 = (F 239) * (F 239) ∧
    F 244 = (F 236) * (2 * F 212 + F 216 - F 240) ∧
    F 245 = (F 237) * (2 * F 213 + F 217 - F 241) ∧
    F 246 = (F 238) * (2 * F 214 + F 218 - F 242) ∧
    F 247 = (F 239) * (2 * F 215 + F 219 - F 243) ∧
    F 248 = (3 * F 159) * (F 204) ∧
    F 249 = (3 * F 156) * (F 205) ∧
    F 250 = (3 * F 182) * (F 206) ∧
    F 251 = (3 * F 182) * (F 207) ∧
    F 252 = (6 * F 167) * (F 208) ∧
    F 253 = (6 * F 164) * (F 209) ∧
    F 254 = (6 * F 190) * (F 210) ∧
    F 255 = (6 * F 190) * (F 211) := by
  simp only [tO6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29, h30] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1, hF.f18]; rw [o0]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o1]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o2]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o12]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o13]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o14]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o28]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o29]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o30]; ring, by simp (disch := decide) only [hF.f1, hF.f18]; rw [o31]; ring⟩
theorem tP7 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO7, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 256 = (F 132) * (F 200) ∧
    F 257 = (F 133) * (F 201) ∧
    F 258 = (F 134) * (F 202) ∧
    F 259 = (F 135) * (F 203) ∧
    F 260 = (F 248 - F 228 + F 212 + F 216) * (F 248 - F 240 + F 212 + F 216) ∧
    F 261 = (F 248 - F 240 + F 212 + F 216) * (F 248 - F 228 + F 212 + F 216) ∧
    F 262 = (F 249 - F 229 + F 213 + F 217) * (F 249 - F 241 + F 213 + F 217) ∧
    F 263 = (F 249 - F 241 + F 213 + F 217) * (F 249 - F 229 + F 213 + F 217) ∧
    F 264 = (F 248 - F 240 + F 212 + F 216) * (F 262) ∧
    F 265 = (F 248 - F 228 + F 212 + F 216) * (F 263) ∧
    F 266 = (F 249 - F 241 + F 213 + F 217) * (F 260) ∧
    F 267 = (F 249 - F 229 + F 213 + F 217) * (F 261) ∧
    F 268 = (F 248 - F 228 + F 212 + F 216) * (F 264) ∧
    F 269 = (F 248 - F 240 + F 212 + F 216) * (F 265) ∧
    F 270 = (F 249 - F 229 + F 213 + F 217) * (F 266) ∧
    F 271 = (F 249 - F 241 + F 213 + F 217) * (F 267) ∧
    F 272 = (F 268) * (F 268) ∧
    F 273 = (F 269) * (F 269) ∧
    F 274 = (F 270) * (F 270) ∧
    F 275 = (F 271) * (F 271) ∧
    F 276 = (F 272) * (F 268) ∧
    F 277 = (F 273) * (F 269) ∧
    F 278 = (F 274) * (F 270) ∧
    F 279 = (F 275) * (F 271) ∧
    F 280 = (F 272) * (F 228 - F 212 - F 216) ∧
    F 281 = (F 273) * (F 240 - F 212 - F 216) ∧
    F 282 = (F 274) * (F 229 - F 213 - F 217) ∧
    F 283 = (F 275) * (F 241 - F 213 - F 217) ∧
    F 284 = (F 272) * (F 248) ∧
    F 285 = (F 273) * (F 248) ∧
    F 286 = (F 274) * (F 249) ∧
    F 287 = (F 275) * (F 249) := by
  simp only [tO7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP8 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO8, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 288 = (F 276) * (F 232 - F 220) ∧
    F 289 = (F 277) * (F 244 - F 220) ∧
    F 290 = (F 278) * (F 233 - F 221) ∧
    F 291 = (F 279) * (F 245 - F 221) ∧
    F 292 = (F 252 - F 232 + F 220) * (F 264) ∧
    F 293 = (F 252 - F 244 + F 220) * (F 265) ∧
    F 294 = (F 253 - F 233 + F 221) * (F 266) ∧
    F 295 = (F 253 - F 245 + F 221) * (F 267) ∧
    F 296 = (F 292) * (F 292) ∧
    F 297 = (F 293) * (F 293) ∧
    F 298 = (F 294) * (F 294) ∧
    F 299 = (F 295) * (F 295) ∧
    F 300 = (F 292) * (2 * F 280 + F 284 - F 296) ∧
    F 301 = (F 293) * (2 * F 281 + F 285 - F 297) ∧
    F 302 = (F 294) * (2 * F 282 + F 286 - F 298) ∧
    F 303 = (F 295) * (2 * F 283 + F 287 - F 299) ∧
    F 304 = (-(F 252) - F 232 + F 220) * (F 264) ∧
    F 305 = (-(F 252) - F 244 + F 220) * (F 265) ∧
    F 306 = (-(F 253) - F 233 + F 221) * (F 266) ∧
    F 307 = (-(F 253) - F 245 + F 221) * (F 267) ∧
    F 308 = (F 304) * (F 304) ∧
    F 309 = (F 305) * (F 305) ∧
    F 310 = (F 306) * (F 306) ∧
    F 311 = (F 307) * (F 307) ∧
    F 312 = (F 304) * (2 * F 280 + F 284 - F 308) ∧
    F 313 = (F 305) * (2 * F 281 + F 285 - F 309) ∧
    F 314 = (F 306) * (2 * F 282 + F 286 - F 310) ∧
    F 315 = (F 307) * (2 * F 283 + F 287 - F 311) ∧
    F 316 = (F 250) * (F 272) ∧
    F 317 = (F 250) * (F 273) ∧
    F 318 = (F 250) * (F 274) ∧
    F 319 = (F 250) * (F 275) := by
  simp only [tO8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP9 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO9, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 320 = (F 254) * (F 276) ∧
    F 321 = (F 254) * (F 277) ∧
    F 322 = (F 254) * (F 278) ∧
    F 323 = (F 254) * (F 279) ∧
    F 324 = (F 256) * (F 268) ∧
    F 325 = (F 257) * (F 269) ∧
    F 326 = (F 258) * (F 270) ∧
    F 327 = (F 259) * (F 271) ∧
    F 328 = (F 298 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 298 - F 282 - F 286 - F 308 + F 280 + F 284) ∧
    F 329 = (F 310 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 310 - F 282 - F 286 - F 308 + F 280 + F 284) ∧
    F 330 = (F 299 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 299 - F 283 - F 287 - F 308 + F 280 + F 284) ∧
    F 331 = (F 311 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 311 - F 283 - F 287 - F 308 + F 280 + F 284) ∧
    F 332 = (F 298 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 298 - F 282 - F 286 - F 309 + F 281 + F 285) ∧
    F 333 = (F 310 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 310 - F 282 - F 286 - F 309 + F 281 + F 285) ∧
    F 334 = (F 299 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 299 - F 283 - F 287 - F 309 + F 281 + F 285) ∧
    F 335 = (F 311 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 311 - F 283 - F 287 - F 309 + F 281 + F 285) ∧
    F 336 = (F 328) * (F 332) ∧
    F 337 = (F 329) * (F 333) ∧
    F 338 = (F 330) * (F 334) ∧
    F 339 = (F 331) * (F 335) ∧
    F 340 = (F 336) * (F 337) ∧
    F 341 = (F 337) * (F 336) ∧
    F 342 = (F 338) * (F 339) ∧
    F 343 = (F 339) * (F 338) ∧
    F 344 = (F 337) * (F 342) ∧
    F 345 = (F 336) * (F 343) ∧
    F 346 = (F 339) * (F 340) ∧
    F 347 = (F 338) * (F 341) ∧
    F 348 = (F 336) * (F 344) ∧
    F 349 = (F 337) * (F 345) ∧
    F 350 = (F 338) * (F 346) ∧
    F 351 = (F 339) * (F 347) := by
  simp only [tO9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP10 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO10, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 352 = (F 332) * (F 344) ∧
    F 353 = (F 333) * (F 345) ∧
    F 354 = (F 334) * (F 346) ∧
    F 355 = (F 335) * (F 347) ∧
    F 356 = (F 328) * (F 344) ∧
    F 357 = (F 329) * (F 345) ∧
    F 358 = (F 330) * (F 346) ∧
    F 359 = (F 331) * (F 347) ∧
    F 360 = (F 298 - F 282 - F 286 - F 308 + F 280 + F 284) * (F 352) ∧
    F 361 = (F 310 - F 282 - F 286 - F 308 + F 280 + F 284) * (F 353) ∧
    F 362 = (F 299 - F 283 - F 287 - F 308 + F 280 + F 284) * (F 354) ∧
    F 363 = (F 311 - F 283 - F 287 - F 308 + F 280 + F 284) * (F 355) ∧
    F 364 = (F 298 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 352) ∧
    F 365 = (F 310 - F 282 - F 286 - F 296 + F 280 + F 284) * (F 353) ∧
    F 366 = (F 299 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 354) ∧
    F 367 = (F 311 - F 283 - F 287 - F 296 + F 280 + F 284) * (F 355) ∧
    F 368 = (F 298 - F 282 - F 286 - F 309 + F 281 + F 285) * (F 356) ∧
    F 369 = (F 310 - F 282 - F 286 - F 309 + F 281 + F 285) * (F 357) ∧
    F 370 = (F 299 - F 283 - F 287 - F 309 + F 281 + F 285) * (F 358) ∧
    F 371 = (F 311 - F 283 - F 287 - F 309 + F 281 + F 285) * (F 359) ∧
    F 372 = (F 298 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 356) ∧
    F 373 = (F 310 - F 282 - F 286 - F 297 + F 281 + F 285) * (F 357) ∧
    F 374 = (F 299 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 358) ∧
    F 375 = (F 311 - F 283 - F 287 - F 297 + F 281 + F 285) * (F 359) ∧
    F 376 = (F 348) * (F 348) ∧
    F 377 = (F 349) * (F 349) ∧
    F 378 = (F 350) * (F 350) ∧
    F 379 = (F 351) * (F 351) ∧
    F 380 = (F 376) * (F 348) ∧
    F 381 = (F 377) * (F 349) ∧
    F 382 = (F 378) * (F 350) ∧
    F 383 = (F 379) * (F 351) := by
  simp only [tO10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP11 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO11, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 384 = (F 324) * (F 348) ∧
    F 385 = (F 325) * (F 349) ∧
    F 386 = (F 326) * (F 350) ∧
    F 387 = (F 327) * (F 351) ∧
    F 388 = (F 376) * (F 298 - F 282 - F 286) ∧
    F 389 = (F 377) * (F 310 - F 282 - F 286) ∧
    F 390 = (F 378) * (F 299 - F 283 - F 287) ∧
    F 391 = (F 379) * (F 311 - F 283 - F 287) ∧
    F 392 = (F 376) * (F 296 - F 280 - F 284) ∧
    F 393 = (F 377) * (F 308 - F 280 - F 284) ∧
    F 394 = (F 378) * (F 297 - F 281 - F 285) ∧
    F 395 = (F 379) * (F 309 - F 281 - F 285) ∧
    F 396 = (F 316) * (F 376) ∧
    F 397 = (F 317) * (F 377) ∧
    F 398 = (F 318) * (F 378) ∧
    F 399 = (F 319) * (F 379) ∧
    F 400 = (F 320) * (F 380) ∧
    F 401 = (F 321) * (F 381) ∧
    F 402 = (F 322) * (F 382) ∧
    F 403 = (F 323) * (F 383) ∧
    F 404 = (F 380) * (F 300 - F 288) ∧
    F 405 = (F 381) * (F 312 - F 288) ∧
    F 406 = (F 382) * (F 301 - F 289) ∧
    F 407 = (F 383) * (F 313 - F 289) ∧
    F 408 = (F 384) * (F 31) ∧
    F 409 = (F 385) * (F 31) ∧
    F 410 = (F 386) * (F 31) ∧
    F 411 = (F 387) * (F 31) ∧
    F 412 = (F 408) * (F 408) ∧
    F 413 = (F 409) * (F 409) ∧
    F 414 = (F 410) * (F 410) ∧
    F 415 = (F 411) * (F 411) := by
  simp only [tO11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP12 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO12, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 416 = (F 412) * (F 408) ∧
    F 417 = (F 413) * (F 409) ∧
    F 418 = (F 414) * (F 410) ∧
    F 419 = (F 415) * (F 411) ∧
    F 420 = (F 302 - F 290 - F 300 + F 288) * (F 360) ∧
    F 421 = (F 314 - F 290 - F 300 + F 288) * (F 361) ∧
    F 422 = (F 303 - F 291 - F 300 + F 288) * (F 362) ∧
    F 423 = (F 315 - F 291 - F 300 + F 288) * (F 363) ∧
    F 424 = (F 420) * (F 420) ∧
    F 425 = (F 421) * (F 421) ∧
    F 426 = (F 422) * (F 422) ∧
    F 427 = (F 423) * (F 423) ∧
    F 428 = (F 420) * (2 * F 392 + F 388 - F 424) ∧
    F 429 = (F 421) * (2 * F 392 + F 389 - F 425) ∧
    F 430 = (F 422) * (2 * F 392 + F 390 - F 426) ∧
    F 431 = (F 423) * (2 * F 392 + F 391 - F 427) ∧
    F 432 = (-(F 302) + F 290 - F 300 + F 288) * (F 360) ∧
    F 433 = (-(F 314) + F 290 - F 300 + F 288) * (F 361) ∧
    F 434 = (-(F 303) + F 291 - F 300 + F 288) * (F 362) ∧
    F 435 = (-(F 315) + F 291 - F 300 + F 288) * (F 363) ∧
    F 436 = (F 432) * (F 432) ∧
    F 437 = (F 433) * (F 433) ∧
    F 438 = (F 434) * (F 434) ∧
    F 439 = (F 435) * (F 435) ∧
    F 440 = (F 432) * (2 * F 392 + F 388 - F 436) ∧
    F 441 = (F 433) * (2 * F 392 + F 389 - F 437) ∧
    F 442 = (F 434) * (2 * F 392 + F 390 - F 438) ∧
    F 443 = (F 435) * (2 * F 392 + F 391 - F 439) ∧
    F 444 = (F 302 - F 290 - F 312 + F 288) * (F 364) ∧
    F 445 = (F 314 - F 290 - F 312 + F 288) * (F 365) ∧
    F 446 = (F 303 - F 291 - F 312 + F 288) * (F 366) ∧
    F 447 = (F 315 - F 291 - F 312 + F 288) * (F 367) := by
  simp only [tO12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP13 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO13, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 448 = (F 444) * (F 444) ∧
    F 449 = (F 445) * (F 445) ∧
    F 450 = (F 446) * (F 446) ∧
    F 451 = (F 447) * (F 447) ∧
    F 452 = (F 444) * (2 * F 393 + F 388 - F 448) ∧
    F 453 = (F 445) * (2 * F 393 + F 389 - F 449) ∧
    F 454 = (F 446) * (2 * F 393 + F 390 - F 450) ∧
    F 455 = (F 447) * (2 * F 393 + F 391 - F 451) ∧
    F 456 = (-(F 302) + F 290 - F 312 + F 288) * (F 364) ∧
    F 457 = (-(F 314) + F 290 - F 312 + F 288) * (F 365) ∧
    F 458 = (-(F 303) + F 291 - F 312 + F 288) * (F 366) ∧
    F 459 = (-(F 315) + F 291 - F 312 + F 288) * (F 367) ∧
    F 460 = (F 456) * (F 456) ∧
    F 461 = (F 457) * (F 457) ∧
    F 462 = (F 458) * (F 458) ∧
    F 463 = (F 459) * (F 459) ∧
    F 464 = (F 456) * (2 * F 393 + F 388 - F 460) ∧
    F 465 = (F 457) * (2 * F 393 + F 389 - F 461) ∧
    F 466 = (F 458) * (2 * F 393 + F 390 - F 462) ∧
    F 467 = (F 459) * (2 * F 393 + F 391 - F 463) ∧
    F 468 = (F 302 - F 290 - F 301 + F 289) * (F 368) ∧
    F 469 = (F 314 - F 290 - F 301 + F 289) * (F 369) ∧
    F 470 = (F 303 - F 291 - F 301 + F 289) * (F 370) ∧
    F 471 = (F 315 - F 291 - F 301 + F 289) * (F 371) ∧
    F 472 = (F 468) * (F 468) ∧
    F 473 = (F 469) * (F 469) ∧
    F 474 = (F 470) * (F 470) ∧
    F 475 = (F 471) * (F 471) ∧
    F 476 = (F 468) * (2 * F 394 + F 388 - F 472) ∧
    F 477 = (F 469) * (2 * F 394 + F 389 - F 473) ∧
    F 478 = (F 470) * (2 * F 394 + F 390 - F 474) ∧
    F 479 = (F 471) * (2 * F 394 + F 391 - F 475) := by
  simp only [tO13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP14 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO14, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 480 = (-(F 302) + F 290 - F 301 + F 289) * (F 368) ∧
    F 481 = (-(F 314) + F 290 - F 301 + F 289) * (F 369) ∧
    F 482 = (-(F 303) + F 291 - F 301 + F 289) * (F 370) ∧
    F 483 = (-(F 315) + F 291 - F 301 + F 289) * (F 371) ∧
    F 484 = (F 480) * (F 480) ∧
    F 485 = (F 481) * (F 481) ∧
    F 486 = (F 482) * (F 482) ∧
    F 487 = (F 483) * (F 483) ∧
    F 488 = (F 480) * (2 * F 394 + F 388 - F 484) ∧
    F 489 = (F 481) * (2 * F 394 + F 389 - F 485) ∧
    F 490 = (F 482) * (2 * F 394 + F 390 - F 486) ∧
    F 491 = (F 483) * (2 * F 394 + F 391 - F 487) ∧
    F 492 = (F 302 - F 290 - F 313 + F 289) * (F 372) ∧
    F 493 = (F 314 - F 290 - F 313 + F 289) * (F 373) ∧
    F 494 = (F 303 - F 291 - F 313 + F 289) * (F 374) ∧
    F 495 = (F 315 - F 291 - F 313 + F 289) * (F 375) ∧
    F 496 = (F 492) * (F 492) ∧
    F 497 = (F 493) * (F 493) ∧
    F 498 = (F 494) * (F 494) ∧
    F 499 = (F 495) * (F 495) ∧
    F 500 = (F 492) * (2 * F 395 + F 388 - F 496) ∧
    F 501 = (F 493) * (2 * F 395 + F 389 - F 497) ∧
    F 502 = (F 494) * (2 * F 395 + F 390 - F 498) ∧
    F 503 = (F 495) * (2 * F 395 + F 391 - F 499) ∧
    F 504 = (-(F 302) + F 290 - F 313 + F 289) * (F 372) ∧
    F 505 = (-(F 314) + F 290 - F 313 + F 289) * (F 373) ∧
    F 506 = (-(F 303) + F 291 - F 313 + F 289) * (F 374) ∧
    F 507 = (-(F 315) + F 291 - F 313 + F 289) * (F 375) ∧
    F 508 = (F 504) * (F 504) ∧
    F 509 = (F 505) * (F 505) ∧
    F 510 = (F 506) * (F 506) ∧
    F 511 = (F 507) * (F 507) := by
  simp only [tO14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring, by simp (disch := decide) only [hF.f1]; rw [o4]; ring, by simp (disch := decide) only [hF.f1]; rw [o5]; ring, by simp (disch := decide) only [hF.f1]; rw [o6]; ring, by simp (disch := decide) only [hF.f1]; rw [o7]; ring, by simp (disch := decide) only [hF.f1]; rw [o8]; ring, by simp (disch := decide) only [hF.f1]; rw [o9]; ring, by simp (disch := decide) only [hF.f1]; rw [o10]; ring, by simp (disch := decide) only [hF.f1]; rw [o11]; ring, by simp (disch := decide) only [hF.f1]; rw [o12]; ring, by simp (disch := decide) only [hF.f1]; rw [o13]; ring, by simp (disch := decide) only [hF.f1]; rw [o14]; ring, by simp (disch := decide) only [hF.f1]; rw [o15]; ring, by simp (disch := decide) only [hF.f1]; rw [o16]; ring, by simp (disch := decide) only [hF.f1]; rw [o17]; ring, by simp (disch := decide) only [hF.f1]; rw [o18]; ring, by simp (disch := decide) only [hF.f1]; rw [o19]; ring, by simp (disch := decide) only [hF.f1]; rw [o20]; ring, by simp (disch := decide) only [hF.f1]; rw [o21]; ring, by simp (disch := decide) only [hF.f1]; rw [o22]; ring, by simp (disch := decide) only [hF.f1]; rw [o23]; ring, by simp (disch := decide) only [hF.f1]; rw [o24]; ring, by simp (disch := decide) only [hF.f1]; rw [o25]; ring, by simp (disch := decide) only [hF.f1]; rw [o26]; ring, by simp (disch := decide) only [hF.f1]; rw [o27]; ring, by simp (disch := decide) only [hF.f1]; rw [o28]; ring, by simp (disch := decide) only [hF.f1]; rw [o29]; ring, by simp (disch := decide) only [hF.f1]; rw [o30]; ring, by simp (disch := decide) only [hF.f1]; rw [o31]; ring⟩
theorem tP15 (E F : Nat → Fe C) (hF : RscOk E F) (hok : ∀ q ∈ tO15, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    F 512 = (F 504) * (2 * F 395 + F 388 - F 508) ∧
    F 513 = (F 505) * (2 * F 395 + F 389 - F 509) ∧
    F 514 = (F 506) * (2 * F 395 + F 390 - F 510) ∧
    F 515 = (F 507) * (2 * F 395 + F 391 - F 511) := by
  simp only [tO15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3⟩ := hok
  exact ⟨by simp (disch := decide) only [hF.f1]; rw [o0]; ring, by simp (disch := decide) only [hF.f1]; rw [o1]; ring, by simp (disch := decide) only [hF.f1]; rw [o2]; ring, by simp (disch := decide) only [hF.f1]; rw [o3]; ring⟩
theorem tC (hC : Law C) {P : Point C} (E : Nat → Fe C) (hp : TPr E) (ha : AM3 C) (h4 : (4 : Fe C) ≠ 0) (h144 : (144 : Fe C) ≠ 0)
    (hi : 24 * E 31 = 1)
    (c0 : Chain C) (k0 : Fe C) (hc0 : c0.Ok) (hpl0 : PlaneSt c0 (E 0) (E 1) (E 2) (E 3) k0)
    (hz0 : zmul 1 P = .affine c0.x0 c0.y0)
    (c1 : Chain C) (k1 : Fe C) (hc1 : c1.Ok) (hpl1 : PlaneSt c1 (E 4) (E 5) (E 6) (E 7) k1)
    (hz1 : zmul 2 P = .affine c1.x0 c1.y0)
    (c2 : Chain C) (k2 : Fe C) (hc2 : c2.Ok) (hpl2 : PlaneSt c2 (E 8) (E 9) (E 10) (E 11) k2)
    (hz2 : zmul V1 P = .affine c2.x0 c2.y0)
    (c3 : Chain C) (k3 : Fe C) (hc3 : c3.Ok) (hpl3 : PlaneSt c3 (E 12) (E 13) (E 14) (E 15) k3)
    (hz3 : zmul V2 P = .affine c3.x0 c3.y0)
    (c4 : Chain C) (k4 : Fe C) (hc4 : c4.Ok) (hpl4 : PlaneSt c4 (E 16) (E 17) (E 18) (E 19) k4)
    (hz4 : zmul V3 P = .affine c4.x0 c4.y0)
    (c5 : Chain C) (k5 : Fe C) (hc5 : c5.Ok) (hpl5 : PlaneSt c5 (E 20) (E 21) (E 22) (E 23) k5)
    (hz5 : zmul V4 P = .affine c5.x0 c5.y0)
    (c6 : Chain C) (k6 : Fe C) (hc6 : c6.Ok) (hpl6 : PlaneSt c6 (E 24) (E 25) (E 26) (E 27) k6)
    (hz6 : zmul V5 P = .affine c6.x0 c6.y0) :
    E 132 ≠ 0 ∧
    E 133 = E 132 ∧
    E 134 = E 132 ∧
    E 135 = E 132 ∧
    Sc (E 132 * E 31) (3 * E 156) (6 * E 164) (zmul 1 P) ∧
    Sc (E 132 * E 31) (3 * E 157) (6 * E 165) (zmul V1 P) ∧
    Sc (E 132 * E 31) (3 * E 158) (6 * E 166) (zmul V2 P) ∧
    Sc (E 132 * E 31) (3 * E 159) (6 * E 167) (zmul V3 P) ∧
    Sc (E 132 * E 31) (3 * E 180) (6 * E 188) (zmul V4 P) ∧
    Sc (E 132 * E 31) (3 * E 181) (6 * E 189) (zmul V5 P) ∧
    Sc (E 132 * E 31) (3 * E 182) (6 * E 190) (zmul 2 P) ∧
    Sc (E 132 * E 31) (3 * E 183) (6 * E 191) (zmul 2 P) := by
  obtain ⟨cF1, cF2, cF3, cF0⟩ := cof4 hp.p23_0 hp.p23_1 hp.p23_2 hp.p23_3 hp.p24_0 hp.p24_1 hp.p24_2 hp.p24_3 hp.p25_0 hp.p25_1 hp.p25_2 hp.p25_3
  have z0_0 := exitZ (Zq := E 60 - 4 * E 64) hC ha h4 h144 hc0 hpl0 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p0_0 hp.p1_0 hp.p2_0 hp.p6_0 hp.p7_0 hp.p8_0
  have z0_1 := exitZ (Zq := E 61 - 4 * E 65) hC ha h4 h144 hc2 hpl2 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p0_1 hp.p1_1 hp.p2_1 hp.p6_1 hp.p7_1 hp.p8_1
  have z0_2 := exitZ (Zq := E 62 - 4 * E 66) hC ha h4 h144 hc3 hpl3 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p0_2 hp.p1_2 hp.p2_2 hp.p6_2 hp.p7_2 hp.p8_2
  have z0_3 := exitZ (Zq := E 63 - 4 * E 67) hC ha h4 h144 hc4 hpl4 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p0_3 hp.p1_3 hp.p2_3 hp.p6_3 hp.p7_3 hp.p8_3
  have z1_0 := exitZ (Zq := E 104 - 4 * E 108) hC ha h4 h144 hc5 hpl5 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p11_0 hp.p12_0 hp.p13_0 hp.p17_0 hp.p18_0 hp.p19_0
  have z1_1 := exitZ (Zq := E 105 - 4 * E 109) hC ha h4 h144 hc6 hpl6 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p11_1 hp.p12_1 hp.p13_1 hp.p17_1 hp.p18_1 hp.p19_1
  have z1_2 := exitZ (Zq := E 106 - 4 * E 110) hC ha h4 h144 hc1 hpl1 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p11_2 hp.p12_2 hp.p13_2 hp.p17_2 hp.p18_2 hp.p19_2
  have z1_3 := exitZ (Zq := E 107 - 4 * E 111) hC ha h4 h144 hc1 hpl1 (by ring) (by ring) (by ring) (by ring) (by ring) hp.p11_3 hp.p12_3 hp.p13_3 hp.p17_3 hp.p18_3 hp.p19_3
  have hF0 : E 132 ≠ 0 := by
    rw [cF0, hp.p22_0, hp.p22_1, hp.p22_2, hp.p22_3]
    exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero z0_0 z1_0) (hC.mul_ne_zero z0_1 z1_1))
      (hC.mul_ne_zero z0_2 z1_2)) (hC.mul_ne_zero z0_3 z1_3)
  have sC0_0 : Sc (E 132 * E 31) (3 * E 156) (6 * E 164) (zmul 1 P) := by
    have := exitCom (X := 3 * E 156) (Y := 6 * E 164) hC ha h4 hc0 hpl0 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p0_0 hp.p1_0 hp.p2_0 hp.p3_0 hp.p4_0 hp.p5_0 hp.p6_0 hp.p7_0 hp.p8_0 hp.p9_0 hp.p10_0 hp.p28_0 hp.p29_0 hp.p30_0 hp.p31_0 hp.p32_0 hp.p33_0 (caL hp.p26_0 hp.p22_0 hp.p25_0) hi hF0
    rwa [← hz0] at this
  have sC0_1 : Sc (E 132 * E 31) (3 * E 157) (6 * E 165) (zmul V1 P) := by
    have := exitCom (X := 3 * E 157) (Y := 6 * E 165) hC ha h4 hc2 hpl2 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p0_1 hp.p1_1 hp.p2_1 hp.p3_1 hp.p4_1 hp.p5_1 hp.p6_1 hp.p7_1 hp.p8_1 hp.p9_1 hp.p10_1 hp.p28_1 hp.p29_1 hp.p30_1 hp.p31_1 hp.p32_1 hp.p33_1 (caL hp.p26_1 hp.p22_1 (by rw [← cF1]; exact hp.p25_1)) hi hF0
    rwa [← hz2] at this
  have sC0_2 : Sc (E 132 * E 31) (3 * E 158) (6 * E 166) (zmul V2 P) := by
    have := exitCom (X := 3 * E 158) (Y := 6 * E 166) hC ha h4 hc3 hpl3 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p0_2 hp.p1_2 hp.p2_2 hp.p3_2 hp.p4_2 hp.p5_2 hp.p6_2 hp.p7_2 hp.p8_2 hp.p9_2 hp.p10_2 hp.p28_2 hp.p29_2 hp.p30_2 hp.p31_2 hp.p32_2 hp.p33_2 (caL hp.p26_2 hp.p22_2 (by rw [← cF2]; exact hp.p25_2)) hi hF0
    rwa [← hz3] at this
  have sC0_3 : Sc (E 132 * E 31) (3 * E 159) (6 * E 167) (zmul V3 P) := by
    have := exitCom (X := 3 * E 159) (Y := 6 * E 167) hC ha h4 hc4 hpl4 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p0_3 hp.p1_3 hp.p2_3 hp.p3_3 hp.p4_3 hp.p5_3 hp.p6_3 hp.p7_3 hp.p8_3 hp.p9_3 hp.p10_3 hp.p28_3 hp.p29_3 hp.p30_3 hp.p31_3 hp.p32_3 hp.p33_3 (caL hp.p26_3 hp.p22_3 (by rw [← cF3]; exact hp.p25_3)) hi hF0
    rwa [← hz4] at this
  have sC1_0 : Sc (E 132 * E 31) (3 * E 180) (6 * E 188) (zmul V4 P) := by
    have := exitCom (X := 3 * E 180) (Y := 6 * E 188) hC ha h4 hc5 hpl5 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p11_0 hp.p12_0 hp.p13_0 hp.p14_0 hp.p15_0 hp.p16_0 hp.p17_0 hp.p18_0 hp.p19_0 hp.p20_0 hp.p21_0 hp.p34_0 hp.p35_0 hp.p36_0 hp.p37_0 hp.p38_0 hp.p39_0 (cbL hp.p27_0 hp.p22_0 hp.p25_0) hi hF0
    rwa [← hz5] at this
  have sC1_1 : Sc (E 132 * E 31) (3 * E 181) (6 * E 189) (zmul V5 P) := by
    have := exitCom (X := 3 * E 181) (Y := 6 * E 189) hC ha h4 hc6 hpl6 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p11_1 hp.p12_1 hp.p13_1 hp.p14_1 hp.p15_1 hp.p16_1 hp.p17_1 hp.p18_1 hp.p19_1 hp.p20_1 hp.p21_1 hp.p34_1 hp.p35_1 hp.p36_1 hp.p37_1 hp.p38_1 hp.p39_1 (cbL hp.p27_1 hp.p22_1 (by rw [← cF1]; exact hp.p25_1)) hi hF0
    rwa [← hz6] at this
  have sC1_2 : Sc (E 132 * E 31) (3 * E 182) (6 * E 190) (zmul 2 P) := by
    have := exitCom (X := 3 * E 182) (Y := 6 * E 190) hC ha h4 hc1 hpl1 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p11_2 hp.p12_2 hp.p13_2 hp.p14_2 hp.p15_2 hp.p16_2 hp.p17_2 hp.p18_2 hp.p19_2 hp.p20_2 hp.p21_2 hp.p34_2 hp.p35_2 hp.p36_2 hp.p37_2 hp.p38_2 hp.p39_2 (cbL hp.p27_2 hp.p22_2 (by rw [← cF2]; exact hp.p25_2)) hi hF0
    rwa [← hz1] at this
  have sC1_3 : Sc (E 132 * E 31) (3 * E 183) (6 * E 191) (zmul 2 P) := by
    have := exitCom (X := 3 * E 183) (Y := 6 * E 191) hC ha h4 hc1 hpl1 (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) hp.p11_3 hp.p12_3 hp.p13_3 hp.p14_3 hp.p15_3 hp.p16_3 hp.p17_3 hp.p18_3 hp.p19_3 hp.p20_3 hp.p21_3 hp.p34_3 hp.p35_3 hp.p36_3 hp.p37_3 hp.p38_3 hp.p39_3 (cbL hp.p27_3 hp.p22_3 (by rw [← cF3]; exact hp.p25_3)) hi hF0
    rwa [← hz1] at this
  exact ⟨hF0, cF1, cF2, cF3, sC0_0, sC0_1, sC0_2, sC0_3, sC1_0, sC1_1, sC1_2, sC1_3⟩

theorem t1 (hC : Law C) {P : Point C} (hO : PrimeOrder C) (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : BB < C.n) (E : Nat → Fe C) (hp : TPr E)
    (sC1_1 : Sc (E 132 * E 31) (3 * E 181) (6 * E 189) (zmul V5 P)) (sC1_0 : Sc (E 132 * E 31) (3 * E 180) (6 * E 188) (zmul V4 P)) (sC0_2 : Sc (E 132 * E 31) (3 * E 158) (6 * E 166) (zmul V2 P)) (sC0_1 : Sc (E 132 * E 31) (3 * E 157) (6 * E 165) (zmul V1 P)) (sC0_3 : Sc (E 132 * E 31) (3 * E 159) (6 * E 167) (zmul V3 P)) (sC0_0 : Sc (E 132 * E 31) (3 * E 156) (6 * E 164) (zmul 1 P)) (sC1_2 : Sc (E 132 * E 31) (3 * E 182) (6 * E 190) (zmul 2 P)) :
    E 200 ≠ 0 ∧
    E 201 = E 200 ∧
    E 202 = E 200 ∧
    E 203 = E 200 ∧
    Sc (E 132 * E 31 * E 200) (E 228 - E 212 - E 216) (E 232 - E 220) (zmul (V5 + V4) P) ∧
    Sc (E 132 * E 31 * E 200) (E 240 - E 212 - E 216) (E 244 - E 220) (zmul (V5 + -V4) P) ∧
    Sc (E 132 * E 31 * E 200) (E 248) (E 252) (zmul V3 P) ∧
    Sc (E 132 * E 31 * E 200) (E 229 - E 213 - E 217) (E 233 - E 221) (zmul (V2 + V1) P) ∧
    Sc (E 132 * E 31 * E 200) (E 241 - E 213 - E 217) (E 245 - E 221) (zmul (V2 + -V1) P) ∧
    Sc (E 132 * E 31 * E 200) (E 249) (E 253) (zmul 1 P) ∧
    Sc (E 132 * E 31 * E 200) (E 230 - E 214 - E 218) (E 234 - E 222) (zmul (V5 + V4) P) ∧
    Sc (E 132 * E 31 * E 200) (E 242 - E 214 - E 218) (E 246 - E 222) (zmul (V5 + -V4) P) ∧
    Sc (E 132 * E 31 * E 200) (E 250) (E 254) (zmul 2 P) ∧
    Sc (E 132 * E 31 * E 200) (E 231 - E 215 - E 219) (E 235 - E 223) (zmul (V2 + V1) P) ∧
    Sc (E 132 * E 31 * E 200) (E 243 - E 215 - E 219) (E 247 - E 223) (zmul (V2 + -V1) P) ∧
    Sc (E 132 * E 31 * E 200) (E 251) (E 255) (zmul 2 P) := by
  obtain ⟨cQ1, cQ2, cQ3, cQ0⟩ := cof4 hp.p40_0 hp.p40_1 hp.p40_2 hp.p40_3 hp.p41_0 hp.p41_1 hp.p41_2 hp.p41_3 hp.p42_0 hp.p42_1 hp.p42_2 hp.p42_3
  have x0 : afx (zmul V5 P) ≠ afx (zmul V4 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n0 := sc_hne (h := 3 * E 180 - 3 * E 181) hC sC1_1 sC1_0 x0 (by ring)
  have x1 : afx (zmul V2 P) ≠ afx (zmul V1 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n1 := sc_hne (h := 3 * E 157 - 3 * E 158) hC sC0_2 sC0_1 x1 (by ring)
  have x2 : afx (zmul V5 P) ≠ afx (zmul V4 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n2 := sc_hne (h := 3 * E 180 - 3 * E 181) hC sC1_1 sC1_0 x2 (by ring)
  have x3 : afx (zmul V2 P) ≠ afx (zmul V1 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n3 := sc_hne (h := 3 * E 157 - 3 * E 158) hC sC0_2 sC0_1 x3 (by ring)
  have hQ : E 200 ≠ 0 := by rw [cQ0]; exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero n0 n1) n2) n3
  have t1p_0 : Sc (E 132 * E 31 * E 200) (E 228 - E 212 - E 216) (E 232 - E 220) (zmul (V5 + V4) P) := by
    have := lvlG (Xn := E 228 - E 212 - E 216) (Yn := E 232 - E 220) (h := 3 * E 180 - 3 * E 181) (xa := E 212) (xb := E 216) (ya := E 220) hC sC1_1 sC1_0 x0 hQ (by ring) hp.p42_0.symm rfl rfl
      (by rw [hp.p45_0, hp.p43_0]) (by rw [hp.p46_0, hp.p43_0])
      (by rw [hp.p47_0, hp.p44_0, hp.p43_0]) (by ring) hp.p48_0 hp.p49_0 (by ring) hp.p50_0 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t1m_0 : Sc (E 132 * E 31 * E 200) (E 240 - E 212 - E 216) (E 244 - E 220) (zmul (V5 + -V4) P) := by
    have := lvlGM (Xn := E 240 - E 212 - E 216) (Yn := E 244 - E 220) (h := 3 * E 180 - 3 * E 181) (xa := E 212) (xb := E 216) (ya := E 220) hC sC1_1 sC1_0 x0 hQ (by ring) hp.p42_0.symm rfl rfl
      (by rw [hp.p45_0, hp.p43_0]) (by rw [hp.p46_0, hp.p43_0])
      (by rw [hp.p47_0, hp.p44_0, hp.p43_0]) (by ring) hp.p51_0 hp.p52_0 (by ring) hp.p53_0 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t1o_0 : Sc (E 132 * E 31 * E 200) (E 248) (E 252) (zmul V3 P) :=
    scl hC sC0_3 hQ rfl rfl (by rw [hp.p54_0, hp.p43_0]) (by rw [hp.p55_0, hp.p44_0, hp.p43_0])
  have t1p_1 : Sc (E 132 * E 31 * E 200) (E 229 - E 213 - E 217) (E 233 - E 221) (zmul (V2 + V1) P) := by
    have := lvlG (Xn := E 229 - E 213 - E 217) (Yn := E 233 - E 221) (h := 3 * E 157 - 3 * E 158) (xa := E 213) (xb := E 217) (ya := E 221) hC sC0_2 sC0_1 x1 hQ (by ring) (by rw [← hp.p42_1, cQ1]) rfl rfl
      (by rw [hp.p45_1, hp.p43_1, cQ1]) (by rw [hp.p46_1, hp.p43_1, cQ1])
      (by rw [hp.p47_1, hp.p44_1, hp.p43_1, cQ1]) (by ring) hp.p48_1 hp.p49_1 (by ring) hp.p50_1 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t1m_1 : Sc (E 132 * E 31 * E 200) (E 241 - E 213 - E 217) (E 245 - E 221) (zmul (V2 + -V1) P) := by
    have := lvlGM (Xn := E 241 - E 213 - E 217) (Yn := E 245 - E 221) (h := 3 * E 157 - 3 * E 158) (xa := E 213) (xb := E 217) (ya := E 221) hC sC0_2 sC0_1 x1 hQ (by ring) (by rw [← hp.p42_1, cQ1]) rfl rfl
      (by rw [hp.p45_1, hp.p43_1, cQ1]) (by rw [hp.p46_1, hp.p43_1, cQ1])
      (by rw [hp.p47_1, hp.p44_1, hp.p43_1, cQ1]) (by ring) hp.p51_1 hp.p52_1 (by ring) hp.p53_1 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t1o_1 : Sc (E 132 * E 31 * E 200) (E 249) (E 253) (zmul 1 P) :=
    scl hC sC0_0 hQ rfl rfl (by rw [hp.p54_1, hp.p43_1, cQ1]) (by rw [hp.p55_1, hp.p44_1, hp.p43_1, cQ1])
  have t1p_2 : Sc (E 132 * E 31 * E 200) (E 230 - E 214 - E 218) (E 234 - E 222) (zmul (V5 + V4) P) := by
    have := lvlG (Xn := E 230 - E 214 - E 218) (Yn := E 234 - E 222) (h := 3 * E 180 - 3 * E 181) (xa := E 214) (xb := E 218) (ya := E 222) hC sC1_1 sC1_0 x2 hQ (by ring) (by rw [← hp.p42_2, cQ2]) rfl rfl
      (by rw [hp.p45_2, hp.p43_2, cQ2]) (by rw [hp.p46_2, hp.p43_2, cQ2])
      (by rw [hp.p47_2, hp.p44_2, hp.p43_2, cQ2]) (by ring) hp.p48_2 hp.p49_2 (by ring) hp.p50_2 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t1m_2 : Sc (E 132 * E 31 * E 200) (E 242 - E 214 - E 218) (E 246 - E 222) (zmul (V5 + -V4) P) := by
    have := lvlGM (Xn := E 242 - E 214 - E 218) (Yn := E 246 - E 222) (h := 3 * E 180 - 3 * E 181) (xa := E 214) (xb := E 218) (ya := E 222) hC sC1_1 sC1_0 x2 hQ (by ring) (by rw [← hp.p42_2, cQ2]) rfl rfl
      (by rw [hp.p45_2, hp.p43_2, cQ2]) (by rw [hp.p46_2, hp.p43_2, cQ2])
      (by rw [hp.p47_2, hp.p44_2, hp.p43_2, cQ2]) (by ring) hp.p51_2 hp.p52_2 (by ring) hp.p53_2 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t1o_2 : Sc (E 132 * E 31 * E 200) (E 250) (E 254) (zmul 2 P) :=
    scl hC sC1_2 hQ rfl rfl (by rw [hp.p54_2, hp.p43_2, cQ2]) (by rw [hp.p55_2, hp.p44_2, hp.p43_2, cQ2])
  have t1p_3 : Sc (E 132 * E 31 * E 200) (E 231 - E 215 - E 219) (E 235 - E 223) (zmul (V2 + V1) P) := by
    have := lvlG (Xn := E 231 - E 215 - E 219) (Yn := E 235 - E 223) (h := 3 * E 157 - 3 * E 158) (xa := E 215) (xb := E 219) (ya := E 223) hC sC0_2 sC0_1 x3 hQ (by ring) (by rw [← hp.p42_3, cQ3]) rfl rfl
      (by rw [hp.p45_3, hp.p43_3, cQ3]) (by rw [hp.p46_3, hp.p43_3, cQ3])
      (by rw [hp.p47_3, hp.p44_3, hp.p43_3, cQ3]) (by ring) hp.p48_3 hp.p49_3 (by ring) hp.p50_3 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t1m_3 : Sc (E 132 * E 31 * E 200) (E 243 - E 215 - E 219) (E 247 - E 223) (zmul (V2 + -V1) P) := by
    have := lvlGM (Xn := E 243 - E 215 - E 219) (Yn := E 247 - E 223) (h := 3 * E 157 - 3 * E 158) (xa := E 215) (xb := E 219) (ya := E 223) hC sC0_2 sC0_1 x3 hQ (by ring) (by rw [← hp.p42_3, cQ3]) rfl rfl
      (by rw [hp.p45_3, hp.p43_3, cQ3]) (by rw [hp.p46_3, hp.p43_3, cQ3])
      (by rw [hp.p47_3, hp.p44_3, hp.p43_3, cQ3]) (by ring) hp.p51_3 hp.p52_3 (by ring) hp.p53_3 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t1o_3 : Sc (E 132 * E 31 * E 200) (E 251) (E 255) (zmul 2 P) :=
    scl hC sC1_2 hQ rfl rfl (by rw [hp.p54_3, hp.p43_3, cQ3]) (by rw [hp.p55_3, hp.p44_3, hp.p43_3, cQ3])
  exact ⟨hQ, cQ1, cQ2, cQ3, t1p_0, t1m_0, t1o_0, t1p_1, t1m_1, t1o_1, t1p_2, t1m_2, t1o_2, t1p_3, t1m_3, t1o_3⟩

theorem t2 (hC : Law C) {P : Point C} (hO : PrimeOrder C) (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : BB < C.n) (E : Nat → Fe C) (hp : TPr E)
    (t1p_0 : Sc (E 132 * E 31 * E 200) (E 228 - E 212 - E 216) (E 232 - E 220) (zmul (V5 + V4) P)) (t1o_0 : Sc (E 132 * E 31 * E 200) (E 248) (E 252) (zmul V3 P)) (t1m_0 : Sc (E 132 * E 31 * E 200) (E 240 - E 212 - E 216) (E 244 - E 220) (zmul (V5 + -V4) P)) (t1p_1 : Sc (E 132 * E 31 * E 200) (E 229 - E 213 - E 217) (E 233 - E 221) (zmul (V2 + V1) P)) (t1o_1 : Sc (E 132 * E 31 * E 200) (E 249) (E 253) (zmul 1 P)) (t1m_1 : Sc (E 132 * E 31 * E 200) (E 241 - E 213 - E 217) (E 245 - E 221) (zmul (V2 + -V1) P)) (t1o_2 : Sc (E 132 * E 31 * E 200) (E 250) (E 254) (zmul 2 P)) :
    E 268 ≠ 0 ∧
    E 269 = E 268 ∧
    E 270 = E 268 ∧
    E 271 = E 268 ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 296 - E 280 - E 284) (E 300 - E 288) (zmul ((V5 + V4) + V3) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 308 - E 280 - E 284) (E 312 - E 288) (zmul ((V5 + V4) + -V3) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 316) (E 320) (zmul 2 P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 297 - E 281 - E 285) (E 301 - E 289) (zmul ((V5 + -V4) + V3) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 309 - E 281 - E 285) (E 313 - E 289) (zmul ((V5 + -V4) + -V3) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 317) (E 321) (zmul 2 P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 298 - E 282 - E 286) (E 302 - E 290) (zmul ((V2 + V1) + 1) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 310 - E 282 - E 286) (E 314 - E 290) (zmul ((V2 + V1) + -1) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 318) (E 322) (zmul 2 P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 299 - E 283 - E 287) (E 303 - E 291) (zmul ((V2 + -V1) + 1) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 311 - E 283 - E 287) (E 315 - E 291) (zmul ((V2 + -V1) + -1) P) ∧
    Sc (E 132 * E 31 * E 200 * E 268) (E 319) (E 323) (zmul 2 P) := by
  obtain ⟨cQ1, cQ2, cQ3, cQ0⟩ := cof4 hp.p57_0 hp.p57_1 hp.p57_2 hp.p57_3 hp.p58_0 hp.p58_1 hp.p58_2 hp.p58_3 hp.p59_0 hp.p59_1 hp.p59_2 hp.p59_3
  have x0 : afx (zmul (V5 + V4) P) ≠ afx (zmul V3 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n0 := sc_hne (h := E 248 - E 228 + E 212 + E 216) hC t1p_0 t1o_0 x0 (by ring)
  have x1 : afx (zmul (V5 + -V4) P) ≠ afx (zmul V3 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n1 := sc_hne (h := E 248 - E 240 + E 212 + E 216) hC t1m_0 t1o_0 x1 (by ring)
  have x2 : afx (zmul (V2 + V1) P) ≠ afx (zmul 1 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n2 := sc_hne (h := E 249 - E 229 + E 213 + E 217) hC t1p_1 t1o_1 x2 (by ring)
  have x3 : afx (zmul (V2 + -V1) P) ≠ afx (zmul 1 P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide)) (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide))
  have n3 := sc_hne (h := E 249 - E 241 + E 213 + E 217) hC t1m_1 t1o_1 x3 (by ring)
  have hQ : E 268 ≠ 0 := by rw [cQ0]; exact hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero n0 n1) n2) n3
  have t2p_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 296 - E 280 - E 284) (E 300 - E 288) (zmul ((V5 + V4) + V3) P) := by
    have := lvlG (Xn := E 296 - E 280 - E 284) (Yn := E 300 - E 288) (h := E 248 - E 228 + E 212 + E 216) (xa := E 280) (xb := E 284) (ya := E 288) hC t1p_0 t1o_0 x0 hQ (by ring) hp.p59_0.symm rfl rfl
      (by rw [hp.p62_0, hp.p60_0]) (by rw [hp.p63_0, hp.p60_0])
      (by rw [hp.p64_0, hp.p61_0, hp.p60_0]) (by ring) hp.p65_0 hp.p66_0 (by ring) hp.p67_0 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t2m_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 308 - E 280 - E 284) (E 312 - E 288) (zmul ((V5 + V4) + -V3) P) := by
    have := lvlGM (Xn := E 308 - E 280 - E 284) (Yn := E 312 - E 288) (h := E 248 - E 228 + E 212 + E 216) (xa := E 280) (xb := E 284) (ya := E 288) hC t1p_0 t1o_0 x0 hQ (by ring) hp.p59_0.symm rfl rfl
      (by rw [hp.p62_0, hp.p60_0]) (by rw [hp.p63_0, hp.p60_0])
      (by rw [hp.p64_0, hp.p61_0, hp.p60_0]) (by ring) hp.p68_0 hp.p69_0 (by ring) hp.p70_0 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t2o_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 316) (E 320) (zmul 2 P) :=
    scl hC t1o_2 hQ rfl rfl (by rw [hp.p71_0, hp.p60_0]) (by rw [hp.p72_0, hp.p61_0, hp.p60_0])
  have t2p_1 : Sc (E 132 * E 31 * E 200 * E 268) (E 297 - E 281 - E 285) (E 301 - E 289) (zmul ((V5 + -V4) + V3) P) := by
    have := lvlG (Xn := E 297 - E 281 - E 285) (Yn := E 301 - E 289) (h := E 248 - E 240 + E 212 + E 216) (xa := E 281) (xb := E 285) (ya := E 289) hC t1m_0 t1o_0 x1 hQ (by ring) (by rw [← hp.p59_1, cQ1]) rfl rfl
      (by rw [hp.p62_1, hp.p60_1, cQ1]) (by rw [hp.p63_1, hp.p60_1, cQ1])
      (by rw [hp.p64_1, hp.p61_1, hp.p60_1, cQ1]) (by ring) hp.p65_1 hp.p66_1 (by ring) hp.p67_1 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t2m_1 : Sc (E 132 * E 31 * E 200 * E 268) (E 309 - E 281 - E 285) (E 313 - E 289) (zmul ((V5 + -V4) + -V3) P) := by
    have := lvlGM (Xn := E 309 - E 281 - E 285) (Yn := E 313 - E 289) (h := E 248 - E 240 + E 212 + E 216) (xa := E 281) (xb := E 285) (ya := E 289) hC t1m_0 t1o_0 x1 hQ (by ring) (by rw [← hp.p59_1, cQ1]) rfl rfl
      (by rw [hp.p62_1, hp.p60_1, cQ1]) (by rw [hp.p63_1, hp.p60_1, cQ1])
      (by rw [hp.p64_1, hp.p61_1, hp.p60_1, cQ1]) (by ring) hp.p68_1 hp.p69_1 (by ring) hp.p70_1 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t2o_1 : Sc (E 132 * E 31 * E 200 * E 268) (E 317) (E 321) (zmul 2 P) :=
    scl hC t1o_2 hQ rfl rfl (by rw [hp.p71_1, hp.p60_1, cQ1]) (by rw [hp.p72_1, hp.p61_1, hp.p60_1, cQ1])
  have t2p_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 298 - E 282 - E 286) (E 302 - E 290) (zmul ((V2 + V1) + 1) P) := by
    have := lvlG (Xn := E 298 - E 282 - E 286) (Yn := E 302 - E 290) (h := E 249 - E 229 + E 213 + E 217) (xa := E 282) (xb := E 286) (ya := E 290) hC t1p_1 t1o_1 x2 hQ (by ring) (by rw [← hp.p59_2, cQ2]) rfl rfl
      (by rw [hp.p62_2, hp.p60_2, cQ2]) (by rw [hp.p63_2, hp.p60_2, cQ2])
      (by rw [hp.p64_2, hp.p61_2, hp.p60_2, cQ2]) (by ring) hp.p65_2 hp.p66_2 (by ring) hp.p67_2 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t2m_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 310 - E 282 - E 286) (E 314 - E 290) (zmul ((V2 + V1) + -1) P) := by
    have := lvlGM (Xn := E 310 - E 282 - E 286) (Yn := E 314 - E 290) (h := E 249 - E 229 + E 213 + E 217) (xa := E 282) (xb := E 286) (ya := E 290) hC t1p_1 t1o_1 x2 hQ (by ring) (by rw [← hp.p59_2, cQ2]) rfl rfl
      (by rw [hp.p62_2, hp.p60_2, cQ2]) (by rw [hp.p63_2, hp.p60_2, cQ2])
      (by rw [hp.p64_2, hp.p61_2, hp.p60_2, cQ2]) (by ring) hp.p68_2 hp.p69_2 (by ring) hp.p70_2 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t2o_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 318) (E 322) (zmul 2 P) :=
    scl hC t1o_2 hQ rfl rfl (by rw [hp.p71_2, hp.p60_2, cQ2]) (by rw [hp.p72_2, hp.p61_2, hp.p60_2, cQ2])
  have t2p_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 299 - E 283 - E 287) (E 303 - E 291) (zmul ((V2 + -V1) + 1) P) := by
    have := lvlG (Xn := E 299 - E 283 - E 287) (Yn := E 303 - E 291) (h := E 249 - E 241 + E 213 + E 217) (xa := E 283) (xb := E 287) (ya := E 291) hC t1m_1 t1o_1 x3 hQ (by ring) (by rw [← hp.p59_3, cQ3]) rfl rfl
      (by rw [hp.p62_3, hp.p60_3, cQ3]) (by rw [hp.p63_3, hp.p60_3, cQ3])
      (by rw [hp.p64_3, hp.p61_3, hp.p60_3, cQ3]) (by ring) hp.p65_3 hp.p66_3 (by ring) hp.p67_3 (by ring) (by ring)
    rwa [hC.add_zmul hP] at this
  have t2m_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 311 - E 283 - E 287) (E 315 - E 291) (zmul ((V2 + -V1) + -1) P) := by
    have := lvlGM (Xn := E 311 - E 283 - E 287) (Yn := E 315 - E 291) (h := E 249 - E 241 + E 213 + E 217) (xa := E 283) (xb := E 287) (ya := E 291) hC t1m_1 t1o_1 x3 hQ (by ring) (by rw [← hp.p59_3, cQ3]) rfl rfl
      (by rw [hp.p62_3, hp.p60_3, cQ3]) (by rw [hp.p63_3, hp.p60_3, cQ3])
      (by rw [hp.p64_3, hp.p61_3, hp.p60_3, cQ3]) (by ring) hp.p68_3 hp.p69_3 (by ring) hp.p70_3 (by ring) (by ring)
    rwa [← zmul_neg, hC.add_zmul hP] at this
  have t2o_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 319) (E 323) (zmul 2 P) :=
    scl hC t1o_2 hQ rfl rfl (by rw [hp.p71_3, hp.p60_3, cQ3]) (by rw [hp.p72_3, hp.p61_3, hp.p60_3, cQ3])
  exact ⟨hQ, cQ1, cQ2, cQ3, t2p_0, t2m_0, t2o_0, t2p_1, t2m_1, t2o_1, t2p_2, t2m_2, t2o_2, t2p_3, t2m_3, t2o_3⟩


theorem cof16 {F : Type _} [CommRing F] {h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33 A0 A1 A2 A3 B0 B1 B2 B3 H0 H1 H2 H3 q0 q1 q2 q3 c0 c1 c2 c3 Q0 Q1 Q2 Q3 U0 U1 U2 U3 D0 D1 D2 D3 k00 k01 k02 k03 k10 k11 k12 k13 k20 k21 k22 k23 k30 k31 k32 k33 : F}
    (a0 : A0 = h00 * h10)
    (a1 : A1 = h01 * h11)
    (a2 : A2 = h02 * h12)
    (a3 : A3 = h03 * h13)
    (b0 : B0 = h20 * h30)
    (b1 : B1 = h21 * h31)
    (b2 : B2 = h22 * h32)
    (b3 : B3 = h23 * h33)
    (e0 : H0 = A0 * B0)
    (e1 : H1 = A1 * B1)
    (e2 : H2 = A2 * B2)
    (e3 : H3 = A3 * B3)
    (f0 : q0 = H0 * H1)
    (f1 : q1 = H1 * H0)
    (f2 : q2 = H2 * H3)
    (f3 : q3 = H3 * H2)
    (g0 : c0 = H1 * q2)
    (g1 : c1 = H0 * q3)
    (g2 : c2 = H3 * q0)
    (g3 : c3 = H2 * q1)
    (i0 : Q0 = H0 * c0)
    (i1 : Q1 = H1 * c1)
    (i2 : Q2 = H2 * c2)
    (i3 : Q3 = H3 * c3)
    (u0 : U0 = B0 * c0)
    (u1 : U1 = B1 * c1)
    (u2 : U2 = B2 * c2)
    (u3 : U3 = B3 * c3)
    (d0 : D0 = A0 * c0)
    (d1 : D1 = A1 * c1)
    (d2 : D2 = A2 * c2)
    (d3 : D3 = A3 * c3)
    (m00 : k00 = h10 * U0)
    (m01 : k01 = h11 * U1)
    (m02 : k02 = h12 * U2)
    (m03 : k03 = h13 * U3)
    (m10 : k10 = h00 * U0)
    (m11 : k11 = h01 * U1)
    (m12 : k12 = h02 * U2)
    (m13 : k13 = h03 * U3)
    (m20 : k20 = h30 * D0)
    (m21 : k21 = h31 * D1)
    (m22 : k22 = h32 * D2)
    (m23 : k23 = h33 * D3)
    (m30 : k30 = h20 * D0)
    (m31 : k31 = h21 * D1)
    (m32 : k32 = h22 * D2)
    (m33 : k33 = h23 * D3) :
    h00 * k00 = Q0 ∧
    h01 * k01 = Q0 ∧
    h02 * k02 = Q0 ∧
    h03 * k03 = Q0 ∧
    h10 * k10 = Q0 ∧
    h11 * k11 = Q0 ∧
    h12 * k12 = Q0 ∧
    h13 * k13 = Q0 ∧
    h20 * k20 = Q0 ∧
    h21 * k21 = Q0 ∧
    h22 * k22 = Q0 ∧
    h23 * k23 = Q0 ∧
    h30 * k30 = Q0 ∧
    h31 * k31 = Q0 ∧
    h32 * k32 = Q0 ∧
    h33 * k33 = Q0 ∧
    Q1 = Q0 ∧
    Q2 = Q0 ∧
    Q3 = Q0 ∧
    Q0 = (h00 * h10 * h20 * h30) * (h01 * h11 * h21 * h31) * (h02 * h12 * h22 * h32) * (h03 * h13 * h23 * h33) := by
  subst m33 m32 m31 m30 m23 m22 m21 m20 m13 m12 m11 m10 m03 m02 m01 m00 d3 d2 d1 d0 u3 u2 u1 u0 i3 i2 i1 i0 g3 g2 g1 g0 f3 f2 f1 f0 e3 e2 e1 e0 b3 b2 b1 b0 a3 a2 a1 a0
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem t3c (hC : Law C) {P : Point C} (hO : PrimeOrder C) (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : BB < C.n) (E : Nat → Fe C) (hp : TPr E)
    (t2p_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 296 - E 280 - E 284) (E 300 - E 288) (zmul ((V5 + V4) + V3) P)) (t2m_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 308 - E 280 - E 284) (E 312 - E 288) (zmul ((V5 + V4) + -V3) P)) (t2p_1 : Sc (E 132 * E 31 * E 200 * E 268) (E 297 - E 281 - E 285) (E 301 - E 289) (zmul ((V5 + -V4) + V3) P)) (t2m_1 : Sc (E 132 * E 31 * E 200 * E 268) (E 309 - E 281 - E 285) (E 313 - E 289) (zmul ((V5 + -V4) + -V3) P)) (t2p_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 298 - E 282 - E 286) (E 302 - E 290) (zmul ((V2 + V1) + 1) P)) (t2m_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 310 - E 282 - E 286) (E 314 - E 290) (zmul ((V2 + V1) + -1) P)) (t2p_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 299 - E 283 - E 287) (E 303 - E 291) (zmul ((V2 + -V1) + 1) P)) (t2m_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 311 - E 283 - E 287) (E 315 - E 291) (zmul ((V2 + -V1) + -1) P)) :
    E 348 ≠ 0 ∧
    E 349 = E 348 ∧
    E 350 = E 348 ∧
    E 351 = E 348 ∧
    afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) ∧
    afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) ∧
    afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) ∧
    afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) ∧
    afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) ∧
    afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) ∧
    afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) ∧
    afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) ∧
    afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) ∧
    afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) ∧
    afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) ∧
    afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) ∧
    afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) ∧
    afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) ∧
    afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) ∧
    afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) ∧
    (E 298 - E 282 - E 286 - E 296 + E 280 + E 284) * E 360 = E 348 ∧
    (E 310 - E 282 - E 286 - E 296 + E 280 + E 284) * E 361 = E 348 ∧
    (E 299 - E 283 - E 287 - E 296 + E 280 + E 284) * E 362 = E 348 ∧
    (E 311 - E 283 - E 287 - E 296 + E 280 + E 284) * E 363 = E 348 ∧
    (E 298 - E 282 - E 286 - E 308 + E 280 + E 284) * E 364 = E 348 ∧
    (E 310 - E 282 - E 286 - E 308 + E 280 + E 284) * E 365 = E 348 ∧
    (E 299 - E 283 - E 287 - E 308 + E 280 + E 284) * E 366 = E 348 ∧
    (E 311 - E 283 - E 287 - E 308 + E 280 + E 284) * E 367 = E 348 ∧
    (E 298 - E 282 - E 286 - E 297 + E 281 + E 285) * E 368 = E 348 ∧
    (E 310 - E 282 - E 286 - E 297 + E 281 + E 285) * E 369 = E 348 ∧
    (E 299 - E 283 - E 287 - E 297 + E 281 + E 285) * E 370 = E 348 ∧
    (E 311 - E 283 - E 287 - E 297 + E 281 + E 285) * E 371 = E 348 ∧
    (E 298 - E 282 - E 286 - E 309 + E 281 + E 285) * E 372 = E 348 ∧
    (E 310 - E 282 - E 286 - E 309 + E 281 + E 285) * E 373 = E 348 ∧
    (E 299 - E 283 - E 287 - E 309 + E 281 + E 285) * E 374 = E 348 ∧
    (E 311 - E 283 - E 287 - E 309 + E 281 + E 285) * E 375 = E 348 := by
  obtain ⟨hc00, hc01, hc02, hc03, hc10, hc11, hc12, hc13, hc20, hc21, hc22, hc23, hc30, hc31, hc32, hc33, cQ3_1, cQ3_2, cQ3_3, cQ3_0⟩ := cof16 hp.p74_0 hp.p74_1 hp.p74_2 hp.p74_3 hp.p75_0 hp.p75_1 hp.p75_2 hp.p75_3 hp.p76_0 hp.p76_1 hp.p76_2 hp.p76_3 hp.p77_0 hp.p77_1 hp.p77_2 hp.p77_3 hp.p78_0 hp.p78_1 hp.p78_2 hp.p78_3 hp.p79_0 hp.p79_1 hp.p79_2 hp.p79_3 hp.p80_0 hp.p80_1 hp.p80_2 hp.p80_3 hp.p81_0 hp.p81_1 hp.p81_2 hp.p81_3 hp.p82_0 hp.p82_1 hp.p82_2 hp.p82_3 hp.p83_0 hp.p83_1 hp.p83_2 hp.p83_3 hp.p84_0 hp.p84_1 hp.p84_2 hp.p84_3 hp.p85_0 hp.p85_1 hp.p85_2 hp.p85_3
  have x00 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n00 := sc_hne (h := E 298 - E 282 - E 286 - E 296 + E 280 + E 284) hC t2p_0 t2p_2 x00 (by ring)
  have x01 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n01 := sc_hne (h := E 310 - E 282 - E 286 - E 296 + E 280 + E 284) hC t2p_0 t2m_2 x01 (by ring)
  have x02 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n02 := sc_hne (h := E 299 - E 283 - E 287 - E 296 + E 280 + E 284) hC t2p_0 t2p_3 x02 (by ring)
  have x03 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n03 := sc_hne (h := E 311 - E 283 - E 287 - E 296 + E 280 + E 284) hC t2p_0 t2m_3 x03 (by ring)
  have x10 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n10 := sc_hne (h := E 298 - E 282 - E 286 - E 308 + E 280 + E 284) hC t2m_0 t2p_2 x10 (by ring)
  have x11 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n11 := sc_hne (h := E 310 - E 282 - E 286 - E 308 + E 280 + E 284) hC t2m_0 t2m_2 x11 (by ring)
  have x12 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n12 := sc_hne (h := E 299 - E 283 - E 287 - E 308 + E 280 + E 284) hC t2m_0 t2p_3 x12 (by ring)
  have x13 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n13 := sc_hne (h := E 311 - E 283 - E 287 - E 308 + E 280 + E 284) hC t2m_0 t2m_3 x13 (by ring)
  have x20 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n20 := sc_hne (h := E 298 - E 282 - E 286 - E 297 + E 281 + E 285) hC t2p_1 t2p_2 x20 (by ring)
  have x21 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n21 := sc_hne (h := E 310 - E 282 - E 286 - E 297 + E 281 + E 285) hC t2p_1 t2m_2 x21 (by ring)
  have x22 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n22 := sc_hne (h := E 299 - E 283 - E 287 - E 297 + E 281 + E 285) hC t2p_1 t2p_3 x22 (by ring)
  have x23 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n23 := sc_hne (h := E 311 - E 283 - E 287 - E 297 + E 281 + E 285) hC t2p_1 t2m_3 x23 (by ring)
  have x30 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n30 := sc_hne (h := E 298 - E 282 - E 286 - E 309 + E 281 + E 285) hC t2m_1 t2p_2 x30 (by ring)
  have x31 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n31 := sc_hne (h := E 310 - E 282 - E 286 - E 309 + E 281 + E 285) hC t2m_1 t2m_2 x31 (by ring)
  have x32 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n32 := sc_hne (h := E 299 - E 283 - E 287 - E 309 + E 281 + E 285) hC t2m_1 t2p_3 x32 (by ring)
  have x33 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P) := afx_zmul_ne hC hO hP hP0 (nd hn (by decide))
    (nd hn (by decide)) (nd hn (by decide)) (nd hn (by decide))
  have n33 := sc_hne (h := E 311 - E 283 - E 287 - E 309 + E 281 + E 285) hC t2m_1 t2m_3 x33 (by ring)
  have hQ : E 348 ≠ 0 := by rw [cQ3_0]; exact (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero n00 n10) n20) n30) (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero n01 n11) n21) n31)) (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero n02 n12) n22) n32)) (hC.mul_ne_zero (hC.mul_ne_zero (hC.mul_ne_zero n03 n13) n23) n33))
  exact ⟨hQ, cQ3_1, cQ3_2, cQ3_3, x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22, x23, x30, x31, x32, x33, hc00, hc01, hc02, hc03, hc10, hc11, hc12, hc13, hc20, hc21, hc22, hc23, hc30, hc31, hc32, hc33⟩

theorem t3e0 (hC : Law C) {P : Point C} (hP : onCurve C P = true) (E : Nat → Fe C) (hp : TPr E)
    (t2p_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 296 - E 280 - E 284) (E 300 - E 288) (zmul ((V5 + V4) + V3) P)) (t2p_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 298 - E 282 - E 286) (E 302 - E 290) (zmul ((V2 + V1) + 1) P)) (t2m_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 310 - E 282 - E 286) (E 314 - E 290) (zmul ((V2 + V1) + -1) P)) (t2p_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 299 - E 283 - E 287) (E 303 - E 291) (zmul ((V2 + -V1) + 1) P)) (t2m_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 311 - E 283 - E 287) (E 315 - E 291) (zmul ((V2 + -V1) + -1) P))
    (hQ : E 348 ≠ 0) (cQ3_1 : E 349 = E 348) (cQ3_2 : E 350 = E 348) (cQ3_3 : E 351 = E 348) (x0 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + V1) + 1) P)) (x1 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + V1) + -1) P)) (x2 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P)) (x3 : afx (zmul ((V5 + V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P)) (hc0 : (E 298 - E 282 - E 286 - E 296 + E 280 + E 284) * E 360 = E 348) (hc1 : (E 310 - E 282 - E 286 - E 296 + E 280 + E 284) * E 361 = E 348) (hc2 : (E 299 - E 283 - E 287 - E 296 + E 280 + E 284) * E 362 = E 348) (hc3 : (E 311 - E 283 - E 287 - E 296 + E 280 + E 284) * E 363 = E 348) :
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 424 - E 392 - E 388) (2 * E 428 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 425 - E 392 - E 389) (2 * E 429 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 426 - E 392 - E 390) (2 * E 430 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 427 - E 392 - E 391) (2 * E 431 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + -V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 436 - E 392 - E 388) (2 * E 440 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 437 - E 392 - E 389) (2 * E 441 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 438 - E 392 - E 390) (2 * E 442 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 439 - E 392 - E 391) (2 * E 443 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + -V1) + -1)) P) := by
  have e0 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 424 - E 392 - E 388) (2 * E 428 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + V1) + 1)) P) := by
    have := lvlG (Xn := E 424 - E 392 - E 388) (Yn := E 428 - E 404) (h := E 298 - E 282 - E 286 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 388) (ya := E 404) hC t2p_0 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p97_0 hp.p98_0 (by ring) hp.p99_0 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e1 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 425 - E 392 - E 389) (2 * E 429 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + V1) + -1)) P) := by
    have := lvlG (Xn := E 425 - E 392 - E 389) (Yn := E 429 - E 404) (h := E 310 - E 282 - E 286 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 389) (ya := E 404) hC t2p_0 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p97_1 hp.p98_1 (by ring) hp.p99_1 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e2 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 426 - E 392 - E 390) (2 * E 430 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + -V1) + 1)) P) := by
    have := lvlG (Xn := E 426 - E 392 - E 390) (Yn := E 430 - E 404) (h := E 299 - E 283 - E 287 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 390) (ya := E 404) hC t2p_0 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p97_2 hp.p98_2 (by ring) hp.p99_2 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e3 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 427 - E 392 - E 391) (2 * E 431 - 2 * E 404) (zmul (((V5 + V4) + V3) + ((V2 + -V1) + -1)) P) := by
    have := lvlG (Xn := E 427 - E 392 - E 391) (Yn := E 431 - E 404) (h := E 311 - E 283 - E 287 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 391) (ya := E 404) hC t2p_0 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p97_3 hp.p98_3 (by ring) hp.p99_3 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e4 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 436 - E 392 - E 388) (2 * E 440 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + V1) + 1)) P) := by
    have := lvlGM (Xn := E 436 - E 392 - E 388) (Yn := E 440 - E 404) (h := E 298 - E 282 - E 286 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 388) (ya := E 404) hC t2p_0 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p100_0 hp.p101_0 (by ring) hp.p102_0 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e5 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 437 - E 392 - E 389) (2 * E 441 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + V1) + -1)) P) := by
    have := lvlGM (Xn := E 437 - E 392 - E 389) (Yn := E 441 - E 404) (h := E 310 - E 282 - E 286 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 389) (ya := E 404) hC t2p_0 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p100_1 hp.p101_1 (by ring) hp.p102_1 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e6 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 438 - E 392 - E 390) (2 * E 442 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + -V1) + 1)) P) := by
    have := lvlGM (Xn := E 438 - E 392 - E 390) (Yn := E 442 - E 404) (h := E 299 - E 283 - E 287 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 390) (ya := E 404) hC t2p_0 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p100_2 hp.p101_2 (by ring) hp.p102_2 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e7 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 439 - E 392 - E 391) (2 * E 443 - 2 * E 404) (zmul (((V5 + V4) + V3) + -((V2 + -V1) + -1)) P) := by
    have := lvlGM (Xn := E 439 - E 392 - E 391) (Yn := E 443 - E 404) (h := E 311 - E 283 - E 287 - E 296 + E 280 + E 284) (xa := E 392) (xb := E 391) (ya := E 404) hC t2p_0 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_0, hp.p86_0]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_0, hp.p87_0, hp.p86_0]) (by ring) hp.p100_3 hp.p101_3 (by ring) hp.p102_3 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

theorem t3e1 (hC : Law C) {P : Point C} (hP : onCurve C P = true) (E : Nat → Fe C) (hp : TPr E)
    (t2m_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 308 - E 280 - E 284) (E 312 - E 288) (zmul ((V5 + V4) + -V3) P)) (t2p_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 298 - E 282 - E 286) (E 302 - E 290) (zmul ((V2 + V1) + 1) P)) (t2m_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 310 - E 282 - E 286) (E 314 - E 290) (zmul ((V2 + V1) + -1) P)) (t2p_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 299 - E 283 - E 287) (E 303 - E 291) (zmul ((V2 + -V1) + 1) P)) (t2m_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 311 - E 283 - E 287) (E 315 - E 291) (zmul ((V2 + -V1) + -1) P))
    (hQ : E 348 ≠ 0) (cQ3_1 : E 349 = E 348) (cQ3_2 : E 350 = E 348) (cQ3_3 : E 351 = E 348) (x0 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + 1) P)) (x1 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + -1) P)) (x2 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P)) (x3 : afx (zmul ((V5 + V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P)) (hc0 : (E 298 - E 282 - E 286 - E 308 + E 280 + E 284) * E 364 = E 348) (hc1 : (E 310 - E 282 - E 286 - E 308 + E 280 + E 284) * E 365 = E 348) (hc2 : (E 299 - E 283 - E 287 - E 308 + E 280 + E 284) * E 366 = E 348) (hc3 : (E 311 - E 283 - E 287 - E 308 + E 280 + E 284) * E 367 = E 348) :
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 448 - E 393 - E 388) (2 * E 452 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 449 - E 393 - E 389) (2 * E 453 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 450 - E 393 - E 390) (2 * E 454 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 451 - E 393 - E 391) (2 * E 455 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + -V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 460 - E 393 - E 388) (2 * E 464 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 461 - E 393 - E 389) (2 * E 465 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 462 - E 393 - E 390) (2 * E 466 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 463 - E 393 - E 391) (2 * E 467 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + -V1) + -1)) P) := by
  have e8 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 448 - E 393 - E 388) (2 * E 452 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + V1) + 1)) P) := by
    have := lvlG (Xn := E 448 - E 393 - E 388) (Yn := E 452 - E 405) (h := E 298 - E 282 - E 286 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 388) (ya := E 405) hC t2m_0 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p103_0 hp.p104_0 (by ring) hp.p105_0 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e9 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 449 - E 393 - E 389) (2 * E 453 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + V1) + -1)) P) := by
    have := lvlG (Xn := E 449 - E 393 - E 389) (Yn := E 453 - E 405) (h := E 310 - E 282 - E 286 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 389) (ya := E 405) hC t2m_0 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p103_1 hp.p104_1 (by ring) hp.p105_1 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e10 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 450 - E 393 - E 390) (2 * E 454 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + -V1) + 1)) P) := by
    have := lvlG (Xn := E 450 - E 393 - E 390) (Yn := E 454 - E 405) (h := E 299 - E 283 - E 287 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 390) (ya := E 405) hC t2m_0 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p103_2 hp.p104_2 (by ring) hp.p105_2 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e11 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 451 - E 393 - E 391) (2 * E 455 - 2 * E 405) (zmul (((V5 + V4) + -V3) + ((V2 + -V1) + -1)) P) := by
    have := lvlG (Xn := E 451 - E 393 - E 391) (Yn := E 455 - E 405) (h := E 311 - E 283 - E 287 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 391) (ya := E 405) hC t2m_0 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p103_3 hp.p104_3 (by ring) hp.p105_3 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e12 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 460 - E 393 - E 388) (2 * E 464 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + V1) + 1)) P) := by
    have := lvlGM (Xn := E 460 - E 393 - E 388) (Yn := E 464 - E 405) (h := E 298 - E 282 - E 286 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 388) (ya := E 405) hC t2m_0 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p106_0 hp.p107_0 (by ring) hp.p108_0 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e13 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 461 - E 393 - E 389) (2 * E 465 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + V1) + -1)) P) := by
    have := lvlGM (Xn := E 461 - E 393 - E 389) (Yn := E 465 - E 405) (h := E 310 - E 282 - E 286 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 389) (ya := E 405) hC t2m_0 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p106_1 hp.p107_1 (by ring) hp.p108_1 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e14 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 462 - E 393 - E 390) (2 * E 466 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + -V1) + 1)) P) := by
    have := lvlGM (Xn := E 462 - E 393 - E 390) (Yn := E 466 - E 405) (h := E 299 - E 283 - E 287 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 390) (ya := E 405) hC t2m_0 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p106_2 hp.p107_2 (by ring) hp.p108_2 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e15 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 463 - E 393 - E 391) (2 * E 467 - 2 * E 405) (zmul (((V5 + V4) + -V3) + -((V2 + -V1) + -1)) P) := by
    have := lvlGM (Xn := E 463 - E 393 - E 391) (Yn := E 467 - E 405) (h := E 311 - E 283 - E 287 - E 308 + E 280 + E 284) (xa := E 393) (xb := E 391) (ya := E 405) hC t2m_0 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_1, hp.p86_1, cQ3_1]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_1, hp.p87_1, hp.p86_1, cQ3_1]) (by ring) hp.p106_3 hp.p107_3 (by ring) hp.p108_3 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩

theorem t3e2 (hC : Law C) {P : Point C} (hP : onCurve C P = true) (E : Nat → Fe C) (hp : TPr E)
    (t2p_1 : Sc (E 132 * E 31 * E 200 * E 268) (E 297 - E 281 - E 285) (E 301 - E 289) (zmul ((V5 + -V4) + V3) P)) (t2p_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 298 - E 282 - E 286) (E 302 - E 290) (zmul ((V2 + V1) + 1) P)) (t2m_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 310 - E 282 - E 286) (E 314 - E 290) (zmul ((V2 + V1) + -1) P)) (t2p_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 299 - E 283 - E 287) (E 303 - E 291) (zmul ((V2 + -V1) + 1) P)) (t2m_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 311 - E 283 - E 287) (E 315 - E 291) (zmul ((V2 + -V1) + -1) P))
    (hQ : E 348 ≠ 0) (cQ3_1 : E 349 = E 348) (cQ3_2 : E 350 = E 348) (cQ3_3 : E 351 = E 348) (x0 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + V1) + 1) P)) (x1 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + V1) + -1) P)) (x2 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P)) (x3 : afx (zmul ((V5 + -V4) + V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P)) (hc0 : (E 298 - E 282 - E 286 - E 297 + E 281 + E 285) * E 368 = E 348) (hc1 : (E 310 - E 282 - E 286 - E 297 + E 281 + E 285) * E 369 = E 348) (hc2 : (E 299 - E 283 - E 287 - E 297 + E 281 + E 285) * E 370 = E 348) (hc3 : (E 311 - E 283 - E 287 - E 297 + E 281 + E 285) * E 371 = E 348) :
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 472 - E 394 - E 388) (2 * E 476 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 473 - E 394 - E 389) (2 * E 477 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 474 - E 394 - E 390) (2 * E 478 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 475 - E 394 - E 391) (2 * E 479 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + -V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 484 - E 394 - E 388) (2 * E 488 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 485 - E 394 - E 389) (2 * E 489 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 486 - E 394 - E 390) (2 * E 490 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 487 - E 394 - E 391) (2 * E 491 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + -V1) + -1)) P) := by
  have e16 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 472 - E 394 - E 388) (2 * E 476 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + V1) + 1)) P) := by
    have := lvlG (Xn := E 472 - E 394 - E 388) (Yn := E 476 - E 406) (h := E 298 - E 282 - E 286 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 388) (ya := E 406) hC t2p_1 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p109_0 hp.p110_0 (by ring) hp.p111_0 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e17 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 473 - E 394 - E 389) (2 * E 477 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + V1) + -1)) P) := by
    have := lvlG (Xn := E 473 - E 394 - E 389) (Yn := E 477 - E 406) (h := E 310 - E 282 - E 286 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 389) (ya := E 406) hC t2p_1 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p109_1 hp.p110_1 (by ring) hp.p111_1 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e18 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 474 - E 394 - E 390) (2 * E 478 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + -V1) + 1)) P) := by
    have := lvlG (Xn := E 474 - E 394 - E 390) (Yn := E 478 - E 406) (h := E 299 - E 283 - E 287 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 390) (ya := E 406) hC t2p_1 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p109_2 hp.p110_2 (by ring) hp.p111_2 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e19 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 475 - E 394 - E 391) (2 * E 479 - 2 * E 406) (zmul (((V5 + -V4) + V3) + ((V2 + -V1) + -1)) P) := by
    have := lvlG (Xn := E 475 - E 394 - E 391) (Yn := E 479 - E 406) (h := E 311 - E 283 - E 287 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 391) (ya := E 406) hC t2p_1 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p109_3 hp.p110_3 (by ring) hp.p111_3 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e20 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 484 - E 394 - E 388) (2 * E 488 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + V1) + 1)) P) := by
    have := lvlGM (Xn := E 484 - E 394 - E 388) (Yn := E 488 - E 406) (h := E 298 - E 282 - E 286 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 388) (ya := E 406) hC t2p_1 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p112_0 hp.p113_0 (by ring) hp.p114_0 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e21 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 485 - E 394 - E 389) (2 * E 489 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + V1) + -1)) P) := by
    have := lvlGM (Xn := E 485 - E 394 - E 389) (Yn := E 489 - E 406) (h := E 310 - E 282 - E 286 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 389) (ya := E 406) hC t2p_1 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p112_1 hp.p113_1 (by ring) hp.p114_1 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e22 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 486 - E 394 - E 390) (2 * E 490 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + -V1) + 1)) P) := by
    have := lvlGM (Xn := E 486 - E 394 - E 390) (Yn := E 490 - E 406) (h := E 299 - E 283 - E 287 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 390) (ya := E 406) hC t2p_1 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p112_2 hp.p113_2 (by ring) hp.p114_2 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e23 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 487 - E 394 - E 391) (2 * E 491 - 2 * E 406) (zmul (((V5 + -V4) + V3) + -((V2 + -V1) + -1)) P) := by
    have := lvlGM (Xn := E 487 - E 394 - E 391) (Yn := E 491 - E 406) (h := E 311 - E 283 - E 287 - E 297 + E 281 + E 285) (xa := E 394) (xb := E 391) (ya := E 406) hC t2p_1 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_2, hp.p86_2, cQ3_2]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_2, hp.p87_2, hp.p86_2, cQ3_2]) (by ring) hp.p112_3 hp.p113_3 (by ring) hp.p114_3 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  exact ⟨e16, e17, e18, e19, e20, e21, e22, e23⟩

theorem t3e3 (hC : Law C) {P : Point C} (hP : onCurve C P = true) (E : Nat → Fe C) (hp : TPr E)
    (t2m_1 : Sc (E 132 * E 31 * E 200 * E 268) (E 309 - E 281 - E 285) (E 313 - E 289) (zmul ((V5 + -V4) + -V3) P)) (t2p_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 298 - E 282 - E 286) (E 302 - E 290) (zmul ((V2 + V1) + 1) P)) (t2m_2 : Sc (E 132 * E 31 * E 200 * E 268) (E 310 - E 282 - E 286) (E 314 - E 290) (zmul ((V2 + V1) + -1) P)) (t2p_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 299 - E 283 - E 287) (E 303 - E 291) (zmul ((V2 + -V1) + 1) P)) (t2m_3 : Sc (E 132 * E 31 * E 200 * E 268) (E 311 - E 283 - E 287) (E 315 - E 291) (zmul ((V2 + -V1) + -1) P))
    (hQ : E 348 ≠ 0) (cQ3_1 : E 349 = E 348) (cQ3_2 : E 350 = E 348) (cQ3_3 : E 351 = E 348) (x0 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + 1) P)) (x1 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + V1) + -1) P)) (x2 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + 1) P)) (x3 : afx (zmul ((V5 + -V4) + -V3) P) ≠ afx (zmul ((V2 + -V1) + -1) P)) (hc0 : (E 298 - E 282 - E 286 - E 309 + E 281 + E 285) * E 372 = E 348) (hc1 : (E 310 - E 282 - E 286 - E 309 + E 281 + E 285) * E 373 = E 348) (hc2 : (E 299 - E 283 - E 287 - E 309 + E 281 + E 285) * E 374 = E 348) (hc3 : (E 311 - E 283 - E 287 - E 309 + E 281 + E 285) * E 375 = E 348) :
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 496 - E 395 - E 388) (2 * E 500 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 497 - E 395 - E 389) (2 * E 501 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 498 - E 395 - E 390) (2 * E 502 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 499 - E 395 - E 391) (2 * E 503 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + -V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 508 - E 395 - E 388) (2 * E 512 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 509 - E 395 - E 389) (2 * E 513 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + V1) + -1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 510 - E 395 - E 390) (2 * E 514 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + -V1) + 1)) P) ∧
    Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 511 - E 395 - E 391) (2 * E 515 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + -V1) + -1)) P) := by
  have e24 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 496 - E 395 - E 388) (2 * E 500 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + V1) + 1)) P) := by
    have := lvlG (Xn := E 496 - E 395 - E 388) (Yn := E 500 - E 407) (h := E 298 - E 282 - E 286 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 388) (ya := E 407) hC t2m_1 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p115_0 hp.p116_0 (by ring) hp.p117_0 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e25 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 497 - E 395 - E 389) (2 * E 501 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + V1) + -1)) P) := by
    have := lvlG (Xn := E 497 - E 395 - E 389) (Yn := E 501 - E 407) (h := E 310 - E 282 - E 286 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 389) (ya := E 407) hC t2m_1 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p115_1 hp.p116_1 (by ring) hp.p117_1 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e26 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 498 - E 395 - E 390) (2 * E 502 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + -V1) + 1)) P) := by
    have := lvlG (Xn := E 498 - E 395 - E 390) (Yn := E 502 - E 407) (h := E 299 - E 283 - E 287 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 390) (ya := E 407) hC t2m_1 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p115_2 hp.p116_2 (by ring) hp.p117_2 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e27 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 499 - E 395 - E 391) (2 * E 503 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + ((V2 + -V1) + -1)) P) := by
    have := lvlG (Xn := E 499 - E 395 - E 391) (Yn := E 503 - E 407) (h := E 311 - E 283 - E 287 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 391) (ya := E 407) hC t2m_1 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p115_3 hp.p116_3 (by ring) hp.p117_3 (by ring) (by ring)
    rw [hC.add_zmul hP] at this
    exact tent this (by ring)
  have e28 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 508 - E 395 - E 388) (2 * E 512 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + V1) + 1)) P) := by
    have := lvlGM (Xn := E 508 - E 395 - E 388) (Yn := E 512 - E 407) (h := E 298 - E 282 - E 286 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 388) (ya := E 407) hC t2m_1 t2p_2 x0 hQ (by ring)
      hc0 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_0, hp.p86_0])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p118_0 hp.p119_0 (by ring) hp.p120_0 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e29 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 509 - E 395 - E 389) (2 * E 513 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + V1) + -1)) P) := by
    have := lvlGM (Xn := E 509 - E 395 - E 389) (Yn := E 513 - E 407) (h := E 310 - E 282 - E 286 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 389) (ya := E 407) hC t2m_1 t2m_2 x1 hQ (by ring)
      hc1 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_1, hp.p86_1, cQ3_1])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p118_1 hp.p119_1 (by ring) hp.p120_1 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e30 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 510 - E 395 - E 390) (2 * E 514 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + -V1) + 1)) P) := by
    have := lvlGM (Xn := E 510 - E 395 - E 390) (Yn := E 514 - E 407) (h := E 299 - E 283 - E 287 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 390) (ya := E 407) hC t2m_1 t2p_3 x2 hQ (by ring)
      hc2 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_2, hp.p86_2, cQ3_2])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p118_2 hp.p119_2 (by ring) hp.p120_2 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  have e31 : Step5r4.TEnt (E 132 * E 31 * E 200 * E 268 * E 348) (E 511 - E 395 - E 391) (2 * E 515 - 2 * E 407) (zmul (((V5 + -V4) + -V3) + -((V2 + -V1) + -1)) P) := by
    have := lvlGM (Xn := E 511 - E 395 - E 391) (Yn := E 515 - E 407) (h := E 311 - E 283 - E 287 - E 309 + E 281 + E 285) (xa := E 395) (xb := E 391) (ya := E 407) hC t2m_1 t2m_3 x3 hQ (by ring)
      hc3 rfl rfl (by rw [hp.p90_3, hp.p86_3, cQ3_3]) (by rw [hp.p89_3, hp.p86_3, cQ3_3])
      (by rw [hp.p93_3, hp.p87_3, hp.p86_3, cQ3_3]) (by ring) hp.p118_3 hp.p119_3 (by ring) hp.p120_3 (by ring) (by ring)
    rw [← zmul_neg, hC.add_zmul hP] at this
    exact tent this (by ring)
  exact ⟨e24, e25, e26, e27, e28, e29, e30, e31⟩

theorem tF (hC : Law C) {P : Point C} (E : Nat → Fe C) (hp : TPr E) (t2o_0 : Sc (E 132 * E 31 * E 200 * E 268) (E 316) (E 320) (zmul 2 P)) (hQ : E 348 ≠ 0) :
    Sc (E 132 * E 31 * E 200 * E 268 * E 348) (E 396) (E 400) (zmul 2 P) ∧ E 408 = E 132 * E 31 * E 200 * E 268 * E 348 ∧ E 416 = (E 132 * E 31 * E 200 * E 268 * E 348) * (E 132 * E 31 * E 200 * E 268 * E 348) * (E 132 * E 31 * E 200 * E 268 * E 348) := by
  have h94 : E 408 = E 132 * E 31 * E 200 * E 268 * E 348 := by rw [hp.p94_0, hp.p88_0, hp.p73_0, hp.p56_0]; ring
  exact ⟨scl hC t2o_0 hQ rfl rfl (by rw [hp.p91_0, hp.p86_0]) (by rw [hp.p92_0, hp.p87_0, hp.p86_0]), h94, by rw [hp.p96_0, hp.p95_0, h94]⟩

end VG.Proof.Fe48.X86_64.P521C6
