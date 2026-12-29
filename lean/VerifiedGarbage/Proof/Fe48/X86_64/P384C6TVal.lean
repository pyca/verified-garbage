module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Tbl
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6TMath
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
import Mathlib.Tactic.Ring

-- separate module: the table's values, built in parallel with the table's runs

/-!
# P-384's six-base comb: the table's values are the points `P_5 ± … ± P_0`

The table phase's atoms (`envO I tO`, `tO` the parts' products) follow the steps of `P384C6TMath` lane by lane: the
products' equations (`TPr`, from each part's obligations, `tP0`, …), the plane exits and their common scale
(`tC*`), and three levels of chords (`t1*`, `t2*`, `t3*`), each with its cofactors' identities. Generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384Chain
open Fin.CommRing

variable {C : Curve}

private theorem ofNat_litC (c : Nat) : Fin.ofNat C.p c = (c : Fe C) := Fin.ofNat_eq_cast C.p c

/-- The chords' ends are far apart. -/
theorem farV (hn : BB < C.n) : FarV C V1 V2 V3 V4 V5 := by
  constructor <;> exact ⟨nd hn (by decide), nd hn (by decide), nd hn (by decide), nd hn (by decide)⟩

theorem tP0 (E : Nat → Fe C) (hok : ∀ q ∈ tO0, E q.1 = evF E q.2.1 * evF E q.2.2) :
    E 32 = (3 * E 2) * (E 3) ∧
    E 33 = (3 * E 10) * (E 11) ∧
    E 34 = (3 * E 14) * (E 15) ∧
    E 35 = (3 * E 18) * (E 19) ∧
    E 36 = (E 3 + E 2) * (E 3 + E 2) ∧
    E 37 = (E 11 + E 10) * (E 11 + E 10) ∧
    E 38 = (E 15 + E 14) * (E 15 + E 14) ∧
    E 39 = (E 19 + E 18) * (E 19 + E 18) ∧
    E 40 = (E 0) * (E 2) ∧
    E 41 = (E 8) * (E 10) ∧
    E 42 = (E 12) * (E 14) ∧
    E 43 = (E 16) * (E 18) ∧
    E 44 = (E 1) * (E 1) ∧
    E 45 = (E 9) * (E 9) ∧
    E 46 = (E 13) * (E 13) ∧
    E 47 = (E 17) * (E 17) ∧
    E 48 = (E 44) * (E 1) ∧
    E 49 = (E 45) * (E 9) ∧
    E 50 = (E 46) * (E 13) ∧
    E 51 = (E 47) * (E 17) ∧
    E 52 = (E 48) * (E 0) ∧
    E 53 = (E 49) * (E 8) ∧
    E 54 = (E 50) * (E 12) ∧
    E 55 = (E 51) * (E 16) ∧
    E 56 = (E 32) * (E 0) ∧
    E 57 = (E 33) * (E 8) ∧
    E 58 = (E 34) * (E 12) ∧
    E 59 = (E 35) * (E 16) ∧
    E 60 = (E 36 + 4 * E 40) * (E 36 + 4 * E 40) ∧
    E 61 = (E 37 + 4 * E 41) * (E 37 + 4 * E 41) ∧
    E 62 = (E 38 + 4 * E 42) * (E 38 + 4 * E 42) ∧
    E 63 = (E 39 + 4 * E 43) * (E 39 + 4 * E 43) := by
  simp only [tO0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP1 (E : Nat → Fe C) (hok : ∀ q ∈ tO1, E q.1 = evF E q.2.1 * evF E q.2.2) :
    E 64 = (2 * E 3 + 2 * E 2) * (E 56) ∧
    E 65 = (2 * E 11 + 2 * E 10) * (E 57) ∧
    E 66 = (2 * E 15 + 2 * E 14) * (E 58) ∧
    E 67 = (2 * E 19 + 2 * E 18) * (E 59) ∧
    E 68 = (E 52) * (E 52) ∧
    E 69 = (E 53) * (E 53) ∧
    E 70 = (E 54) * (E 54) ∧
    E 71 = (E 55) * (E 55) ∧
    E 72 = (E 68) * (E 52) ∧
    E 73 = (E 69) * (E 53) ∧
    E 74 = (E 70) * (E 54) ∧
    E 75 = (E 71) * (E 55) ∧
    E 76 = (3 * E 22) * (E 23) ∧
    E 77 = (3 * E 26) * (E 27) ∧
    E 78 = (3 * E 6) * (E 7) ∧
    E 79 = (3 * E 6) * (E 7) ∧
    E 80 = (E 23 + E 22) * (E 23 + E 22) ∧
    E 81 = (E 27 + E 26) * (E 27 + E 26) ∧
    E 82 = (E 7 + E 6) * (E 7 + E 6) ∧
    E 83 = (E 7 + E 6) * (E 7 + E 6) ∧
    E 84 = (E 20) * (E 22) ∧
    E 85 = (E 24) * (E 26) ∧
    E 86 = (E 4) * (E 6) ∧
    E 87 = (E 4) * (E 6) ∧
    E 88 = (E 21) * (E 21) ∧
    E 89 = (E 25) * (E 25) ∧
    E 90 = (E 5) * (E 5) ∧
    E 91 = (E 5) * (E 5) ∧
    E 92 = (E 88) * (E 21) ∧
    E 93 = (E 89) * (E 25) ∧
    E 94 = (E 90) * (E 5) ∧
    E 95 = (E 91) * (E 5) := by
  simp only [tO1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP2 (E : Nat → Fe C) (hok : ∀ q ∈ tO2, E q.1 = evF E q.2.1 * evF E q.2.2) (h29 : E 29 = 0) :
    E 96 = (E 92) * (E 20) ∧
    E 97 = (E 93) * (E 24) ∧
    E 98 = (E 94) * (E 4) ∧
    E 99 = (E 95) * (E 4) ∧
    E 100 = (E 76) * (E 20) ∧
    E 101 = (E 77) * (E 24) ∧
    E 102 = (E 78) * (E 4) ∧
    E 103 = (E 79) * (E 4) ∧
    E 104 = (E 80 + 4 * E 84) * (E 80 + 4 * E 84) ∧
    E 105 = (E 81 + 4 * E 85) * (E 81 + 4 * E 85) ∧
    E 106 = (E 82 + 4 * E 86) * (E 82 + 4 * E 86) ∧
    E 107 = (E 83 + 4 * E 87) * (E 83 + 4 * E 87) ∧
    E 108 = (2 * E 23 + 2 * E 22) * (E 100) ∧
    E 109 = (2 * E 27 + 2 * E 26) * (E 101) ∧
    E 110 = (2 * E 7 + 2 * E 6) * (E 102) ∧
    E 111 = (2 * E 7 + 2 * E 6) * (E 103) ∧
    E 112 = (E 96) * (E 96) ∧
    E 113 = (E 97) * (E 97) ∧
    E 114 = (E 98) * (E 98) ∧
    E 115 = (E 99) * (E 99) ∧
    E 116 = (E 112) * (E 96) ∧
    E 117 = (E 113) * (E 97) ∧
    E 118 = (E 114) * (E 98) ∧
    E 119 = (E 115) * (E 99) ∧
    E 120 = (E 60 - 4 * E 64) * (E 104 - 4 * E 108) ∧
    E 121 = (E 61 - 4 * E 65) * (E 105 - 4 * E 109) ∧
    E 122 = (E 62 - 4 * E 66) * (E 106 - 4 * E 110) ∧
    E 123 = (E 63 - 4 * E 67) * (E 107 - 4 * E 111) ∧
    E 124 = (E 120) * (E 121) ∧
    E 125 = (E 121) * (E 120) ∧
    E 126 = (E 122) * (E 123) ∧
    E 127 = (E 123) * (E 122) := by
  simp only [tO2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP3 (E : Nat → Fe C) (hok : ∀ q ∈ tO3, E q.1 = evF E q.2.1 * evF E q.2.2) (h29 : E 29 = 0) :
    E 128 = (E 121) * (E 126) ∧
    E 129 = (E 120) * (E 127) ∧
    E 130 = (E 123) * (E 124) ∧
    E 131 = (E 122) * (E 125) ∧
    E 132 = (E 120) * (E 128) ∧
    E 133 = (E 121) * (E 129) ∧
    E 134 = (E 122) * (E 130) ∧
    E 135 = (E 123) * (E 131) ∧
    E 136 = (E 104 - 4 * E 108) * (E 128) ∧
    E 137 = (E 105 - 4 * E 109) * (E 129) ∧
    E 138 = (E 106 - 4 * E 110) * (E 130) ∧
    E 139 = (E 107 - 4 * E 111) * (E 131) ∧
    E 140 = (E 60 - 4 * E 64) * (E 128) ∧
    E 141 = (E 61 - 4 * E 65) * (E 129) ∧
    E 142 = (E 62 - 4 * E 66) * (E 130) ∧
    E 143 = (E 63 - 4 * E 67) * (E 131) ∧
    E 144 = (E 136) * (E 136) ∧
    E 145 = (E 137) * (E 137) ∧
    E 146 = (E 138) * (E 138) ∧
    E 147 = (E 139) * (E 139) ∧
    E 148 = (E 144) * (6 * E 136) ∧
    E 149 = (E 145) * (6 * E 137) ∧
    E 150 = (E 146) * (6 * E 138) ∧
    E 151 = (E 147) * (6 * E 139) ∧
    E 152 = (E 68) * (E 144) ∧
    E 153 = (E 69) * (E 145) ∧
    E 154 = (E 70) * (E 146) ∧
    E 155 = (E 71) * (E 147) ∧
    E 156 = (E 36 + 4 * E 40) * (E 152) ∧
    E 157 = (E 37 + 4 * E 41) * (E 153) ∧
    E 158 = (E 38 + 4 * E 42) * (E 154) ∧
    E 159 = (E 39 + 4 * E 43) * (E 155) := by
  simp only [tO3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP4 (E : Nat → Fe C) (hok : ∀ q ∈ tO4, E q.1 = evF E q.2.1 * evF E q.2.2) :
    E 160 = (E 72) * (E 148) ∧
    E 161 = (E 73) * (E 149) ∧
    E 162 = (E 74) * (E 150) ∧
    E 163 = (E 75) * (E 151) ∧
    E 164 = (E 56) * (E 160) ∧
    E 165 = (E 57) * (E 161) ∧
    E 166 = (E 58) * (E 162) ∧
    E 167 = (E 59) * (E 163) ∧
    E 168 = (E 140) * (E 140) ∧
    E 169 = (E 141) * (E 141) ∧
    E 170 = (E 142) * (E 142) ∧
    E 171 = (E 143) * (E 143) ∧
    E 172 = (E 168) * (6 * E 140) ∧
    E 173 = (E 169) * (6 * E 141) ∧
    E 174 = (E 170) * (6 * E 142) ∧
    E 175 = (E 171) * (6 * E 143) ∧
    E 176 = (E 112) * (E 168) ∧
    E 177 = (E 113) * (E 169) ∧
    E 178 = (E 114) * (E 170) ∧
    E 179 = (E 115) * (E 171) ∧
    E 180 = (E 80 + 4 * E 84) * (E 176) ∧
    E 181 = (E 81 + 4 * E 85) * (E 177) ∧
    E 182 = (E 82 + 4 * E 86) * (E 178) ∧
    E 183 = (E 83 + 4 * E 87) * (E 179) ∧
    E 184 = (E 116) * (E 172) ∧
    E 185 = (E 117) * (E 173) ∧
    E 186 = (E 118) * (E 174) ∧
    E 187 = (E 119) * (E 175) ∧
    E 188 = (E 100) * (E 184) ∧
    E 189 = (E 101) * (E 185) ∧
    E 190 = (E 102) * (E 186) ∧
    E 191 = (E 103) * (E 187) := by
  simp only [tO4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, ofNat_litC] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP5 (E : Nat → Fe C) (hok : ∀ q ∈ tO5, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    E 192 = (3 * E 180 - 3 * E 181) * (3 * E 157 - 3 * E 158) ∧
    E 193 = (3 * E 157 - 3 * E 158) * (3 * E 180 - 3 * E 181) ∧
    E 194 = (3 * E 180 - 3 * E 181) * (3 * E 157 - 3 * E 158) ∧
    E 195 = (3 * E 157 - 3 * E 158) * (3 * E 180 - 3 * E 181) ∧
    E 196 = (3 * E 157 - 3 * E 158) * (E 194) ∧
    E 197 = (3 * E 180 - 3 * E 181) * (E 195) ∧
    E 198 = (3 * E 157 - 3 * E 158) * (E 192) ∧
    E 199 = (3 * E 180 - 3 * E 181) * (E 193) ∧
    E 200 = (3 * E 180 - 3 * E 181) * (E 196) ∧
    E 201 = (3 * E 157 - 3 * E 158) * (E 197) ∧
    E 202 = (3 * E 180 - 3 * E 181) * (E 198) ∧
    E 203 = (3 * E 157 - 3 * E 158) * (E 199) ∧
    E 204 = (E 200) * (E 200) ∧
    E 205 = (E 201) * (E 201) ∧
    E 206 = (E 202) * (E 202) ∧
    E 207 = (E 203) * (E 203) ∧
    E 208 = (E 204) * (E 200) ∧
    E 209 = (E 205) * (E 201) ∧
    E 210 = (E 206) * (E 202) ∧
    E 211 = (E 207) * (E 203) ∧
    E 212 = (E 204) * (3 * E 181) ∧
    E 213 = (E 205) * (3 * E 158) ∧
    E 214 = (E 206) * (3 * E 181) ∧
    E 215 = (E 207) * (3 * E 158) ∧
    E 216 = (E 204) * (3 * E 180) ∧
    E 217 = (E 205) * (3 * E 157) ∧
    E 218 = (E 206) * (3 * E 180) ∧
    E 219 = (E 207) * (3 * E 157) ∧
    E 220 = (E 208) * (6 * E 189) ∧
    E 221 = (E 209) * (6 * E 166) ∧
    E 222 = (E 210) * (6 * E 189) ∧
    E 223 = (E 211) * (6 * E 166) := by
  simp only [tO5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP6 (E : Nat → Fe C) (hok : ∀ q ∈ tO6, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) (h30 : E 30 = 0) :
    E 224 = (6 * E 188 - 6 * E 189) * (E 196) ∧
    E 225 = (6 * E 165 - 6 * E 166) * (E 197) ∧
    E 226 = (6 * E 188 - 6 * E 189) * (E 198) ∧
    E 227 = (6 * E 165 - 6 * E 166) * (E 199) ∧
    E 228 = (E 224) * (E 224) ∧
    E 229 = (E 225) * (E 225) ∧
    E 230 = (E 226) * (E 226) ∧
    E 231 = (E 227) * (E 227) ∧
    E 232 = (E 224) * (2 * E 212 + E 216 - E 228) ∧
    E 233 = (E 225) * (2 * E 213 + E 217 - E 229) ∧
    E 234 = (E 226) * (2 * E 214 + E 218 - E 230) ∧
    E 235 = (E 227) * (2 * E 215 + E 219 - E 231) ∧
    E 236 = (-(6 * E 188) - 6 * E 189) * (E 196) ∧
    E 237 = (-(6 * E 165) - 6 * E 166) * (E 197) ∧
    E 238 = (-(6 * E 188) - 6 * E 189) * (E 198) ∧
    E 239 = (-(6 * E 165) - 6 * E 166) * (E 199) ∧
    E 240 = (E 236) * (E 236) ∧
    E 241 = (E 237) * (E 237) ∧
    E 242 = (E 238) * (E 238) ∧
    E 243 = (E 239) * (E 239) ∧
    E 244 = (E 236) * (2 * E 212 + E 216 - E 240) ∧
    E 245 = (E 237) * (2 * E 213 + E 217 - E 241) ∧
    E 246 = (E 238) * (2 * E 214 + E 218 - E 242) ∧
    E 247 = (E 239) * (2 * E 215 + E 219 - E 243) ∧
    E 248 = (3 * E 159) * (E 204) ∧
    E 249 = (3 * E 156) * (E 205) ∧
    E 250 = (3 * E 182) * (E 206) ∧
    E 251 = (3 * E 182) * (E 207) ∧
    E 252 = (6 * E 167) * (E 208) ∧
    E 253 = (6 * E 164) * (E 209) ∧
    E 254 = (6 * E 190) * (E 210) ∧
    E 255 = (6 * E 190) * (E 211) := by
  simp only [tO6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29, h30] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP7 (E : Nat → Fe C) (hok : ∀ q ∈ tO7, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    E 256 = (E 132) * (E 200) ∧
    E 257 = (E 133) * (E 201) ∧
    E 258 = (E 134) * (E 202) ∧
    E 259 = (E 135) * (E 203) ∧
    E 260 = (E 248 - E 228 + E 212 + E 216) * (E 248 - E 240 + E 212 + E 216) ∧
    E 261 = (E 248 - E 240 + E 212 + E 216) * (E 248 - E 228 + E 212 + E 216) ∧
    E 262 = (E 249 - E 229 + E 213 + E 217) * (E 249 - E 241 + E 213 + E 217) ∧
    E 263 = (E 249 - E 241 + E 213 + E 217) * (E 249 - E 229 + E 213 + E 217) ∧
    E 264 = (E 248 - E 240 + E 212 + E 216) * (E 262) ∧
    E 265 = (E 248 - E 228 + E 212 + E 216) * (E 263) ∧
    E 266 = (E 249 - E 241 + E 213 + E 217) * (E 260) ∧
    E 267 = (E 249 - E 229 + E 213 + E 217) * (E 261) ∧
    E 268 = (E 248 - E 228 + E 212 + E 216) * (E 264) ∧
    E 269 = (E 248 - E 240 + E 212 + E 216) * (E 265) ∧
    E 270 = (E 249 - E 229 + E 213 + E 217) * (E 266) ∧
    E 271 = (E 249 - E 241 + E 213 + E 217) * (E 267) ∧
    E 272 = (E 268) * (E 268) ∧
    E 273 = (E 269) * (E 269) ∧
    E 274 = (E 270) * (E 270) ∧
    E 275 = (E 271) * (E 271) ∧
    E 276 = (E 272) * (E 268) ∧
    E 277 = (E 273) * (E 269) ∧
    E 278 = (E 274) * (E 270) ∧
    E 279 = (E 275) * (E 271) ∧
    E 280 = (E 272) * (E 228 - E 212 - E 216) ∧
    E 281 = (E 273) * (E 240 - E 212 - E 216) ∧
    E 282 = (E 274) * (E 229 - E 213 - E 217) ∧
    E 283 = (E 275) * (E 241 - E 213 - E 217) ∧
    E 284 = (E 272) * (E 248) ∧
    E 285 = (E 273) * (E 248) ∧
    E 286 = (E 274) * (E 249) ∧
    E 287 = (E 275) * (E 249) := by
  simp only [tO7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP8 (E : Nat → Fe C) (hok : ∀ q ∈ tO8, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    E 288 = (E 276) * (E 232 - E 220) ∧
    E 289 = (E 277) * (E 244 - E 220) ∧
    E 290 = (E 278) * (E 233 - E 221) ∧
    E 291 = (E 279) * (E 245 - E 221) ∧
    E 292 = (E 252 - E 232 + E 220) * (E 264) ∧
    E 293 = (E 252 - E 244 + E 220) * (E 265) ∧
    E 294 = (E 253 - E 233 + E 221) * (E 266) ∧
    E 295 = (E 253 - E 245 + E 221) * (E 267) ∧
    E 296 = (E 292) * (E 292) ∧
    E 297 = (E 293) * (E 293) ∧
    E 298 = (E 294) * (E 294) ∧
    E 299 = (E 295) * (E 295) ∧
    E 300 = (E 292) * (2 * E 280 + E 284 - E 296) ∧
    E 301 = (E 293) * (2 * E 281 + E 285 - E 297) ∧
    E 302 = (E 294) * (2 * E 282 + E 286 - E 298) ∧
    E 303 = (E 295) * (2 * E 283 + E 287 - E 299) ∧
    E 304 = (-(E 252) - E 232 + E 220) * (E 264) ∧
    E 305 = (-(E 252) - E 244 + E 220) * (E 265) ∧
    E 306 = (-(E 253) - E 233 + E 221) * (E 266) ∧
    E 307 = (-(E 253) - E 245 + E 221) * (E 267) ∧
    E 308 = (E 304) * (E 304) ∧
    E 309 = (E 305) * (E 305) ∧
    E 310 = (E 306) * (E 306) ∧
    E 311 = (E 307) * (E 307) ∧
    E 312 = (E 304) * (2 * E 280 + E 284 - E 308) ∧
    E 313 = (E 305) * (2 * E 281 + E 285 - E 309) ∧
    E 314 = (E 306) * (2 * E 282 + E 286 - E 310) ∧
    E 315 = (E 307) * (2 * E 283 + E 287 - E 311) ∧
    E 316 = (E 250) * (E 272) ∧
    E 317 = (E 250) * (E 273) ∧
    E 318 = (E 250) * (E 274) ∧
    E 319 = (E 250) * (E 275) := by
  simp only [tO8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP9 (E : Nat → Fe C) (hok : ∀ q ∈ tO9, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    E 320 = (E 254) * (E 276) ∧
    E 321 = (E 254) * (E 277) ∧
    E 322 = (E 254) * (E 278) ∧
    E 323 = (E 254) * (E 279) ∧
    E 324 = (E 256) * (E 268) ∧
    E 325 = (E 257) * (E 269) ∧
    E 326 = (E 258) * (E 270) ∧
    E 327 = (E 259) * (E 271) ∧
    E 328 = (E 298 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 298 - E 282 - E 286 - E 308 + E 280 + E 284) ∧
    E 329 = (E 310 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 310 - E 282 - E 286 - E 308 + E 280 + E 284) ∧
    E 330 = (E 299 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 299 - E 283 - E 287 - E 308 + E 280 + E 284) ∧
    E 331 = (E 311 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 311 - E 283 - E 287 - E 308 + E 280 + E 284) ∧
    E 332 = (E 298 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 298 - E 282 - E 286 - E 309 + E 281 + E 285) ∧
    E 333 = (E 310 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 310 - E 282 - E 286 - E 309 + E 281 + E 285) ∧
    E 334 = (E 299 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 299 - E 283 - E 287 - E 309 + E 281 + E 285) ∧
    E 335 = (E 311 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 311 - E 283 - E 287 - E 309 + E 281 + E 285) ∧
    E 336 = (E 328) * (E 332) ∧
    E 337 = (E 329) * (E 333) ∧
    E 338 = (E 330) * (E 334) ∧
    E 339 = (E 331) * (E 335) ∧
    E 340 = (E 336) * (E 337) ∧
    E 341 = (E 337) * (E 336) ∧
    E 342 = (E 338) * (E 339) ∧
    E 343 = (E 339) * (E 338) ∧
    E 344 = (E 337) * (E 342) ∧
    E 345 = (E 336) * (E 343) ∧
    E 346 = (E 339) * (E 340) ∧
    E 347 = (E 338) * (E 341) ∧
    E 348 = (E 336) * (E 344) ∧
    E 349 = (E 337) * (E 345) ∧
    E 350 = (E 338) * (E 346) ∧
    E 351 = (E 339) * (E 347) := by
  simp only [tO9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP10 (E : Nat → Fe C) (hok : ∀ q ∈ tO10, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    E 352 = (E 332) * (E 344) ∧
    E 353 = (E 333) * (E 345) ∧
    E 354 = (E 334) * (E 346) ∧
    E 355 = (E 335) * (E 347) ∧
    E 356 = (E 328) * (E 344) ∧
    E 357 = (E 329) * (E 345) ∧
    E 358 = (E 330) * (E 346) ∧
    E 359 = (E 331) * (E 347) ∧
    E 360 = (E 298 - E 282 - E 286 - E 308 + E 280 + E 284) * (E 352) ∧
    E 361 = (E 310 - E 282 - E 286 - E 308 + E 280 + E 284) * (E 353) ∧
    E 362 = (E 299 - E 283 - E 287 - E 308 + E 280 + E 284) * (E 354) ∧
    E 363 = (E 311 - E 283 - E 287 - E 308 + E 280 + E 284) * (E 355) ∧
    E 364 = (E 298 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 352) ∧
    E 365 = (E 310 - E 282 - E 286 - E 296 + E 280 + E 284) * (E 353) ∧
    E 366 = (E 299 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 354) ∧
    E 367 = (E 311 - E 283 - E 287 - E 296 + E 280 + E 284) * (E 355) ∧
    E 368 = (E 298 - E 282 - E 286 - E 309 + E 281 + E 285) * (E 356) ∧
    E 369 = (E 310 - E 282 - E 286 - E 309 + E 281 + E 285) * (E 357) ∧
    E 370 = (E 299 - E 283 - E 287 - E 309 + E 281 + E 285) * (E 358) ∧
    E 371 = (E 311 - E 283 - E 287 - E 309 + E 281 + E 285) * (E 359) ∧
    E 372 = (E 298 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 356) ∧
    E 373 = (E 310 - E 282 - E 286 - E 297 + E 281 + E 285) * (E 357) ∧
    E 374 = (E 299 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 358) ∧
    E 375 = (E 311 - E 283 - E 287 - E 297 + E 281 + E 285) * (E 359) ∧
    E 376 = (E 348) * (E 348) ∧
    E 377 = (E 349) * (E 349) ∧
    E 378 = (E 350) * (E 350) ∧
    E 379 = (E 351) * (E 351) ∧
    E 380 = (E 376) * (E 348) ∧
    E 381 = (E 377) * (E 349) ∧
    E 382 = (E 378) * (E 350) ∧
    E 383 = (E 379) * (E 351) := by
  simp only [tO10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP11 (E : Nat → Fe C) (hok : ∀ q ∈ tO11, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    E 384 = (E 324) * (E 348) ∧
    E 385 = (E 325) * (E 349) ∧
    E 386 = (E 326) * (E 350) ∧
    E 387 = (E 327) * (E 351) ∧
    E 388 = (E 376) * (E 298 - E 282 - E 286) ∧
    E 389 = (E 377) * (E 310 - E 282 - E 286) ∧
    E 390 = (E 378) * (E 299 - E 283 - E 287) ∧
    E 391 = (E 379) * (E 311 - E 283 - E 287) ∧
    E 392 = (E 376) * (E 296 - E 280 - E 284) ∧
    E 393 = (E 377) * (E 308 - E 280 - E 284) ∧
    E 394 = (E 378) * (E 297 - E 281 - E 285) ∧
    E 395 = (E 379) * (E 309 - E 281 - E 285) ∧
    E 396 = (E 316) * (E 376) ∧
    E 397 = (E 317) * (E 377) ∧
    E 398 = (E 318) * (E 378) ∧
    E 399 = (E 319) * (E 379) ∧
    E 400 = (E 320) * (E 380) ∧
    E 401 = (E 321) * (E 381) ∧
    E 402 = (E 322) * (E 382) ∧
    E 403 = (E 323) * (E 383) ∧
    E 404 = (E 380) * (E 300 - E 288) ∧
    E 405 = (E 381) * (E 312 - E 288) ∧
    E 406 = (E 382) * (E 301 - E 289) ∧
    E 407 = (E 383) * (E 313 - E 289) ∧
    E 408 = (E 384) * (E 31) ∧
    E 409 = (E 385) * (E 31) ∧
    E 410 = (E 386) * (E 31) ∧
    E 411 = (E 387) * (E 31) ∧
    E 412 = (E 408) * (E 408) ∧
    E 413 = (E 409) * (E 409) ∧
    E 414 = (E 410) * (E 410) ∧
    E 415 = (E 411) * (E 411) := by
  simp only [tO11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP12 (E : Nat → Fe C) (hok : ∀ q ∈ tO12, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    E 416 = (E 412) * (E 408) ∧
    E 417 = (E 413) * (E 409) ∧
    E 418 = (E 414) * (E 410) ∧
    E 419 = (E 415) * (E 411) ∧
    E 420 = (E 302 - E 290 - E 300 + E 288) * (E 360) ∧
    E 421 = (E 314 - E 290 - E 300 + E 288) * (E 361) ∧
    E 422 = (E 303 - E 291 - E 300 + E 288) * (E 362) ∧
    E 423 = (E 315 - E 291 - E 300 + E 288) * (E 363) ∧
    E 424 = (E 420) * (E 420) ∧
    E 425 = (E 421) * (E 421) ∧
    E 426 = (E 422) * (E 422) ∧
    E 427 = (E 423) * (E 423) ∧
    E 428 = (E 420) * (2 * E 392 + E 388 - E 424) ∧
    E 429 = (E 421) * (2 * E 392 + E 389 - E 425) ∧
    E 430 = (E 422) * (2 * E 392 + E 390 - E 426) ∧
    E 431 = (E 423) * (2 * E 392 + E 391 - E 427) ∧
    E 432 = (-(E 302) + E 290 - E 300 + E 288) * (E 360) ∧
    E 433 = (-(E 314) + E 290 - E 300 + E 288) * (E 361) ∧
    E 434 = (-(E 303) + E 291 - E 300 + E 288) * (E 362) ∧
    E 435 = (-(E 315) + E 291 - E 300 + E 288) * (E 363) ∧
    E 436 = (E 432) * (E 432) ∧
    E 437 = (E 433) * (E 433) ∧
    E 438 = (E 434) * (E 434) ∧
    E 439 = (E 435) * (E 435) ∧
    E 440 = (E 432) * (2 * E 392 + E 388 - E 436) ∧
    E 441 = (E 433) * (2 * E 392 + E 389 - E 437) ∧
    E 442 = (E 434) * (2 * E 392 + E 390 - E 438) ∧
    E 443 = (E 435) * (2 * E 392 + E 391 - E 439) ∧
    E 444 = (E 302 - E 290 - E 312 + E 288) * (E 364) ∧
    E 445 = (E 314 - E 290 - E 312 + E 288) * (E 365) ∧
    E 446 = (E 303 - E 291 - E 312 + E 288) * (E 366) ∧
    E 447 = (E 315 - E 291 - E 312 + E 288) * (E 367) := by
  simp only [tO12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP13 (E : Nat → Fe C) (hok : ∀ q ∈ tO13, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    E 448 = (E 444) * (E 444) ∧
    E 449 = (E 445) * (E 445) ∧
    E 450 = (E 446) * (E 446) ∧
    E 451 = (E 447) * (E 447) ∧
    E 452 = (E 444) * (2 * E 393 + E 388 - E 448) ∧
    E 453 = (E 445) * (2 * E 393 + E 389 - E 449) ∧
    E 454 = (E 446) * (2 * E 393 + E 390 - E 450) ∧
    E 455 = (E 447) * (2 * E 393 + E 391 - E 451) ∧
    E 456 = (-(E 302) + E 290 - E 312 + E 288) * (E 364) ∧
    E 457 = (-(E 314) + E 290 - E 312 + E 288) * (E 365) ∧
    E 458 = (-(E 303) + E 291 - E 312 + E 288) * (E 366) ∧
    E 459 = (-(E 315) + E 291 - E 312 + E 288) * (E 367) ∧
    E 460 = (E 456) * (E 456) ∧
    E 461 = (E 457) * (E 457) ∧
    E 462 = (E 458) * (E 458) ∧
    E 463 = (E 459) * (E 459) ∧
    E 464 = (E 456) * (2 * E 393 + E 388 - E 460) ∧
    E 465 = (E 457) * (2 * E 393 + E 389 - E 461) ∧
    E 466 = (E 458) * (2 * E 393 + E 390 - E 462) ∧
    E 467 = (E 459) * (2 * E 393 + E 391 - E 463) ∧
    E 468 = (E 302 - E 290 - E 301 + E 289) * (E 368) ∧
    E 469 = (E 314 - E 290 - E 301 + E 289) * (E 369) ∧
    E 470 = (E 303 - E 291 - E 301 + E 289) * (E 370) ∧
    E 471 = (E 315 - E 291 - E 301 + E 289) * (E 371) ∧
    E 472 = (E 468) * (E 468) ∧
    E 473 = (E 469) * (E 469) ∧
    E 474 = (E 470) * (E 470) ∧
    E 475 = (E 471) * (E 471) ∧
    E 476 = (E 468) * (2 * E 394 + E 388 - E 472) ∧
    E 477 = (E 469) * (2 * E 394 + E 389 - E 473) ∧
    E 478 = (E 470) * (2 * E 394 + E 390 - E 474) ∧
    E 479 = (E 471) * (2 * E 394 + E 391 - E 475) := by
  simp only [tO13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP14 (E : Nat → Fe C) (hok : ∀ q ∈ tO14, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) (h29 : E 29 = 0) :
    E 480 = (-(E 302) + E 290 - E 301 + E 289) * (E 368) ∧
    E 481 = (-(E 314) + E 290 - E 301 + E 289) * (E 369) ∧
    E 482 = (-(E 303) + E 291 - E 301 + E 289) * (E 370) ∧
    E 483 = (-(E 315) + E 291 - E 301 + E 289) * (E 371) ∧
    E 484 = (E 480) * (E 480) ∧
    E 485 = (E 481) * (E 481) ∧
    E 486 = (E 482) * (E 482) ∧
    E 487 = (E 483) * (E 483) ∧
    E 488 = (E 480) * (2 * E 394 + E 388 - E 484) ∧
    E 489 = (E 481) * (2 * E 394 + E 389 - E 485) ∧
    E 490 = (E 482) * (2 * E 394 + E 390 - E 486) ∧
    E 491 = (E 483) * (2 * E 394 + E 391 - E 487) ∧
    E 492 = (E 302 - E 290 - E 313 + E 289) * (E 372) ∧
    E 493 = (E 314 - E 290 - E 313 + E 289) * (E 373) ∧
    E 494 = (E 303 - E 291 - E 313 + E 289) * (E 374) ∧
    E 495 = (E 315 - E 291 - E 313 + E 289) * (E 375) ∧
    E 496 = (E 492) * (E 492) ∧
    E 497 = (E 493) * (E 493) ∧
    E 498 = (E 494) * (E 494) ∧
    E 499 = (E 495) * (E 495) ∧
    E 500 = (E 492) * (2 * E 395 + E 388 - E 496) ∧
    E 501 = (E 493) * (2 * E 395 + E 389 - E 497) ∧
    E 502 = (E 494) * (2 * E 395 + E 390 - E 498) ∧
    E 503 = (E 495) * (2 * E 395 + E 391 - E 499) ∧
    E 504 = (-(E 302) + E 290 - E 313 + E 289) * (E 372) ∧
    E 505 = (-(E 314) + E 290 - E 313 + E 289) * (E 373) ∧
    E 506 = (-(E 303) + E 291 - E 313 + E 289) * (E 374) ∧
    E 507 = (-(E 315) + E 291 - E 313 + E 289) * (E 375) ∧
    E 508 = (E 504) * (E 504) ∧
    E 509 = (E 505) * (E 505) ∧
    E 510 = (E 506) * (E 506) ∧
    E 511 = (E 507) * (E 507) := by
  simp only [tO14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28, h29] at hok
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring, by rw [o4]; ring, by rw [o5]; ring, by rw [o6]; ring, by rw [o7]; ring, by rw [o8]; ring, by rw [o9]; ring, by rw [o10]; ring, by rw [o11]; ring, by rw [o12]; ring, by rw [o13]; ring, by rw [o14]; ring, by rw [o15]; ring, by rw [o16]; ring, by rw [o17]; ring, by rw [o18]; ring, by rw [o19]; ring, by rw [o20]; ring, by rw [o21]; ring, by rw [o22]; ring, by rw [o23]; ring, by rw [o24]; ring, by rw [o25]; ring, by rw [o26]; ring, by rw [o27]; ring, by rw [o28]; ring, by rw [o29]; ring, by rw [o30]; ring, by rw [o31]; ring⟩
theorem tP15 (E : Nat → Fe C) (hok : ∀ q ∈ tO15, E q.1 = evF E q.2.1 * evF E q.2.2) (h28 : E 28 = 0) :
    E 512 = (E 504) * (2 * E 395 + E 388 - E 508) ∧
    E 513 = (E 505) * (2 * E 395 + E 389 - E 509) ∧
    E 514 = (E 506) * (2 * E 395 + E 390 - E 510) ∧
    E 515 = (E 507) * (2 * E 395 + E 391 - E 511) := by
  simp only [tO15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF, Bool.cond_false, Bool.cond_true, ofNat_litC, h28] at hok
  obtain ⟨o0, o1, o2, o3⟩ := hok
  exact ⟨by rw [o0]; ring, by rw [o1]; ring, by rw [o2]; ring, by rw [o3]; ring⟩

end VG.Proof.Fe48.X86_64.P384C6
