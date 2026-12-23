module

public import VerifiedGarbage.Proof.MlKem.X86_64.Avx2
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Top

/-!
# Where the bits of AVX2 registers come from

Permutations, shifts, masks and products by powers of two from the table, and
ORs of values with no common bits, only move bits. `trace` follows a bit of a
register back through a block of them, and `trace_ok` says that it is that
bit, so that what a block that packs or unpacks fields computes is checked bit
by bit, by evaluation.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Y

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Y
open VG.Impl.MlKem.X86_64.Z (Cst)
open VG.Proof.MlKem.X86_64.NttR (wd)

/-- Bit `m` of half `l` of a register. -/
def bt (s : State) (r : XReg) (l m : Nat) : Bool := (s.lane r l).getLsbD m

theorem wd_bt (s : State) (r : XReg) (e : Nat) {b : Nat} (hb : b < 16) : (wd s r e).getLsbD b = bt s r (e / 8) (16 * (e % 8) + b) := by
  rw [wd, getLsbD_word, decide_eq_true hb, Bool.true_and, bt]

/-- Where a bit of a result comes from: nowhere (it is 0), a bit of a register, or two of them. -/
inductive Src
  | zero
  | one (r : XReg) (l m : Nat)
  | or (a b : XReg) (l m : Nat)
  /-- Not known. -/
  | bad

/-- Word `e` of a register that holds a row of the table. -/
def cst (C : List (XReg × Nat)) (r : XReg) (e : Nat) : Option Nat :=
  (C.lookup r).map fun k => ((rows.getD k []).getD e default).val

/-- A shift of lanes of `w` bits by `n`. -/
def shU (w n : Nat) (a : XReg) (l m : Nat) : Src := bif Nat.ble n (m % w) then .one a l (m - n) else .zero
def shD (w n : Nat) (a : XReg) (l m : Nat) : Src := bif Nat.blt (m % w + n) w then .one a l (m + n) else .zero

/-- Where bit `m` of half `l` of the result of an operation comes from. -/
def src (C : List (XReg × Nat)) (l m : Nat) : VOp → Src
  | .vpermq _ a o => let t := o.toNat / 4 ^ (2 * l + m / 64) % 4; .one a (t / 2) (64 * (t % 2) + m % 64)
  | .vbin .vpshufb .l256 _ a x => match cst C x (8 * l + m / 16) with
    | some w => let j := w / 256 ^ (m / 8 % 2) % 256
      bif Nat.blt j 128 then .one a l (8 * (j % 16) + m % 8) else .zero
    | none => .bad
  | .vbin .vpmullw .l256 _ a x => match cst C x (8 * l + m / 16) with
    | some w => let k := w.log2
      bif Nat.beq (2 ^ k) w then shU 16 k a l m else .bad
    | none => .bad
  | .vbin .vpand .l256 _ a x => match cst C x (8 * l + m / 16) with
    | some w => bif w.testBit (m % 16) then .one a l m else .zero
    | none => .bad
  | .vbin .vpor len _ a b => bif len == .l128 && Nat.beq l 1 then .zero else .or a b l m
  | .vbin .vpunpcklqdq .l256 _ a b => .one (bif Nat.blt m 64 then a else b) l (m % 64)
  | .vvar .vpsrlvd .l256 _ a x => match cst C x (8 * l + 2 * (m / 32)), cst C x (8 * l + 2 * (m / 32) + 1) with
    | some u, some v => shD 32 (u + 65536 * v) a l m
    | _, _ => .bad
  | .vvar .vpsllvd .l256 _ a x => match cst C x (8 * l + 2 * (m / 32)), cst C x (8 * l + 2 * (m / 32) + 1) with
    | some u, some v => shU 32 (u + 65536 * v) a l m
    | _, _ => .bad
  | .vvar .vpsrlvq .l256 _ a x => match cst C x (8 * l + 4 * (m / 64)), cst C x (8 * l + 4 * (m / 64) + 1),
      cst C x (8 * l + 4 * (m / 64) + 2), cst C x (8 * l + 4 * (m / 64) + 3) with
    | some u, some 0, some 0, some 0 => shD 64 u a l m
    | _, _, _, _ => .bad
  | .vshift op len _ a n => bif len == .l128 && Nat.beq l 1 then .zero else match op with
    | .psrlw => shD 16 n.toNat a l m
    | .pslld => shU 32 n.toNat a l m
    | .psllq => shU 64 n.toNat a l m
    | .psrlq => shD 64 n.toNat a l m
    | .pslldq => shU 128 (8 * n.toNat) a l m
    | .psrldq => shD 128 (8 * n.toNat) a l m
    | _ => .bad
  | .vpblendw .l256 _ a b n => .one (bif n.toNat.testBit (m / 16) then b else a) l m
  | .vperm2i128 _ a b n => bif n == 0x20 then .one (bif Nat.beq l 0 then a else b) 0 m else
      bif n == 0x31 then .one (bif Nat.beq l 0 then a else b) 1 m else .bad
  | .vextracti128 _ a 1 => bif Nat.beq l 0 then .one a 1 m else .zero
  | .vpalignr .l128 _ a b n => bif Nat.beq l 0 then
      (bif Nat.blt (m + 8 * n.toNat) 128 then .one b 0 (m + 8 * n.toNat) else
        bif Nat.blt (m + 8 * n.toNat) 256 then .one a 0 (m + 8 * n.toNat - 128) else .zero) else .zero
  | .vpermd _ x a => match cst C x (8 * l + 2 * (m / 32)) with
    | some w => .one a (w % 8 / 4) (32 * (w % 4) + m % 32)
    | none => .bad
  | _ => .bad

/-- The register that an operation of `src` writes. -/
def dest : VOp → Option XReg
  | .vpermq d .. | .vbin _ _ d .. | .vvar _ _ d .. | .vshift _ _ d .. | .vpblendw _ d .. | .vperm2i128 d .. | .vextracti128 d ..
  | .vpalignr _ d .. | .vpermd d .. => some d
  | _ => none

def Src.Ok (s : State) (v : Bool) : Src → Prop
  | .zero => v = false
  | .one r l m => l < 2 ∧ m < 128 ∧ v = bt s r l m
  | .or a b l m => l < 2 ∧ m < 128 ∧ v = (bt s a l m || bt s b l m)
  | .bad => True

theorem bt_setV (s : State) (d : XReg) (f : Nat → BitVec 128) {l : Nat} (m : Nat) (hl : l < 2) :
    bt (s.setV .l256 d (f 0) (f 1)) d l m = (f l).getLsbD m := by
  rw [bt, State.lane_setV256, ifp rfl]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> rw [h] <;> rfl

theorem bt_setV1 (s : State) (d : XReg) (x y : BitVec 128) {l : Nat} (m : Nat) (hl : l < 2) :
    bt (s.setV .l128 d x y) d l m = if l = 0 then x.getLsbD m else false := by
  rw [bt, State.lane_setV128, ifp rfl]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h <;> simp

theorem cst_ok {C : List (XReg × Nat)} {s : State} (hC : Consts C s) {r : XReg} {e w : Nat} (h : cst C r e = some w) (he : e < 16) :
    wd s r e = BitVec.ofNat 16 w ∧ w < 65536 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨hC (r, k) ?_ e he, rows_ok k e⟩
  clear hC h he
  induction C with
  | nil => cases hk
  | cons p C ih =>
    rw [List.lookup] at hk
    split at hk
    · rename_i h; obtain rfl := Option.some.inj hk
      rw [show (r, p.2) = p from Prod.ext (by simpa using h) rfl]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hk)

theorem shU_ok {s : State} {w n : Nat} {a : XReg} {l m : Nat} {v : Bool} (hl : l < 2) (hm : m < 128)
    (h : v = (decide (n ≤ m % w) && bt s a l (m - n))) : (shU w n a l m).Ok s v := by
  rw [shU, cond_eq_ite]
  split
  · rename_i h'; rw [Nat.ble_eq] at h'
    exact ⟨hl, by omega_using [hm], by rw [h, decide_eq_true h', Bool.true_and]⟩
  · rename_i h'; rw [Nat.ble_eq] at h'
    rw [Src.Ok, h, decide_eq_false h', Bool.false_and]

theorem shD_ok {s : State} {w n : Nat} {a : XReg} {l m : Nat} {v : Bool} (hl : l < 2) (hb : m % w + n < w → m + n < 128)
    (h : v = (decide (m % w + n < w) && bt s a l (m + n))) : (shD w n a l m).Ok s v := by
  rw [shD, cond_eq_ite]
  split
  · rename_i h'; rw [Nat.blt_eq] at h'
    exact ⟨hl, hb h', by rw [h, decide_eq_true h', Bool.true_and]⟩
  · rename_i h'; rw [Nat.blt_eq] at h'
    rw [Src.Ok, h, decide_eq_false h', Bool.false_and]

/-! ## Lanes -/

theorem shl_bit (w : Nat) {n i : Nat} {x : BitVec w} {v : Bool} (hi : i < w) (h : n ≤ i → x.getLsbD (i - n) = v) :
    (x <<< n).getLsbD i = (decide (n ≤ i) && v) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  by_cases h' : n ≤ i
  · rw [decide_eq_true h', decide_eq_false (by omega_using [h']), h h']; rfl
  · rw [decide_eq_false h', decide_eq_true (by omega_using [h'])]; rfl

theorem shr_bit {w n i : Nat} {x : BitVec w} {v : Bool} (h : i + n < w → x.getLsbD (i + n) = v) :
    (x >>> n).getLsbD i = (decide (i + n < w) && v) := by
  rw [BitVec.getLsbD_ushiftRight, Nat.add_comm n]
  by_cases h' : i + n < w
  · rw [decide_eq_true h', h h']; rfl
  · rw [decide_eq_false h', BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h')]; rfl

theorem bit_words (f : Nat → BitVec 16) {m : Nat} (hm : m < 128) : (ofWords f).getLsbD m = (f (m / 16)).getLsbD (m % 16) := by
  rw [show m = 16 * (m / 16) + m % 16 by omega_using [], getLsbD_ofWords f (by omega_using [hm]) (Nat.mod_lt _ (by decide))]
  congr 1 <;> [congr 1; skip] <;> omega_using []

theorem bit_bytes (f : Nat → BitVec 8) {m : Nat} (hm : m < 128) : (ofBytes f).getLsbD m = (f (m / 8)).getLsbD (m % 8) := by
  conv => lhs; rw [show m = 8 * (m / 8) + m % 8 by omega_using []]
  exact getLsbD_ofBytes f (by omega_using [hm]) (Nat.mod_lt _ (by decide))

theorem bit_ymm (s : State) (r : XReg) {l m : Nat} (hl : l < 2) (hm : m < 128) : (s.ymm r).getLsbD (128 * l + m) = bt s r l m := by
  rw [State.ymm_eq, BitVec.getLsbD_append, bt]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h
  · rw [ifp (by omega_using [hm]), Nat.mul_zero, Nat.zero_add]
  · rw [ifn (by omega_using []), Nat.mul_one, Nat.add_sub_cancel_left]

theorem bit_q256 (f : Nat → BitVec 64) {i : Nat} (hi : i < 256) :
    (f 3 ++ f 2 ++ f 1 ++ f 0).getLsbD i = (f (i / 64)).getLsbD (i % 64) := by
  simp only [BitVec.getLsbD_append]
  rcases (by omega_using [hi] : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3) with h | h | h | h <;> rw [h]
  · rw [ifp (by omega_using [h]), show i % 64 = i by omega_using [h]]
  · rw [ifn (by omega_using [h]), ifp (by omega_using [h]), show i % 64 = i - 64 by omega_using [h]]
  · rw [ifn (by omega_using [h]), ifn (by omega_using [h]), ifp (by omega_using [h]), show i % 64 = i - 64 - 64 by omega_using [h]]
  · rw [ifn (by omega_using [h]), ifn (by omega_using [h]), ifn (by omega_using [h]), show i % 64 = i - 64 - 64 - 64 by omega_using [h]]

theorem bit_d256 (f : Nat → BitVec 32) {i : Nat} (hi : i < 256) :
    (f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0).getLsbD i = (f (i / 32)).getLsbD (i % 32) := by
  simp only [BitVec.getLsbD_append]
  have hj : i / 32 < 8 := by omega_using [hi]
  have e : i % 32 = i - 32 * (i / 32) := by omega_using []
  rw [e]
  generalize h : i / 32 = j at hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    repeat' split
    all_goals first
      | (exfalso; omega_arith)
      | exact congrArg _ (by omega_using [])

theorem bit_word (x : BitVec 128) (m : Nat) : (word x (m / 16)).getLsbD (m % 16) = x.getLsbD m := by
  rw [getLsbD_word, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.div_add_mod]

theorem bit_dwords (f : Nat → BitVec 32) {m : Nat} (hm : m < 128) :
    (ofDwords (f 0) (f 1) (f 2) (f 3)).getLsbD m = (f (m / 32)).getLsbD (m % 32) := by
  conv => lhs; rw [show m = 32 * (m / 32) + m % 32 by omega_using []]
  rw [getLsbD_ofDwords_block _ _ _ _ (by omega_using [hm]) (Nat.mod_lt _ (by decide))]
  rcases (by omega_using [hm] : m / 32 = 0 ∨ m / 32 = 1 ∨ m / 32 = 2 ∨ m / 32 = 3) with h | h | h | h <;> rw [h] <;> rfl

theorem bit_dword (x : BitVec 128) (j b : Nat) (hb : b < 32) : (dword x j).getLsbD b = x.getLsbD (32 * j + b) := by
  rw [getLsbD_dword, decide_eq_true hb, Bool.true_and]

theorem bit_qwords (f : Nat → BitVec 64) {m : Nat} (hm : m < 128) : (f 1 ++ f 0).getLsbD m = (f (m / 64)).getLsbD (m % 64) := by
  rw [BitVec.getLsbD_append]
  split
  · rename_i h; rw [show m / 64 = 0 by omega_using [h], show m % 64 = m by omega_using [h]]
  · rename_i h; rw [show m / 64 = 1 by omega_using [h, hm], show m % 64 = m - 64 by omega_using [h, hm]]

theorem bit_qword (x : BitVec 128) (j b : Nat) (hb : b < 64) : (qword x j).getLsbD b = x.getLsbD (64 * j + b) := by
  simp [qword, hb]

theorem bif_bit {w N n : Nat} {x : BitVec w} {m : Nat} {v : Bool} (h : ¬ N < n → x.getLsbD m = v) (h0 : N < n → v = false) :
    (if N < n then 0 else x).getLsbD m = v := by
  split
  · rename_i h'; rw [h0 h']; exact BitVec.getLsbD_zero
  · rename_i h'; exact h h'

theorem shl_dw (a : BitVec 128) (n : BitVec 8) {m : Nat} (hm : m < 128) :
    (XShiftOp.pslld.eval a n).getLsbD m = (decide (n.toNat ≤ m % 32) && a.getLsbD (m - n.toNat)) := by
  refine bif_bit (fun _ => ?_) fun h => by rw [decide_eq_false (by omega_using [h])]; rfl
  rw [bit_dwords (fun i => dword a i <<< n.toNat) hm]
  exact shl_bit 32 (Nat.mod_lt _ (by decide)) fun h => by
    rw [bit_dword _ _ _ (by omega_using []), show 32 * (m / 32) + (m % 32 - n.toNat) = m - n.toNat by omega_using [h]]

theorem shl_qw (a : BitVec 128) (n : BitVec 8) {m : Nat} (hm : m < 128) :
    (XShiftOp.psllq.eval a n).getLsbD m = (decide (n.toNat ≤ m % 64) && a.getLsbD (m - n.toNat)) := by
  refine bif_bit (fun _ => ?_) fun h => by rw [decide_eq_false (by omega_using [h])]; rfl
  rw [bit_qwords (fun i => qword a i <<< n.toNat) hm]
  exact shl_bit 64 (Nat.mod_lt _ (by decide)) fun h => by
    rw [bit_qword _ _ _ (by omega_using []), show 64 * (m / 64) + (m % 64 - n.toNat) = m - n.toNat by omega_using [h]]

theorem shr_qw (a : BitVec 128) (n : BitVec 8) {m : Nat} (hm : m < 128) :
    (XShiftOp.psrlq.eval a n).getLsbD m = (decide (m % 64 + n.toNat < 64) && a.getLsbD (m + n.toNat)) := by
  refine bif_bit (fun _ => ?_) fun h => by rw [decide_eq_false (by omega_using [h])]; rfl
  rw [bit_qwords (fun i => qword a i >>> n.toNat) hm]
  exact shr_bit fun h => by rw [bit_qword _ _ _ h, show 64 * (m / 64) + (m % 64 + n.toNat) = m + n.toNat by omega_using []]

theorem shr_w (a : BitVec 128) (n : BitVec 8) {m : Nat} (hm : m < 128) :
    (XShiftOp.psrlw.eval a n).getLsbD m = (decide (m % 16 + n.toNat < 16) && a.getLsbD (m + n.toNat)) := by
  refine bif_bit (fun _ => ?_) fun h => by rw [decide_eq_false (by omega_using [h])]; rfl
  rw [bit_words _ hm]
  exact shr_bit fun h => by rw [word, BitVec.getLsbD_extractLsb', decide_eq_true h, Bool.true_and,
    show 16 * (m / 16) + (m % 16 + n.toNat) = m + n.toNat by omega_using []]

theorem shl_dq (a : BitVec 128) (n : BitVec 8) {m : Nat} (hm : m < 128) :
    (XShiftOp.pslldq.eval a n).getLsbD m = (decide (8 * n.toNat ≤ m % 128) && a.getLsbD (m - 8 * n.toNat)) := by
  change (a <<< (min n.toNat 16 * 8)).getLsbD m = _
  rw [Nat.mod_eq_of_lt hm]
  by_cases h : n.toNat ≤ 16
  · rw [Nat.min_eq_left h, Nat.mul_comm]; exact shl_bit 128 hm fun _ => rfl
  · rw [Nat.min_eq_right (by omega_using [h]), shl_bit (v := a.getLsbD (m - 16 * 8)) 128 hm fun _ => rfl,
      decide_eq_false (show ¬ 16 * 8 ≤ m by omega_using [hm]),
      decide_eq_false (show ¬ 8 * n.toNat ≤ m by omega_using [h, hm]), Bool.false_and, Bool.false_and]

theorem shr_dq (a : BitVec 128) (n : BitVec 8) {m : Nat} (hm : m < 128) :
    (XShiftOp.psrldq.eval a n).getLsbD m = (decide (m % 128 + 8 * n.toNat < 128) && a.getLsbD (m + 8 * n.toNat)) := by
  change (a >>> (min n.toNat 16 * 8)).getLsbD m = _
  rw [Nat.mod_eq_of_lt hm]
  by_cases h : n.toNat ≤ 16
  · rw [Nat.min_eq_left h, Nat.mul_comm]; exact shr_bit fun _ => rfl
  · rw [Nat.min_eq_right (by omega_using [h]), shr_bit (v := a.getLsbD (m + 16 * 8)) fun _ => rfl,
      decide_eq_false (Nat.not_lt.mpr (Nat.le_add_left (16 * 8) m)),
      decide_eq_false (show ¬ m + 8 * n.toNat < 128 by omega_using [h]), Bool.false_and, Bool.false_and]

theorem cdword {s : State} {x : XReg} {l j u v : Nat} (hj : j < 4) (h1 : wd s x (8 * l + 2 * j) = BitVec.ofNat 16 u ∧ u < 65536)
    (h2 : wd s x (8 * l + 2 * j + 1) = BitVec.ofNat 16 v ∧ v < 65536) : (dword (s.lane x l) j).toNat = u + 65536 * v := by
  have h := dd_toNat s x (4 * l + j)
  rw [show 2 * (4 * l + j) = 8 * l + 2 * j by omega_using [], h1.1, h2.1, dd, show (4 * l + j) / 4 = l by omega_using [hj],
    show (4 * l + j) % 4 = j by omega_using [hj]] at h
  rw [h, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2]

theorem cqword {s : State} {x : XReg} {l j u : Nat} (hj : j < 2) (h1 : wd s x (8 * l + 4 * j) = BitVec.ofNat 16 u ∧ u < 65536)
    (h2 : wd s x (8 * l + 4 * j + 1) = 0) (h3 : wd s x (8 * l + 4 * j + 2) = 0) (h4 : wd s x (8 * l + 4 * j + 3) = 0) :
    (qword (s.lane x l) j).toNat = u := by
  have e : (qword (s.lane x l) j).toNat = (dword (s.lane x l) (2 * j)).toNat + 2 ^ 32 * (dword (s.lane x l) (2 * j + 1)).toNat := by
    simp only [qword, dword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [show 32 * (2 * j) = 64 * j by omega_using [], show 32 * (2 * j + 1) = 64 * j + 32 by omega_using [], Nat.pow_add, ← Nat.div_div_eq_div_mul]
    omega_using []
  rw [e, cdword (u := u) (v := 0) (by omega_using [hj]) (by rw [← Nat.mul_assoc]; exact h1) ⟨by rw [← Nat.mul_assoc]; exact h2, by decide⟩,
    cdword (u := 0) (v := 0) (by omega_using [hj]) ⟨by rw [show 8 * l + 2 * (2 * j + 1) = 8 * l + 4 * j + 2 by omega_using []]; exact h3, by decide⟩
      ⟨by rw [show 8 * l + 2 * (2 * j + 1) + 1 = 8 * l + 4 * j + 3 by omega_using []]; exact h4, by decide⟩]
  rfl

theorem cbyte {s : State} {x : XReg} {l i w : Nat} (hi : i < 16) (h : wd s x (8 * l + i / 2) = BitVec.ofNat 16 w ∧ w < 65536) :
    (byte (s.lane x l) i).toNat = w / 256 ^ (i % 2) % 256 := by
  have h0 := h.1; have hw := h.2
  rw [← wd_lane s x (by omega_using [hi])] at h0
  have b := byte_word (s.lane x l) (i / 2)
  rw [h0] at b
  rcases (by omega_using [] : i % 2 = 0 ∨ i % 2 = 1) with h' | h'
  · conv => lhs; rw [show i = 2 * (i / 2) by omega_using [h'], b.1]
    simp only [h', BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_using [hw]
  · conv => lhs; rw [show i = 2 * (i / 2) + 1 by omega_using [h'], b.2]
    simp only [h', BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_using [hw]

theorem src_ok {C : List (XReg × Nat)} {s : State} (hC : Consts C s) (o : VOp) {d' : XReg} (hd : dest o = some d') {l m : Nat} (hl : l < 2)
    (hm : m < 128) : (src C l m o).Ok s (bt (o.exec s) d' l m) := by
  unfold src
  split <;> try obtain rfl := Option.some.inj hd
  · -- vpermq
    rename_i d a o
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => (permQwords (s.ymm a) o).extractLsb' (128 * l) 128) m hl]
    have ho : ∀ q, (o.extractLsb' (2 * q) 2).toNat = o.toNat / 4 ^ q % 4 := fun q => by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    simp only [permQwords, BitVec.getLsbD_extractLsb', decide_eq_true hm, Bool.true_and]
    rw [bit_q256 (fun i => qword256 (s.ymm a) (o.extractLsb' (2 * i) 2).toNat) (by omega_using [hl, hm]),
      show (128 * l + m) / 64 = 2 * l + m / 64 by omega_using [], show (128 * l + m) % 64 = m % 64 by omega_using []]
    simp only [ho]
    have ht : o.toNat / 4 ^ (2 * l + m / 64) % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize o.toNat / 4 ^ (2 * l + m / 64) % 4 = t at ht ⊢
    refine ⟨by omega_using [ht], by omega_using [], ?_⟩
    rw [qword256, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, ← bit_ymm _ _ (by omega_using [ht]) (by omega_using [])]
    exact congrArg _ (by omega_using [])
  · -- vpshufb
    rename_i d a x
    split <;> [rename_i w hw; trivial]
    have hw := cst_ok hC hw (by omega_using [hl, hm])
    have hb := cbyte (l := l) (i := m / 8) (by omega_using [hm]) (by rw [Nat.div_div_eq_div_mul]; exact hw)
    simp only [VOp.exec, cond_eq_ite, Nat.blt_eq]
    rw [bt_setV s d (fun l => VBinOp.vpshufb.sse.eval (s.lane a l) (s.lane x l)) m hl]
    simp only [VBinOp.sse, XBinOp.eval]
    rw [bit_bytes _ hm, BitVec.msb_eq_decide, hb]
    generalize hj : w / 256 ^ (m / 8 % 2) % 256 = j
    have hj' : j < 256 := by rw [← hj]; exact Nat.mod_lt _ (by decide)
    split
    · rename_i h
      rw [ifn (by simpa using h)]; exact BitVec.getLsbD_zero
    · rename_i h
      rw [ifp (by simpa using h)]
      refine ⟨hl, by omega_using [], ?_⟩
      rw [byte, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, BitVec.extractLsb'_toNat, hb, bt,
        Nat.shiftRight_zero, hj]
  · -- vpmullw
    rename_i d a x
    split <;> [rename_i w hw; trivial]
    have hw := cst_ok hC hw (by omega_using [hl, hm])
    simp only [cond_eq_ite, Nat.beq_eq]
    split <;> [rename_i hk; trivial]
    refine shU_ok hl hm ?_
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => VBinOp.vpmullw.sse.eval (s.lane a l) (s.lane x l)) m hl]
    simp only [VBinOp.sse, XBinOp.eval]
    rw [bit_words _ hm, NttR.lo_mul, wd_lane s x (by omega_using [hm]), hw.1, show BitVec.ofNat 16 w = BitVec.ofNat 16 (2 ^ w.log2) by rw [hk]]
    generalize w.log2 = k
    rw [show BitVec.ofNat 16 (2 ^ k) = BitVec.twoPow 16 k by apply BitVec.eq_of_toNat_eq; simp, BitVec.mul_twoPow_eq_shiftLeft,
      BitVec.getLsbD_shiftLeft, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
    by_cases h : k ≤ m % 16
    · rw [decide_eq_true h, decide_eq_false (by omega_using [h]), bt, ← bit_word (s.lane a l) (m - k), show (m - k) / 16 = m / 16 by omega_using [h],
        show (m - k) % 16 = m % 16 - k by omega_using [h]]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega_using [h])]; rfl
  · -- vpand
    rename_i d a x
    split <;> [rename_i w hw; trivial]
    have hw := cst_ok hC hw (by omega_using [hl, hm])
    have e : bt (VOp.exec (.vbin .vpand .l256 d a x) s) d l m = (bt s a l m && w.testBit (m % 16)) := by
      simp only [VOp.exec]
      rw [bt_setV s d (fun l => VBinOp.vpand.sse.eval (s.lane a l) (s.lane x l)) m hl]
      simp only [VBinOp.sse, XBinOp.eval, BitVec.getLsbD_and]
      rw [← bit_word (s.lane x l) m, wd_lane s x (by omega_using [hm]), hw.1, BitVec.getLsbD_ofNat, decide_eq_true (Nat.mod_lt _ (by decide))]
      rfl
    simp only [e]
    cases w.testBit (m % 16)
    · exact Bool.and_false _
    · exact ⟨hl, hm, Bool.and_true _⟩
  · -- vpor
    rename_i len d a b
    cases len
    · simp only [VOp.exec]
      rw [bt_setV1 _ _ _ _ _ hl]
      rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h
      · exact ⟨hl, hm, BitVec.getLsbD_or⟩
      · rfl
    · refine ⟨hl, hm, ?_⟩
      simp only [VOp.exec]
      rw [bt_setV s d (fun l => VBinOp.vpor.sse.eval (s.lane a l) (s.lane b l)) m hl]
      simp only [VBinOp.sse, XBinOp.eval, BitVec.getLsbD_or]; rfl
  · -- vpunpcklqdq
    rename_i d a b
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => VBinOp.vpunpcklqdq.sse.eval (s.lane a l) (s.lane b l)) m hl]
    simp only [VBinOp.sse, XBinOp.eval, cond_eq_ite, Nat.blt_eq]
    refine ⟨hl, by omega_using [], ?_⟩
    rw [BitVec.getLsbD_append]
    split
    · rename_i h; rw [bit_qword _ _ _ h, Nat.mod_eq_of_lt h, Nat.mul_zero, Nat.zero_add]; rfl
    · rename_i h; rw [bit_qword _ _ _ (by omega_using [hm]), Nat.mul_zero, Nat.zero_add, show m - 64 = m % 64 by omega_using [h, hm]]; rfl
  · -- vpsrlvd
    rename_i d a x
    split <;> [rename_i u v hu hv; trivial]
    have hn := cdword (by omega_using [hm]) (cst_ok hC hu (by omega_using [hl, hm])) (cst_ok hC hv (by omega_using [hl, hm]))
    refine shD_ok hl (by omega_using [hm]) ?_
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => VVarOp.vpsrlvd.eval (s.lane a l) (s.lane x l)) m hl]
    simp only [VVarOp.eval]
    rw [bit_dwords (fun i => if (dword (s.lane x l) i).toNat < 32 then dword (s.lane a l) i >>> (dword (s.lane x l) i).toNat else 0) hm]
    simp only [hn]
    generalize u + 65536 * v = n
    split
    · rw [BitVec.getLsbD_ushiftRight, getLsbD_dword, bt, show 32 * (m / 32) + (n + m % 32) = m + n by omega_using [], Nat.add_comm]
    · rename_i h; rw [decide_eq_false (by omega_using [h])]; exact BitVec.getLsbD_zero
  · -- vpsllvd
    rename_i d a x
    split <;> [rename_i u v hu hv; trivial]
    have hn := cdword (by omega_using [hm]) (cst_ok hC hu (by omega_using [hl, hm])) (cst_ok hC hv (by omega_using [hl, hm]))
    refine shU_ok hl hm ?_
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => VVarOp.vpsllvd.eval (s.lane a l) (s.lane x l)) m hl]
    simp only [VVarOp.eval]
    rw [bit_dwords (fun i => if (dword (s.lane x l) i).toNat < 32 then dword (s.lane a l) i <<< (dword (s.lane x l) i).toNat else 0) hm]
    simp only [hn]
    generalize u + 65536 * v = n
    split
    · exact shl_bit 32 (Nat.mod_lt _ (by decide)) (fun h => by
        rw [bit_dword _ _ _ (by omega_using []), bt, show 32 * (m / 32) + (m % 32 - n) = m - n by omega_using [h]])
    · rename_i h; rw [decide_eq_false (by omega_using [h])]; exact BitVec.getLsbD_zero
  · -- vpsrlvq
    rename_i d a x
    split <;> [rename_i u hu h1 h2 h3; trivial]
    have hn := cqword (by omega_using [hm]) (cst_ok hC hu (by omega_using [hl, hm])) (cst_ok hC h1 (by omega_using [hl, hm])).1
      (cst_ok hC h2 (by omega_using [hl, hm])).1 (cst_ok hC h3 (by omega_using [hl, hm])).1
    refine shD_ok hl (by omega_using [hm]) ?_
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => VVarOp.vpsrlvq.eval (s.lane a l) (s.lane x l)) m hl]
    simp only [VVarOp.eval]
    rw [bit_qwords (fun i => if (qword (s.lane x l) i).toNat < 64 then qword (s.lane a l) i >>> (qword (s.lane x l) i).toNat else 0) hm]
    simp only [hn]
    split
    · exact shr_bit fun h => by rw [bit_qword _ _ _ (by omega_using [h]), bt, show 64 * (m / 64) + (m % 64 + u) = m + u by omega_using []]
    · rename_i h; rw [decide_eq_false (by omega_using [h])]; exact BitVec.getLsbD_zero
  · -- vshift
    rename_i op len d a n
    have key : ∀ z : Src, (l ≠ 1 ∨ len ≠ .l128 → z.Ok s ((op.eval (s.lane a l) n).getLsbD m)) →
        (bif len == .l128 && Nat.beq l 1 then .zero else z : Src).Ok s (bt (VOp.exec (.vshift op len d a n) s) d l m) := fun z hz => by
      simp only [VOp.exec, cond_eq_ite]
      cases len
      · rw [bt_setV1 _ _ _ _ _ hl]
        rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h
        · exact hz (.inl (by decide))
        · rfl
      · rw [bt_setV s d (fun l => op.eval (s.lane a l) n) m hl]
        exact hz (.inr (by decide))
    refine key _ fun _ => ?_
    clear key
    cases op <;> try trivial
    · exact shU_ok hl hm (shl_dw _ _ hm)
    · exact shU_ok hl hm (shl_qw _ _ hm)
    · exact shD_ok hl (by omega_using [hm]) (shr_qw _ _ hm)
    · exact shU_ok hl hm (shl_dq _ _ hm)
    · exact shD_ok hl (by omega_using [hm]) (shr_dq _ _ hm)
    · exact shD_ok hl (by omega_using [hm]) (shr_w _ _ hm)
  · -- vpblendw
    rename_i d a b n
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => blendWords (s.lane a l) (s.lane b l) n) m hl, blendWords, bit_words _ hm, cond_eq_ite]
    refine ⟨hl, hm, ?_⟩
    rw [show n.getLsbD (m / 16) = n.toNat.testBit (m / 16) from rfl]
    split <;> exact bit_word _ _
  · -- vperm2i128
    rename_i d a b n
    simp only [cond_eq_ite, beq_iff_eq]
    split
    · rename_i h; subst h
      refine ⟨by decide, hm, ?_⟩
      simp only [VOp.exec]
      rw [bt_setV s d (perm2Lanes (s.lane a) (s.lane b) 0x20) m hl]
      rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h <;> rfl
    · split <;> [rename_i h; trivial]
      subst h
      refine ⟨by decide, hm, ?_⟩
      simp only [VOp.exec]
      rw [bt_setV s d (perm2Lanes (s.lane a) (s.lane b) 0x31) m hl]
      rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h <;> rfl
  · -- vextracti128
    simp only [VOp.exec]
    rw [bt_setV1 _ _ _ _ _ hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h
    · exact ⟨by decide, hm, rfl⟩
    · rfl
  · -- vpalignr
    rename_i d a b n
    simp only [VOp.exec]
    rw [bt_setV1 _ _ _ _ _ hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with h | h <;> subst h
    · simp only [show Nat.beq 0 0 = true from rfl, cond_eq_ite, Nat.blt_eq, ite_true]
      rw [alignRight, BitVec.getLsbD_extractLsb', decide_eq_true hm, Bool.true_and, BitVec.getLsbD_ushiftRight, Nat.zero_add, BitVec.getLsbD_append,
        show n.toNat * 8 + m = m + 8 * n.toNat by omega_using []]
      split
      · rename_i h; exact ⟨by decide, h, rfl⟩
      · rename_i h0
        by_cases h : m + 8 * n.toNat < 256
        · rw [ifp h]; exact ⟨by decide, by omega_using [h, h0], rfl⟩
        · rw [ifn h]; exact BitVec.getLsbD_of_ge _ _ (by omega_using [h])
    · rfl
  · -- vpermd
    rename_i d x a
    split <;> [rename_i w hw; trivial]
    have hw := cst_ok hC hw (by omega_using [hl, hm])
    simp only [VOp.exec]
    rw [bt_setV s d (fun l => (permDwords (s.ymm x) (s.ymm a)).extractLsb' (128 * l) 128) m hl]
    simp only [permDwords, BitVec.getLsbD_extractLsb', decide_eq_true hm, Bool.true_and]
    rw [bit_d256 (fun i => (s.ymm a).extractLsb' (32 * ((s.ymm x).extractLsb' (32 * i) 3).toNat) 32) (by omega_using [hl, hm]),
      show (128 * l + m) / 32 = 4 * l + m / 32 by omega_using [], show (128 * l + m) % 32 = m % 32 by omega_using []]
    have h := dword_words s x (j := 4 * l + m / 32) (by omega_using [hl, hm])
    rw [show 2 * (4 * l + m / 32) = 8 * l + 2 * (m / 32) by omega_using [], hw.1] at h
    have e : ((s.ymm x).extractLsb' (32 * (4 * l + m / 32)) 3).toNat = w % 8 := by
      have hw := hw.2
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h ⊢
      omega_using [h, hw]
    refine ⟨by omega_using [], by omega_using [], ?_⟩
    simp only [e]
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, ← bit_ymm _ _ (by omega_using []) (by omega_using [])]
    exact congrArg _ (by omega_using [])
  · trivial

/-! ## Blocks -/

/-- A bit: 0, or bit `i` of the value `k`. -/
inductive Val
  | zero
  | at (k i : Nat)
  /-- Not known. -/
  | bad
  deriving DecidableEq

def Val.Ok {w : Nat} (X : Nat → BitVec w) (v : Bool) : Val → Prop
  | .zero => v = false
  | .at k i => v = (X k).getLsbD i
  | .bad => True

def Val.or : Val → Val → Val
  | .zero, x => x
  | x, .zero => x
  | _, _ => .bad

/-- The bits of the registers. -/
abbrev Bits := XReg → Nat → Nat → Val

/-- The registers have the bits `I` of the values `X`. -/
def Has {w : Nat} (X : Nat → BitVec w) (I : Bits) (s : State) : Prop := ∀ r, ∀ l < 2, ∀ m < 128, (I r l m).Ok X (bt s r l m)

/-- The bits after operations, the last one first, from `I`. -/
def trace (C : List (XReg × Nat)) (I : Bits) : List VOp → Bits
  | [], r, l, m => I r l m
  | o :: os, r, l, m => bif dest o == some r then match src C l m o with
      | .zero => .zero
      | .one a l m => trace C I os a l m
      | .or a b l m => (trace C I os a l m).or (trace C I os b l m)
      | .bad => .bad
    else trace C I os r l m

theorem exec_setV {o : VOp} {d : XReg} (h : dest o = some d) (s : State) : ∃ len lo hi, o.exec s = s.setV len d lo hi := by
  unfold dest at h
  split at h <;> [skip; skip; skip; skip; skip; skip; skip; skip; skip; cases h]
  all_goals
    obtain rfl := Option.some.inj h
    simp only [VOp.exec]
    try split
    all_goals exact ⟨_, _, _, rfl⟩

theorem step_same {o : VOp} {d : XReg} (h : dest o = some d) (s : State) :
    Same [d] s (o.exec s) ∧ ∀ r, r ≠ d → ∀ l < 2, ∀ m, bt (o.exec s) r l m = bt s r l m := by
  obtain ⟨len, lo, hi, e⟩ := exec_setV h s
  have hb : ∀ r, r ≠ d → ∀ l, (o.exec s).lane r l = s.lane r l := fun r hr l => by
    rw [e]; cases len <;> simp only [State.lane_setV128, State.lane_setV256, ifn hr]
  refine ⟨?_, fun r hr l _ m => by rw [bt, hb r hr, bt]⟩
  refine ⟨fun r hr e _ => by rw [wd, hb r (by simpa using hr), wd], ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> rfl

theorem Val.or_ok {w : Nat} {X : Nat → BitVec w} {a b : Bool} {x y : Val} (hx : x.Ok X a) (hy : y.Ok X b) : (x.or y).Ok X (a || b) := by
  cases x <;> cases y <;> simp_all [Val.or, Val.Ok]

theorem trace_ok {w : Nat} {X : Nat → BitVec w} {C : List (XReg × Nat)} : ∀ {ops os : List VOp} {ds : List XReg} {I : Bits} {s : State},
    ops.mapM dest = some ds → (∀ p ∈ C, p.1 ∉ ds) → Consts C s → Has X (trace C I os) s →
    WP isa (.block (ops.map .vop)) s fun s' => Same ds s s' ∧ Has X (trace C I (ops.reverse ++ os)) s'
  | [], os, ds, I, s, hd, _, _, h => WP.block_nil ⟨Same.refl _ _, h⟩
  | o :: ops, os, ds, I, s, hd, hn, hC, h => by
    rw [List.mapM_cons] at hd
    obtain ⟨d, h1, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨ds', h2, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain rfl := Option.some.inj hd
    obtain ⟨u, hb⟩ := step_same h1 s
    refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
    refine WP.mono (trace_ok (X := X) (os := o :: os) (I := I) h2 (fun p hp h => hn p hp (List.mem_cons_of_mem _ h))
      (hC.same u fun p hp h => hn p hp (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)) fun r l hl m hm => ?_) fun s' ⟨u', h'⟩ =>
        ⟨(u.trans u').mono (by simp), by rw [List.reverse_cons, List.append_assoc]; exact h'⟩
    rw [trace, cond_eq_ite]
    split
    · rename_i hr
      have hr : dest o = some r := by simpa using hr
      have k := src_ok hC o hr hl hm
      generalize src C l m o = x at k
      cases x with
      | zero => exact k
      | one a l' m' => rw [k.2.2]; exact h a l' k.1 m' k.2.1
      | or a b l' m' => rw [k.2.2]; exact Val.or_ok (h a l' k.1 m' k.2.1) (h b l' k.1 m' k.2.1)
      | bad => trivial
    · rename_i hr
      rw [hb r (fun e => hr (by rw [h1, e]; exact beq_self_eq_true _)) l hl]
      exact h r l hl m hm

/-- Bits from `lo` on are the `d` bits of value `k` from `o` on, and the others 0. -/
def fld (k o d lo b : Nat) : Val := bif Nat.ble lo b && Nat.blt b (lo + d) then .at k (o + (b - lo)) else .zero

/-- Every word `e` of `r` is `d` bits, from `lo`, of a value: those from `o e` on of value `k e`. -/
def words (B : Bits) (r : XReg) (k o : Nat → Nat) (d lo : Nat) : Bool :=
  (List.range 16).all fun e => (List.range 16).all fun b => B r (e / 8) (16 * (e % 8) + b) == fld (k e) (o e) d lo b

theorem fld_toNat {w : Nat} {X : Nat → BitVec w} {x : BitVec 16} {k o d lo : Nat} (hd : lo + d ≤ 16)
    (h : ∀ b < 16, (fld k o d lo b).Ok X (x.getLsbD b)) : x.toNat = 2 ^ lo * ((X k).toNat / 2 ^ o % 2 ^ d) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hb : b < 16
  · have h := h b hb
    rw [fld, cond_eq_ite] at h
    split at h
    · rename_i h'
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
      rw [show x.toNat.testBit b = x.getLsbD b from rfl, h, decide_eq_true h'.1, decide_eq_true (by omega_using [h']), Bool.true_and, Bool.true_and,
        Nat.add_comm]; rfl
    · rename_i h'
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, not_and, Nat.not_lt] at h'
      rw [show x.toNat.testBit b = x.getLsbD b from rfl, h]
      by_cases h1 : lo ≤ b
      · rw [decide_eq_false (show ¬ b - lo < d by have := h' h1; omega_using [this]), Bool.false_and, Bool.and_false]
      · rw [decide_eq_false h1, Bool.false_and]
  · rw [show x.toNat.testBit b = x.getLsbD b from rfl, BitVec.getLsbD_of_ge _ _ (by omega_using [hb]),
      decide_eq_false (show ¬ b - lo < d by omega_using [hb, hd]), Bool.false_and, Bool.and_false]

theorem words_ok {w : Nat} {X : Nat → BitVec w} {B : Bits} {s : State} {r : XReg} {k o : Nat → Nat} {d lo : Nat} (hB : Has X B s)
    (h : words B r k o d lo = true) (hd : lo + d ≤ 16) {e : Nat} (he : e < 16) :
    (wd s r e).toNat = 2 ^ lo * ((X (k e)).toNat / 2 ^ o e % 2 ^ d) :=
  fld_toNat hd fun b hb => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp h e (List.mem_range.mpr he)) b (List.mem_range.mpr hb)
    rw [wd_bt _ _ _ hb, ← eq_of_beq h]
    exact hB r _ (by omega_using [he]) _ (by omega_using [hb])

end VG.Proof.MlKem.X86_64.Y
