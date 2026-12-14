module

import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Ecdh.RISCV64.PublicKeyAll
public import VerifiedGarbage.Impl.EcKey.Compressed.RISCV64
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
import VerifiedGarbage.Proof.EcKey.Compressed.Encode
import VerifiedGarbage.Proof.EcKey.Compressed.Decode
import VerifiedGarbage.Impl.EcKey.Compressed.Root
import VerifiedGarbage.Proof.Weierstrass.Sqrt
import VerifiedGarbage.Proof.EcKey.Compressed.Parity
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
public import VerifiedGarbage.Proof.Weierstrass.Words

/-!
# SEC 1 point compression and decompression on RISC-V: correctness, for every curve

`vg_ec_<curve>_compress_public_key` meets its contract by register
(`Kit.compress_ok`), once for every curve, over the curve's `Kit` of ECDH
(`Proof/Ecdh/RISCV64/ExchangeAll.lean`): ECDH's saves and its reading of the
point, the flag and the constants (`Kit.peerLoad_ok`), the check of the point
(`Kit.check_ok`), and `02 + (y mod 2)` and `x` (or zeros) under the flag; the
specification's encoding is `compress_eq`'s
(`Proof/EcKey/Compressed/Encode.lean`).

`vg_ec_<curve>_decompress_public_key` meets its contract for a prime
`p ≡ 3 (mod 4)` (`Kit.decompress_ok`): the setup (`Kit.dsetup_ok`),
`rhs = x³ + a x + b` (`Kit.rhs_ok`), its root's candidate by the power,
`y² - rhs` and `y` or `p - y` (`Kit.root_ok`), and the checks into the flag,
the root's choice and the point (`Kit.dfin_ok`). Each `<Curve>/Main.lean` states
them of its curve; P-224, whose `p ≡ 1 (mod 4)`, has its own root and uses the
pieces.
-/

@[expose] public section

namespace VG.Proof.Ecdh.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Impl.Ecdsa.RISCV64 VG.Impl.Ecdh.RISCV64 VG.Impl.Ecdh.RISCV64.Cfg VG.Impl.EcKey.Compressed.RISCV64
open VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.X25519.RISCV64 (Rest wp_and)
open VG.Spec.Weierstrass (Curve Fe Point ofBytes toBytes)
open VG.Spec.Ecdsa (bytesAt)
open VG.WriteBytes (writeBytes writeBytes_snoc writeBytes_nil writeBytes_append)

/-- Slot arithmetic: the offsets of slots given by number, with the kit's bounds on the words. -/
local macro "kit_slots" E:term : tactic => `(tactic| plain_simp_names (
  simp only [Cfg.sl, slot, MP, MN, ZERO, ONE, ONEP, AP, B3P, GX, GY, EXPP, R2P, BP, K, FLAG, RX, RY, RZ, XO, YO, YM,
    CX, CY, CXM, ACC, PT, PAR, EXPS, RHS, TT, YSQ, DIF, Y1, Y2, YF, T0, T1, T2, T3]
  omega_using [TKit.n9 (Kit.toTKit $E), TKit.n4 (Kit.toTKit $E)]))

/-- `∀ w ∈ W, P w` for ranges `W` given as a list of lists: `t` proves it of each. -/
local macro "kit_ranges" t:tacticSeq : tactic =>
  `(tactic| ((repeat' first | with_reducible apply Kit.all_app | with_reducible apply Kit.all_one); all_goals ($t)))

/-- A slot apart from ranges that are other slots, the flag or the constants. -/
local macro "kit_apart" E:term : tactic =>
  `(tactic| kit_ranges (first
    | exact Kit.sl_sep _ (by decide)
    | exact Or.inl (Kit.sl_le _ (by decide))
    | exact Kit.apart_consts _ (by decide)
    | kit_slots $E))

/-! ## Numbers to and from bytes, by calls

The functions `loadCall` and `storeCall` call: `loadBody` and `storeBody`, on
the slot at `a3` and the bytes at `a4` (`loadBody_ok`, `storeBody_ok`), and
the calls (`loadCall_ok`, `storeCall_ok`), which change only `ldRegs`. -/

/-- What a call of `loadCall` or `storeCall` changes. -/
abbrev ldRegs : List Reg := .a3 :: .a4 :: linkRegs

open VG.RISCV64.ByteLoad (be64 beBytes)

theorem preserved_not_ld : ∀ r ∈ preserved, r ∉ ldRegs := by decide

section
variable {s : State} {base : Addr} {is : List Instr} {Q : State → Prop}

/-- `sd t, d(a3)`, `a3` at offset `a` of the working space. -/
theorem sd_a3 (hw : WsReg s base) {a : Nat} (h3 : s.gpr .a3 = base + BitVec.ofNat 64 a) {t : Reg} {d e : Nat}
    (hd : d < 2048) (he : a + d = e) (he' : e + 8 ≤ 8192) (h8 : e % 8 = 0)
    (k : ∀ s', Mupd s s' (s.mem.writeW (off base e) (s.gpr t)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store .d t .a3 d :: is)) s Q := by
  obtain hn := hw.nowrap
  obtain hal := hw.al
  refine wp_sd hd (by rw [h3, add_ofNat_add, he]) ?_
    ⟨_, hw.wr, Offset.contains_base base (by omega_using [he']) (by omega_using [he'])⟩ k
  show (base + BitVec.ofNat 64 e).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using [h8, hal, hn, he']

/-- `ld t, d(a3)`, `a3` at offset `a` of the working space. -/
theorem ld_a3 (hw : WsReg s base) {a : Nat} (h3 : s.gpr .a3 = base + BitVec.ofNat 64 a) {t : Reg} {d e : Nat}
    (hd : d < 2048) (he : a + d = e) (he' : e + 8 ≤ 8192) (h8 : e % 8 = 0)
    (k : ∀ s', Upd s s' t (word s.mem base e) → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t .a3 d :: is)) s Q := by
  obtain hn := hw.nowrap
  obtain hal := hw.al
  refine wp_ld hd (by rw [h3, add_ofNat_add, he]) ?_
    ⟨_, List.mem_append_right _ hw.wr, Offset.contains_base base (by omega_using [he']) (by omega_using [he'])⟩ k
  show (base + BitVec.ofNat 64 e).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using [h8, hal, hn, he']

end

/-- `loadNumR`: the `8 k` bytes at `a4 + off`, big-endian, to the slot at
`a3`, offset `a` of the working space. -/
theorem loadNumR_ok : ∀ (k : Nat) {s : State} {base : Addr} {a f : Nat},
    WsReg s base → s.gpr .a3 = base + BitVec.ofNat 64 a → a % 8 = 0 → a + 8 * k ≤ 4096 → f + 8 * k ≤ 2048 →
    (∀ j < k, InRegions (s.rd ++ s.wr) (s.gpr .a4 + BitVec.ofNat 64 (f + 8 * j)) 8) →
    (∀ i < 8 * k, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr .a4 + BitVec.ofNat 64 (f + i)) 1) →
    WP isa (.block (loadNumR k f)) s fun s' =>
      Rest [.t0, .t1] s s' ∧ Outside base a (8 * k) s.mem s'.mem ∧
      wordsVal s'.mem base a k = ofBytes (bytesAt s.mem (s.gpr .a4 + BitVec.ofNat 64 f) (8 * k))
  | 0, s, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨Rest.refl _ _, Outside.refl _ _ _ _, rfl⟩
  | k + 1, s, base, a, f, hw, h3, ha, ha', hf, hin, hsep => by
    rw [loadNumR, List.append_assoc]
    refine WP.block_append (WP.mono (VG.RISCV64.ByteLoad.loadBE64_ok (d := .t0) (tmp := .t1) (n := .a4) (off := f)
      (by decide) (by decide) (by decide) (by omega_using [hf]) (by simpa using hin 0 (by omega_using []))) fun s₁ e₁ => ?_)
    subst e₁
    obtain r₁ : Rest [.t0, .t1] s ((s.write .t1 ((s.mem (s.gpr .a4 + BitVec.ofNat 64 (f + 7))).setWidth 64)).write .t0
        (be64 s.mem (s.gpr .a4) f)) :=
      ((Upd.write _ _ _).rest (by decide)).trans ((Upd.write _ _ _).rest (by decide))
    obtain hw₁ := hw.of_rest r₁
    refine sd_a3 hw₁ (by rw [r₁.gpr _ (by decide), h3]) (d := 8 * k) (e := a + 8 * k) (by omega_using [hf]) rfl
      (by omega_using [ha']) (by omega_using [ha]) fun s₂ u₂ => ?_
    obtain r₂ : Rest [.t0, .t1] s s₂ := r₁.trans (u₂.rest _)
    obtain O₂ : Outside base (a + 8 * k) 8 s.mem s₂.mem := by
      rw [u₂.mem]; exact writeW_outside _ _ _ (by omega_using [ha'])
    obtain g₂ : s₂.gpr .a4 = s.gpr .a4 := r₂.gpr _ (by decide)
    refine WP.mono (loadNumR_ok k (hw.of_rest r₂) (a := a) (f := f + 8) (by rw [r₂.gpr _ (by decide), h3]) ha
      (by omega_using [ha']) (by omega_using [hf]) (fun j hj => by
        rw [r₂.rd, r₂.wr, g₂, show f + 8 + 8 * j = f + 8 * (j + 1) by omega_using []]
        exact hin (j + 1) (by omega_using [hj]))
      (fun i hi => by
        rw [g₂, show f + 8 + i = f + (8 + i) by omega_using []]
        exact hsep _ (by omega_using [hi])))
      fun s₃ ⟨r₃, O₃, e₃⟩ => ⟨r₂.trans r₃, (O₂.mono (by omega_using []) (by omega_using [])).trans
        (O₃.mono (by omega_using []) (by omega_using [])), ?_⟩
    obtain e₃' : wordsVal s₃.mem base a k = ofBytes (bytesAt s.mem (s.gpr .a4 + BitVec.ofNat 64 (f + 8)) (8 * k)) := by
      rw [e₃, g₂, bytesAt_out O₂ (by omega_using [ha']) (fun i hi => by
        rw [add_ofNat_add, show f + 8 + i = f + (8 + i) by omega_using []]; exact hsep (8 + i) (by omega_using [hi]))]
    rw [wordsVal_top, e₃', O₃.word (by omega_using []) (by omega_using [ha']), u₂.mem, word_writeW_self]
    simp only [State.write, ↓reduceIte]
    rw [be64_toNat, show 8 * (k + 1) = 8 + 8 * k by omega_using [], bytesAt_add, ofBytes_append, length_bytesAt,
      add_ofNat_add, show (256 : Nat) ^ (8 * k) = 2 ^ (64 * k) by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega_using []]
    rw [Nat.mul_comm (2 ^ (64 * k))]
    omega_using []

/-- `loadLenR`: the `len` bytes at `a4 + off`, big-endian, to the slot at
`a3`, offset `a` of the working space, in `⌈len / 8⌉` words. -/
theorem loadLenR_ok (len : Nat) {s : State} {base : Addr} {a f : Nat} (hw : WsReg s base)
    (h3 : s.gpr .a3 = base + BitVec.ofNat 64 a) (ha : a % 8 = 0) (ha' : a + 8 * ((len + 7) / 8) ≤ 4096)
    (hf : f + len ≤ 2048)
    (hin : ∀ i n, i + n ≤ len → InRegions (s.rd ++ s.wr) (s.gpr .a4 + BitVec.ofNat 64 (f + i)) n)
    (hsep : ∀ i < len, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr .a4 + BitVec.ofNat 64 (f + i)) 1) :
    WP isa (.block (loadLenR len f)) s fun s' =>
      Rest [.t0, .t1] s s' ∧ Outside base a (8 * ((len + 7) / 8)) s.mem s'.mem ∧
      wordsVal s'.mem base a ((len + 7) / 8) = ofBytes (bytesAt s.mem (s.gpr .a4 + BitVec.ofNat 64 f) len) := by
  obtain hin' : ∀ {s₀ : State}, s₀.rd ++ s₀.wr = s.rd ++ s.wr → s₀.gpr .a4 = s.gpr .a4 → ∀ i n, i + n ≤ len →
      InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .a4 + BitVec.ofNat 64 (f + i)) n := fun e g i n hi => by
    rw [e, g]; exact hin i n hi
  rw [loadLenR]
  split
  · rename_i h8
    rw [List.nil_append, h8, Nat.add_zero, show (len + 7) / 8 = len / 8 by omega_using [h8]]
    refine WP.mono (loadNumR_ok (len / 8) hw h3 ha (by omega_using [ha']) (by omega_using [hf])
      (fun j hj => hin _ _ (by omega_using [hj]))
      (fun i hi => hsep i (by omega_using [hi]))) fun s' ⟨r', O', e'⟩ => ⟨r', O', ?_⟩
    rw [e', show 8 * (len / 8) = len by omega_using [h8]]
  · rename_i h8
    obtain hq : (len + 7) / 8 = len / 8 + 1 := by omega_using [h8]
    rw [hq, List.append_assoc, List.append_assoc, List.singleton_append]
    refine wp_li (imm := 0) (by decide) fun s₁ u₁ => ?_
    obtain r₁ : Rest [.t0, .t1] s s₁ := u₁.rest (by decide)
    obtain g₁ : s₁.gpr .a4 = s.gpr .a4 := r₁.gpr _ (by decide)
    refine WP.block_append (WP.mono (loadBytesBE_ok (len % 8) (s := s₁) (p := .a4) (off := f)
      (by decide) (by omega_using [hf]) (by omega_using []) (by rw [u₁.gpr]; exact Nat.pow_pos (by decide))
      (fun i hi => hin' (by rw [r₁.rd, r₁.wr]) g₁ _ _ (by omega_using [hi]))) fun s₂ ⟨r₂, m₂, e₂⟩ => ?_)
    obtain r₁₂ := r₁.trans r₂
    refine sd_a3 (hw.of_rest r₁₂) (by rw [r₁₂.gpr _ (by decide), h3]) (d := 8 * (len / 8)) (e := a + 8 * (len / 8))
      (by omega_using [hf, h8]) rfl (by omega_using [ha', h8]) (by omega_using [ha]) fun s₃ u₃ => ?_
    obtain r₃ : Rest [.t0, .t1] s s₃ := r₁₂.trans (u₃.rest _)
    obtain O₃ : Outside base (a + 8 * (len / 8)) 8 s.mem s₃.mem := by
      rw [u₃.mem, m₂, u₁.mem]; exact writeW_outside _ _ _ (by omega_using [ha'])
    obtain g₃ : s₃.gpr .a4 = s.gpr .a4 := r₃.gpr _ (by decide)
    refine WP.mono (loadNumR_ok (len / 8) (hw.of_rest r₃) (a := a) (f := f + len % 8)
      (by rw [r₃.gpr _ (by decide), h3]) ha (by omega_using [ha']) (by omega_using [hf])
      (fun j hj => by
        rw [show f + len % 8 + 8 * j = f + (len % 8 + 8 * j) by omega_using []]
        exact hin' (by rw [r₃.rd, r₃.wr]) g₃ _ _ (by omega_using [hj]))
      (fun i hi => by
        rw [g₃, show f + len % 8 + i = f + (len % 8 + i) by omega_using []]
        exact hsep _ (by omega_using [hi])))
      fun s₄ ⟨r₄, O₄, e₄⟩ => ⟨r₃.trans r₄, (O₃.mono (by omega_using []) (by omega_using [])).trans
        (O₄.mono (by omega_using []) (by omega_using [])), ?_⟩
    obtain e₄' : wordsVal s₄.mem base a (len / 8) =
        ofBytes (bytesAt s.mem (s.gpr .a4 + BitVec.ofNat 64 (f + len % 8)) (8 * (len / 8))) := by
      rw [e₄, g₃, bytesAt_out O₃ (by omega_using [ha']) (fun i hi => by
        rw [add_ofNat_add, show f + len % 8 + i = f + (len % 8 + i) by omega_using []]; exact hsep _ (by omega_using [hi]))]
    rw [wordsVal_top, e₄', O₄.word (by omega_using []) (by omega_using [ha']), u₃.mem, word_writeW_self, e₂, u₁.gpr, g₁]
    rw [show len = len % 8 + 8 * (len / 8) by omega_using [], bytesAt_add, ofBytes_append, length_bytesAt,
      add_ofNat_add, show (256 : Nat) ^ (8 * (len / 8)) = 2 ^ (64 * (len / 8)) by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega_using []]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    rw [show (len % 8 + 8 * (len / 8)) % 8 = len % 8 by omega_using [],
      show (len % 8 + 8 * (len / 8)) / 8 = len / 8 by omega_using []]
    rw [Nat.mul_comm (2 ^ (64 * (len / 8))), u₁.mem]
    omega_using []

/-- `zeroWordsR`: the `j` words at `a3 + d`, offset `a + d` of the working
space, zero. -/
theorem zeroWordsR_ok : ∀ (j : Nat) {s : State} {base : Addr} {a d : Nat},
    WsReg s base → s.gpr .a3 = base + BitVec.ofNat 64 a → (a + d) % 8 = 0 → a + d + 8 * j ≤ 4096 →
    d + 8 * j ≤ 2048 →
    WP isa (.block (zeroWordsR j d)) s fun s' =>
      Rest [.t0, .t1] s s' ∧ Outside base (a + d) (8 * j) s.mem s'.mem ∧ wordsVal s'.mem base (a + d) j = 0
  | 0, s, _, _, _, _, _, _, _, _ => WP.block_nil ⟨Rest.refl _ _, Outside.refl _ _ _ _, rfl⟩
  | j + 1, s, base, a, d, hw, h3, ha, ha', hd => by
    rw [zeroWordsR, List.cons_append, List.cons_append, List.nil_append]
    refine wp_li (imm := 0) (by decide) fun s₁ u₁ => ?_
    obtain r₁ : Rest [.t0, .t1] s s₁ := u₁.rest (by decide)
    refine sd_a3 (hw.of_rest r₁) (by rw [r₁.gpr _ (by decide), h3]) (d := d) (e := a + d) (by omega_using [hd]) rfl
      (by omega_using [ha']) ha fun s₂ u₂ => ?_
    obtain r₂ : Rest [.t0, .t1] s s₂ := r₁.trans (u₂.rest _)
    obtain O₂ : Outside base (a + d) 8 s.mem s₂.mem := by
      rw [u₂.mem, u₁.mem]; exact writeW_outside _ _ _ (by omega_using [ha'])
    refine WP.mono (zeroWordsR_ok j (hw.of_rest r₂) (a := a) (d := d + 8) (by rw [r₂.gpr _ (by decide), h3])
      (by omega_using [ha]) (by omega_using [ha']) (by omega_using [hd]))
      fun s₃ ⟨r₃, O₃, e₃⟩ => ⟨r₂.trans r₃, (O₂.mono (by omega_using []) (by omega_using [])).trans
        (O₃.mono (by omega_using []) (by omega_using [])), ?_⟩
    rw [wordsVal, show a + d + 8 = a + (d + 8) by omega_using [], e₃,
      O₃.word (by omega_using []) (by omega_using [ha']), u₂.mem, word_writeW_self, u₁.gpr]
    rfl

/-- `j + k` words at `d`: the `j` low ones and the `k` above them. -/
theorem wordsVal_split (m : Mem) (base : Addr) (d j k : Nat) :
    wordsVal m base d (j + k) = wordsVal m base d j + 2 ^ (64 * j) * wordsVal m base (d + 8 * j) k := by
  induction j generalizing d with
  | zero => simp only [wordsVal, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  | succ j ih =>
    rw [Nat.add_right_comm, wordsVal, ih, wordsVal, pow64_succ, show d + 8 + 8 * j = d + 8 * (j + 1) by omega_arith,
      Nat.mul_add, Nat.mul_assoc]
    omega_arith

/-- `loadBody`: the `len` bytes at `a4`, big-endian, to the `n` words at
`a3`, offset `a` of the working space. -/
theorem loadBody_ok (len n : Nat) {s : State} {base : Addr} {a : Nat} (hw : WsReg s base)
    (h3 : s.gpr .a3 = base + BitVec.ofNat 64 a) (ha : a % 8 = 0) (hn : (len + 7) / 8 ≤ n) (ha' : a + 8 * n ≤ 4096)
    (hn' : 8 * n ≤ 2048) (hl : len ≤ 2048)
    (hin : ∀ i m, i + m ≤ len → InRegions (s.rd ++ s.wr) (s.gpr .a4 + BitVec.ofNat 64 i) m)
    (hsep : ∀ i < len, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr .a4 + BitVec.ofNat 64 i) 1) :
    WP isa (.block (loadBody len n)) s fun s' =>
      Rest [.t0, .t1] s s' ∧ Outside base a (8 * n) s.mem s'.mem ∧
      wordsVal s'.mem base a n = ofBytes (bytesAt s.mem (s.gpr .a4) len) := by
  rw [loadBody]
  refine WP.block_append (WP.mono (zeroWordsR_ok (n - (len + 7) / 8) hw h3 (a := a) (d := 8 * ((len + 7) / 8))
    (by omega_using [ha]) (by omega_using [ha', hn]) (by omega_using [hn', hn])) fun s₁ ⟨r₁, O₁, e₁⟩ => ?_)
  obtain g₁ : s₁.gpr .a4 = s.gpr .a4 := r₁.gpr _ (by decide)
  refine WP.mono (loadLenR_ok len (hw.of_rest r₁) (a := a) (f := 0) (by rw [r₁.gpr _ (by decide), h3]) ha
    (by omega_using [ha', hn]) (by omega_using [hl])
    (fun i m hi => by rw [r₁.rd, r₁.wr, g₁, Nat.zero_add]; exact hin i m hi)
    (fun i hi => by rw [g₁, Nat.zero_add]; exact hsep i hi)) fun s₂ ⟨r₂, O₂, e₂⟩ => ⟨r₁.trans r₂,
      (O₁.mono (by omega_using []) (by omega_using [hn])).trans (O₂.mono (by omega_using []) (by omega_using [hn])), ?_⟩
  rw [show n = (len + 7) / 8 + (n - (len + 7) / 8) by omega_using [hn], wordsVal_split,
    O₂.wordsVal (d := a + 8 * ((len + 7) / 8)) (k := n - (len + 7) / 8) (by omega_using []) (by omega_using [ha', hn]),
    e₁, Nat.mul_zero, Nat.add_zero, e₂, g₁, BitVec.add_zero,
    bytesAt_out O₁ (by omega_using [ha', hn]) (fun i hi => hsep i hi)]

open VG.WriteBytes in
/-- `storeNumR`: the `k`-word number at `a3`, offset `a` of the working
space, under the mask, or zeros, big-endian at `a4 + off`. -/
theorem storeNumR_ok (c : Bool) : ∀ (k : Nat) {s : State} {base : Addr} {a f : Nat},
    WsReg s base → s.gpr .a3 = base + BitVec.ofNat 64 a → s.gpr .a7 = maskOf c → a % 8 = 0 → a + 8 * k ≤ 4096 →
    f + 8 * k ≤ 2048 →
    (∀ i < 8 * k, InRegions s.wr (s.gpr .a4 + BitVec.ofNat 64 (f + i)) 1) →
    (∀ i < 8 * k, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr .a4 + BitVec.ofNat 64 (f + i)) 1) →
    WP isa (.block (storeNumR k f)) s fun s' =>
      Rest [.t0, .t1] s s' ∧ s'.mem = writeBytes s.mem (s.gpr .a4 + BitVec.ofNat 64 f)
        (toBytes (8 * k) (if c then wordsVal s.mem base a k else 0))
  | 0, s, _, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨Rest.refl _ _, by
      simp only [Nat.mul_zero]; rfl⟩
  | k + 1, s, base, a, f, hw, h3, hc, ha, ha', hf, hout, hsep => by
    simp only [storeNumR, List.cons_append, List.append_assoc]
    refine ld_a3 hw h3 (d := 8 * k) (e := a + 8 * k) (by omega_using [hf]) rfl (by omega_using [ha'])
      (by omega_using [ha]) fun s₁ u₁ => wp_and fun s₂ u₂ => ?_
    obtain r₂ : Rest [.t0, .t1] s s₂ := (u₁.rest (by decide)).trans (u₂.rest (by decide))
    obtain g₂ : s₂.gpr .a4 = s.gpr .a4 := r₂.gpr _ (by decide)
    obtain m₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
    obtain v₂ : s₂.gpr .t0 = word s.mem base (a + 8 * k) &&& maskOf c := by
      rw [u₂.gpr, u₁.gpr, u₁.other .a7 (by decide), hc]
    rw [List.nil_append]
    refine WP.block_append (WP.mono (VG.RISCV64.ByteLoad.storeBE_ok (s := s₂) (v := .t0) (tmp := .t1) (n := .a4)
      (off := f) (w := 8) (by decide) (by decide) (by decide) (by decide) (by omega_using [hf]) (fun j hj => by
        rw [r₂.wr, g₂]; exact hout j (by omega_using [hj]))) fun s₃ e₃ => ?_)
    obtain hB : (beBytes 8 (s₂.gpr .t0)).length = 8 := VG.RISCV64.ByteLoad.beBytes_length _ _
    obtain U₃ := writeBytes_unch (base := base) (Q := s.gpr .a4 + BitVec.ofNat 64 f) (xs := beBytes 8 (s₂.gpr .t0))
      s.mem (fun i hi => by rw [hB] at hi; rw [add_ofNat_add]; exact hsep i (by omega_using [hi]))
    obtain mem₃ : s₃.mem = writeBytes s₂.mem (s₂.gpr .a4 + BitVec.ofNat 64 f) (beBytes 8 (s₂.gpr .t0)) := by
      rw [e₃]; rfl
    obtain r₃ : Rest [.t0, .t1] s₂ s₃ := ⟨fun r hr => by
      have : r ≠ .t1 := fun h => hr (by simp [h])
      rw [e₃]; simp only [State.write, this, ↓reduceIte], by rw [e₃]; rfl, by rw [e₃]; rfl, by rw [e₃]; rfl⟩
    obtain r₂₃ := r₂.trans r₃
    obtain g₃ : s₃.gpr .a4 = s.gpr .a4 := r₂₃.gpr _ (by decide)
    refine WP.mono (storeNumR_ok c k ((hw.of_rest r₂).of_rest r₃) (a := a) (f := f + 8)
      (by rw [r₂₃.gpr _ (by decide), h3]) (by rw [r₂₃.gpr _ (by decide), hc]) ha
      (by omega_using [ha']) (by omega_using [hf])
      (fun i hi => by
        rw [r₂₃.wr, g₃, show f + 8 + i = f + (8 + i) by omega_using []]
        exact hout _ (by omega_using [hi]))
      (fun i hi => by
        rw [g₃, show f + 8 + i = f + (8 + i) by omega_using []]
        exact hsep _ (by omega_using [hi])))
      fun s₄ ⟨r₄, m₄⟩ => ⟨r₂₃.trans r₄, ?_⟩
    obtain hwa := writeBytes_append s.mem (s.gpr .a4 + BitVec.ofNat 64 f) (beBytes 8 (s₂.gpr .t0))
      (toBytes (8 * k) (if c then wordsVal s.mem base a k else 0)) (by
        rw [hB, VG.Proof.Weierstrass.length_toBytes]; omega_using [ha'])
    rw [hB, add_ofNat_add] at hwa
    rw [m₄, mem₃, g₃, g₂, m₂]
    rw [U₃.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega_using [ha'])
      (by omega_using [ha']), hwa]
    congr 1
    rw [v₂, beBytes_eq, wordsVal_top, show 8 * (k + 1) = 8 + 8 * k by omega_using [], toBytes_add]
    obtain hX := wordsVal_lt s.mem base a k
    cases c
    · simp [maskOf]
    · simp only [maskOf, ↓reduceIte, BitVec.and_allOnes]
      obtain e1 : (wordsVal s.mem base a k + 2 ^ (64 * k) * (word s.mem base (a + 8 * k)).toNat) >>> (8 * (8 * k)) =
          (word s.mem base (a + 8 * k)).toNat := by
        rw [Nat.shiftRight_eq_div_pow, show 8 * (8 * k) = 64 * k by omega_using [],
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hX, Nat.zero_add]
      rw [e1, show 2 ^ (64 * k) = 2 ^ (8 * (8 * k)) by congr 1; omega_using [], toBytes_mod]

open VG.WriteBytes in
/-- `storeLenR`: the `⌈len / 8⌉`-word number at `a3`, offset `a` of the
working space, under the mask, or zeros, in `len` bytes big-endian at
`a4 + off`. -/
theorem storeLenR_ok (c : Bool) (len : Nat) {s : State} {base : Addr} {a f : Nat} (hw : WsReg s base)
    (h3 : s.gpr .a3 = base + BitVec.ofNat 64 a) (hc : s.gpr .a7 = maskOf c) (ha : a % 8 = 0)
    (ha' : a + 8 * ((len + 7) / 8) ≤ 4096) (hf : f + len ≤ 2048)
    (hout : ∀ i < len, InRegions s.wr (s.gpr .a4 + BitVec.ofNat 64 (f + i)) 1)
    (hsep : ∀ i < len, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr .a4 + BitVec.ofNat 64 (f + i)) 1) :
    WP isa (.block (storeLenR len f)) s fun s' =>
      Rest [.t0, .t1] s s' ∧ s'.mem = writeBytes s.mem (s.gpr .a4 + BitVec.ofNat 64 f)
        (toBytes len (if c then wordsVal s.mem base a ((len + 7) / 8) else 0)) := by
  rw [storeLenR]
  split
  · rename_i h8
    rw [List.nil_append, h8, Nat.add_zero, show (len + 7) / 8 = len / 8 by omega_using [h8]]
    refine WP.mono (storeNumR_ok c (len / 8) hw h3 hc ha (by omega_using [ha']) (by omega_using [hf])
      (fun i hi => hout i (by omega_using [hi])) (fun i hi => hsep i (by omega_using [hi]))) fun s' ⟨r', m'⟩ => ⟨r', ?_⟩
    rw [m', show 8 * (len / 8) = len by omega_using [h8]]
  · rename_i h8
    rw [show (len + 7) / 8 = len / 8 + 1 by omega_using [h8]]
    simp only [List.cons_append]
    refine ld_a3 hw h3 (d := 8 * (len / 8)) (e := a + 8 * (len / 8)) (by omega_using [hf, h8]) rfl
      (by omega_using [ha', h8]) (by omega_using [ha]) fun s₁ u₁ => wp_and fun s₂ u₂ => ?_
    obtain r₂ : Rest [.t0, .t1] s s₂ := (u₁.rest (by decide)).trans (u₂.rest (by decide))
    obtain g₂ : s₂.gpr .a4 = s.gpr .a4 := r₂.gpr _ (by decide)
    obtain m₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
    obtain v₂ : s₂.gpr .t0 = word s.mem base (a + 8 * (len / 8)) &&& maskOf c := by
      rw [u₂.gpr, u₁.gpr, u₁.other .a7 (by decide), hc]
    refine WP.block_append (WP.mono (VG.RISCV64.ByteLoad.storeBE_ok (s := s₂) (v := .t0) (tmp := .t1) (n := .a4)
      (off := f) (w := len % 8) (by decide) (by decide) (by omega_using [h8]) (by omega_using []) (by omega_using [hf])
      (fun j hj => by rw [r₂.wr, g₂]; exact hout j (by omega_using [hj]))) fun s₃ e₃ => ?_)
    obtain hB : (beBytes (len % 8) (s₂.gpr .t0)).length = len % 8 := VG.RISCV64.ByteLoad.beBytes_length _ _
    obtain U₃ := writeBytes_unch (base := base) (Q := s.gpr .a4 + BitVec.ofNat 64 f)
      (xs := beBytes (len % 8) (s₂.gpr .t0)) s.mem (fun i hi => by
        rw [hB] at hi; rw [add_ofNat_add]; exact hsep i (by omega_using [hi]))
    obtain mem₃ : s₃.mem = writeBytes s₂.mem (s₂.gpr .a4 + BitVec.ofNat 64 f) (beBytes (len % 8) (s₂.gpr .t0)) := by
      rw [e₃]; rfl
    obtain r₃ : Rest [.t0, .t1] s₂ s₃ := ⟨fun r hr => by
      have : r ≠ .t1 := fun h => hr (by simp [h])
      rw [e₃]; simp only [State.write, this, ↓reduceIte], by rw [e₃]; rfl, by rw [e₃]; rfl, by rw [e₃]; rfl⟩
    obtain r₂₃ := r₂.trans r₃
    obtain g₃ : s₃.gpr .a4 = s.gpr .a4 := r₂₃.gpr _ (by decide)
    refine WP.mono (storeNumR_ok c (len / 8) ((hw.of_rest r₂).of_rest r₃) (a := a) (f := f + len % 8)
      (by rw [r₂₃.gpr _ (by decide), h3]) (by rw [r₂₃.gpr _ (by decide), hc]) ha (by omega_using [ha'])
      (by omega_using [hf])
      (fun i hi => by
        rw [r₂₃.wr, g₃, show f + len % 8 + i = f + (len % 8 + i) by omega_using []]
        exact hout _ (by omega_using [hi]))
      (fun i hi => by
        rw [g₃, show f + len % 8 + i = f + (len % 8 + i) by omega_using []]
        exact hsep _ (by omega_using [hi])))
      fun s₄ ⟨r₄, m₄⟩ => ⟨r₂₃.trans r₄, ?_⟩
    obtain hwa := writeBytes_append s.mem (s.gpr .a4 + BitVec.ofNat 64 f) (beBytes (len % 8) (s₂.gpr .t0))
      (toBytes (8 * (len / 8)) (if c then wordsVal s.mem base a (len / 8) else 0)) (by
        rw [hB, VG.Proof.Weierstrass.length_toBytes]; omega_using [ha'])
    rw [hB, add_ofNat_add] at hwa
    rw [m₄, mem₃, g₃, g₂, m₂]
    rw [U₃.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; omega_using [ha'])
      (by omega_using [ha']), hwa]
    congr 1
    obtain hl : toBytes len = toBytes (len % 8 + 8 * (len / 8)) := by congr 1; omega_using []
    rw [v₂, beBytes_toBytes, wordsVal_top, hl, toBytes_add]
    obtain hX := wordsVal_lt s.mem base a (len / 8)
    cases c
    · simp [maskOf]
    · simp only [maskOf, ↓reduceIte, BitVec.and_allOnes]
      obtain e1 : (wordsVal s.mem base a (len / 8) + 2 ^ (64 * (len / 8)) *
          (word s.mem base (a + 8 * (len / 8))).toNat) >>> (8 * (8 * (len / 8))) =
          (word s.mem base (a + 8 * (len / 8))).toNat := by
        rw [Nat.shiftRight_eq_div_pow, show 8 * (8 * (len / 8)) = 64 * (len / 8) by omega_using [],
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hX, Nat.zero_add]
      rw [e1, show 2 ^ (64 * (len / 8)) = 2 ^ (8 * (8 * (len / 8))) by congr 1; omega_using [], toBytes_mod]

/-- `toBytes len` of `n ≥ ⌈len / 8⌉` words is that of the low `⌈len / 8⌉`. -/
theorem toBytes_words (m : Mem) (base : Addr) (a len n : Nat) (hn : (len + 7) / 8 ≤ n) :
    toBytes len (wordsVal m base a n) = toBytes len (wordsVal m base a ((len + 7) / 8)) := by
  rw [show n = (len + 7) / 8 + (n - (len + 7) / 8) by omega_using [hn], wordsVal_split,
    show 2 ^ (64 * ((len + 7) / 8)) = 2 ^ (8 * len) * 2 ^ (64 * ((len + 7) / 8) - 8 * len) by
      rw [← Nat.pow_add]; congr 1; omega_using [],
    Nat.mul_assoc, toBytes_mod]

/-- A call of `body` that changes only the registers `ws`, not `ra`: it
changes those and `linkRegs`. -/
theorem wp_callR {f : String} {body : Prog isa} {s : State} {ws : List Reg} {P : State → Prop}
    (hra : Reg.ra ∉ ws) (h : WP isa body s.callEntry fun t => Rest ws s.callEntry t ∧ P t) :
    WP isa (.call f body) s fun t => Rest (ws ++ linkRegs) s t ∧ P t := by
  obtain ⟨tr, t, he, r, hP⟩ := h
  have hret : isa.ret s.callEntry t = some t := by
    simp only [isa, ret]
    exact ite_eq_left_of_eq_true _ _ (eq_true (r.gpr .ra hra))
  refine ⟨_, t, Exec.call (call_callEntry s) he hret, ⟨fun x hx => ?_, r.rd, r.wr, r.sp⟩, hP⟩
  rw [r.gpr x (fun h => hx (List.mem_append_left _ h)),
    State.callEntry_gpr s (fun h => hx (List.mem_append_right _ h))]

/-- `addAt d b v`: `d = b + v`, for `v < 4095`. -/
theorem wp_addAtR {s : State} {is : List Instr} {Q : State → Prop} {d b : Reg} {v : Nat} (hv : v < 4095)
    (k : ∀ s', Upd s s' d (s.gpr b + BitVec.ofNat 64 v) → WP isa (.block is) s' Q) :
    WP isa (.block (addAt d b v ++ is)) s Q := by
  unfold addAt
  by_cases h : v < 2048
  · simp only [h, ↓reduceIte]
    exact wp_addi h k
  · simp only [h, hv, ↓reduceIte]
    refine wp_addi (imm := 2047) (by decide) fun s₁ u₁ => wp_addi (by omega_using [hv]) fun s₂ u₂ => k s₂
      ⟨by rw [u₂.gpr, u₁.gpr, add_2047_add _ (by omega_using [h])], fun r hr => by rw [u₂.other r hr, u₁.other r hr],
        by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], by rw [u₂.sp, u₁.sp]⟩

/-- The setup of a call of `loadCall` or `storeCall`: `a4 = p + off` and
`a3 = s0 + o`. -/
theorem argsR_ok {s : State} {base : Addr} (hw : WsReg s base) {p : Reg} {f o : Nat} (hf : f < 2048) (ho : o < 4095)
    {P : Prog isa} {Q : State → Prop}
    (k : ∀ s', Rest [.a3, .a4] s s' → s'.mem = s.mem → s'.gpr .a4 = s.gpr p + BitVec.ofNat 64 f →
      s'.gpr .a3 = base + BitVec.ofNat 64 o → WP isa P s' Q) :
    WP isa (.seq (.block (.addi .a4 p f :: addAt .a3 wb o)) P) s Q := by
  rw [← List.append_nil (addAt .a3 wb o)]
  refine WP.seq (wp_addi hf fun s₁ u₁ => wp_addAtR ho fun s₂ u₂ => WP.block_nil ?_)
  exact k s₂ ((u₁.rest (by decide)).trans (u₂.rest (by decide))) (by rw [u₂.mem, u₁.mem])
    (by rw [u₂.other _ (by decide), u₁.gpr]) (by rw [u₂.gpr, u₁.other _ (by decide), hw.s0])

/-- `loadCall`: the `len` bytes at `p + off`, big-endian, to the `n` words
of the slot at `o`. -/
theorem loadCall_ok (len n : Nat) {s : State} {base : Addr} {o : Nat} {p : Reg} {f R : Nat} (hw : WsReg s base)
    (ho : o % 8 = 0) (ho' : o + 8 * n ≤ 4096) (hn : (len + 7) / 8 ≤ n) (hn1 : 0 < n) (hn' : 8 * n ≤ 2048)
    (hf2 : f < 2048) (hf : f + len ≤ R) (hR : R ≤ 2048) (hrd : (⟨s.gpr p, R⟩ : Region) ∈ s.rd ++ s.wr)
    (hsep : ∀ j < len, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr p + BitVec.ofNat 64 (f + j)) 1) :
    WP isa (loadCall len n o p f) s fun s' =>
      Rest ldRegs s s' ∧ Outside base o (8 * n) s.mem s'.mem ∧
      wordsVal s'.mem base o n = ofBytes (bytesAt s.mem (s.gpr p + BitVec.ofNat 64 f) len) := by
  rw [loadCall]
  refine argsR_ok hw hf2 (by omega_using [ho', hn1]) fun s₁ r₁ m₁ g4 g3 => ?_
  obtain kc : Rest linkRegs s₁ s₁.callEntry := ⟨fun r hr => State.callEntry_gpr s₁ hr, rfl, rfl, rfl⟩
  obtain hwc := (hw.of_rest r₁).of_rest kc
  obtain c4 : s₁.callEntry.gpr .a4 = s.gpr p + BitVec.ofNat 64 f := by rw [kc.gpr _ (by decide), g4]
  refine WP.mono (wp_callR (ws := [.t0, .t1]) (by decide) (loadBody_ok len n hwc (a := o)
    (by rw [kc.gpr _ (by decide), g3]) ho hn ho' hn' (by omega_using [hf, hR])
    (fun i m hi => by
      rw [kc.rd, kc.wr, r₁.rd, r₁.wr, c4, add_ofNat_add]
      exact ⟨_, hrd, Offset.contains_base _ (by omega_using [hf, hi]) (by omega_using [hf, hR, hi])⟩)
    (fun i hi => by rw [c4, add_ofNat_add]; exact hsep i hi)))
    fun t ⟨r, O, e⟩ => ⟨(r₁.mono (by decide)).trans (r.mono (by decide)), ?_, ?_⟩
  · rw [← m₁]; exact O
  · rw [e, c4]; show ofBytes (bytesAt s₁.mem _ len) = _; rw [m₁]

open VG.WriteBytes in
/-- `storeCall`: the `n`-word number at the slot at `a` under the mask, or
zeros, in `len` bytes big-endian at `q + off`. -/
theorem storeCall_ok (b : Bool) (len n : Nat) {s : State} {base : Addr} {a : Nat} {q : Reg} {f : Nat}
    (hw : WsReg s base) (hc : s.gpr .a7 = maskOf b) (ha : a % 8 = 0) (ha' : a + 8 * n ≤ 4096)
    (hn : (len + 7) / 8 ≤ n) (hn1 : 0 < n) (hf2 : f < 2048) (hf : f + len ≤ 2048)
    (hout : ∀ j < len, InRegions s.wr (s.gpr q + BitVec.ofNat 64 (f + j)) 1)
    (hsep : ∀ j < len, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr q + BitVec.ofNat 64 (f + j)) 1) :
    WP isa (storeCall len a q f) s fun s' =>
      Rest ldRegs s s' ∧ s'.mem = writeBytes s.mem (s.gpr q + BitVec.ofNat 64 f)
        (toBytes len (if b then wordsVal s.mem base a n else 0)) := by
  rw [storeCall]
  refine argsR_ok hw hf2 (by omega_using [ha', hn1]) fun s₁ r₁ m₁ g4 g3 => ?_
  obtain kc : Rest linkRegs s₁ s₁.callEntry := ⟨fun r hr => State.callEntry_gpr s₁ hr, rfl, rfl, rfl⟩
  obtain hwc := (hw.of_rest r₁).of_rest kc
  obtain c4 : s₁.callEntry.gpr .a4 = s.gpr q + BitVec.ofNat 64 f := by rw [kc.gpr _ (by decide), g4]
  refine WP.mono (wp_callR (ws := [.t0, .t1]) (by decide) (storeLenR_ok b len hwc (a := a) (f := 0)
    (by rw [kc.gpr _ (by decide), g3]) (by rw [kc.gpr _ (by decide), r₁.gpr _ (by decide), hc]) ha
    (by omega_using [ha', hn]) (by omega_using [hf])
    (fun i hi => by rw [kc.wr, r₁.wr, c4, add_ofNat_add, Nat.zero_add]; exact hout i hi)
    (fun i hi => by rw [c4, add_ofNat_add, Nat.zero_add]; exact hsep i hi)))
    fun t ⟨r, m⟩ => ⟨(r₁.mono (by decide)).trans (r.mono (by decide)), ?_⟩
  rw [m, c4, BitVec.add_zero, State.callEntry_mem, m₁]
  cases b
  · rfl
  · simp only [↓reduceIte]; rw [toBytes_words s.mem base a len n hn]

namespace Kit

variable (E : Kit)

/-! ## The curve's numbers, by calls or in place -/

/-- `Cfg.ldP`, as the kit reads its numbers. -/
def ldP (i : Nat) (p : Reg) (f : Nat) : Prog isa :=
  bif E.call then loadCall E.L E.c.n (E.c.sl i) p f else .block (E.load (E.c.sl i) p f)

/-- `Cfg.stP`, as the kit writes its numbers. -/
def stP (i : Nat) (q : Reg) (f : Nat) : Prog isa :=
  bif E.call then storeCall E.L (E.c.sl i) q f else .block (E.store (E.c.sl i) q f)

/-- `ldP`: the `L` bytes at `p + off`, big-endian, to the slot `i`. -/
theorem ldP_ok {s : State} {base : Addr} {i : Nat} {p : Reg} {f R : Nat} (hw : WsReg s base) (hi : i < 45)
    (hp : p ∉ [Reg.t0, .t1]) (hf2 : f < 2048) (hf : f + E.L ≤ R) (hR : R ≤ 2048) (hrd : (⟨s.gpr p, R⟩ : Region) ∈ s.rd ++ s.wr)
    (hsep : ∀ j < E.L, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr p + BitVec.ofNat 64 (f + j)) 1) :
    WP isa (E.ldP i p f) s fun s' =>
      Rest ldRegs s s' ∧ Outside base (E.c.sl i) (8 * E.c.n) s.mem s'.mem ∧
      wordsVal s'.mem base (E.c.sl i) E.c.n = ofBytes (bytesAt s.mem (s.gpr p + BitVec.ofNat 64 f) E.L) := by
  obtain hL := E.Ln
  obtain h9 := E.n9
  unfold ldP
  cases E.call
  · exact WP.mono (E.load_ok hw hi hp hf hR hrd hsep) fun s' ⟨r, O, e⟩ => ⟨r.mono (by decide), O, e⟩
  · exact loadCall_ok E.L E.c.n hw (sl8 _ _) (sl_top h9 (by omega_using [hi])) (by omega_using [hL]) (Nat.lt_of_lt_of_le (by decide) E.n4)
      (by omega_using [h9]) hf2 hf hR hrd hsep

open VG.WriteBytes in
/-- `stP`: the slot `i`'s number under the mask, or zeros, in `L` bytes
big-endian at `q + off`. -/
theorem stP_ok (b : Bool) {s : State} {base : Addr} {i : Nat} {q : Reg} {f : Nat} (hw : WsReg s base)
    (hc : s.gpr .a7 = maskOf b) (hi : i < 45) (hq : q ∉ [Reg.t0, .t1]) (hf2 : f < 2048) (hf : f + E.L ≤ 2048)
    (hout : ∀ j < E.L, InRegions s.wr (s.gpr q + BitVec.ofNat 64 (f + j)) 1)
    (hsep : ∀ j < E.L, ¬ (⟨base, 8192⟩ : Region).Contains (s.gpr q + BitVec.ofNat 64 (f + j)) 1) :
    WP isa (E.stP i q f) s fun s' =>
      Rest ldRegs s s' ∧ s'.mem = writeBytes s.mem (s.gpr q + BitVec.ofNat 64 f)
        (toBytes E.L (if b then wordsVal s.mem base (E.c.sl i) E.c.n else 0)) := by
  obtain hL := E.Ln
  obtain h9 := E.n9
  unfold stP
  cases E.call
  · exact WP.mono (E.store_ok b hw hc hi hq hf hout hsep) fun s' ⟨r, m⟩ => ⟨r.mono (by decide), m⟩
  · exact storeCall_ok b E.L E.c.n hw hc (sl8 _ _) (sl_top h9 (by omega_using [hi])) (by omega_using [hL]) (Nat.lt_of_lt_of_le (by decide) E.n4)
      hf2 hf hout hsep

/-! ## Compression -/

/-- `vg_ec_<curve>_compress_public_key`, as the kit reads and writes its numbers. -/
def compProg : Prog isa :=
  .seq (.block (saveCode .a2)) <|
  .seq (.seq (E.ldP CX .a1 1) (.seq (E.ldP CY .a1 (1 + E.L))
    (.seq (.block (leadMask .a1 ++ sdAt .a7 wb (E.c.sl FLAG))) (constsP E.c E.call)))) <|
  .seq (wsCall E.checkN E.checkC) <|
  .seq (.block (ldAt .a7 wb (E.c.sl FLAG) ++ ldAt .t0 wb (E.c.sl CY) ++ [.logicImm .and .t0 .t0 1, .addi .t0 .t0 2,
      .logic .and .t0 .t0 .a7, .store .b .t0 .s2 0])) <|
  .seq (E.stP CX .s2 1) <|
  .block (retCode E.c)

/-- `vg_ec_<curve>_compress_public_key(out = a0, public = a1, scratch = a2)`'s
precondition, by register. -/
def CompPre (s : State) : Prop :=
  let out : Region := ⟨s.gpr .a0, 1 + E.L⟩
  let pk : Region := ⟨s.gpr .a1, 1 + 2 * E.L⟩
  let ws : Region := ⟨s.gpr .a2, 8192⟩
  s.rd = [pk] ∧ s.wr = [out, ws] ∧ pk.Disjoint out ∧ pk.Disjoint ws ∧ out.Disjoint ws ∧
    (s.gpr .a0).toNat + (1 + E.L) ≤ 2 ^ 64 ∧ (s.gpr .a1).toNat + (1 + 2 * E.L) ≤ 2 ^ 64 ∧
    (s.gpr .a2).toNat + 8192 ≤ 2 ^ 64 ∧ (s.gpr .a2).toNat % 8 = 0

/-- What it returns. -/
def compPost (s s' : State) : Prop :=
  match Spec.EcKey.compressPublicKey E.c.C (bytesAt s.mem (s.gpr .a1) (1 + 2 * E.L)) with
  | some bs => s'.gpr .a0 = 1 ∧ bytesAt s'.mem (s.gpr .a0) (1 + E.L) = bs
  | none => s'.gpr .a0 = 0 ∧ bytesAt s'.mem (s.gpr .a0) (1 + E.L) = List.replicate (1 + E.L) 0

theorem n1 : 0 < E.c.n := Nat.lt_of_lt_of_le (by decide) E.n4

theorem tag_eq (m : Mem) (base : Addr) (B : Bool) :
    ((((word m base (E.c.sl CY) &&& BitVec.ofInt 64 1) + BitVec.ofInt 64 2) &&& maskOf B).setWidth 8) =
      if B then BitVec.ofNat 8 (2 + wordsVal m base (E.c.sl CY) E.c.n % 2) else 0 :=
  VG.Proof.EcKey.Compressed.tag_byte m base (E.c.sl CY) E.c.n E.n1 B

/-- The check keeps the point it reads. -/
theorem check_xy : ∀ i ∈ [CX, CY], ∀ w ∈ E.checkKW, E.c.sl i + 8 * E.c.n ≤ w.1 ∨ w.1 + w.2 ≤ E.c.sl i := by
  obtain h9 := E.n9
  obtain hown : 64 + 8 * E.c.n * 45 + 8 ≤ own E.c.n := own_ge h9
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;>
    (simp only [checkKW, TKit.checkKW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Cfg.sl, slot, CX, CY, FLAG]; omega_using [h9, hown])

/-- The peer's point's setup writes above the saves. -/
theorem peer_lo : ∀ w ∈ E.peerW, 40 ≤ w.1 := by
  kit_ranges (first | exact lo_consts _ | exact Nat.le_trans (by decide) (sl_lo _ _))

/-- The point read from `[q]` (`x` and `y` to the check's slots, by `ldP`),
the flag set to the mask of its first byte being `04`, and the constants:
`peerLoadC_ok`, the numbers by `ldP`. -/
theorem compLoad_ok {s : State} {base : Addr} {q : Reg} (hw : WsReg s base) (hq : q ∉ Reg.a7 :: ldRegs)
    (hrd : (⟨s.gpr q, 1 + 2 * E.L⟩ : Region) ∈ s.rd ++ s.wr)
    (hdis : (⟨s.gpr q, 1 + 2 * E.L⟩ : Region).Disjoint ⟨base, 8192⟩)
    (hfit : (s.gpr q).toNat + (1 + 2 * E.L) ≤ 2 ^ 64) :
    WP isa (.seq (E.ldP CX q 1) (.seq (E.ldP CY q (1 + E.L))
      (.seq (.block (leadMask q ++ sdAt .a7 wb (E.c.sl FLAG))) (constsP E.c E.call)))) s fun s' =>
      WsReg s' base ∧ Rest (.a7 :: ldRegs) s s' ∧ Unch base E.peerW s.mem s'.mem ∧
      sv E.c base s' CX = ofBytes (bytesAt s.mem (s.gpr q + BitVec.ofNat 64 1) E.L) ∧
      sv E.c base s' CY = ofBytes (bytesAt s.mem (s.gpr q + BitVec.ofNat 64 (1 + E.L)) E.L) ∧
      word s'.mem base (E.c.sl FLAG) = maskOf (decide (s.mem (s.gpr q) = 4)) ∧
      ∀ e ∈ consts E.c, sv E.c base s' e.1 = e.2 := by
  obtain hq2 : q ∉ [Reg.t0, .t1] := fun h => hq (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
  obtain hql : q ∉ ldRegs := fun h => hq (List.mem_cons_of_mem _ h)
  obtain hL := E.Ln
  obtain h9 := E.n9
  refine WP.seq (WP.mono (E.ldP_ok (i := CX) (p := q) (f := 1) (R := 1 + 2 * E.L) hw (by decide) hq2
    (by decide) (by omega_using []) (by omega_using [hL, h9]) hrd
    (fun j hj => out_of_disj hdis hfit (by omega_using [hj])))
    fun s₃ ⟨r₃, O₃, e₃⟩ => ?_)
  obtain hw₃ := hw.of_rest r₃
  obtain q₃ : s₃.gpr q = s.gpr q := r₃.gpr _ hql
  refine WP.seq (WP.mono (E.ldP_ok (i := CY) (p := q) (f := 1 + E.L) (R := 1 + 2 * E.L) hw₃ (by decide)
    hq2 (by omega_using [hL, h9]) (by omega_using []) (by omega_using [hL, h9]) (by rw [q₃, r₃.rd, r₃.wr]; exact hrd)
    (fun j hj => by rw [q₃]; exact out_of_disj hdis hfit (by omega_using [hj])))
    fun s₄ ⟨r₄, O₄, e₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  obtain r₃₄ := r₃.trans r₄
  obtain q₄ : s₄.gpr q = s.gpr q := r₃₄.gpr _ hql
  refine WP.seq ?_
  -- The first byte, and the flag.
  refine WP.block_append (WP.mono (leadMask_ok (s := s₄) (q := q) (by
      rw [r₃₄.rd, r₃₄.wr, q₄]
      have := Offset.contains_base (s.gpr q) (d := 0) (n := 1) (k := 1 + 2 * E.L) (by omega_using []) (by decide)
      exact ⟨_, hrd, by simpa using this⟩))
    fun s₅ ⟨r₅, m₅, g₅⟩ => ?_)
  obtain hw₅ := hw₄.of_rest r₅
  rw [← List.append_nil (sdAt _ _ _)]
  refine sdAt_ws hw₅ (by decide) (d := E.c.sl FLAG) (by kit_slots E) (sl8 _ _) fun s₆ u₆ => WP.block_nil ?_
  obtain hw₆ := hw₅.of_kp (Kp.of_mupd u₆)
  -- The constants, by `constsP`.
  refine WP.mono (TKit.constsP_ok E.c E.n9 E.call hw₆) fun s₇ ⟨_, r₇, U₇, e₇⟩ => ?_
  obtain O₆ : Outside base (E.c.sl FLAG) 8 s₅.mem s₆.mem := by
    rw [u₆.mem]; exact writeW_outside _ _ _ (by kit_slots E)
  obtain m₄₆ : Unch base [(E.c.sl FLAG, 8)] s₄.mem s₆.mem := by rw [← m₅]; exact O₆.unch
  obtain U₄₇ := m₄₆.trans U₇
  obtain U₃₇ := O₄.unch.trans U₄₇
  obtain r₇' : Rest (.a7 :: ldRegs) s s₇ :=
    ((r₃₄.mono (by decide)).trans (r₅.mono (by decide))).trans ((u₆.rest _).trans (r₇.mono (by decide)))
  refine ⟨hw₆.of_rest r₇, r₇', ((O₃.unch.trans O₄.unch).trans m₄₆).trans U₇, ?_, ?_, ?_, ?_⟩
  · show wordsVal _ _ _ _ = _
    rw [U₃₇.wordsVal (by kit_apart E) (by kit_slots E), e₃]
  · show wordsVal _ _ _ _ = _
    rw [U₄₇.wordsVal (by kit_apart E) (by kit_slots E), e₄, q₃,
      bytesAt_unch O₃.unch (all_one (by kit_slots E)) (sep_at' hdis hfit (off := 1 + E.L) (k := E.L) (by omega_using []))]
  · rw [U₇.word (flag_consts _) (by kit_slots E), u₆.mem, word_writeW_self, g₅, q₄]
    obtain h1 := bytesAt_unch (O₃.unch.trans O₄.unch) (q := s.gpr q) (n := 1) (by kit_ranges kit_slots E)
      (by simpa using sep_at' hdis hfit (off := 0) (k := 1) (by omega_using []))
    simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    simp only [BitVec.add_zero] at h1
    rw [h1]
  · intro e he
    rw [e₇ e he, Nat.mod_eq_of_lt (E.consts_lt e he)]

/-- `vg_ec_<curve>_compress_public_key` by register. -/
theorem compress_ok {s : State} (hs : E.CompPre s) :
    WP isa E.compProg s fun s' => abiPreserved s s' ∧ E.compPost s s' := by
  obtain ⟨hrd, hwr, hpo, hpw, how, hfo, hfp, hfs, hal⟩ := hs
  obtain hL := E.Ln
  obtain h9 := E.n9
  obtain fit : ∀ {i}, i < 45 → E.c.sl i + 8 * E.c.n ≤ 4096 := fun hi => sl_top h9 (by omega_using [hi])
  rw [compProg]
  generalize hb : s.gpr .a2 = base at hwr hpw how hfs hal
  obtain hwr' : (⟨base, 8192⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  refine WP.seq (WP.mono (TKit.save_ok hb hwr' hfs hal)
    fun s₁ ⟨hw₁, h3₁, o₁, g₁, rd₁, wr₁, sp₁, U₁, w0, w1, w2, w3, w4⟩ => ?_)
  obtain a1 : s₁.gpr .a1 = s.gpr .a1 := g₁ _ (by decide) (by decide) (by decide)
  refine WP.seq (WP.mono (E.compLoad_ok hw₁ (q := .a1) (by decide) (by rw [rd₁, wr₁, a1, hrd]; simp)
    (by rw [a1]; exact hpw) (by rw [a1]; exact hfp)) fun s₂ ⟨hw₂, r₂, U₂, x₂, y₂, f₂, c₂⟩ => ?_)
  obtain h3₂ : s₂.gpr .s3 = base := by rw [r₂.gpr _ (by decide), h3₁]
  obtain hf₂ : word s₂.mem base (E.c.sl FLAG) = 0 ∨ word s₂.mem base (E.c.sl FLAG) = BitVec.allOnes 64 := by
    rw [f₂]; unfold maskOf; split <;> simp
  -- The check.
  refine WP.seq (WP.mono (E.check_ok hw₂ h3₂ c₂ hf₂) fun s₃ ⟨K₃, U₃, f₃, _, _⟩ => ?_)
  obtain hw₃ := hw₂.of_kp K₃
  obtain q₃ : s₃.gpr .s2 = s.gpr .a0 := by rw [K₃.gpr _ (by decide), r₂.gpr _ (by decide), o₁]
  obtain wr₃ : s₃.wr = s.wr := by rw [K₃.wr, r₂.wr, wr₁]
  generalize hout : s.gpr .a0 = out at q₃ hwr hpo how hfo
  have hdis : (⟨out, 1 + E.L⟩ : Region).Disjoint ⟨base, 8192⟩ := how
  -- The values.
  obtain x₁ : sv E.c base s₂ CX = ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) := by
    rw [x₂, a1, bytesAt_unch U₁ (by decide) (sep_at' hpw hfp (off := 1) (k := E.L) (by omega_using []))]
  obtain y₁ : sv E.c base s₂ CY = ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 (1 + E.L)) E.L) := by
    rw [y₂, a1, bytesAt_unch U₁ (by decide) (sep_at' hpw hfp (off := 1 + E.L) (k := E.L) (by omega_using []))]
  obtain b₁ : s₁.mem (s₁.gpr .a1) = s.mem (s.gpr .a1) := by
    obtain h1 := bytesAt_unch U₁ (q := s.gpr .a1) (n := 1) (by decide)
      (by simpa using sep_at' hpw hfp (off := 0) (k := 1) (by omega_using []))
    simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    simp only [BitVec.add_zero] at h1
    rw [a1, h1]
  generalize hx : sv E.c base s₂ CX = x at x₁ f₃
  generalize hy : sv E.c base s₂ CY = y at y₁ f₃
  generalize hB : (decide (s.mem (s.gpr .a1) = 4) && decide (E.CC.Valid x y)) = B
  obtain fl₃ : word s₃.mem base (E.c.sl FLAG) = maskOf B := by
    rw [f₃, f₂, b₁, mask_eq, maskOf_and, hB]
  obtain cy₃ : wordsVal s₃.mem base (E.c.sl CY) E.c.n = y := by
    rw [U₃.wordsVal (E.check_xy CY (by decide)) (Nat.le_trans (fit (by decide)) (by decide))]; exact hy
  obtain cx₃ : wordsVal s₃.mem base (E.c.sl CX) E.c.n = x := by
    rw [U₃.wordsVal (E.check_xy CX (by decide)) (Nat.le_trans (fit (by decide)) (by decide))]; exact hx
  -- The first byte.
  refine WP.seq ?_
  simp only [List.append_assoc]
  refine ldAt_ws hw₃ (d := E.c.sl FLAG) (by kit_slots E) (sl8 _ _) fun s₄ u₄ => ?_
  obtain hw₄ := hw₃.of_kp (Kp.of_upd u₄)
  refine ldAt_ws hw₄ (d := E.c.sl CY) (by kit_slots E) (sl8 _ _) fun s₅ u₅ => ?_
  refine WP.cons (exec_logicImm (by decide)) ?_
  obtain u₅a := Upd.write s₅ .t0 (s₅.gpr .t0 &&& BitVec.ofInt 64 1)
  refine WP.cons (exec_addi (by decide)) ?_
  obtain u₅b := Upd.write (s₅.write .t0 (s₅.gpr .t0 &&& BitVec.ofInt 64 1)) .t0
    ((s₅.write .t0 (s₅.gpr .t0 &&& BitVec.ofInt 64 1)).gpr .t0 + BitVec.ofInt 64 2)
  refine wp_and fun s₆ u₆ => ?_
  obtain hw₆ := ((((hw₄.of_kp (Kp.of_upd u₅)).of_kp (Kp.of_upd u₅a)).of_kp (Kp.of_upd u₅b))).of_kp (Kp.of_upd u₆)
  obtain q₆ : s₆.gpr .s2 = out := by
    rw [u₆.other _ (by decide), u₅b.other _ (by decide), u₅a.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), q₃]
  obtain wr₆ : s₆.wr = s.wr := by rw [u₆.wr, u₅b.wr, u₅a.wr, u₅.wr, u₄.wr, wr₃]
  obtain a₆ : s₆.gpr .a7 = maskOf B := by
    rw [u₆.other _ (by decide), u₅b.other _ (by decide), u₅a.other _ (by decide), u₅.other _ (by decide), u₄.gpr,
      fl₃]
  obtain v₆ : (s₆.gpr .t0).setWidth 8 = if B then BitVec.ofNat 8 (2 + y % 2) else 0 := by
    rw [u₆.gpr, u₅b.gpr, u₅b.other _ (by decide), u₅a.gpr, u₅a.other _ (by decide), u₅.gpr, u₄.mem,
      u₅.other _ (by decide), u₄.gpr, fl₃, E.tag_eq, cy₃]
  obtain hout' : ∀ i < 1 + E.L, InRegions s.wr (out + BitVec.ofNat 64 i) 1 := fun i hi => by
    rw [hwr]
    exact ⟨_, List.mem_cons_self .., Offset.contains_base out (d := i) (n := 1) (k := 1 + E.L) (by omega_using [hi])
      (by omega_using [hi, hL, h9])⟩
  refine wp_sb (off := 0) (a := out) (by decide) (by rw [q₆, BitVec.add_zero])
    (by rw [wr₆]; simpa using hout' 0 (by omega_using [])) fun s₇ u₇ => WP.block_nil ?_
  obtain hw₇ := hw₆.of_kp (Kp.of_mupd u₇)
  obtain m₇ : s₇.mem = writeBytes s₃.mem out [if B then BitVec.ofNat 8 (2 + y % 2) else 0] := by
    rw [u₇.mem, v₆, u₆.mem, u₅b.mem, u₅a.mem, u₅.mem, u₄.mem]
    have := writeBytes_snoc s₃.mem out [] (if B then BitVec.ofNat 8 (2 + y % 2) else 0) (by decide)
    rw [List.nil_append, writeBytes_nil] at this
    rw [this]; simp
  obtain sp' : ∀ {off k : Nat}, off + k ≤ 1 + E.L → ∀ i < k,
      ¬ (⟨base, 8192⟩ : Region).Contains (out + BitVec.ofNat 64 off + BitVec.ofNat 64 i) 1 :=
    fun hk => sep_at' hdis hfo hk
  obtain U₇ : Unch base [(8192, 2 ^ 64)] s₃.mem s₇.mem := by
    rw [m₇]; exact writeBytes_unch _ fun i hi => by
      have := sp' (off := 0) (k := 1) (by omega_using []) i (by simpa using hi); simpa using this
  obtain q₇ : s₇.gpr .s2 = out := by rw [u₇.gpr, q₆]
  obtain a₇ : s₇.gpr .a7 = maskOf B := by rw [u₇.gpr, a₆]
  obtain ap : ∀ {i}, i < 45 → ∀ w ∈ [((8192 : Nat), (2 ^ 64 : Nat))],
      E.c.sl i + 8 * E.c.n ≤ w.1 ∨ w.1 + w.2 ≤ E.c.sl i :=
    fun hi => all_one (.inl (Nat.le_trans (fit hi) (by decide)))
  -- `x`.
  refine WP.seq (WP.mono (E.stP_ok _ (i := CX) (q := .s2) (f := 1) hw₇ a₇ (by decide) (by decide) (by decide)
    (by omega_using [hL, h9])
    (fun i hi => by rw [q₇, u₇.wr, wr₆]; exact hout' (1 + i) (by omega_using [hi]))
    (fun i hi => by rw [q₇]; exact out_of_disj hdis hfo (by omega_using [hi]))) fun s₈ ⟨r₈, m₈⟩ => ?_)
  obtain hw₈ := hw₇.of_rest r₈
  obtain xo₇ : wordsVal s₇.mem base (E.c.sl CX) E.c.n = x := by
    rw [U₇.wordsVal (ap (by decide)) (Nat.le_trans (fit (by decide)) (by decide)), cx₃]
  rw [q₇, xo₇] at m₈
  obtain U₈ : Unch base [(8192, 2 ^ 64)] s₇.mem s₈.mem := by
    rw [m₈]; exact writeBytes_unch _ fun i hi => sp' (off := 1) (k := E.L) (by omega_using []) i
      (by simpa [VG.Proof.Weierstrass.length_toBytes] using hi)
  obtain U₃₈ := U₇.trans U₈
  obtain hX := VG.Proof.Weierstrass.length_toBytes E.L (if B = true then x else 0)
  obtain bytes₈ : bytesAt s₈.mem out (1 + E.L) = (if B then BitVec.ofNat 8 (2 + y % 2) else 0) ::
      toBytes E.L (if B then x else 0) := by
    obtain e1 := writeBytes_append s₃.mem out [if B then BitVec.ofNat 8 (2 + y % 2) else 0]
      (toBytes E.L (if B then x else 0)) (by rw [hX, List.length_singleton]; omega_using [hL, h9])
    simp only [List.length_singleton] at e1
    rw [m₈, m₇, e1]
    have := bytesAt_writeBytes s₃.mem out
      ([if B then BitVec.ofNat 8 (2 + y % 2) else 0] ++ toBytes E.L (if B then x else 0))
      (by simp only [List.length_append, List.length_singleton, hX]; omega_using [hL, h9])
    simp only [List.length_append, List.length_singleton, hX] at this
    rw [this]; rfl
  -- The return value and the restores.
  obtain wd : ∀ d, d + 8 ≤ 40 → word s₈.mem base d = word s₁.mem base d := fun d hd => by
    rw [U₃₈.word (by simp; omega_using [hd]) (by omega_using [hd]), lo_word U₃ E.check_lo hd, lo_word U₂ E.peer_lo hd]
  obtain fl₈ : word s₈.mem base (E.c.sl FLAG) = maskOf B := by
    rw [U₃₈.word (by simp; kit_slots E) (by kit_slots E), fl₃]
  rw [retCode, restoreCode]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ldAt_ws hw₈ (d := E.c.sl FLAG) (by kit_slots E) (sl8 _ _) fun s₉ u₉ => ?_
  refine WP.cons (exec_logicImm (by decide)) ?_
  obtain u₉' := Upd.write s₉ .a0 (s₉.gpr .a0 &&& BitVec.ofInt 64 1)
  obtain hw₉ := (hw₈.of_kp (Kp.of_upd u₉)).of_kp (Kp.of_upd u₉')
  refine ld_ws hw₉ (d := 24) (by decide) (by decide) fun t₁ v₁ => ?_
  obtain hv₁ := hw₉.of_kp (Kp.of_upd v₁)
  refine ld_ws hv₁ (d := 16) (by decide) (by decide) fun t₂ v₂ => ?_
  obtain hv₂ : WsReg t₂ base := ⟨by rw [v₂.other _ (by decide)]; exact hv₁.s0, by rw [v₂.wr]; exact hv₁.wr,
    hv₁.nowrap, hv₁.al⟩
  refine ld_ws hv₂ (d := 8) (by decide) (by decide) fun t₃ v₃ => ?_
  obtain hv₃ : WsReg t₃ base := ⟨by rw [v₃.other _ (by decide)]; exact hv₂.s0, by rw [v₃.wr]; exact hv₂.wr,
    hv₂.nowrap, hv₂.al⟩
  refine ld_ws hv₃ (d := 32) (by decide) (by decide) fun t₄ v₄ => ?_
  obtain hv₄ : WsReg t₄ base := ⟨by rw [v₄.other _ (by decide)]; exact hv₃.s0, by rw [v₄.wr]; exact hv₃.wr,
    hv₃.nowrap, hv₃.al⟩
  refine ld_ws hv₄ (d := 0) (by decide) (by decide) fun t₅ v₅ => WP.block_nil ?_
  obtain M₄ : t₄.mem = s₈.mem := by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem, u₉'.mem, u₉.mem]
  obtain np : ∀ r ∈ preserved, r ∉ [Reg.t0, .t1, .a7, .a0, .ra] := by decide
  obtain npa : ∀ r ∈ preserved, r ∉ Reg.a7 :: ldRegs := by decide
  obtain gp : ∀ r ∈ preserved, r ≠ .s0 → r ≠ .s1 → r ≠ .s2 → r ≠ .s3 → t₅.gpr r = s.gpr r := by
    intro r hr h0 h1 h2' h3'
    obtain hn := np r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [v₅.other _ h0, v₄.other _ h3', v₃.other _ h1, v₂.other _ h2', v₁.other _ hn.2.2.2.2,
      u₉'.other _ hn.2.2.2.1, u₉.other _ hn.2.2.2.1, r₈.gpr _ (preserved_not_ld r hr), u₇.gpr,
      u₆.other _ hn.1, u₅b.other _ hn.1, u₅a.other _ hn.1, u₅.other _ hn.1, u₄.other _ hn.2.2.1,
      K₃.gpr _ hr, r₂.gpr _ (npa r hr), g₁ _ h0 h2' h3']
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · by_cases h0 : r = .s0
    · subst h0; rw [v₅.gpr, M₄, wd 0 (by decide), w0]
    by_cases h1 : r = .s1
    · subst h1
      rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.mem, v₁.mem, u₉'.mem, u₉.mem,
        wd 8 (by decide), w1]
    by_cases h2' : r = .s2
    · subst h2'
      rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.mem, u₉'.mem,
        u₉.mem, wd 16 (by decide), w2]
    by_cases h3' : r = .s3
    · subst h3'; rw [v₅.other _ (by decide), v₄.gpr, v₃.mem, v₂.mem, v₁.mem, u₉'.mem, u₉.mem, wd 32 (by decide), w4]
    exact gp r hr h0 h1 h2' h3'
  · rw [v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp, u₉'.sp, u₉.sp, r₈.sp, u₇.sp, u₆.sp, u₅b.sp, u₅a.sp, u₅.sp, u₄.sp,
      K₃.sp, r₂.sp, sp₁]
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr,
      u₉'.mem, u₉.mem, wd 24 (by decide), w3]
  -- The specification.
  obtain a0' : t₅.gpr .a0 = if B then 1 else 0 := by
    rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
      v₁.other _ (by decide), u₉'.gpr, u₉.gpr, fl₈, and_one]
  obtain bytes' : bytesAt t₅.mem out (1 + E.L) = (if B then BitVec.ofNat 8 (2 + y % 2) else 0) ::
      toBytes E.L (if B then x else 0) := by rw [v₅.mem, M₄]; exact bytes₈
  obtain hlen : (bytesAt s.mem (s.gpr .a1) (1 + 2 * E.L)).length = 2 * E.c.C.len + 1 := by
    rw [VG.Proof.Weierstrass.length_bytesAt, E.len, Nat.add_comm]
  obtain hpb := peer_bytes s.mem (s.gpr .a1) E.L
  obtain hhd : (bytesAt s.mem (s.gpr .a1) (1 + 2 * E.L)).head? = some (s.mem (s.gpr .a1)) := by rw [hpb]; rfl
  obtain hxv : ofBytes (((bytesAt s.mem (s.gpr .a1) (1 + 2 * E.L)).drop 1).take E.c.C.len) = x := by
    rw [E.len, hpb, List.drop_one, List.tail_cons,
      List.take_left' (VG.Proof.Weierstrass.length_bytesAt _ _ _)]; exact x₁.symm
  obtain hyv : ofBytes ((bytesAt s.mem (s.gpr .a1) (1 + 2 * E.L)).drop (E.c.C.len + 1)) = y := by
    rw [E.len, hpb, List.drop_succ_cons, List.drop_left' (VG.Proof.Weierstrass.length_bytesAt _ _ _)]
    exact y₁.symm
  obtain hce := VG.Proof.EcKey.Compressed.compress_eq hlen hhd hxv hyv
  rw [E.len] at hce
  unfold compPost
  rw [hout, hce]
  obtain key : B = true ↔ VG.Proof.Ecdh.Valid E.c.C (s.mem (s.gpr .a1)) x y := by
    rw [← hB]
    unfold VG.Proof.Ecdh.Valid
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, valid_iff_of E.CCW]
  by_cases hv : VG.Proof.Ecdh.Valid E.c.C (s.mem (s.gpr .a1)) x y
  · rw [ite_eq_left hv]
    rw [key.mpr hv] at a0' bytes'
    exact ⟨a0', bytes'⟩
  · rw [ite_eq_right hv]
    obtain hb' : B = false := by
      cases h : B
      · rfl
      · exact absurd (key.mp h) hv
    rw [hb'] at a0' bytes'
    exact ⟨a0', bytes'.trans (by
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, toBytes_zero, Nat.add_comm 1,
        List.replicate_succ])⟩

/-! ## Decompression -/

/-- `subCall_ok`, for a field of `k` words modulo `p`. -/
theorem subCall_kit {F : Field} (hF : FieldOk F) {k p : Nat} (hk : F.S.k = k) (hm : F.S.m = p) {s : State}
    {base : Addr} (hw : WsReg s base) {o a b : Nat}
    (ho : o + 8 * k ≤ own k) (ha : a + 8 * k ≤ own k) (hb : b + 8 * k ≤ own k)
    (ho' : o < 4095) (ha' : a < 4095) (hb' : b < 4095)
    (hA : wordsVal s.mem base a k < p) (hB : wordsVal s.mem base b k < p) :
    WP isa (subCall F o a b) s fun s' => CallKeep k base o s s' ∧
      wordsVal s'.mem base o k = (wordsVal s.mem base a k + p - wordsVal s.mem base b k) % p := by
  subst hk hm; exact subCall_ok hF hw ho ha hb ho' ha' hb' hA hB

/-- `pow_ok`, for a field of `k` words modulo `p`. -/
theorem pow_kit {P : PowCfg} {F : Field} {k p : Nat} [NeZero p] (hF : FieldOk F) (hk : F.S.k = k) (hm : F.S.m = p)
    (hn : P.M.n = k) (hL : PowLayR P k) (hU : UnitMod p (2 ^ (64 * k))) {base : Addr} {s : State}
    (hs : WsReg s base) (hO : wordsVal s.mem base P.one k = 2 ^ (64 * k) % p)
    (he : wordsVal s.mem base P.bits k < 2 ^ P.nbits) :
    WP isa (pow P F) s fun s' => Kc s s' ∧ Unch base (powWx P k) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc k < p ∧
      toM p (2 ^ (64 * k)) (wordsVal s'.mem base P.acc k) =
        toM p (2 ^ (64 * k)) (wordsVal s.mem base P.base k) ^ wordsVal s.mem base P.bits k := by
  subst hk hm; exact pow_ok hF hn hL hU hs (Nat.pos_of_ne_zero (NeZero.ne _)) hO he

/-- A slot apart from what a call of a field function writes to another. -/
theorem call_apart {c : Cfg} (h9 : c.n ≤ 9) {i o : Nat} (hi : i < 45) (hne : i ≠ o) :
    ∀ w ∈ [(c.sl o, 8 * c.n), (own c.n, 64 * c.n)], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  obtain hle := sl_le c hi
  obtain hown := own_ge h9
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact sl_sep c hne
  · exact .inl (by omega_using [hle, hown])

/-- A word of a slot that is not a constant's is apart from the constants. -/
theorem word_consts (c : Cfg) (h1 : 0 < c.n) {i : Nat} (hi : ∀ j ∈ cslots, i ≠ j) :
    ∀ w ∈ (consts c).map (fun e => (c.sl e.1, 8 * c.n)), c.sl i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
  fun w hw => by have := apart_consts c hi w hw; omega_using [this, h1]

/-- The mask of a byte being `02` or `03`. -/
theorem tag_mask (b : BitVec 8) :
    (0 : BitVec 64) - ((((b.setWidth 64 ^^^ BitVec.ofInt 64 2) >>> 1) + BitVec.ofInt 64 (-1)) >>> 63) =
      maskOf (decide (b = 2 ∨ b = 3)) := by
  revert b; decide

/-- `tagMask q`: `a7` is the mask of the byte at `[q]` being `02` or `03`. -/
theorem tagMask_ok {s : State} {q : Reg}
    (hin : InRegions (s.rd ++ s.wr) (s.gpr q) 1) :
    WP isa (.block (Cfg.tagMask q)) s fun s' =>
      Rest [.t0, .t1, .a7] s s' ∧ s'.mem = s.mem ∧ s'.gpr .a7 = maskOf (decide (s.mem (s.gpr q) = 2 ∨
        s.mem (s.gpr q) = 3)) := by
  rw [Cfg.tagMask]
  refine wp_lbu (off := 0) (by decide) (by simp) hin fun s₁ u₁ => ?_
  refine WP.cons (exec_logicImm (by decide)) ?_
  refine wp_srl (by decide) fun s₂ u₂ => ?_
  refine WP.cons (exec_addi (by decide)) ?_
  refine wp_srl (by decide) fun s₃ u₃ => wp_li (imm := 0) (by decide) fun s₄ u₄ => wp_sub fun s₅ u₅ =>
    WP.block_nil ⟨?_, ?_, ?_⟩
  · have R := fun {a b : State} {d : Reg} {v : BitVec 64} (u : Upd a b d v) (h : d ∈ [Reg.t0, .t1, .a7]) =>
      u.rest (ws := [Reg.t0, .t1, .a7]) h
    exact ((((R u₁ (by decide)).trans (R (Upd.write _ _ _) (by decide))).trans (R u₂ (by decide))).trans
      (R (Upd.write _ _ _) (by decide))).trans
      (((R u₃ (by decide)).trans (R u₄ (by decide))).trans (R u₅ (by decide)))
  · rw [u₅.mem, u₄.mem, u₃.mem]; simp only [State.write]; rw [u₂.mem]; simp only [State.write]; exact u₁.mem
  · rw [u₅.gpr, u₄.gpr, u₄.other _ (by decide), u₃.gpr]
    simp only [State.write, ↓reduceIte]
    rw [u₂.gpr]
    simp only [State.write, ↓reduceIte]
    rw [u₁.gpr, show BitVec.ofNat 64 0 = 0 from rfl, tag_mask]

/-- `vg_ec_<curve>_decompress_public_key(out = a0, public = a1, scratch = a2)`'s
precondition, by register. -/
def DPre (s : State) : Prop :=
  let out : Region := ⟨s.gpr .a0, 1 + 2 * E.L⟩
  let pk : Region := ⟨s.gpr .a1, 1 + E.L⟩
  let ws : Region := ⟨s.gpr .a2, 8192⟩
  s.rd = [pk] ∧ s.wr = [out, ws] ∧ pk.Disjoint out ∧ pk.Disjoint ws ∧ out.Disjoint ws ∧
    (s.gpr .a0).toNat + (1 + 2 * E.L) ≤ 2 ^ 64 ∧ (s.gpr .a1).toNat + (1 + E.L) ≤ 2 ^ 64 ∧
    (s.gpr .a2).toNat + 8192 ≤ 2 ^ 64 ∧ (s.gpr .a2).toNat % 8 = 0

/-- What decompression's setup leaves. -/
structure DPost (E : Kit) (s s' : State) : Prop where
  ws : WsReg s' (s.gpr .a2)
  s2 : s'.gpr .s2 = s.gpr .a0
  s3 : s'.gpr .s3 = s.gpr .a2
  regs : ∀ x, x ≠ .s0 → x ≠ .s2 → x ≠ .s3 → x ∈ preserved → s'.gpr x = s.gpr x
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  sv0 : word s'.mem (s.gpr .a2) 0 = s.gpr .s0
  sv1 : word s'.mem (s.gpr .a2) 8 = s.gpr .s1
  sv2 : word s'.mem (s.gpr .a2) 16 = s.gpr .s2
  sv3 : word s'.mem (s.gpr .a2) 24 = s.gpr .ra
  sv4 : word s'.mem (s.gpr .a2) 32 = s.gpr .s3
  x : sv E.c (s.gpr .a2) s' CX = ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L)
  par : word s'.mem (s.gpr .a2) (E.c.sl PAR) = (s.mem (s.gpr .a1)).setWidth 64 &&& BitVec.ofInt 64 1
  flag : word s'.mem (s.gpr .a2) (E.c.sl FLAG) =
    maskOf (decide (s.mem (s.gpr .a1) = 2 ∨ s.mem (s.gpr .a1) = 3) &&
      decide (ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) < E.c.C.p))
  consts : ∀ e ∈ consts E.c, sv E.c (s.gpr .a2) s' e.1 = e.2
  exps : sv E.c (s.gpr .a2) s' EXPS = (E.c.C.p + 1) / 4

/-- `p`, the first constant, is below `2^(64 n)`. -/
theorem p_lt : E.c.C.p < 2 ^ (64 * E.c.n) :=
  E.consts_lt ((consts E.c)[0]'(by rw [consts_len]; decide)) (List.getElem_mem _)

/-- The setup: the saves, `x`, the first byte's low bit, the flag set to the
mask of that byte being `02` or `03` and of `x < p`, the constants and the
root's exponent. -/
theorem dsetup_ok {s : State} (hs : E.DPre s) :
    WP isa (.seq (.block (saveCode .a2)) <|
      .seq (E.ldP CX .a1 1) <|
      .seq (.block (Cfg.parCode E.c .a1 ++ Cfg.tagMask .a1 ++ sdAt .a7 wb (E.c.sl FLAG))) <|
      .seq (constsP E.c E.call) (.block (setConst E.c.n (E.c.sl EXPS) ((E.c.C.p + 1) / 4) ++
        ltMask E.c.n (E.c.sl CX) (E.c.sl MP) ++ andFlag E.c))) s fun s' => E.DPost s s' := by
  obtain ⟨hrd, hwr, hpo, hpw, how, hfo, hfp, hfs, hal⟩ := hs
  obtain hL := E.Ln
  obtain h9 := E.n9
  obtain h1 := E.n1
  obtain fit : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ 4096 := fun _ hi => sl_top h9 (by omega_using [hi])
  obtain top : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ 2 ^ 64 := fun i hi => Nat.le_trans (fit i hi) (by decide)
  generalize hb : s.gpr .a2 = base at hwr hpw how hfs hal
  obtain hwr' : (⟨base, 8192⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  refine WP.seq (WP.mono (TKit.save_ok hb hwr' hfs hal)
    fun s₁ ⟨hw₁, h3₁, o₁, g₁, rd₁, wr₁, sp₁, U₁, w0, w1, w2, w3, w4⟩ => ?_)
  obtain a1 : s₁.gpr .a1 = s.gpr .a1 := g₁ _ (by decide) (by decide) (by decide)
  obtain rdp : (⟨s.gpr .a1, 1 + E.L⟩ : Region) ∈ s₁.rd ++ s₁.wr := by rw [rd₁, wr₁, hrd]; simp
  -- `x`.
  refine WP.seq (WP.mono (E.ldP_ok (i := CX) (p := .a1) (f := 1) (R := 1 + E.L) hw₁ (by decide)
    (by decide) (by decide) (by omega_using []) (by omega_using [hL, h9]) (by rw [a1]; exact rdp)
    (fun j hj => by rw [a1]; exact out_of_disj hpw hfp (by omega_using [hj]))) fun s₂ ⟨r₂, O₂, e₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  obtain a1₂ : s₂.gpr .a1 = s.gpr .a1 := by rw [r₂.gpr _ (by decide), a1]
  obtain in₂ : InRegions (s₂.rd ++ s₂.wr) (s.gpr .a1) 1 := by
    rw [r₂.rd, r₂.wr]
    have := Offset.contains_base (s.gpr .a1) (d := 0) (n := 1) (k := 1 + E.L) (by omega_using []) (by decide)
    exact ⟨_, rdp, by simpa using this⟩
  -- The first byte's low bit.
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [Cfg.parCode, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
  refine wp_lbu (off := 0) (by decide) (by rw [a1₂, BitVec.add_zero]) in₂ fun s₃ u₃ => ?_
  refine WP.cons (exec_logicImm (by decide)) ?_
  obtain u₃a := Upd.write s₃ .t0 (s₃.gpr .t0 &&& BitVec.ofInt 64 1)
  obtain hw₃ := (hw₂.of_kp (Kp.of_upd u₃)).of_kp (Kp.of_upd u₃a)
  refine sd_ws hw₃ (d := E.c.sl PAR) (by kit_slots E) (sl8 _ _) fun s₄ u₄ => ?_
  obtain hw₄ := hw₃.of_kp (Kp.of_mupd u₄)
  obtain par₄ : word s₄.mem base (E.c.sl PAR) = (s₂.mem (s.gpr .a1)).setWidth 64 &&& BitVec.ofInt 64 1 := by
    rw [u₄.mem, word_writeW_self, u₃a.gpr, u₃.gpr]
  obtain O₄ : Outside base (E.c.sl PAR) 8 s₂.mem s₄.mem := by
    rw [u₄.mem, u₃a.mem, u₃.mem]; exact writeW_outside _ _ _ (by kit_slots E)
  obtain a1₄ : s₄.gpr .a1 = s.gpr .a1 := by
    rw [u₄.gpr, u₃a.other _ (by decide), u₃.other _ (by decide), a1₂]
  -- The tag's mask.
  refine WP.block_append (WP.mono (tagMask_ok (s := s₄) (q := .a1) (by
      rw [a1₄, u₄.rd, u₄.wr, u₃a.rd, u₃a.wr, u₃.rd, u₃.wr]; exact in₂))
    fun s₅ ⟨r₅, m₅, g₅⟩ => ?_)
  obtain hw₅ := hw₄.of_rest r₅
  rw [← List.append_nil (sdAt _ _ _)]
  refine sdAt_ws hw₅ (by decide) (d := E.c.sl FLAG) (by kit_slots E) (sl8 _ _) fun s₆ u₆ => WP.block_nil ?_
  obtain hw₆ := hw₅.of_kp (Kp.of_mupd u₆)
  -- The constants, by `constsP`, and the root's exponent.
  refine WP.seq (WP.mono (TKit.constsP_ok E.c E.n9 E.call hw₆) fun s₇ ⟨_, r₇, U₇, e₇⟩ => ?_)
  obtain hw₇ := hw₆.of_rest r₇
  refine WP.block_append (WP.mono (setConst_ok E.c.n hw₇ (o := E.c.sl EXPS) (x := (E.c.C.p + 1) / 4) (sl8 _ _)
    (fit _ (by decide))) fun s₈ ⟨r₈, O₈, e₈⟩ => ?_)
  obtain hw₈ := hw₇.of_rest r₈
  -- `x < p`.
  refine WP.block_append (WP.mono (ltMask_ok hw₈ (n := E.c.n) (a := E.c.sl CX) (m := E.c.sl MP) (sl8 _ _)
    (sl8 _ _) (fit _ (by decide)) (fit _ (by decide))) fun s₉ ⟨r₉, m₉, g₉⟩ => ?_)
  obtain hw₉ := hw₈.of_rest r₉
  refine WP.mono (E.andFlag_ok hw₉) fun s₁₀ ⟨f₁₀, r₁₀, O₁₀⟩ => ?_
  -- What changed.
  obtain O₆ : Unch base [(E.c.sl FLAG, 8)] s₅.mem s₆.mem := by
    rw [u₆.mem]; exact (writeW_outside _ _ _ (by kit_slots E)).unch
  obtain U₈₁₀ : Unch base [(E.c.sl FLAG, 8)] s₈.mem s₁₀.mem := by rw [← m₉]; exact O₁₀.unch
  obtain U₆₁₀ := (U₇.trans O₈.unch).trans U₈₁₀
  obtain U₄₆ : Unch base [(E.c.sl FLAG, 8)] s₄.mem s₆.mem := by rw [← m₅]; exact O₆
  obtain U₄₁₀ := U₄₆.trans U₆₁₀
  obtain U₂₁₀ := O₄.unch.trans U₄₁₀
  obtain U₁₁₀ := O₂.unch.trans U₂₁₀
  obtain hp1 : ∀ x ∈ preserved, x ∉ [Reg.t0, .t1, .a7] := by decide
  obtain hp2 : ∀ x ∈ preserved, x ∉ [Reg.t0, .t1] := by decide
  obtain hp3 : ∀ x ∈ preserved, x ∉ [Reg.t3, .t4, .t5, .t6, .a4, .a7] := by decide
  obtain hp4 : ∀ x ∈ preserved, x ∉ [Reg.t0] := by decide
  obtain hp5 : ∀ x ∈ preserved, x ≠ .t0 := by decide
  obtain gp : ∀ x ∈ preserved, s₁₀.gpr x = s₁.gpr x := fun x hx => by
    rw [r₁₀.gpr _ (hp4 x hx), r₉.gpr _ (hp3 x hx), r₈.gpr _ (hp2 x hx), r₇.gpr _ (preserved_not_link x hx), u₆.gpr,
      r₅.gpr _ (hp1 x hx), u₄.gpr, u₃a.other _ (hp5 x hx), u₃.other _ (hp5 x hx), r₂.gpr _ (preserved_not_ld x hx)]
  obtain b₂ : s₂.mem (s.gpr .a1) = s.mem (s.gpr .a1) := by
    obtain h1 := bytesAt_unch (U₁.trans O₂.unch) (q := s.gpr .a1) (n := 1) (by kit_ranges (first | decide | kit_slots E))
      (by simpa using sep_at' hpw hfp (off := 0) (k := 1) (by omega_using []))
    simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    simp only [BitVec.add_zero] at h1
    exact h1
  obtain x₂ : sv E.c base s₂ CX = ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) := by
    show wordsVal _ _ _ _ = _
    rw [e₂, a1, bytesAt_unch U₁ (by decide) (sep_at' hpw hfp (off := 1) (k := E.L) (by omega_using []))]
  obtain cs₇ : ∀ e ∈ consts E.c, sv E.c base s₇ e.1 = e.2 := fun e he => by
    rw [e₇ e he, Nat.mod_eq_of_lt (E.consts_lt e he)]
  obtain lo : ∀ d, d + 8 ≤ 40 → word s₁₀.mem base d = word s₁.mem base d := fun d hd =>
    lo_word U₁₁₀ (by kit_ranges (first | exact lo_consts _ | exact Nat.le_trans (by decide) (sl_lo _ _))) hd
  obtain cx₄ : sv E.c base s₄ CX = ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) := by
    show wordsVal _ _ _ _ = _
    rw [O₄.wordsVal (by kit_slots E) (top CX (by decide))]; exact x₂
  subst hb
  refine ⟨hw₉.of_rest r₁₀, by rw [gp _ (by decide), o₁], by rw [gp _ (by decide), h3₁],
    fun x h0 h2 h3 hx => by rw [gp _ hx, g₁ _ h0 h2 h3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r₁₀.rd, r₉.rd, r₈.rd, r₇.rd, u₆.rd, r₅.rd, u₄.rd, u₃a.rd, u₃.rd, r₂.rd, rd₁]
  · rw [r₁₀.wr, r₉.wr, r₈.wr, r₇.wr, u₆.wr, r₅.wr, u₄.wr, u₃a.wr, u₃.wr, r₂.wr, wr₁]
  · rw [r₁₀.sp, r₉.sp, r₈.sp, r₇.sp, u₆.sp, r₅.sp, u₄.sp, u₃a.sp, u₃.sp, r₂.sp, sp₁]
  · rw [lo 0 (by decide)]; exact w0
  · rw [lo 8 (by decide)]; exact w1
  · rw [lo 16 (by decide)]; exact w2
  · rw [lo 24 (by decide)]; exact w3
  · rw [lo 32 (by decide)]; exact w4
  · show wordsVal _ _ _ _ = _
    rw [U₄₁₀.wordsVal (by kit_apart E) (top CX (by decide))]; exact cx₄
  · rw [U₄₁₀.word (by kit_ranges (first | exact word_consts _ h1 (by decide) | kit_slots E)) (by kit_slots E),
      par₄, b₂]
  · have b₄ : s₄.mem (s.gpr .a1) = s.mem (s.gpr .a1) := by
      obtain h1 := bytesAt_unch ((U₁.trans O₂.unch).trans O₄.unch) (q := s.gpr .a1) (n := 1)
        (by kit_ranges (first | decide | kit_slots E))
        (by simpa using sep_at' hpw hfp (off := 0) (k := 1) (by omega_using []))
      simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
      simp only [BitVec.add_zero] at h1
      exact h1
    obtain mp₈ : wordsVal s₈.mem (s.gpr .a2) (E.c.sl MP) E.c.n = E.c.C.p := by
      rw [O₈.wordsVal (sl_sep _ (i := MP) (j := EXPS) (by decide)) (top MP (by decide))]; exact E.const_at cs₇ 0
    obtain cx₈ : wordsVal s₈.mem (s.gpr .a2) (E.c.sl CX) E.c.n =
        ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) := by
      rw [O₈.wordsVal (sl_sep _ (i := CX) (j := EXPS) (by decide)) (top CX (by decide)),
        (U₄₆.trans U₇).wordsVal (by kit_apart E) (top CX (by decide))]; exact cx₄
    rw [f₁₀, m₉, O₈.word (.inr (sl_le _ (by decide))) (by kit_slots E), U₇.word (flag_consts _) (by kit_slots E),
      u₆.mem, word_writeW_self, g₅, g₉, a1₄, b₄, mp₈, cx₈, maskOf_and]
  · intro e he
    obtain hj := (by decide : ∀ j ∈ cslots, j < FLAG ∧ j ≠ EXPS ∧ j < 45) _ (mem_cslots he)
    show wordsVal _ _ _ _ = _
    rw [U₈₁₀.wordsVal (all_one (.inl (sl_le _ hj.1))) (top _ hj.2.2),
      O₈.wordsVal (sl_sep _ hj.2.1) (top _ hj.2.2)]
    exact cs₇ e he
  · show wordsVal _ _ _ _ = _
    rw [U₈₁₀.wordsVal (all_one (.inl (sl_le _ (i := EXPS) (j := FLAG) (by decide)))) (top EXPS (by decide)), e₈]
    obtain hp := E.p_lt
    exact Nat.mod_eq_of_lt (by omega_using [hp])

/-! ### `rhs = x³ + a x + b` -/

/-- The slots of `rhs`'s operations after the first, by number, and the operations on them. -/
abbrev rhsIdx : List Nat := [CXM, RHS, TT, AP, BP]

abbrev rhsOpsI : List FOp :=
  [.mul RHS CXM CXM, .mul RHS RHS CXM, .mul TT AP CXM, .add RHS RHS TT, .add RHS RHS BP]

theorem rhsOps_tail (c : Cfg) : (Cfg.rhsOps c).tail = rhsOpsI.map (FOp.rename c.sl) := rfl

/-- The slots of `rhs`'s operations after the first. -/
abbrev rhsSlots (c : Cfg) : List Nat := rhsIdx.map c.sl

theorem rhsLay (c : Cfg) (h9 : c.n ≤ 9) : Lay c.MP' (own c.n) (· ∈ rhsSlots c) := by
  obtain hown := own_ge h9
  refine ⟨fun x hx => ?_, fun x y hx hy hne => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have : c.sl i + 8 * c.n ≤ c.sl 45 := sl_le c ((by decide : ∀ i ∈ rhsIdx, i < 45) i hi)
    show c.sl i + 8 * c.n ≤ own c.n
    omega_using [this, hown]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact sl_sep c fun h => hne (congrArg c.sl h)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact sl_sep c ((by decide : ∀ i ∈ rhsIdx, i ≠ MP) i hi)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact sl_sep c ((by decide : ∀ i ∈ rhsIdx, i ≠ TMP) i hi)

theorem rhsShort (c : Cfg) (h1 : 1 ≤ c.n) (h9 : c.n ≤ 9) : Short (· ∈ rhsSlots c) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have := sl_top h9 (i := i) ((by decide : ∀ i ∈ rhsIdx, i ≤ 55) i hi)
  omega_using [this, h1]

theorem rhs_run (c : Cfg) (h1 : 1 ≤ c.n) {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    runOps (Cfg.rhsOps c).tail e (c.sl RHS) =
      e (c.sl CXM) * e (c.sl CXM) * e (c.sl CXM) + e (c.sl AP) * e (c.sl CXM) + e (c.sl BP) := by
  have h := congrFun (runOps_rename c.sl rhsOpsI e fun _ _ _ hy => TKit.sl_inj c h1 hy) RHS
  rw [rhsOps_tail]
  refine h.trans ?_
  simp only [rhsOpsI, runOps_cons, runOps_nil, FOp.run, Fun.update_apply]
  simp only [RHS, TT, CXM, AP, BP, T0, T1, Nat.reduceEqDiff, ↓reduceIte]

/-- `x R` to `CXM` and `rhs` (in Montgomery's form) to `RHS`. -/
theorem rhs_ok {s : State} {base : Addr} (hw : WsReg s base)
    (hr2 : sv E.c base s R2P = 2 ^ (64 * E.c.n) * 2 ^ (64 * E.c.n) % E.c.C.p)
    (hap : sv E.c base s AP = E.c.C.a * 2 ^ (64 * E.c.n) % E.c.C.p)
    (hbp : sv E.c base s BP = E.c.C.b * 2 ^ (64 * E.c.n) % E.c.C.p) :
    WP isa (fprog E.c.FP (Cfg.rhsOps E.c)) s fun s' =>
      Kp s s' ∧ Unch base ([(E.c.sl CXM, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] ++
        (((Cfg.rhsOps E.c).tail.map FOp.out).map (fun w => (w, 8 * E.c.n)) ++ [(own E.c.n, 64 * E.c.n)]))
          s.mem s'.mem ∧
      sv E.c base s' RHS < E.c.C.p ∧
      toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s' RHS) =
        Fin.ofNat E.c.C.p (sv E.c base s CX) * Fin.ofNat E.c.C.p (sv E.c base s CX) *
            Fin.ofNat E.c.C.p (sv E.c base s CX) +
          Fin.ofNat E.c.C.p E.c.C.a * Fin.ofNat E.c.C.p (sv E.c base s CX) + Fin.ofNat E.c.C.p E.c.C.b := by
  obtain hp0 : 0 < E.c.C.p := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain h9 := E.n9
  obtain h1 : 1 ≤ E.c.n := E.n1
  obtain hown := own_ge h9
  obtain fit : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ own E.c.n := fun i hi => by
    have := sl_le E.c hi; omega_using [this, hown]
  obtain lt4 : ∀ i, i < 45 → E.c.sl i < 4095 := fun i hi => by
    have := sl_top h9 (i := i) (by omega_using [hi]); omega_using [this, h1]
  obtain top : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ 2 ^ 64 := fun i hi =>
    Nat.le_trans (sl_top h9 (by omega_using [hi])) (by decide)
  show WP isa (.seq (mulCall E.c.FP (E.c.sl CXM) (E.c.sl CX) (E.c.sl R2P))
    (fprog E.c.FP (Cfg.rhsOps E.c).tail)) s _
  refine WP.seq (WP.mono (TKit.mulCall_kit E.field_ok E.FPk E.FPm hw (o := E.c.sl CXM) (a := E.c.sl CX)
    (b := E.c.sl R2P) (fit CXM (by decide)) (fit CX (by decide)) (fit R2P (by decide)) (lt4 CXM (by decide))
    (lt4 CX (by decide)) (lt4 R2P (by decide))
    (by show sv E.c base s R2P < _; rw [hr2]; exact Nat.mod_lt _ hp0)) fun s₁ ⟨C₁, lt₁, e₁⟩ => ?_)
  obtain hw₁ := hw.of_kp C₁.kp
  have U₁ : Unch base [(E.c.sl CXM, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] s.mem s₁.mem := C₁.mem
  obtain xm₁ : sv E.c base s₁ CXM = sv E.c base s CX * 2 ^ (64 * E.c.n) % E.c.C.p :=
    mont_eq E.unit lt₁ (e₁.trans (by show sv E.c base s CX * sv E.c base s R2P % E.c.C.p = _; rw [hr2]))
  obtain ap₁ : sv E.c base s₁ AP = E.c.C.a * 2 ^ (64 * E.c.n) % E.c.C.p := by
    show wordsVal _ _ _ _ = _
    rw [U₁.wordsVal (call_apart h9 (i := AP) (o := CXM) (by decide) (by decide)) (top AP (by decide))]; exact hap
  obtain bp₁ : sv E.c base s₁ BP = E.c.C.b * 2 ^ (64 * E.c.n) % E.c.C.p := by
    show wordsVal _ _ _ _ = _
    rw [U₁.wordsVal (call_apart h9 (i := BP) (o := CXM) (by decide) (by decide)) (top BP (by decide))]; exact hbp
  obtain hR : E.c.sl RHS ∈ validAfter (Cfg.rhsOps E.c).tail [E.c.sl CXM, E.c.sl AP, E.c.sl BP] :=
    (mem_validAfter _ _).mpr (.inr (by
      rw [rhsOps_tail, List.map_map]
      exact List.mem_map.mpr ⟨.mul RHS CXM CXM, List.getElem_mem (show 0 < rhsOpsI.length by decide), rfl⟩))
  refine WP.mono (TKit.fprog_kit (M := E.c.MP') (F := E.c.FP) E.field_ok E.FPm E.FPk (rhsLay E.c h9)
    (rhsShort E.c h1 h9) E.unit (Cfg.rhsOps E.c).tail (V := [E.c.sl CXM, E.c.sl AP, E.c.sl BP])
    (E := fun x => toM E.c.C.p (2 ^ (64 * E.c.n)) (wordsVal s₁.mem base x E.c.n))
    ⟨hw₁, fun x hx => ?_, fun x hx => ?_, fun _ _ => rfl⟩ (fun op hop x hx => ?_) ?_)
    fun s' ⟨K, I⟩ => ⟨C₁.kp.trans K.kp, U₁.trans K.mem, I.lt _ hR, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show x ∈ ([CXM, AP, BP] : List Nat).map E.c.sl from hx)
    exact List.mem_map_of_mem ((by decide : ∀ i ∈ ([CXM, AP, BP] : List Nat), i ∈ rhsIdx) i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact lt₁
    · show sv E.c base s₁ AP < _; rw [ap₁]; exact Nat.mod_lt _ hp0
    · show sv E.c base s₁ BP < _; rw [bp₁]; exact Nat.mod_lt _ hp0
  · rw [rhsOps_tail] at hop
    obtain ⟨op', hop', rfl⟩ := List.mem_map.mp hop
    rw [TKit.rename_slots] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem ((by decide : ∀ op ∈ rhsOpsI, ∀ y ∈ op.out :: op.ins, y ∈ rhsIdx) op' hop' y hy)
  · rw [rhsOps_tail]
    exact readsOk_rename E.c.sl (V := [CXM, AP, BP]) (by decide)
  · have v := I.val (E.c.sl RHS) hR
    refine v.trans ((rhs_run E.c h1 (F := Fe E.c.C) _).trans ?_)
    show toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₁ CXM) * toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₁ CXM) *
        toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₁ CXM) +
        toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₁ AP) * toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₁ CXM) +
        toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₁ BP) = _
    rw [xm₁, ap₁, bp₁, toM_mont E.unit, toM_mont E.unit, toM_mont E.unit]

/-! ### The root's checks -/

/-- `y²` and `y² - rhs` (in Montgomery's form), `y` out of it, and `p - y`. -/
theorem root_ok {s : State} {base : Addr} (hw : WsReg s base) (hacc : sv E.c base s ACC < E.c.C.p)
    (hrhs : sv E.c base s RHS < E.c.C.p) (hone : sv E.c base s ONE = 1) (hzero : sv E.c base s ZERO = 0) :
    WP isa (fprog E.c.FP (Cfg.rootOps E.c)) s fun s' =>
      Kp s s' ∧ Unch base ([(E.c.sl YSQ, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] ++
        [(E.c.sl DIF, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] ++ [(E.c.sl Y1, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] ++
        [(E.c.sl Y2, 8 * E.c.n), (own E.c.n, 64 * E.c.n)]) s.mem s'.mem ∧
      sv E.c base s' DIF < E.c.C.p ∧
      toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s' DIF) =
        toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s ACC) * toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s ACC) -
          toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s RHS) ∧
      sv E.c base s' Y1 < E.c.C.p ∧
      Fin.ofNat E.c.C.p (sv E.c base s' Y1) = toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s ACC) ∧
      sv E.c base s' Y2 = (E.c.C.p - sv E.c base s' Y1) % E.c.C.p := by
  obtain hp0 : 0 < E.c.C.p := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain hp1 := E.p1
  obtain h9 := E.n9
  obtain h1 : 1 ≤ E.c.n := E.n1
  obtain hown := own_ge h9
  obtain fit : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ own E.c.n := fun i hi => by
    have := sl_le E.c hi; omega_using [this, hown]
  obtain lt4 : ∀ i, i < 45 → E.c.sl i < 4095 := fun i hi => by
    have := sl_top h9 (i := i) (by omega_using [hi]); omega_using [this, h1]
  obtain top : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ 2 ^ 64 := fun i hi =>
    Nat.le_trans (sl_top h9 (by omega_using [hi])) (by decide)
  obtain keep : ∀ {o i : Nat} {m m' : Mem}, Unch base [(E.c.sl o, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] m m' →
      i < 45 → i ≠ o → wordsVal m' base (E.c.sl i) E.c.n = wordsVal m base (E.c.sl i) E.c.n :=
    fun U hi hne => U.wordsVal (call_apart h9 hi hne) (top _ hi)
  show WP isa (.seq (mulCall E.c.FP (E.c.sl YSQ) (E.c.sl ACC) (E.c.sl ACC)) <|
    .seq (subCall E.c.FP (E.c.sl DIF) (E.c.sl YSQ) (E.c.sl RHS)) <|
    .seq (mulCall E.c.FP (E.c.sl Y1) (E.c.sl ACC) (E.c.sl ONE))
      (subCall E.c.FP (E.c.sl Y2) (E.c.sl ZERO) (E.c.sl Y1))) s _
  refine WP.seq (WP.mono (TKit.mulCall_kit E.field_ok E.FPk E.FPm hw (o := E.c.sl YSQ) (a := E.c.sl ACC)
    (b := E.c.sl ACC) (fit YSQ (by decide)) (fit ACC (by decide)) (fit ACC (by decide)) (lt4 YSQ (by decide))
    (lt4 ACC (by decide)) (lt4 ACC (by decide)) hacc) fun s₁ ⟨C₁, lt₁, e₁⟩ => ?_)
  obtain hw₁ := hw.of_kp C₁.kp
  have U₁ : Unch base [(E.c.sl YSQ, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] s.mem s₁.mem := C₁.mem
  obtain e₁' : ∀ i, i ∈ [ACC, RHS, ONE, ZERO] → sv E.c base s₁ i = sv E.c base s i := fun i hi =>
    keep U₁ ((by decide : ∀ i ∈ [ACC, RHS, ONE, ZERO], i < 45) i hi)
      ((by decide : ∀ i ∈ [ACC, RHS, ONE, ZERO], i ≠ YSQ) i hi)
  refine WP.seq (WP.mono (subCall_kit E.field_ok E.FPk E.FPm hw₁ (o := E.c.sl DIF) (a := E.c.sl YSQ)
    (b := E.c.sl RHS) (fit DIF (by decide)) (fit YSQ (by decide)) (fit RHS (by decide)) (lt4 DIF (by decide))
    (lt4 YSQ (by decide)) (lt4 RHS (by decide)) lt₁
    (by show sv E.c base s₁ RHS < _; rw [e₁' RHS (by simp)]; exact hrhs)) fun s₂ ⟨C₂, e₂⟩ => ?_)
  obtain hw₂ := hw₁.of_kp C₂.kp
  have U₂ : Unch base [(E.c.sl DIF, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] s₁.mem s₂.mem := C₂.mem
  obtain e₂' : ∀ i, i ∈ [ACC, ONE, ZERO] → sv E.c base s₂ i = sv E.c base s i := fun i hi =>
    (keep U₂ ((by decide : ∀ i ∈ [ACC, ONE, ZERO], i < 45) i hi)
      ((by decide : ∀ i ∈ [ACC, ONE, ZERO], i ≠ DIF) i hi)).trans
      (e₁' i ((by decide : ∀ i ∈ [ACC, ONE, ZERO], i ∈ [ACC, RHS, ONE, ZERO]) i hi))
  refine WP.seq (WP.mono (TKit.mulCall_kit E.field_ok E.FPk E.FPm hw₂ (o := E.c.sl Y1) (a := E.c.sl ACC)
    (b := E.c.sl ONE) (fit Y1 (by decide)) (fit ACC (by decide)) (fit ONE (by decide)) (lt4 Y1 (by decide))
    (lt4 ACC (by decide)) (lt4 ONE (by decide))
    (by show sv E.c base s₂ ONE < _; rw [e₂' ONE (by simp), hone]; exact hp1)) fun s₃ ⟨C₃, lt₃, e₃⟩ => ?_)
  obtain hw₃ := hw₂.of_kp C₃.kp
  have U₃ : Unch base [(E.c.sl Y1, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] s₂.mem s₃.mem := C₃.mem
  obtain z₃ : sv E.c base s₃ ZERO = 0 := by
    show wordsVal _ _ _ _ = _
    rw [keep U₃ (i := ZERO) (by decide) (by decide)]; rw [← hzero]; exact e₂' ZERO (by simp)
  refine WP.mono (subCall_kit E.field_ok E.FPk E.FPm hw₃ (o := E.c.sl Y2) (a := E.c.sl ZERO) (b := E.c.sl Y1)
    (fit Y2 (by decide)) (fit ZERO (by decide)) (fit Y1 (by decide)) (lt4 Y2 (by decide)) (lt4 ZERO (by decide))
    (lt4 Y1 (by decide)) (by show sv E.c base s₃ ZERO < _; rw [z₃]; exact hp0) lt₃) fun s₄ ⟨C₄, e₄⟩ => ?_
  have U₄ : Unch base [(E.c.sl Y2, 8 * E.c.n), (own E.c.n, 64 * E.c.n)] s₃.mem s₄.mem := C₄.mem
  obtain dif₄ : sv E.c base s₄ DIF = sv E.c base s₂ DIF := by
    show wordsVal _ _ _ _ = _
    rw [keep U₄ (i := DIF) (by decide) (by decide)]; exact keep U₃ (i := DIF) (by decide) (by decide)
  obtain y1₄ : sv E.c base s₄ Y1 = sv E.c base s₃ Y1 := keep U₄ (i := Y1) (by decide) (by decide)
  have h2 : sv E.c base s₂ DIF = (sv E.c base s₁ YSQ + E.c.C.p - sv E.c base s₁ RHS) % E.c.C.p := e₂
  obtain lt₂ : sv E.c base s₂ DIF < E.c.C.p := by rw [h2]; exact Nat.mod_lt _ hp0
  refine ⟨C₁.kp.trans (C₂.kp.trans (C₃.kp.trans C₄.kp)), ((U₁.trans U₂).trans U₃).trans U₄, by rw [dif₄]; exact lt₂,
    ?_, by rw [y1₄]; exact lt₃, ?_, ?_⟩
  · rw [dif₄]
    obtain hr1 : sv E.c base s₁ RHS < E.c.C.p := by rw [e₁' RHS (by simp)]; exact hrhs
    obtain hm : toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₁ YSQ) = toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s ACC) *
        toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s ACC) := toM_mul E.unit e₁
    rw [h2, toM_sub (by omega_using [hr1]), hm, e₁' RHS (by simp)]
  · rw [y1₄]
    refine toM_one_mul E.unit ?_
    have h := e₃
    rw [show wordsVal s₂.mem base (E.c.sl ONE) E.c.n = 1 from (e₂' ONE (by simp)).trans hone,
      show wordsVal s₂.mem base (E.c.sl ACC) E.c.n = sv E.c base s ACC from e₂' ACC (by simp)] at h
    exact h
  · have h4 : sv E.c base s₄ Y2 = (sv E.c base s₃ ZERO + E.c.C.p - sv E.c base s₃ Y1) % E.c.C.p := e₄
    rw [h4, z₃, Nat.zero_add, y1₄]

/-! ### The checks into the flag, the root's choice and the output -/

theorem mask_maskOf (P : Prop) [Decidable P] : VG.Proof.Weierstrass.mask P = maskOf (decide P) := by
  unfold VG.Proof.Weierstrass.mask maskOf; by_cases h : P <;> simp [h]

theorem same_mask (x y : BitVec 64) :
    ((x ^^^ y) &&& BitVec.ofInt 64 1) + BitVec.ofInt 64 (-1) = maskOf (decide (x.toNat % 2 = y.toNat % 2)) := by
  obtain hlow : (x ^^^ y) &&& 1 = if x.toNat % 2 = y.toNat % 2 then 0 else 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_xor, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.and_one_is_mod, show 2 = 2 ^ 1 from rfl, Nat.xor_mod_two_pow]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y.toNat with hy | hy <;> simp [hx, hy]
  rw [show BitVec.ofInt 64 1 = 1 from rfl, hlow]
  by_cases h : x.toNat % 2 = y.toNat % 2 <;> simp [h, maskOf] <;> decide

/-- `parMask a`: `a7` is the mask of the low bits of `[a]` and `PAR` differing. -/
theorem parMask_ok {s : State} {base : Addr} (hw : WsReg s base) {a : Nat} (ha : E.c.sl a < 2048) :
    WP isa (.block (Cfg.parMask E.c a)) s fun s' =>
      Rest [.t0, .t1, .a7] s s' ∧ s'.mem = s.mem ∧
      s'.gpr .a7 = maskOf (decide ((word s.mem base (E.c.sl a)).toNat % 2 ≠
        (word s.mem base (E.c.sl PAR)).toNat % 2)) := by
  rw [Cfg.parMask]
  refine ld_ws hw ha (sl8 _ _) fun s₁ u₁ => ?_
  refine ld_ws (hw.of_kp (Kp.of_upd u₁)) (d := E.c.sl PAR) (by kit_slots E) (sl8 _ _) fun s₂ u₂ => ?_
  refine wp_xor fun s₃ u₃ => ?_
  refine WP.cons (exec_logicImm (by decide)) ?_
  obtain u₃a := Upd.write s₃ .t0 (s₃.gpr .t0 &&& BitVec.ofInt 64 1)
  refine wp_li (imm := 0) (by decide) fun s₄ u₄ => wp_sub fun s₅ u₅ => WP.block_nil ⟨?_, ?_, ?_⟩
  · have R := fun {a b : State} {d : Reg} {v : BitVec 64} (u : Upd a b d v) (h : d ∈ [Reg.t0, .t1, .a7]) =>
      u.rest (ws := [Reg.t0, .t1, .a7]) h
    exact ((((R u₁ (by decide)).trans (R u₂ (by decide))).trans (R u₃ (by decide))).trans
      (R u₃a (by decide))).trans ((R u₄ (by decide)).trans (R u₅ (by decide)))
  · rw [u₅.mem, u₄.mem, u₃a.mem, u₃.mem, u₂.mem, u₁.mem]
  · rw [u₅.gpr, u₄.gpr, u₄.other _ (by decide), u₃a.gpr, u₃.gpr, u₂.other _ (by decide), u₂.gpr, u₁.gpr, u₁.mem,
      show BitVec.ofNat 64 0 = 0 from rfl, show BitVec.ofInt 64 1 = 1 from rfl,
      VG.Proof.EcKey.Compressed.xor_low_mask, mask_maskOf]

/-- `sameMask a`: `a7` is the mask of the low bits of `[a]` and `PAR` being equal. -/
theorem sameMask_ok {s : State} {base : Addr} (hw : WsReg s base) {a : Nat} (ha : E.c.sl a < 2048) :
    WP isa (.block (Cfg.sameMask E.c a)) s fun s' =>
      Rest [.t0, .t1, .a7] s s' ∧ s'.mem = s.mem ∧
      s'.gpr .a7 = maskOf (decide ((word s.mem base (E.c.sl a)).toNat % 2 =
        (word s.mem base (E.c.sl PAR)).toNat % 2)) := by
  rw [Cfg.sameMask]
  refine ld_ws hw ha (sl8 _ _) fun s₁ u₁ => ?_
  refine ld_ws (hw.of_kp (Kp.of_upd u₁)) (d := E.c.sl PAR) (by kit_slots E) (sl8 _ _) fun s₂ u₂ => ?_
  refine wp_xor fun s₃ u₃ => ?_
  refine WP.cons (exec_logicImm (by decide)) ?_
  obtain u₃a := Upd.write s₃ .t0 (s₃.gpr .t0 &&& BitVec.ofInt 64 1)
  refine WP.cons (exec_addi (by decide)) ?_
  obtain u₄ := Upd.write (s₃.write .t0 (s₃.gpr .t0 &&& BitVec.ofInt 64 1)) .a7
    ((s₃.write .t0 (s₃.gpr .t0 &&& BitVec.ofInt 64 1)).gpr .t0 + BitVec.ofInt 64 (-1))
  refine WP.block_nil ⟨?_, ?_, ?_⟩
  · have R := fun {a b : State} {d : Reg} {v : BitVec 64} (u : Upd a b d v) (h : d ∈ [Reg.t0, .t1, .a7]) =>
      u.rest (ws := [Reg.t0, .t1, .a7]) h
    exact ((((R u₁ (by decide)).trans (R u₂ (by decide))).trans (R u₃ (by decide))).trans
      (R u₃a (by decide))).trans (R u₄ (by decide))
  · rw [u₄.mem, u₃a.mem, u₃.mem, u₂.mem, u₁.mem]
  · rw [u₄.gpr, u₃a.gpr, u₃.gpr, u₂.other _ (by decide), u₂.gpr, u₁.gpr, u₁.mem, same_mask]

/-- `Cfg.pointOutP`, as the kit writes its numbers. -/
def pointOutP (xo yo : Nat) : Prog isa :=
  .seq (.block [.li .t0 4, .logic .and .t0 .t0 .a7, .store .b .t0 .s2 0]) <|
  .seq (E.stP xo .s2 1) <|
  .seq (E.stP yo .s2 (1 + E.L)) <|
  .block (retCode E.c)

/-- `pointOut_ok`, the numbers by `stP`. -/
theorem pointOutP_ok {s : State} {base out : Addr} (hw : WsReg s base) (h2 : s.gpr .s2 = out)
    (hfit : out.toNat + (1 + 2 * E.L) ≤ 2 ^ 64)
    (hout : ∀ i < 1 + 2 * E.L, InRegions s.wr (out + BitVec.ofNat 64 i) 1)
    (hdis : (⟨out, 1 + 2 * E.L⟩ : Region).Disjoint ⟨base, 8192⟩)
    {B : Bool} (ha7 : s.gpr .a7 = maskOf B) (hfl : word s.mem base (E.c.sl FLAG) = maskOf B)
    {xo yo : Nat} (hxo : xo < 45) (hyo : yo < 45) :
    WP isa (E.pointOutP xo yo) s fun s' =>
      s'.gpr .a0 = (if B then 1 else 0) ∧
      bytesAt s'.mem out (1 + 2 * E.L) = (if B then 4 else 0) ::
        (toBytes E.L (if B then sv E.c base s xo else 0) ++ toBytes E.L (if B then sv E.c base s yo else 0)) ∧
      s'.gpr .s0 = word s.mem base 0 ∧ s'.gpr .s1 = word s.mem base 8 ∧ s'.gpr .s2 = word s.mem base 16 ∧
      s'.gpr .ra = word s.mem base 24 ∧ s'.gpr .s3 = word s.mem base 32 ∧
      (∀ r ∈ preserved, r ≠ .s0 → r ≠ .s1 → r ≠ .s2 → r ≠ .s3 → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp := by
  obtain hL := E.Ln
  obtain h9 := E.n9
  obtain fit : ∀ {i}, i < 45 → E.c.sl i + 8 * E.c.n ≤ 4096 := fun hi => sl_top h9 (by omega_using [hi])
  obtain ap : ∀ {i}, i < 45 → ∀ w ∈ [((8192 : Nat), (2 ^ 64 : Nat))],
      E.c.sl i + 8 * E.c.n ≤ w.1 ∨ w.1 + w.2 ≤ E.c.sl i :=
    fun hi => all_one (.inl (Nat.le_trans (fit hi) (by decide)))
  -- `04` under the mask.
  rw [pointOutP]
  refine WP.seq ?_
  refine wp_li (imm := 4) (by decide) fun s₄ u₄ => wp_and fun s₅ u₅ => ?_
  refine wp_sb (off := 0) (a := out) (by decide) (by rw [u₅.other _ (by decide), u₄.other _ (by decide), h2,
    BitVec.add_zero]) (by rw [u₅.wr, u₄.wr]; simpa using hout 0 (by omega_using [])) fun s₆ u₆ => WP.block_nil ?_
  obtain hw₆ := ((hw.of_kp (Kp.of_upd u₄)).of_kp (Kp.of_upd u₅)).of_kp (Kp.of_mupd u₆)
  obtain v₆ : (s₅.gpr .t0).setWidth 8 = if B then 4 else 0 := by
    rw [u₅.gpr, u₄.gpr, u₄.other _ (by decide), ha7, byte_eq]
  obtain m₆ : s₆.mem = writeBytes s.mem out [if B then 4 else 0] := by
    rw [u₆.mem, v₆, u₅.mem, u₄.mem]
    have := writeBytes_snoc s.mem out [] (if B then 4 else 0) (by decide)
    rw [List.nil_append, writeBytes_nil] at this
    rw [this]; simp
  obtain q₆ : s₆.gpr .s2 = out := by rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), h2]
  obtain wr₆ : s₆.wr = s.wr := by rw [u₆.wr, u₅.wr, u₄.wr]
  obtain a₆ : s₆.gpr .a7 = maskOf B := by rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), ha7]
  obtain sp' : ∀ {off k : Nat}, off + k ≤ 1 + 2 * E.L → ∀ i < k,
      ¬ (⟨base, 8192⟩ : Region).Contains (out + BitVec.ofNat 64 off + BitVec.ofNat 64 i) 1 :=
    fun hk => sep_at' hdis hfit hk
  obtain U₆ : Unch base [(8192, 2 ^ 64)] s.mem s₆.mem := by
    rw [m₆]; exact writeBytes_unch _ fun i hi => by
      have := sp' (off := 0) (k := 1) (by omega_using []) i (by simpa using hi); simpa using this
  -- `x` and `y` under the mask.
  refine WP.seq (WP.mono (E.stP_ok _ (i := xo) (q := .s2) (f := 1) hw₆ a₆ hxo (by decide) (by decide)
    (by omega_using [hL, h9])
    (fun i hi => by rw [q₆, wr₆]; exact hout (1 + i) (by omega_using [hi]))
    (fun i hi => by rw [q₆]; exact out_of_disj hdis hfit (by omega_using [hi]))) fun s₇ ⟨r₇, m₇⟩ => ?_)
  obtain hw₇ := hw₆.of_rest r₇
  obtain q₇ : s₇.gpr .s2 = out := by rw [r₇.gpr _ (by decide), q₆]
  obtain a₇ : s₇.gpr .a7 = maskOf B := by rw [r₇.gpr _ (by decide), a₆]
  obtain xo₆ : wordsVal s₆.mem base (E.c.sl xo) E.c.n = sv E.c base s xo :=
    U₆.wordsVal (ap hxo) (Nat.le_trans (fit hxo) (by decide))
  rw [q₆, xo₆] at m₇
  obtain U₇ : Unch base [(8192, 2 ^ 64)] s₆.mem s₇.mem := by
    rw [m₇]; exact writeBytes_unch _ fun i hi => sp' (off := 1) (k := E.L) (by omega_using []) i
      (by simpa [VG.Proof.Weierstrass.length_toBytes] using hi)
  refine WP.seq (WP.mono (E.stP_ok _ (i := yo) (q := .s2) (f := 1 + E.L) hw₇ a₇ hyo (by decide)
    (by omega_using [hL, h9]) (by omega_using [hL, h9])
    (fun i hi => by rw [q₇, r₇.wr, wr₆]; exact hout (1 + E.L + i) (by omega_using [hi]))
    (fun i hi => by rw [q₇]; exact out_of_disj hdis hfit (by omega_using [hi]))) fun s₈ ⟨r₈, m₈⟩ => ?_)
  obtain hw₈ := hw₇.of_rest r₈
  obtain yo₇ : wordsVal s₇.mem base (E.c.sl yo) E.c.n = sv E.c base s yo := by
    rw [U₇.wordsVal (ap hyo) (Nat.le_trans (fit hyo) (by decide))]
    exact U₆.wordsVal (ap hyo) (Nat.le_trans (fit hyo) (by decide))
  rw [q₇, yo₇] at m₈
  obtain U₈ : Unch base [(8192, 2 ^ 64)] s₇.mem s₈.mem := by
    rw [m₈]; exact writeBytes_unch _ fun i hi => sp' (off := 1 + E.L) (k := E.L) (by omega_using []) i
      (by simpa [VG.Proof.Weierstrass.length_toBytes] using hi)
  obtain U₃₈ := (U₆.trans U₇).trans U₈
  obtain wd : ∀ d, d + 8 ≤ 4096 → word s₈.mem base d = word s.mem base d := fun d hd =>
    U₃₈.word (by simp; omega_using [hd]) (by omega_using [hd])
  obtain fl₈ : word s₈.mem base (E.c.sl FLAG) = maskOf B := by rw [wd _ (by kit_slots E), hfl]
  -- The bytes.
  obtain hX := VG.Proof.Weierstrass.length_toBytes E.L (if B = true then sv E.c base s xo else 0)
  obtain hY := VG.Proof.Weierstrass.length_toBytes E.L (if B = true then sv E.c base s yo else 0)
  obtain bytes₈ : bytesAt s₈.mem out (1 + 2 * E.L) = (if B then 4 else 0) ::
      (toBytes E.L (if B then sv E.c base s xo else 0) ++ toBytes E.L (if B then sv E.c base s yo else 0)) := by
    obtain e1 := writeBytes_append s.mem out [if B then 4 else 0] (toBytes E.L (if B then sv E.c base s xo else 0))
      (by rw [hX, List.length_singleton]; omega_using [hL, h9])
    obtain e2 := writeBytes_append s.mem out ([if B then 4 else 0] ++ toBytes E.L (if B then sv E.c base s xo else 0))
      (toBytes E.L (if B then sv E.c base s yo else 0))
      (by simp only [List.length_append, List.length_singleton, hX, hY]; omega_using [hL, h9])
    simp only [List.length_singleton] at e1
    simp only [List.length_append, List.length_singleton, hX] at e2
    rw [m₈, m₇, m₆]
    rw [e1, e2]
    have := bytesAt_writeBytes s.mem out
      ([if B then 4 else 0] ++ toBytes E.L (if B then sv E.c base s xo else 0) ++
        toBytes E.L (if B then sv E.c base s yo else 0))
      (by simp only [List.length_append, List.length_singleton, hX, hY]; omega_using [hL, h9])
    simp only [List.length_append, List.length_singleton, hX, hY] at this
    rw [show 1 + 2 * E.L = 1 + E.L + E.L by omega_using [], this]; rfl
  -- The return value and the restores.
  rw [retCode, restoreCode]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ldAt_ws hw₈ (d := E.c.sl FLAG) (by kit_slots E) (sl8 _ _) fun s₉ u₉ => ?_
  refine WP.cons (exec_logicImm (by decide)) ?_
  obtain u₉' := Upd.write s₉ .a0 (s₉.gpr .a0 &&& BitVec.ofInt 64 1)
  obtain hw₉ := (hw₈.of_kp (Kp.of_upd u₉)).of_kp (Kp.of_upd u₉')
  refine ld_ws hw₉ (d := 24) (by decide) (by decide) fun t₁ v₁ => ?_
  obtain hv₁ := hw₉.of_kp (Kp.of_upd v₁)
  refine ld_ws hv₁ (d := 16) (by decide) (by decide) fun t₂ v₂ => ?_
  obtain hv₂ : WsReg t₂ base := ⟨by rw [v₂.other _ (by decide)]; exact hv₁.s0, by rw [v₂.wr]; exact hv₁.wr,
    hv₁.nowrap, hv₁.al⟩
  refine ld_ws hv₂ (d := 8) (by decide) (by decide) fun t₃ v₃ => ?_
  obtain hv₃ : WsReg t₃ base := ⟨by rw [v₃.other _ (by decide)]; exact hv₂.s0, by rw [v₃.wr]; exact hv₂.wr,
    hv₂.nowrap, hv₂.al⟩
  refine ld_ws hv₃ (d := 32) (by decide) (by decide) fun t₄ v₄ => ?_
  obtain hv₄ : WsReg t₄ base := ⟨by rw [v₄.other _ (by decide)]; exact hv₃.s0, by rw [v₄.wr]; exact hv₃.wr,
    hv₃.nowrap, hv₃.al⟩
  refine ld_ws hv₄ (d := 0) (by decide) (by decide) fun t₅ v₅ => WP.block_nil ?_
  obtain M₄ : t₄.mem = s₈.mem := by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem, u₉'.mem, u₉.mem]
  obtain np : ∀ r ∈ preserved, r ∉ [Reg.t0, .t1, .t3, .t4, .a7, .a0, .ra] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
      v₁.other _ (by decide), u₉'.gpr, u₉.gpr, fl₈, and_one]
  · rw [v₅.mem, M₄]; exact bytes₈
  · rw [v₅.gpr, M₄, wd 0 (by decide)]
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.mem, v₁.mem, u₉'.mem, u₉.mem,
      wd 8 (by decide)]
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.mem, u₉'.mem, u₉.mem,
      wd 16 (by decide)]
  · rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr,
      u₉'.mem, u₉.mem, wd 24 (by decide)]
  · rw [v₅.other _ (by decide), v₄.gpr, v₃.mem, v₂.mem, v₁.mem, u₉'.mem, u₉.mem, wd 32 (by decide)]
  · intro r hr h0 h1 h2' h3'
    obtain hn := np r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [v₅.other _ h0, v₄.other _ h3', v₃.other _ h1, v₂.other _ h2', v₁.other _ hn.2.2.2.2.2.2,
      u₉'.other _ hn.2.2.2.2.2.1, u₉.other _ hn.2.2.2.2.2.1, r₈.gpr _ (preserved_not_ld r hr),
      r₇.gpr _ (preserved_not_ld r hr), u₆.gpr, u₅.other _ hn.1, u₄.other _ hn.1]
  · rw [v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp, u₉'.sp, u₉.sp, r₈.sp, r₇.sp, u₆.sp, u₅.sp, u₄.sp]

/-- `Cfg.dfin`, as the kit writes its numbers. -/
def dfinP : Prog isa :=
  .seq (.block (zeroMask E.c.n (E.c.sl DIF) ++ andFlag E.c ++ Cfg.parMask E.c Y1 ++
    sel E.c.n (E.c.sl YF) (E.c.sl Y1) (E.c.sl Y2) ++ Cfg.sameMask E.c YF ++ andFlag E.c ++
    ldAt .a7 wb (E.c.sl FLAG))) (E.pointOutP CX YF)

/-- The end: the masks of `y² = rhs` and of the chosen root's parity into the
flag, the root of the first byte's parity chosen, and the point (or zeros)
to `out`, the flag's low bit returned and the saved registers restored. -/
theorem dfin_ok {s : State} {base out : Addr} (hw : WsReg s base) (h2 : s.gpr .s2 = out)
    (hfit : out.toNat + (1 + 2 * E.L) ≤ 2 ^ 64)
    (hout : ∀ i < 1 + 2 * E.L, InRegions s.wr (out + BitVec.ofNat 64 i) 1)
    (hdis : (⟨out, 1 + 2 * E.L⟩ : Region).Disjoint ⟨base, 8192⟩)
    {c : Bool} (hF : word s.mem base (E.c.sl FLAG) = maskOf c) {pr : Nat}
    (hpr : (word s.mem base (E.c.sl PAR)).toNat % 2 = pr) :
    WP isa E.dfinP s fun s' =>
      s'.gpr .a0 = (if (c && decide (sv E.c base s DIF = 0)) &&
          decide ((if sv E.c base s Y1 % 2 ≠ pr then sv E.c base s Y2 else sv E.c base s Y1) % 2 = pr) then 1 else 0) ∧
      bytesAt s'.mem out (1 + 2 * E.L) = (if (c && decide (sv E.c base s DIF = 0)) &&
          decide ((if sv E.c base s Y1 % 2 ≠ pr then sv E.c base s Y2 else sv E.c base s Y1) % 2 = pr) then 4 else 0) ::
        (toBytes E.L (if (c && decide (sv E.c base s DIF = 0)) &&
          decide ((if sv E.c base s Y1 % 2 ≠ pr then sv E.c base s Y2 else sv E.c base s Y1) % 2 = pr) then
            sv E.c base s CX else 0) ++
        toBytes E.L (if (c && decide (sv E.c base s DIF = 0)) &&
          decide ((if sv E.c base s Y1 % 2 ≠ pr then sv E.c base s Y2 else sv E.c base s Y1) % 2 = pr) then
            (if sv E.c base s Y1 % 2 ≠ pr then sv E.c base s Y2 else sv E.c base s Y1) else 0)) ∧
      s'.gpr .s0 = word s.mem base 0 ∧ s'.gpr .s1 = word s.mem base 8 ∧ s'.gpr .s2 = word s.mem base 16 ∧
      s'.gpr .ra = word s.mem base 24 ∧ s'.gpr .s3 = word s.mem base 32 ∧
      (∀ r ∈ preserved, r ≠ .s0 → r ≠ .s1 → r ≠ .s2 → r ≠ .s3 → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp := by
  obtain h9 := E.n9
  obtain h1 := E.n1
  obtain hfl := sl_lo E.c FLAG
  obtain hyf := sl_lo E.c YF
  obtain fit : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ 4096 := fun _ hi => sl_top h9 (by omega_using [hi])
  obtain top : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ 2 ^ 64 := fun i hi => Nat.le_trans (fit i hi) (by decide)
  refine WP.seq ?_
  simp only [List.append_assoc]
  -- `y² = rhs`.
  refine WP.block_append (WP.mono (zeroMask_ok hw (n := E.c.n) (a := E.c.sl DIF) (sl8 _ _) (fit DIF (by decide)))
    fun s₁ ⟨r₁, m₁, g₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  refine WP.block_append (WP.mono (E.andFlag_ok hw₁) fun s₂ ⟨f₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  obtain w₂ : ∀ i, i < 44 → wordsVal s₂.mem base (E.c.sl i) E.c.n = sv E.c base s i := fun i hi => by
    rw [O₂.wordsVal (.inl (sl_le _ hi)) (top i (by omega_using [hi])), m₁]
  obtain wd₂ : ∀ i, i < 44 → word s₂.mem base (E.c.sl i) = word s.mem base (E.c.sl i) := fun i hi => by
    obtain hle := sl_le E.c (i := i) (j := FLAG) hi
    obtain ht := top i (by omega_using [hi])
    rw [O₂.word (.inl (by omega_using [hle, h1])) (by omega_using [ht, h1]), m₁]
  -- The root of the first byte's parity.
  refine WP.block_append (WP.mono (E.parMask_ok hw₂ (a := Y1) (by kit_slots E)) fun s₃ ⟨r₃, m₃, g₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rest r₃
  obtain par₂ : (word s₂.mem base (E.c.sl PAR)).toNat % 2 = pr := by rw [wd₂ PAR (by decide), hpr]
  obtain y1₂ : (word s₂.mem base (E.c.sl Y1)).toNat % 2 = sv E.c base s Y1 % 2 := by
    rw [VG.Proof.EcKey.Compressed.slot_parity s₂.mem base (E.c.sl Y1) E.c.n h1]
    exact congrArg (· % 2) (w₂ Y1 (by decide))
  rw [par₂, y1₂] at g₃
  refine WP.block_append (WP.mono (sel_ok (decide (sv E.c base s Y1 % 2 ≠ pr)) E.c.n hw₃ g₃ (o := E.c.sl YF)
    (a := E.c.sl Y1) (b := E.c.sl Y2) (sl8 _ _) (sl8 _ _) (sl8 _ _) (fit YF (by decide)) (fit Y1 (by decide))
    (fit Y2 (by decide)) (.inr (sl_le _ (by decide))) (.inr (sl_le _ (by decide)))) fun s₄ ⟨v₄, r₄, O₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  obtain yf₄ : wordsVal s₄.mem base (E.c.sl YF) E.c.n =
      if sv E.c base s Y1 % 2 ≠ pr then sv E.c base s Y2 else sv E.c base s Y1 := by
    rw [v₄, m₃, w₂ Y1 (by decide), w₂ Y2 (by decide)]
    by_cases h : sv E.c base s Y1 % 2 ≠ pr <;> simp [h]
  generalize hy : (if sv E.c base s Y1 % 2 ≠ pr then sv E.c base s Y2 else sv E.c base s Y1) = y at yf₄
  refine WP.block_append (WP.mono (E.sameMask_ok hw₄ (a := YF) (by kit_slots E)) fun s₅ ⟨r₅, m₅, g₅⟩ => ?_)
  obtain hw₅ := hw₄.of_rest r₅
  obtain par₄ : (word s₄.mem base (E.c.sl PAR)).toNat % 2 = pr := by
    rw [O₄.word (by kit_slots E) (by kit_slots E), m₃, par₂]
  obtain yf₄' : (word s₄.mem base (E.c.sl YF)).toNat % 2 = y % 2 := by
    rw [VG.Proof.EcKey.Compressed.slot_parity s₄.mem base (E.c.sl YF) E.c.n h1, yf₄]
  rw [par₄, yf₄'] at g₅
  refine WP.block_append (WP.mono (E.andFlag_ok hw₅) fun s₆ ⟨f₆, r₆, O₆⟩ => ?_)
  obtain hw₆ := hw₅.of_rest r₆
  rw [← List.append_nil (ldAt .a7 wb (E.c.sl FLAG))]
  refine ldAt_ws hw₆ (d := E.c.sl FLAG) (by kit_slots E) (sl8 _ _) fun s₇ u₇ => WP.block_nil ?_
  obtain hw₇ := hw₆.of_kp (Kp.of_upd u₇)
  generalize hB : ((c && decide (sv E.c base s DIF = 0)) && decide (y % 2 = pr)) = B
  obtain fl₆ : word s₆.mem base (E.c.sl FLAG) = maskOf B := by
    rw [f₆, m₅, O₄.word (by kit_slots E) (by kit_slots E), m₃, f₂, g₁, g₅, m₁, hF, maskOf_and, maskOf_and, ← hB]
  obtain a₇ : s₇.gpr .a7 = maskOf B := by rw [u₇.gpr, fl₆]
  obtain q₇ : s₇.gpr .s2 = out := by
    rw [u₇.other _ (by decide), r₆.gpr _ (by decide), r₅.gpr _ (by decide), r₄.gpr _ (by decide),
      r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2]
  obtain wr₇ : s₇.wr = s.wr := by rw [u₇.wr, r₆.wr, r₅.wr, r₄.wr, r₃.wr, r₂.wr, r₁.wr]
  refine WP.mono (E.pointOutP_ok hw₇ q₇ hfit (by rw [wr₇]; exact hout) hdis a₇ (by rw [u₇.mem]; exact fl₆)
    (xo := CX) (yo := YF) (by decide) (by decide))
    fun s' ⟨a0', b', s0', s1', s2', ra', s3', regs', sp'⟩ => ?_
  have m₇₄ : s₇.mem = s₆.mem := u₇.mem
  obtain w₇ : ∀ d, d + 8 ≤ 40 → word s₇.mem base d = word s.mem base d := fun d hd => by
    rw [m₇₄, O₆.word (.inl (by omega_using [hd, hfl])) (by omega_using [hd]), m₅,
      O₄.word (.inl (by omega_using [hd, hyf])) (by omega_using [hd]), m₃,
      O₂.word (.inl (by omega_using [hd, hfl])) (by omega_using [hd]), m₁]
  obtain cx₇ : sv E.c base s₇ CX = sv E.c base s CX := by
    show wordsVal _ _ _ _ = _
    rw [m₇₄, O₆.wordsVal (.inl (sl_le _ (i := CX) (j := FLAG) (by decide))) (top CX (by decide)), m₅,
      O₄.wordsVal (sl_sep _ (i := CX) (j := YF) (by decide)) (top CX (by decide)), m₃, w₂ CX (by decide)]
  obtain yf₇ : sv E.c base s₇ YF = y := by
    show wordsVal _ _ _ _ = _
    rw [m₇₄, O₆.wordsVal (.inl (sl_le _ (i := YF) (j := FLAG) (by decide))) (top YF (by decide)), m₅, yf₄]
  refine ⟨a0', by rw [b', cx₇, yf₇], by rw [s0', w₇ 0 (by decide)], by rw [s1', w₇ 8 (by decide)],
    by rw [s2', w₇ 16 (by decide)], by rw [ra', w₇ 24 (by decide)], by rw [s3', w₇ 32 (by decide)],
    fun r hr h0 h1 h2' h3' => ?_, by rw [sp', u₇.sp, r₆.sp, r₅.sp, r₄.sp, r₃.sp, r₂.sp, r₁.sp]⟩
  obtain hn : r ∉ [Reg.t0, .t1, .t3, .t4, .a7] := by
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact absurd hr (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rw [regs' r hr h0 h1 h2' h3', u₇.other _ hn.2.2.2.2, r₆.gpr _ (by simp [hn.1]),
    r₅.gpr _ (by simp [hn.1, hn.2.1, hn.2.2.2.2]), r₄.gpr _ (by simp [hn.1, hn.2.1]),
    r₃.gpr _ (by simp [hn.1, hn.2.1, hn.2.2.2.2]), r₂.gpr _ (by simp [hn.1]),
    r₁.gpr _ (by simp [hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2])]

/-! ### The whole decompression, for `p ≡ 3 (mod 4)` -/

/-- The root's power's slots. -/
theorem sqrtLay (c : Cfg) (h1 : 1 ≤ c.n) (h9 : c.n ≤ 9) : PowLayR (Cfg.sqrtP c) c.n := by
  obtain h := rvOwn_cases c.n
  constructor
  all_goals first
    | exact sl8 _ _
    | exact h1
    | (simp only [Cfg.sqrtP, powWx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Cfg.sl, slot, ACC, PT, RHS, ONEP, EXPS, T0, own]; omega_using [h1, h9, h])

theorem par_bit (b : BitVec 8) : (b.setWidth 64 &&& BitVec.ofInt 64 1).toNat % 2 = b.toNat % 2 := by
  revert b; decide

theorem neg_ofNat {p : Nat} [NeZero p] {v : Nat} (hv : v < p) : Fin.ofNat p ((p - v) % p) = -Fin.ofNat p v := by
  apply Fin.ext
  rw [Fin.val_ofNat, Fin.neg_def, Fin.val_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_mod]

/-- `vg_ec_<curve>_decompress_public_key`, as the kit reads and writes its numbers. -/
def decompProg : Prog isa :=
  .seq (.seq (.block (saveCode .a2)) <|
    .seq (E.ldP CX .a1 1) <|
    .seq (.block (Cfg.parCode E.c .a1 ++ Cfg.tagMask .a1 ++ sdAt .a7 wb (E.c.sl FLAG))) <|
    .seq (constsP E.c E.call) (.block (setConst E.c.n (E.c.sl EXPS) ((E.c.C.p + 1) / 4) ++
      ltMask E.c.n (E.c.sl CX) (E.c.sl MP) ++ andFlag E.c))) <|
  .seq (fprog E.c.FP (Cfg.rhsOps E.c)) <|
  .seq (pow (Cfg.sqrtP E.c) E.c.FP) <|
  .seq (fprog E.c.FP (Cfg.rootOps E.c)) <|
  E.dfinP

/-- `vg_ec_<curve>_decompress_public_key`'s postcondition, by register. -/
def DPostC (s s' : State) : Prop :=
  let bs := bytesAt s.mem (s.gpr .a1) (1 + E.L)
  (s'.gpr .a0 = 1 ∧ ∃ Q, Spec.EcKey.matchesCompressedPublicKey E.c.C bs Q ∧
      bytesAt s'.mem (s.gpr .a0) (1 + 2 * E.L) = Spec.EcKey.encodePoint Q) ∨
    (s'.gpr .a0 = 0 ∧ (¬ ∃ Q, Spec.EcKey.matchesCompressedPublicKey E.c.C bs Q) ∧
      bytesAt s'.mem (s.gpr .a0) (1 + 2 * E.L) = List.replicate (1 + 2 * E.L) 0)

/-- Layout facts: slots given by number against the ranges that `rhs`, the power and the root's checks
write, unfolded to arithmetic in the words' count, with its bounds and the place of the field's own working
space. -/
local macro "kit_lay" "[" hs:term,* "]" : tactic => `(tactic| plain_simp_names (
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
    Cfg.rhsOps, List.tail, List.map_cons, List.map_nil, FOp.out, powWx, Cfg.sqrtP, Cfg.sl, slot, MP, ZERO, ONE,
    ONEP, AP, BP, R2P, FLAG, CX, CXM, ACC, PT, PAR, EXPS, RHS, TT, YSQ, DIF, Y1, Y2, YF, T0, T1, T2, T3]
  omega_using [$hs,*]))

/-- `vg_ec_<curve>_decompress_public_key` by register, for `p ≡ 3 (mod 4)`. -/
theorem decompress_ok (h34 : E.c.C.p % 4 = 3) (hL : Law E.c.C) {s : State} (hs : E.DPre s) :
    WP isa E.decompProg s fun s' => abiPreserved s s' ∧ E.DPostC s s' := by
  obtain hp0 : 0 < E.c.C.p := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain hLn := E.Ln
  obtain h9 := E.n9
  obtain h1 : 1 ≤ E.c.n := E.n1
  obtain hplt := E.p_lt
  obtain hown : 64 + 8 * E.c.n * 45 + 8 ≤ own E.c.n := own_ge h9
  obtain top : ∀ i, i < 45 → E.c.sl i + 8 * E.c.n ≤ 2 ^ 64 := fun i hi =>
    Nat.le_trans (sl_top h9 (by omega_using [hi])) (by decide)
  have hs' := hs
  obtain ⟨hrd, hwr, hpo, hpw, how, hfo, hfp, hfs, hal⟩ := hs'
  rw [decompProg]
  refine WP.seq (WP.mono (E.dsetup_ok hs) fun s₁ S => ?_)
  obtain ⟨hw₁, S2, S3, Sregs, Srd, Swr, Ssp, Ssv0, Ssv1, Ssv2, Ssv3, Ssv4, Sx, Spar, Sflag, Scs, Sexps⟩ := S
  generalize hb : s.gpr .a2 = base at hw₁ S3 Ssv0 Ssv1 Ssv2 Ssv3 Ssv4 Sx Spar Sflag Scs Sexps hwr hpw how
  -- `rhs`.
  refine WP.seq (WP.mono (E.rhs_ok hw₁ (E.const_at Scs 10) (E.const_at Scs 5) (E.const_at Scs 11))
    fun s₂ ⟨K₂, U₂, lt₂, v₂⟩ => ?_)
  obtain hw₂ := hw₁.of_kp K₂
  obtain one₂ : sv E.c base s₂ ONEP = 2 ^ (64 * E.c.n) % E.c.C.p := by
    show wordsVal _ _ _ _ = _
    rw [U₂.wordsVal (by kit_lay [h9, h1, hown]) (top ONEP (by decide))]
    exact (E.const_at Scs 4).trans (by
      show 1 * 2 ^ (64 * E.c.n) % E.c.C.p = 2 ^ (64 * E.c.n) % E.c.C.p; rw [Nat.one_mul])
  obtain exps₂ : sv E.c base s₂ EXPS = (E.c.C.p + 1) / 4 := by
    show wordsVal _ _ _ _ = _
    rw [U₂.wordsVal (by kit_lay [h9, h1, hown]) (top EXPS (by decide))]; exact Sexps
  -- The root.
  refine WP.seq (WP.mono (pow_kit (P := Cfg.sqrtP E.c) (F := E.c.FP) E.field_ok E.FPk E.FPm rfl
    (sqrtLay E.c h1 h9) E.unit hw₂ one₂
    (by show sv E.c base s₂ EXPS < 2 ^ (64 * E.c.n); rw [exps₂]; omega_using [hplt]))
    fun s₃ ⟨Kc₃, U₃, lt₃, v₃⟩ => ?_)
  obtain hw₃ := hw₂.of_kc Kc₃
  obtain rhs₃ : sv E.c base s₃ RHS = sv E.c base s₂ RHS :=
    U₃.wordsVal (by kit_lay [h9, h1, hown]) (top RHS (by decide))
  obtain one₃ : sv E.c base s₃ ONE = 1 := by
    show wordsVal _ _ _ _ = _
    rw [U₃.wordsVal (by kit_lay [h9, h1, hown]) (top ONE (by decide)),
      U₂.wordsVal (by kit_lay [h9, h1, hown]) (top ONE (by decide))]; exact E.const_at Scs 3
  obtain zero₃ : sv E.c base s₃ ZERO = 0 := by
    show wordsVal _ _ _ _ = _
    rw [U₃.wordsVal (by kit_lay [h9, h1, hown]) (top ZERO (by decide)),
      U₂.wordsVal (by kit_lay [h9, h1, hown]) (top ZERO (by decide))]; exact E.const_at Scs 2
  -- The root's checks.
  refine WP.seq (WP.mono (E.root_ok hw₃ lt₃ (by rw [rhs₃]; exact lt₂) one₃ zero₃)
    fun s₄ ⟨K₄, U₄, ltd₄, vd₄, lty₄, vy₄, y2₄⟩ => ?_)
  obtain hw₄ := hw₃.of_kp K₄
  obtain U₁₄ := (U₂.trans U₃).trans U₄
  obtain lo : ∀ d, d + 8 ≤ 40 → word s₄.mem base d = word s₁.mem base d := fun d hd =>
    lo_word U₁₄ (by kit_lay [h9, h1, hown]) hd
  obtain hF : word s₄.mem base (E.c.sl FLAG) = maskOf (decide (s.mem (s.gpr .a1) = 2 ∨ s.mem (s.gpr .a1) = 3) &&
      decide (ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) < E.c.C.p)) := by
    rw [U₁₄.word (by kit_lay [h9, h1, hown]) (by kit_slots E)]; exact Sflag
  obtain hpr : (word s₄.mem base (E.c.sl PAR)).toNat % 2 = (s.mem (s.gpr .a1)).toNat % 2 := by
    rw [U₁₄.word (by kit_lay [h9, h1, hown]) (by kit_slots E), Spar, par_bit]
  obtain cx₄ : sv E.c base s₄ CX = ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) := by
    show wordsVal _ _ _ _ = _
    rw [U₁₄.wordsVal (by kit_lay [h9, h1, hown]) (top CX (by decide))]; exact Sx
  obtain h2₄ : s₄.gpr .s2 = s.gpr .a0 := by
    rw [K₄.gpr _ (by decide), Kc₃.gpr _ (by decide) (by decide), K₂.gpr _ (by decide), S2]
  obtain wr₄ : s₄.wr = s.wr := by rw [K₄.wr, Kc₃.wr, K₂.wr, Swr]
  refine WP.mono (E.dfin_ok hw₄ h2₄ hfo (fun i hi => by
      rw [wr₄, hwr]
      exact ⟨_, List.mem_cons_self .., Offset.contains_base (s.gpr .a0) (d := i) (n := 1) (k := 1 + 2 * E.L)
        (by omega_using [hi]) (by omega_using [hi, hLn, h9])⟩) how hF hpr)
    fun s' ⟨a0', b', s0', s1', s2', ra', s3', regs', sp'⟩ => ?_
  -- The registers.
  refine ⟨⟨fun r hr => ?_, by rw [sp', K₄.sp, Kc₃.sp, K₂.sp, Ssp],
    by rw [ra', lo 24 (by decide), Ssv3]⟩, ?_⟩
  · by_cases h0 : r = .s0
    · subst h0; rw [s0', lo 0 (by decide), Ssv0]
    by_cases h1 : r = .s1
    · subst h1; rw [s1', lo 8 (by decide), Ssv1]
    by_cases h2' : r = .s2
    · subst h2'; rw [s2', lo 16 (by decide), Ssv2]
    by_cases h3' : r = .s3
    · subst h3'; rw [s3', lo 32 (by decide), Ssv4]
    rw [regs' r hr h0 h1 h2' h3', K₄.gpr r hr, Kc₃.gpr r hr h1, K₂.gpr r hr, Sregs r h0 h2' h3' hr]
  -- The values.
  have x₁ : sv E.c base s₁ CX = ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) := Sx
  rw [cx₄] at b'
  generalize hx : ofBytes (bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L) = x at x₁ a0' b' hF
  generalize htag : s.mem (s.gpr .a1) = tag at a0' b' hF hpr
  rw [x₁] at v₂
  obtain v₃' : toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₃ ACC) =
      toM E.c.C.p (2 ^ (64 * E.c.n)) (sv E.c base s₂ RHS) ^ ((E.c.C.p + 1) / 4) := by
    have := v₃
    rw [show wordsVal s₂.mem base (Cfg.sqrtP E.c).bits E.c.n = (E.c.C.p + 1) / 4 from exps₂] at this
    exact this
  rw [rhs₃] at vd₄
  generalize hxf : (Fin.ofNat E.c.C.p x : Fe E.c.C) = xf at v₂
  generalize hrhs : xf * xf * xf + Fin.ofNat E.c.C.p E.c.C.a * xf + Fin.ofNat E.c.C.p E.c.C.b = rhsF at v₂
  rw [v₂] at v₃' vd₄
  rw [v₃'] at vy₄ vd₄
  generalize hr : rhsF ^ ((E.c.C.p + 1) / 4) = r at vy₄ vd₄
  obtain hy1 : r.val = sv E.c base s₄ Y1 := by rw [← vy₄, Fin.val_ofNat, Nat.mod_eq_of_lt lty₄]
  generalize hyN : (if sv E.c base s₄ Y1 % 2 ≠ tag.toNat % 2 then sv E.c base s₄ Y2 else sv E.c base s₄ Y1) = yN
    at a0' b'
  obtain hyNlt : yN < E.c.C.p := by
    rw [← hyN]; split
    · rw [y2₄]; exact Nat.mod_lt _ hp0
    · exact lty₄
  obtain hch : VG.Impl.EcKey.Compressed.chooseRoot r (tag.toNat % 2) = Fin.ofNat E.c.C.p yN := by
    unfold VG.Impl.EcKey.Compressed.chooseRoot
    rw [hy1, ← hyN]
    by_cases h : sv E.c base s₄ Y1 % 2 = tag.toNat % 2
    · rw [ite_eq_left h, ite_eq_right (fun h' => h' h), vy₄]
    · rw [ite_eq_right h, ite_eq_left h, y2₄, neg_ofNat lty₄, vy₄]
  obtain hval : (Fin.ofNat E.c.C.p yN : Fe E.c.C).val = yN := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hyNlt]
  obtain hsq : VG.Impl.EcKey.Compressed.chooseRoot r (tag.toNat % 2) *
      VG.Impl.EcKey.Compressed.chooseRoot r (tag.toNat % 2) = r * r := by
    unfold VG.Impl.EcKey.Compressed.chooseRoot; split
    · rfl
    · rw [Lean.Grind.Ring.neg_mul, Lean.Grind.Ring.mul_neg, Lean.Grind.AddCommGroup.neg_neg]
  obtain hdif : sv E.c base s₄ DIF = 0 ↔ r * r = rhsF := by
    rw [← toM_eq_zero_iff E.unit ltd₄, vd₄]
    exact Lean.Grind.AddCommGroup.sub_eq_zero_iff
  -- The specification's decoding.
  obtain hsplit : bytesAt s.mem (s.gpr .a1) (1 + E.L) =
      tag :: bytesAt s.mem (s.gpr .a1 + BitVec.ofNat 64 1) E.L := by
    obtain h1 : bytesAt s.mem (s.gpr .a1) 1 = [tag] := by
      simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, htag]
    rw [VG.Proof.Weierstrass.bytesAt_add, h1]; rfl
  obtain hlen : (bytesAt s.mem (s.gpr .a1) (1 + E.L)).length = E.c.C.len + 1 := by
    rw [VG.Proof.Weierstrass.length_bytesAt, E.len, Nat.add_comm]
  obtain hhd : (bytesAt s.mem (s.gpr .a1) (1 + E.L)).head? = some tag := by rw [hsplit]; rfl
  obtain hxv : ofBytes ((bytesAt s.mem (s.gpr .a1) (1 + E.L)).drop 1) = x := by
    rw [hsplit, List.drop_one, List.tail_cons]; exact hx
  obtain hdec := VG.Proof.EcKey.Compressed.decode_checked_eq (C := E.c.C)
    VG.Impl.EcKey.Compressed.rootThreeModFour hlen hhd hxv
  simp only [] at hdec
  rw [hxf, hrhs, VG.Impl.EcKey.Compressed.rootThreeModFour, VG.Proof.Weierstrass.pow_eq_npow, hr, hch] at hdec
  rw [hch] at hsq
  rw [hval] at hdec
  generalize hB : (((decide (tag = 2 ∨ tag = 3) && decide (x < E.c.C.p)) && decide (sv E.c base s₄ DIF = 0)) &&
    decide (yN % 2 = tag.toNat % 2)) = B at a0' b'
  obtain key : B = true ↔ ((tag = 2 ∨ tag = 3) ∧ x < E.c.C.p) ∧
      (Fin.ofNat E.c.C.p yN * Fin.ofNat E.c.C.p yN = rhsF ∧ yN % 2 = tag.toNat % 2) := by
    rw [← hB, hsq, ← hdif]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  obtain hroot := VG.Proof.Weierstrass.rootFacts_three_mod_four hL h34
  unfold DPostC
  simp only []
  cases B
  · have hn : ¬ (((tag = 2 ∨ tag = 3) ∧ x < E.c.C.p) ∧
        (Fin.ofNat E.c.C.p yN * Fin.ofNat E.c.C.p yN = rhsF ∧ yN % 2 = tag.toNat % 2)) := fun h =>
      Bool.false_ne_true (key.mpr h)
    rw [ite_eq_right hn] at hdec
    refine Or.inr ⟨a0', (VG.Proof.EcKey.Compressed.decode_none_iff hroot _).mp hdec, ?_⟩
    rw [b', ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    exact zeros_eq E.L
  · have hc := key.mp rfl
    rw [ite_eq_left hc] at hdec
    refine Or.inl ⟨a0', _, VG.Proof.EcKey.Compressed.decode_sound hdec, ?_⟩
    rw [b']
    show _ = 4 :: (toBytes E.c.C.len xf.val ++ toBytes E.c.C.len (Fin.ofNat E.c.C.p yN : Fe E.c.C).val)
    rw [E.len, hval, ← hxf, Fin.val_ofNat, Nat.mod_eq_of_lt hc.1.2]
    rfl

end Kit

end VG.Proof.Ecdh.RISCV64
