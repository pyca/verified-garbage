module

-- separate module: the entry and the invariant `XK`, which the later phases' proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.ChainOrder
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsBase
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.XmssDigits
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `xmssPk`: the digits, what holds throughout, and the prologue

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssBase.lean` and `XmssDigits.lean`).
`Xmss.digits` stores the two halves of each of the `n` bytes at `S + oMsg`
(`r19 = S`), high first, to the bytes from `S + oDigits`, summing them in
`r12`; then the three digits of the checksum: the `len` bytes there are the
WOTS⁺ digits of the message (`digits_ok`).

`xmssPk(scratch = r3, idx = r4, sig = r5)` (`Impl/SlhDsa/PPC64LE/Verify.lean`)
saves the return address and the caller's `r19`–`r26` in frame 1, keeps
`scratch`, `idx` and `sig` in `r19`–`r21` and computes the digits of the
message at `oMsg` (`entry_ok`). From then on (`XK0`), it keeps those, the
callee-saved registers it does not use, the stack pointer, the permissions,
`Env`, the saved registers and the digits, and changes memory only in
`changes p S` and the `t4Stack` bytes below the stack pointer; from the
table of the chains in the order of their digits on (`XK`), that table too.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr env_frame regions_scr bytesAt_frame byte_frame
  readW_frame getD_bytesAt at_add)
open VG.Proof.SlhDsa.PPC64LE.ForsPk (wo_add wo_sub wo_and wo_xor wo_li wo_addi wo_subi wo_lsl wo_lsr wo_mov wo_mulN
  copyW wp_flatRange bytesAt_cat lt_bit neg_bit clamp_eq)

/-! ## Bytes -/

theorem writeW8_self (m : Mem) (a : Addr) (v : BitVec 8) : (m.writeW a v) a = v := by
  simp only [Mem.writeW, Mem.write, BitVec.sub_self, BitVec.toNat_zero, show (8 / 8 : Nat) = 1 from rfl,
    Nat.lt_one_iff, ite_true, Nat.mul_zero, BitVec.setWidth_eq]
  exact BitVec.extractLsb'_eq_self

theorem writeW8_other (m : Mem) {a x : Addr} (v : BitVec 8) (h : x ≠ a) : (m.writeW a v) x = m x := by
  refine Mem.write_apply fun h' => h ?_
  have : (x - a).toNat = 0 := by simp only [show (8 / 8 : Nat) = 1 from rfl] at h'; omega
  have e : x - a = 0 := BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  rw [← BitVec.sub_add_cancel x a, e]; simp

theorem at_ne (S : Addr) {a c : Nat} (ha : a < 65536) (hc : c < 65536) (h : a ≠ c) : at' S a ≠ at' S c :=
  Offset.add_ofNat_ne S (by omega) (by omega) h

theorem setw8 (v : Nat) : (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd v (by decide)

theorem shr_ofNat (v k : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v >>> k : BitVec 64) = BitVec.ofNat 64 (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem and15 (v : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v &&& BitVec.ofNat 64 15) = BitVec.ofNat 64 (v % 16) := by
  rw [show (BitVec.ofNat 64 15 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem sub_ofNat' {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable {p : Params}

/-! ## What holds throughout -/

/-- The registers the code saves in frame 1, in its slots. -/
abbrev xsaved : List Reg := Impl.SlhDsa.PPC64LE.Verify.xsaved

/-- Slot `i` of frame 1 as the prologue fills it: the registers `xsaved`, then the return address. -/
def svX (σ : State) (i : Nat) : BitVec 64 := if i < 9 then σ.gpr (xsaved.getD i .r19) else σ.lr

/-- The callee-saved registers `xmssPk` does not use, which it keeps. -/
abbrev xKR : List Reg := [.r2, .r14, .r15, .r16, .r17, .r18, .r28, .r29, .r30, .r31]

theorem xpro_eq : Impl.SlhDsa.PPC64LE.Verify.xpro =
    Impl.SlhDsa.PPC64LE.saveRegsAt 1152 .r3 xsaved ++
      ([.addi .r19 .r3 0, .addi .r20 .r4 0, .addi .r21 .r5 0, .addi .r27 .r6 0] : List Instr) :=
  rfl

theorem xsaved_get : ∀ i (h : i < 9), xsaved[i]'h = xsaved.getD i .r19 := by decide

/-- What holds throughout `xmssPk` from the digits on, from its entry state
`σ`, with `scratch` at `S`, the signature at `sig`, and the digits `D`. -/
structure XK0 (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (t : State) : Prop where
  r19 : t.gpr .r19 = S
  r20 : t.gpr .r20 = σ.gpr .r4
  r21 : t.gpr .r21 = sig
  r27 : t.gpr .r27 = σ.gpr .r6
  kept : ∀ r ∈ xKR, t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  env : Env p t.mem S pk a
  saved : ∀ i < 10, t.mem.readW (at' S (1152 + 8 * i)) 64 = svX σ i
  dig : ∀ i < p.len, digitAt t.mem S i = D.getD i 0
  frame : Frame (changes p S ++ [below σ.sp t4Stack]) σ.mem t.mem
  sp_le : t4Stack ≤ σ.sp.toNat
  stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩

/-- The chains in the order of the digits `D`. -/
def permL (p : Params) (D : List Nat) : List Nat := sortedBelow p.len (fun c => D.getD c 0) 16

/-- The table at `oPerm` holds `L` followed by a copy of its last byte. -/
def PermOk (m : Mem) (S : Addr) (L : List Nat) : Prop :=
  ∀ i ≤ L.length, m (at' S (Impl.SlhDsa.PPC64LE.Verify.oPerm + i)) =
    BitVec.ofNat 8 (L.getD (min i (L.length - 1)) 0)

/-- What holds throughout `xmssPk` from the table on: `XK0`, the table of the
chains in the order of the digits, which are below 16. -/
structure XK (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (t : State) : Prop
    extends XK0 p σ S sig pk a D t where
  tbl : PermOk t.mem S (permL p D)
  dlt : ∀ i < p.len, D.getD i 0 < 16

theorem XK.spLe {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} (hx : XK p σ S sig pk a D t) :
    t4Stack ≤ t.sp.toNat := by rw [hx.sp]; exact hx.sp_le

theorem XK.stkS {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} (hx : XK p σ S sig pk a D t) :
    (below t.sp t4Stack).Disjoint ⟨S, 65536⟩ := by rw [hx.sp]; exact hx.stk

/-- The saved slots past a frame apart from them. -/
theorem savedX_frame {σ : State} {S : Addr} {m m' : Mem} {rs : List Region}
    (h : ∀ i < 10, m.readW (at' S (1152 + 8 * i)) 64 = svX σ i) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S 1152, 80⟩ r) :
    ∀ i < 10, m'.readW (at' S (1152 + 8 * i)) 64 = svX σ i := fun i hi => by
  rw [readW_frame hf fun r hr => (hd r hr).sub_left (by
      rw [← TreeBase.at_add]; exact Offset.sub_base _ (by omega)), h i hi]

/-- The prologue and the digits. -/
theorem entry_ok (hz : Sz p) {σ : State} {S : Addr} (hS : σ.gpr .r3 = S)
    (hR : Regions σ S [⟨σ.gpr .r5, p.xmssSigLen⟩] ⟨S, 0⟩) {pk a : List Byte} (hE : Env p σ.mem S pk a) :
    WP isa (.seq (.block Impl.SlhDsa.PPC64LE.Verify.xpro) (.seq (Impl.SlhDsa.PPC64LE.Xmss.digits ⟨p.n, p.len⟩)
      (.block ([.li .r22 0] : List Instr)))) σ fun t =>
      XK0 p σ S (σ.gpr .r5) pk a (wotsDigits p (bytesAt σ.mem (at' S Layout.oMsg) p.n)) t ∧
        t.gpr .r22 = BitVec.ofNat 64 0 := by
  have hn32 := hz.n32
  have hl := hz.len
  have eD : Layout.oDigits = 1856 := rfl
  have eM : Layout.oMsg = 1984 := rfl
  have hwS := regions_scr hR
  refine WP.seq ?_
  rw [xpro_eq]
  refine saveRegsAt_ok (b := .r3) (o := 1152) (rs := xsaved) (by decide) ⟨by decide, by decide⟩ (by decide)
    (by rw [hS]; exact in_scr hwS (by decide)) fun t₀ k₀ lr₀ sv₀ f₀ => ?_
  rw [hS] at lr₀ sv₀ f₀
  have hf₁ : Frame [⟨at' S 1152, 80⟩] σ.mem t₀.mem := f₀
  have hsv : ∀ i < 10, t₀.mem.readW (at' S (1152 + 8 * i)) 64 = svX σ i := fun i hi => by
    by_cases h9 : i < 9
    · rw [sv₀ i h9, svX, ite_eq_left h9, xsaved_get i h9]
    · have : i = 9 := by omega
      subst this; rw [svX, ite_eq_right (by decide)]; exact lr₀
  refine wo_addi (by decide) (by decide) fun t₁ o₁ e₁ => wo_addi (by decide) (by decide) fun t₂ o₂ e₂ =>
    wo_addi (by decide) (by decide) fun t₃' o₃' e₃' => wo_addi (by decide) (by decide) fun t₃ o₃ e₃'' => ?_
  have h19 : t₃.gpr .r19 = S := by
    rw [o₃.vg .r19, o₃'.vg .r19, o₂.vg .r19, e₁, BitVec.add_zero, k₀.vg .r3]; exact hS
  have h27 : t₃.gpr .r27 = σ.gpr .r6 := by
    rw [e₃'', BitVec.add_zero, o₃'.vg .r6, o₂.vg .r6, o₁.vg .r6, k₀.vg .r6]
  have hm₃ : t₃.mem = t₀.mem := by rw [o₃.mem, o₃'.mem, o₂.mem, o₁.mem]
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ t₃.wr := by rw [o₃.wr, o₃'.wr, o₂.wr, o₁.wr, k₀.wr]; exact hwS
  refine WP.block_nil (WP.seq (WP.mono (Xmss.digits_ok hz h19 hw₃) fun t₄ ⟨hdig, hfd, hg₄, hsp₄, hrd₄, hwr₄⟩ => ?_))
  refine wo_li (by decide) fun t₅ o₅ e₅ => WP.block_nil ?_
  rw [hm₃] at hdig hfd
  have hm₅ : t₅.mem = t₄.mem := o₅.mem
  have hd₁ : ∀ {o l : Nat}, (o + l ≤ 1152 ∨ 1232 ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S 1152, 80⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by omega)
  have hd₂ : ∀ {o l : Nat}, (o + l ≤ Layout.oDigits ∨ Layout.oDigits + p.len ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oDigits, p.len⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S h₁ h₂ (by rw [eD, hl]; omega)
  have hM : bytesAt t₀.mem (at' S Layout.oMsg) p.n = bytesAt σ.mem (at' S Layout.oMsg) p.n :=
    bytesAt_frame hf₁ (hd₁ (by rw [eM]; omega) (by rw [eM]; omega)) (by omega)
  have hF : Frame ([(⟨at' S 1152, 80⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩]) σ.mem t₅.mem := by
    rw [hm₅]
    exact (hf₁.mono fun r hr => List.mem_append_left _ hr).trans (hfd.mono fun r hr => List.mem_append_right _ hr)
  have hkeep : ∀ {o l : Nat}, (1232 ≤ o ∧ o + l ≤ Layout.oDigits) ∨ (Layout.oDigits + p.len ≤ o ∧ o + l ≤ 65536) →
      ∀ r ∈ [(⟨at' S 1152, 80⟩ : Region)] ++ [⟨at' S Layout.oDigits, p.len⟩], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l ho r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hd₁ (by omega) (by rw [eD] at ho; omega) r hr
    · exact hd₂ (by omega) (by rw [eD] at ho; omega) r hr
  have nk : ∀ r ∈ xKR, r ∉ [Reg.r22] ∧ Xmss.DRegs r ∧ r ∉ [Reg.r27] ∧ r ∉ [Reg.r21] ∧ r ∉ [Reg.r20] ∧
      r ∉ [Reg.r19] ∧ r ∉ [Reg.r0] := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR.sp_le, hR.stk_scr⟩, ?_⟩
  · rw [o₅.vg .r19, hg₄ _ (by decide), h19]
  · rw [o₅.vg .r20, hg₄ _ (by decide), o₃.vg .r20, o₃'.vg .r20, e₂, BitVec.add_zero, o₁.vg .r4, k₀.vg .r4]
  · rw [o₅.vg .r21, hg₄ _ (by decide), o₃.vg .r21, e₃', BitVec.add_zero, o₂.vg .r5, o₁.vg .r5, k₀.vg .r5]
  · rw [o₅.vg .r27, hg₄ _ (by decide), h27]
  · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := nk r hr
    rw [o₅.gpr r n₁, hg₄ r n₂, o₃.gpr r n₃, o₃'.gpr r n₄, o₂.gpr r n₅, o₁.gpr r n₆, k₀.gpr r n₇]
  · rw [o₅.sp, hsp₄, o₃.sp, o₃'.sp, o₂.sp, o₁.sp, k₀.sp]
  · rw [o₅.rd, hrd₄, o₃.rd, o₃'.rd, o₂.rd, o₁.rd, k₀.rd]
  · rw [o₅.wr, hwr₄, o₃.wr, o₃'.wr, o₂.wr, o₁.wr, k₀.wr]
  · exact env_frame hn32 hE hF fun ho₁ ho₂ => hkeep (.inr ⟨by rw [eD, hl]; simp only [tabOff] at ho₁; omega,
      by simp only [Layout.oN] at ho₂; omega⟩)
  · rw [hm₅]
    exact savedX_frame hsv hfd fun r hr => hd₂ (by rw [eD]; omega) (by omega) r hr
  · intro i hi; simp only [digitAt]; rw [hm₅]; rw [← hM]; exact hdig i hi
  · refine hF.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, List.mem_append_left _ (by simp [changes]),
        Offset.sub S (by simp [Layout.oVars]) (by simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oDigits, 128⟩, List.mem_append_left _ (by simp [changes]),
        Region.sub_prefix (by rw [hl]; omega)⟩
  · rw [e₅]

end VG.Proof.SlhDsa.PPC64LE.XmssPk
