module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Message
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.Sign
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.SignCT
public import VerifiedGarbage.Proof.Sha3.PPC64LE.PiecesCT
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Proof.Ed25519.PPC64LE.Whole.Common
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.MlDsa.Message.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.Message
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.MlDsa.Message.Common
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.SignCT
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.PiecesCT

/-!
# ML-DSA on PPC64LE, `verify_message_cached`: correctness

As signing (`Sign.lean`), with `sig` in `r8` and `scratch` in `r9`: from a
state satisfying `MCPre` (`MVPre`, and `tr = H(pk, 64)` at `tr`, in `r10`),
`verifyMessageCached n f p` returns 2 if the context string is longer than
255 bytes; otherwise it saves our caller's registers in the 1 KiB at `E`
(`MV1`), computes `μ` of the formatted message from the cached `tr`, kept in
`r28` (`cachedHash_ok`, `MV3`), as signing does from `sk`, and calls the
verification function on `μ` `f`, whose result is the result
(`verifyMessageCached_wp`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Message

open VG VG.PPC64LE VG.Proof.X25519.PPC64LE
open VG.Impl.MlDsa.PPC64LE.Message
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Impl.Ed25519.PPC64LE.Whole (saveRegs restoreRegs slots)
open VG.Proof.Ed25519.PPC64LE.Whole (Inv slotArea restore_ok restoreList)
open VG.Impl.Sha3.PPC64LE.Pieces (Piece Len hash)
open VG.Proof.Sha3.PPC64LE.Pieces (Kept PieceOk KEnv kW hash_ok)
open VG.Proof.MlDsa.PPC64LE.KeyGen (Callee)
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The invariant -/

/-- What the registers hold: the arguments, and `E`. -/
def verifyV (p : Params) (q : KeyForm) (s : State) : Reg → BitVec 64
  | .r22 => s.gpr .r3 | .r23 => s.gpr .r4 | .r24 => s.gpr .r5 | .r25 => s.gpr .r6 | .r26 => s.gpr .r7
  | .r27 => s.gpr .r8 | .r28 => s.gpr .r10 | .r29 => s.gpr .r9 | .r30 => eAt (verifyWords p q) (s.gpr .r9) | _ => 0

/-- What the body may write. -/
abbrev vW (p : Params) (q : KeyForm) (STK : Nat) (s : State) : List Region := [vscrR p q s, below s.sp STK]

abbrev VInv (p : Params) (q : KeyForm) (STK : Nat) (s : State) : State → Prop :=
  Inv s (eAt (verifyWords p q) (s.gpr .r9)) oSV cachedRegs (verifyV p q s) (vW p q STK s)

theorem vRegs_pres : ∀ r ∈ cachedRegs, r ∈ preserved := by decide

/-- The slots of `cachedRegs` end before `oSV + 80`. -/
theorem vRegs_len : 8 * (cachedRegs.length + 1) ≤ 80 := by decide

section
variable {p : Params} {q : KeyForm} {STK : Nat} {s : State} (hF : MFacts p) (hp : MVPre p q STK s) (h48 : 48 ≤ STK)

theorem v_e {t : State} (h : VInv p q STK s t) : t.gpr .r30 = eAt (verifyWords p q) (s.gpr .r9) :=
  h.regs _ (by decide)

theorem vslot_end : oSV + 8 * (cachedRegs.length + 1) ≤ 1024 := by decide

theorem vslot_sub : Region.Sub (slotArea (eAt (verifyWords p q) (s.gpr .r9)) oSV cachedRegs) (vscrR p q s) :=
  e_sub vslot_end

theorem vslot_e {d n : Nat} (h : d + n ≤ oSV ∨ oSV + 80 ≤ d) (h₁ : d + n ≤ 1024) :
    (slotArea (eAt (verifyWords p q) (s.gpr .r9)) oSV cachedRegs).Disjoint ⟨eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 d, n⟩ :=
  e_e (h.symm.imp (fun h' => by have := vRegs_len; omega_arith) id) vslot_end h₁

theorem vslot_e0 {n : Nat} (h : n ≤ oSV) :
    (slotArea (eAt (verifyWords p q) (s.gpr .r9)) oSV cachedRegs).Disjoint ⟨eAt (verifyWords p q) (s.gpr .r9), n⟩ :=
  (e_e0 h vslot_end).symm

include hF in
theorem vslot_w :
    (slotArea (eAt (verifyWords p q) (s.gpr .r9)) oSV cachedRegs).Disjoint ⟨s.gpr .r9, verifyWords p q * 8⟩ :=
  (e_w (hF.ev q) vslot_end).symm

include hp h48 in
theorem vbelow48 : Region.Sub (below s.sp 48) (below s.sp STK) := below_sub h48 (by have := hp.stk; omega_arith)

include hp h48 in
theorem vslot_b : (slotArea (eAt (verifyWords p q) (s.gpr .r9)) oSV cachedRegs).Disjoint (below s.sp 48) :=
  (hp.bx.symm.sub_left vslot_sub).sub_right (vbelow48 hp h48)

include hF hp in
theorem ve_in {t : State} (hw : t.wr = s.wr) {d n : Nat} (h : d + n ≤ 1024) :
    InRegions t.wr (eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 d) n := by
  rw [hw, hp.wr, e_add]
  exact in_base List.mem_cons_self (by rw [vsw]; omega_arith) (by have := hF.ev q; omega_arith)

include hp in
theorem ve_cov {t : State} (hw : t.wr = s.wr) {d n : Nat} (h : d + n ≤ 1024) :
    PPC64LE.Covers [⟨eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 d, n⟩] t.wr := by
  rw [hw, hp.wr]
  refine Covers.of_sub fun r hr => ?_
  rw [List.mem_singleton.mp hr]
  exact ⟨vscrR p q s, List.mem_cons_self, oE (verifyWords p q) + d, e_add _ _ _, by simp only [vsw p q]; omega_arith⟩

include hp in
theorem ve_cov0 {t : State} (hw : t.wr = s.wr) {n : Nat} (h : n ≤ 1024) :
    PPC64LE.Covers [⟨eAt (verifyWords p q) (s.gpr .r9), n⟩] t.wr := by
  have := ve_cov hp hw (d := 0) (n := n) (by omega_arith)
  rwa [BitVec.add_zero] at this

/-- The inputs, while the body runs: none of them is in `vW`. -/
theorem v_keep {t : State} (h : VInv p q STK s t) {R : Region} (hn : R.len < 2 ^ 64)
    (hc : R.Disjoint (vscrR p q s)) (hb : (below s.sp STK).Disjoint R) :
    bytesAt t.mem R.base R.len = bytesAt s.mem R.base R.len := by
  refine Proof.Sha3.PPC64LE.Pieces.bytes_keep h.frame hn fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hc
  · exact hb.symm

end

/-! ## The setup -/

/-- After the setup: the invariant, and `0 ‖ ctx_len` at `oHdr(E)`. -/
structure MV1 (p : Params) (q : KeyForm) (STK : Nat) (s t : State) : Prop where
  inv : VInv p q STK s t
  hdr : bytesAt t.mem (eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oHdr) 2 = [0, BitVec.ofNat 8 (s.gpr .r7).toNat]

/-! ## `tr` and `μ` -/

/-- The public key. -/
abbrev pkB (p : Params) (s : State) : List Byte := bytesAt s.mem (s.gpr .r3) p.pkLen

/-- The signature. -/
abbrev vsigB (p : Params) (s : State) : List Byte := bytesAt s.mem (s.gpr .r8) p.sigLen

/-- What a hash keeps of the invariant. -/
theorem vinv_hash {p : Params} {q : KeyForm} {STK : Nat} {s t t' : State} (hp : MVPre p q STK s) (h48 : 48 ≤ STK)
    (hi : VInv p q STK s t)
    (k : Kept ([⟨eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU, 64⟩] ++ kW 840 (eAt (verifyWords p q) (s.gpr .r9)) t.sp) t t') :
    VInv p q STK s t' := by
  have hsp : t.sp = s.sp := hi.sp
  refine inv_kept hi vRegs_pres k (fun r hr => ?_) fun r hr => ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨vscrR p q s, by simp, e_sub (by decide)⟩
    · exact ⟨vscrR p q s, by simp, e_sub0 (by decide)⟩
    · exact ⟨below s.sp STK, by simp, by rw [hsp]; exact vbelow48 hp h48⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact vslot_e (.inl (by decide)) (by decide)
    · exact vslot_e0 (by decide)
    · rw [hsp]; exact vslot_b hp h48

/-- After `μ`: the invariant, and `μ` at `oMU(E)`. -/
structure MV3 (p : Params) (q : KeyForm) (STK : Nat) (s t : State) : Prop where
  inv : VInv p q STK s t
  mu : bytesAt t.mem (eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU) 64 = messageRep (pkTr (pkB p s)) (fmtB s)

section
variable {p : Params} {q : KeyForm} {STK : Nat} {s t : State} (hF : MFacts p) (hp : MVPre p q STK s) (h48 : 48 ≤ STK)
include hF hp h48

omit hF in
theorem vke (hi : VInv p q STK s t) : KEnv 840 (eAt (verifyWords p q) (s.gpr .r9)) t :=
  ⟨by decide, ve_cov0 hp hi.wr (by decide), by rw [hi.sp]; have := hp.stk; omega_arith,
    by rw [hi.sp]; exact (hp.bx.sub_left (vbelow48 hp h48)).sub_right (e_sub0 (by decide))⟩

omit hF in
/-- The pieces of the formatted message. -/
theorem fmt_ins (hi : VInv p q STK s t) :
    ∀ c ∈ fmtPieces, PieceOk 840 (eAt (verifyWords p q) (s.gpr .r9)) t c := by
  obtain g23 : t.gpr .r23 = s.gpr .r4 := hi.regs _ (by decide)
  obtain g24 : t.gpr .r24 = s.gpr .r5 := hi.regs _ (by decide)
  obtain g25 : t.gpr .r25 = s.gpr .r6 := hi.regs _ (by decide)
  obtain g26 : t.gpr .r26 = s.gpr .r7 := hi.regs _ (by decide)
  obtain g30 := v_e hi
  have hsp : t.sp = s.sp := hi.sp
  obtain b48 := vbelow48 hp h48
  obtain eS := e_sub0 (W := verifyWords p q) (x := s.gpr .r9) (n := 840) (by decide)
  obtain cr : ∀ R ∈ [pkR p q s, msgR s, ctxR s, vsigR p s], PPC64LE.Covers [R] (t.rd ++ t.wr) := fun R hR => by
    rw [hi.rd]; exact cov_rd fun a n ⟨r, hr, hc⟩ => ⟨r, by rw [List.mem_singleton.mp hr]; exact hp.rd _ hR, hc⟩
  intro c hq
  simp only [fmtPieces, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact pieceOk_of (R := ⟨eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oHdr, 2⟩)
      (by simp only [Piece.R, Piece.addr, Len.val, g30]) (by decide) (by decide) (show 2 < 2 ^ 15 by decide)
      (Proof.Sha3.PPC64LE.Pieces.cov_right (ve_cov hp hi.wr (by decide))) (e_e0 (by decide) (by decide)).symm
      (by rw [hsp]; exact (hp.bx.sub_left b48).sub_right (e_sub (by decide)))
  · exact pieceOk_of (R := ctxR s) (by simp only [Piece.R, Piece.addr, Len.val, g25, g26, BitVec.add_zero])
      (by decide) (by decide) (show Reg.r26 ∈ preserved by decide) (cr _ (by simp))
      (hp.cc.sub_right eS) (by rw [hsp]; exact hp.bc.sub_left b48)
  · exact pieceOk_of (R := msgR s) (by simp only [Piece.R, Piece.addr, Len.val, g23, g24, BitVec.add_zero])
      (by decide) (by decide) (show Reg.r24 ∈ preserved by decide) (cr _ (by simp))
      (hp.mc.sub_right eS) (by rw [hsp]; exact hp.bm.sub_left b48)

omit hF in
omit hF in
theorem muHash_ins {tr : Piece} (hi : VInv p q STK s t) (htr : PieceOk 840 (eAt (verifyWords p q) (s.gpr .r9)) t tr) :
    ∀ c ∈ tr :: fmtPieces, PieceOk 840 (eAt (verifyWords p q) (s.gpr .r9)) t c := fun c hq =>
  (List.mem_cons.mp hq).elim (fun e => e ▸ htr) (fmt_ins hp h48 hi c)

omit hF in
/-- `μ` from the 64 bytes of the piece `tr`, which hold `tr = H(pk, 64)`. -/
theorem muHash_ok {tr : Piece} (hi : VInv p q STK s t)
    (hhdr : bytesAt t.mem (eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oHdr) 2 = [0, BitVec.ofNat 8 (s.gpr .r7).toNat])
    (htr : PieceOk 840 (eAt (verifyWords p q) (s.gpr .r9)) t tr) (hb : tr.bytes t.mem t.gpr = pkTr (pkB p s)) :
    WP isa (muHash tr) t (MV3 p q STK s) := by
  obtain g23 : t.gpr .r23 = s.gpr .r4 := hi.regs _ (by decide)
  obtain g24 : t.gpr .r24 = s.gpr .r5 := hi.regs _ (by decide)
  obtain g25 : t.gpr .r25 = s.gpr .r6 := hi.regs _ (by decide)
  obtain g26 : t.gpr .r26 = s.gpr .r7 := hi.regs _ (by decide)
  obtain g30 := v_e hi
  have hsp : t.sp = s.sp := hi.sp
  obtain b48 := vbelow48 hp h48
  obtain hin := muHash_ins hp h48 hi htr
  unfold muHash
  refine WP.mono (hash_ok (N := 840) (n := 64) (o := oMU) (out := eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU)
    (by decide) (by decide) (by decide) (by decide) g30 (by rw [g30]) (vke hp h48 hi) (by simp) hin
    (ve_cov hp hi.wr (by decide)) (e_e0 (by decide) (by decide)).symm
    (by rw [hsp]; exact (hp.bx.sub_left b48).sub_right (e_sub (by decide)))) fun t' ⟨k', d'⟩ => ⟨?_, ?_⟩
  · exact vinv_hash hp h48 hi k'
  · rw [d']
    obtain kc : bytesAt t.mem (s.gpr .r6) (s.gpr .r7).toNat = ctxB s :=
      v_keep hi (R := ctxR s) (BitVec.isLt _) hp.cc hp.bc
    obtain km : bytesAt t.mem (s.gpr .r4) (s.gpr .r5).toNat = msgB s :=
      v_keep hi (R := msgR s) (BitVec.isLt _) hp.mc hp.bm
    simp only [List.map_cons, hb]
    simp only [fmtPieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      Piece.bytes, Piece.addr, Len.val, g23, g24, g25, g26, g30, BitVec.add_zero]
    rw [hhdr, kc, km]
    simp only [messageRep, H, List.append_assoc]

omit hF in
end

/-! ## The call of the verification function on `μ` -/

/-- The arguments of the call. -/
abbrev verifyArgs : List Instr := [mov .r3 .r22, .addi .r4 .r30 oMU, mov .r5 .r27, mov .r6 .r29]

theorem args4_ok {t : State} {a b c d : Reg} {i j k l : Nat} (ha : a ≠ .r0) (hb : b ≠ .r0) (hc : c ≠ .r0)
    (hd : d ≠ .r0) (hi : i < 2 ^ 15) (hj : j < 2 ^ 15) (hk : k < 2 ^ 15) (hl : l < 2 ^ 15)
    (hs : ∀ x ∈ [b, c, d], x ∈ preserved) {Q : State → Prop}
    (K : ∀ u, u.mem = t.mem → u.rd = t.rd → u.wr = t.wr → u.sp = t.sp → (∀ r ∈ preserved, u.gpr r = t.gpr r) →
      u.gpr .r3 = t.gpr a + BitVec.ofNat 64 i →
      u.gpr .r4 = t.gpr b + BitVec.ofNat 64 j → u.gpr .r5 = t.gpr c + BitVec.ofNat 64 k →
      u.gpr .r6 = t.gpr d + BitVec.ofNat 64 l → Q u) :
    WP isa (.block [.addi .r3 a i, .addi .r4 b j, .addi .r5 c k, .addi .r6 d l]) t Q := by
  obtain pb := Ed25519.PPC64LE.Whole.pres_args (hs b (by simp))
  obtain pc := Ed25519.PPC64LE.Whole.pres_args (hs c (by simp))
  obtain pd := Ed25519.PPC64LE.Whole.pres_args (hs d (by simp))
  exact wp_addi ha hi fun u₁ h₁ => wp_addi hb hj fun u₂ h₂ => wp_addi hc hk fun u₃ h₃ =>
    wp_addi hd hl fun u₄ h₄ => WP.block_nil <|
    K u₄ (by rw [h₄.mem, h₃.mem, h₂.mem, h₁.mem]) (by rw [h₄.rd, h₃.rd, h₂.rd, h₁.rd])
      (by rw [h₄.wr, h₃.wr, h₂.wr, h₁.wr]) (by rw [h₄.sp, h₃.sp, h₂.sp, h₁.sp]) (fun r hr => by
        obtain ⟨p3, p4, p5, p6, -⟩ := Ed25519.PPC64LE.Whole.pres_args hr
        rw [h₄.other _ p6, h₃.other _ p5, h₂.other _ p4, h₁.other _ p3])
      (by rw [h₄.other _ (by decide), h₃.other _ (by decide), h₂.other _ (by decide), h₁.gpr])
      (by rw [h₄.other _ (by decide), h₃.other _ (by decide), h₂.gpr, h₁.other _ pb.1])
      (by rw [h₄.other _ (by decide), h₃.gpr, h₂.other _ pc.2.1, h₁.other _ pc.1])
      (by rw [h₄.gpr, h₃.other _ pd.2.2.1, h₂.other _ pd.2.1, h₁.other _ pd.1])

/-- What the verification function on `μ` returns. -/
abbrev vres (p : Params) (s : State) (r : BitVec 32) : Prop :=
  let v := fun b => verifyMu p b (pkB p s) (messageRep (pkTr (pkB p s)) (fmtB s)) (vsigB p s)
  (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true)

/-- After the arguments of the call: `μ`, and the arguments in `r3`–`r6`. -/
structure VA (p : Params) (q : KeyForm) (STK : Nat) (s u : State) : Prop where
  ms : MV3 p q STK s u
  r3 : u.gpr .r3 = s.gpr .r3
  r4 : u.gpr .r4 = eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU
  r5 : u.gpr .r5 = s.gpr .r8
  r6 : u.gpr .r6 = s.gpr .r9

theorem verifyArgs_ok {p : Params} {q : KeyForm} {STK : Nat} {s t : State} (h : MV3 p q STK s t) :
    WP isa (.block verifyArgs) t (VA p q STK s) := by
  have hi := h.inv
  obtain g22 : t.gpr .r22 = s.gpr .r3 := hi.regs _ (by decide)
  obtain g27 : t.gpr .r27 = s.gpr .r8 := hi.regs _ (by decide)
  obtain g29 : t.gpr .r29 = s.gpr .r9 := hi.regs _ (by decide)
  obtain g30 := v_e hi
  unfold verifyArgs mov
  refine args4_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun u um urd' uwr' usp' upres a3 a4 a5 a6 =>
    ⟨⟨hi.step vRegs_pres urd' uwr' usp' upres (by rw [um]; exact Frame.refl _ _)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil), by rw [um]; exact h.mu⟩,
      ?_, ?_, ?_, ?_⟩
  · rw [a3, g22, BitVec.add_zero]
  · rw [a4, g30]
  · rw [a5, g27, BitVec.add_zero]
  · rw [a6, g29, BitVec.add_zero]

/-- What the verification function on `μ` reads and writes. -/
abbrev vRd (p : Params) (q : KeyForm) (s : State) : List Region :=
  [pkR p q s, ⟨eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU, 64⟩, vsigR p s]
abbrev vWr (p : Params) (q : KeyForm) (s : State) : List Region := [⟨s.gpr .r9, verifyWords p q * 8⟩]

/-- The call's precondition, and its regions. -/
theorem verifyCall_pre {p : Params} {q : KeyForm} {STK stk : Nat} {s u : State} (hF : MFacts p) (hp : MVPre p q STK s)
    (hstk : stk ≤ STK) (h : VA p q STK s u) (hx : PublicHolds p q s.mem (s.gpr .r3)) :
    (verifyK p q PPC64LE.abi stk).pre (u.callEntry.withRegions (vRd p q s) (vWr p q s)) ∧
      PPC64LE.Covers (vRd p q s ++ vWr p q s) (u.rd ++ u.wr) ∧ PPC64LE.Covers (vWr p q s) u.wr := by
  have iu := h.ms.inv
  have hstkS : STK ≤ s.sp.toNat := hp.stk
  have hE := hF.ev q
  have fx := hp.fx
  rw [vsw] at fx
  obtain hsw : verifyWords p q * 8 ≤ oE (verifyWords p q) := by simp only [oE]; omega_arith
  have usp : u.sp = s.sp := iu.sp
  have urd : u.rd = s.rd := iu.rd
  have uwr : u.wr = s.wr := iu.wr
  obtain bs : Region.Sub (below s.sp stk) (below s.sp STK) := below_sub (by omega_arith) (by omega_arith)
  obtain muS : Region.Sub ⟨eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU, 64⟩ (vscrR p q s) := e_sub (by decide)
  obtain muW : Region.Disjoint ⟨s.gpr .r9, verifyWords p q * 8⟩ ⟨eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU, 64⟩ :=
    e_w (hF.ev q) (by decide)
  obtain muF : (eAt (verifyWords p q) (s.gpr .r9) + BitVec.ofNat 64 oMU).toNat + 64 ≤ 2 ^ 64 := e_fit hp.fx (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · refine verify_pre ((ce_gpr _ _ _ (by decide)).trans h.r3) ((ce_gpr _ _ _ (by decide)).trans h.r4)
      ((ce_gpr _ _ _ (by decide)).trans h.r5) ((ce_gpr _ _ _ (by decide)).trans h.r6) rfl rfl
      (by simp only [State.withRegions_sp, State.callEntry_sp, usp]; omega_arith)
      (hp.kc.sub_right w_sub) muW.symm (hp.gc.sub_right w_sub) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp.fk muF hp.fg (by omega_arith)
      (by
        simp only [State.withRegions_mem, State.callEntry_mem]
        exact PublicHolds.congr (v_keep iu (hF.klv q) hp.kc hp.bk) hx)
    all_goals simp only [State.withRegions_sp, State.callEntry_sp, usp]
    · exact hp.bk.sub_left bs
    · exact (hp.bx.sub_left bs).sub_right muS
    · exact hp.bg.sub_left bs
    · exact (hp.bx.sub_left bs).sub_right w_sub
    · exact hp.lk
    · exact hp.lx.sub_right muS
    · exact hp.lg
    · exact hp.lx.sub_right w_sub
  · rw [urd, uwr, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨pkR p q s, List.mem_append_left _ (hp.rd _ (by simp)), 0, by simp, by simp⟩
    · exact ⟨vscrR p q s, by simp, oE (verifyWords p q) + oMU, e_add _ _ _, e_len (verifyWords p q) (d := oMU) (n := 64) (by decide)⟩
    · exact ⟨vsigR p s, List.mem_append_left _ (hp.rd _ (by simp)), 0, by simp, by simp⟩
    · exact ⟨vscrR p q s, by simp, 0, by simp, by simp only [vsw p q]; omega_arith⟩
  · rw [uwr, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact ⟨vscrR p q s, by simp, 0, by simp, by simp only [vsw p q]; omega_arith⟩

theorem verifyCall_ok {p : Params} {q : KeyForm} {STK S : Nat} {s t : State} (hF : MFacts p) (hp : MVPre p q STK s)
    {f : Prog isa} (hf : Callee f (fun stk => verifyK p q PPC64LE.abi stk) S) (hS : S ≤ STK) {n : String}
    (h : MV3 p q STK s t) (hx : PublicHolds p q s.mem (s.gpr .r3)) :
    WP isa (.seq (.block verifyArgs) (.call n f)) t fun t' => VInv p q STK s t' ∧
      vres p s ((t'.gpr .r3).setWidth 32) := by
  obtain ⟨stk, hstk, hver⟩ := hf.verified
  have hstkS : STK ≤ s.sp.toNat := hp.stk
  refine WP.seq (WP.mono (verifyArgs_ok h) fun u hu => ?_)
  have iu := hu.ms.inv
  have usp : u.sp = s.sp := iu.sp
  obtain ⟨hpre, hc, hw⟩ := verifyCall_pre hF hp (Nat.le_trans hstk hS) hu hx
  obtain hd : sdepth f < 2 ^ 64 := by have := hf.stack; omega_arith
  refine WP.callAny hver.1 hpre hc hw (fun s' rd' wr' sp' fr' cs' post' => ?_) hd
  refine ⟨iu.step vRegs_pres rd' wr' sp' cs' fr' (fun r hr => ?_) fun r hr => ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨vscrR p q s, by simp, w_sub⟩
    · exact ⟨below s.sp STK, by simp, by rw [usp]; exact below_sub (by have := hf.stack; omega_arith) (by omega_arith)⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact vslot_w hF
    · rw [usp]
      exact (hp.bx.symm.sub_left vslot_sub).sub_right (below_sub (by have := hf.stack; omega_arith) (by omega_arith))
  · have q := verify_post post'
    simp only [State.withRegions_mem, State.withRegions_gpr, State.callEntry_mem,
      State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r4 ∉ linkRegs by decide),
      State.callEntry_gpr _ (show Reg.r5 ∉ linkRegs by decide), hu.r3, hu.r4, hu.r5] at q
    rw [v_keep iu (R := ⟨s.gpr .r3, p.pkLen⟩) (by have := hF.pk; show p.pkLen < 2 ^ 64; omega_arith)
      (hp.kc.sub_left hp.subK) (hp.bk.sub_right hp.subK), hu.ms.mu,
      v_keep iu (R := vsigR p s) (by have := hF.sgl; show p.sigLen < 2 ^ 64; omega_arith) hp.gc hp.bg] at q
    exact q

/-! ## `verify_message_cached` -/

theorem cachedSetup_ok {p : Params} {q : KeyForm} {STK : Nat} {s u : State} (hF : MFacts p) (hp : MCPre p q STK s)
    (hu : ∀ r, r ≠ .r11 → u.gpr r = s.gpr r) (hrd : u.rd = s.rd) (hwr : u.wr = s.wr) (hsp : u.sp = s.sp)
    (hlr : u.lr = s.lr) (hm : u.mem = s.mem) :
    WP isa (.block (enter .r9 (verifyWords p q) cachedRegs cachedMs)) u (MV1 p q STK s) := by
  unfold enter
  refine WP.block_append_iff.mpr (WP.mono (base_ok (hF.ev q) (by decide) u) fun u₁ ⟨h₁, l₁⟩ => ?_)
  obtain g9 : u.gpr .r9 = s.gpr .r9 := hu _ (by decide)
  rw [g9] at h₁
  obtain hw₁ : u₁.wr = s.wr := h₁.wr.trans hwr
  refine setup_ok (v := verifyV p q s) (W := vW p q STK s) (by decide) (by decide) (by decide)
    (fun q hq => by rw [h₁.gpr]; exact ve_in hF hp.toMVPre hw₁ (by revert q; decide))
    ⟨vscrR p q s, by simp, by rw [h₁.gpr]; exact vslot_sub⟩ rfl (by decide) (by decide) (fun q hq => by
      simp only [cachedMs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 8 exact ((h₁.other _ (by decide)).trans (hu _ (by decide))).symm
      exact h₁.gpr.symm)
    fun t₁ i₁ => ?_
  rw [h₁.gpr] at i₁
  obtain i₁ : VInv p q STK s t₁ := inv_rebase i₁ vRegs_pres (h₁.rd.trans hrd) hw₁ (h₁.sp.trans hsp)
    (l₁.trans hlr)
    (fun r hr => (h₁.other r fun e => by revert hr; rw [e]; decide).trans (hu r fun e => by revert hr; rw [e]; decide))
    (h₁.mem.trans hm)
  obtain g30 : t₁.gpr .r30 = eAt (verifyWords p q) (s.gpr .r9) := i₁.regs _ (by decide)
  obtain g26 : t₁.gpr .r26 = s.gpr .r7 := i₁.regs _ (by decide)
  refine hdr_ok (o := oHdr) (by decide) (by decide) (by decide)
    (by rw [g30]; exact ve_in hF hp.toMVPre i₁.wr (by decide))
    (by rw [g30]; exact ve_in hF hp.toMVPre i₁.wr (by decide)) fun t ht hrd' hwr' hsp' hg => WP.block_nil ⟨?_, ?_⟩
  · refine i₁.step vRegs_pres hrd' hwr' hsp' (fun r hr => hg r fun e => by revert hr; rw [e]; decide)
      (ht ▸ hdrMem_frame _ _ _) (fun r hr => ?_) fun r hr => ?_
    · rw [List.mem_singleton.mp hr, g30]; exact ⟨vscrR p q s, by simp, e_sub (by decide)⟩
    · rw [List.mem_singleton.mp hr, g30]; exact vslot_e (.inr (by decide)) (by decide)
  · rw [ht, g30, g26, show s.gpr .r7 = BitVec.ofNat 64 (s.gpr .r7).toNat by simp, hdrMem_bytes]
    simp

/-- The cached `tr` (`r28`). -/
theorem cachedTr_ok {p : Params} {q : KeyForm} {STK : Nat} {s t : State} (hp : MCPre p q STK s) (h48 : 48 ≤ STK)
    (hi : VInv p q STK s t) : PieceOk 840 (eAt (verifyWords p q) (s.gpr .r9)) t ⟨.r28, 0, .imm 64⟩ := by
  obtain g28 : t.gpr .r28 = s.gpr .r10 := hi.regs _ (by decide)
  exact pieceOk_of (R := trR s) (by simp only [Piece.R, Piece.addr, Len.val, g28, BitVec.add_zero])
    (show Reg.r28 ∈ preserved by decide) (show (0 : Nat) < 2 ^ 15 by decide) (show 64 < 2 ^ 15 by decide)
    (cov_rd (by rw [hi.rd]; exact cov_in0 (k := 64) hp.rdt (Nat.le_refl _)))
    (hp.ct.symm.sub_right (e_sub0 (by decide))) (by rw [hi.sp]; exact hp.bt.sub_left (vbelow48 hp.toMVPre h48))

/-- `μ` from the cached `tr`. -/
theorem cachedHash_ok {p : Params} {q : KeyForm} {STK : Nat} {s t : State} (hp : MCPre p q STK s) (h48 : 48 ≤ STK)
    (h : MV1 p q STK s t) : WP isa (muHash ⟨.r28, 0, .imm 64⟩) t (MV3 p q STK s) := by
  have hi := h.inv
  obtain g28 : t.gpr .r28 = s.gpr .r10 := hi.regs _ (by decide)
  refine muHash_ok hp.toMVPre h48 hi h.hdr (cachedTr_ok hp h48 hi) ?_
  simp only [Piece.bytes, Piece.addr, Len.val, g28, BitVec.add_zero]
  rw [v_keep hi (R := trR s) (show (64 : Nat) < 2 ^ 64 by decide) hp.ct.symm hp.bt]
  exact hp.tr

theorem verifyMessageCached_wp {p : Params} {q : KeyForm} {STK S : Nat} (hF : MFacts p) (h48 : 48 ≤ STK) {f : Prog isa}
    (hf : Callee f (fun stk => verifyK p q PPC64LE.abi stk) S) (hS : S ≤ STK) {n : String} {s : State}
    (hp : MCPre p q STK s) :
    WP isa (verifyMessageCached n f p q) s fun t =>
      abiPreserved s t ∧ (msgVK p q PPC64LE.abi STK).post s t := by
  unfold verifyMessageCached top
  refine WP.seq (WP.cons (exec_lsr_d (by decide)) (WP.block_nil ?_))
  obtain hu := Upd.write s .r11 (s.gpr .r7 >>> 8)
  refine wp_ite (decide ((s.gpr .r7).toNat < 256)) (by rw [eval_zero, hu.gpr]; exact congrArg some (shr8_zero _))
    (fun hcl => ?_) fun hcl => ?_
  · have hcl' : (s.gpr .r7).toNat < 256 := of_decide_eq_true hcl
    refine WP.seq (WP.mono (cachedSetup_ok hF hp hu.other hu.rd hu.wr hu.sp rfl hu.mem) fun t₁ h₁ => ?_)
    refine WP.seq (WP.mono (cachedHash_ok hp h48 h₁) fun t₃ h₃ => ?_)
    refine WP.seq (WP.mono (verifyCall_ok hF hp.toMVPre hf hS h₃ hp.x) fun t₄ ⟨h₄, r₄⟩ => ?_)
    obtain hrl : ∀ q ∈ restoreList oSV cachedRegs, q.2 + 8 ≤ 1024 := by decide
    refine restore_ok h₄ (by decide) (v_e h₄) (by decide) (by decide) (by decide) (by decide)
      (fun x hx => by
        have := hrl x hx
        have : _ ≤ (verifyWords p q + 128) * 8 := e_len (verifyWords p q) (d := x.2) (n := 8) (by omega_arith)
        have := hF.ev q
        rw [h₄.rd, h₄.wr, hp.wr, e_add]
        exact ⟨vscrR p q s, by simp, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
      fun t₅ g₅ sp₅ lr₅ m₅ o₅ => ⟨⟨g₅, sp₅, lr₅⟩, ?_⟩
    cases q <;> simp only [msgVK]
    all_goals
      sig_post [verifyMessageCachedContract, verifyMessageCachedSig, matrixVerifyMessageContract,
        matrixVerifyMessageSig, PPC64LE.abi, PPC64LE.argRegs]
      rw [Proof.MlDsa.Message.formatMessage_some (by rw [Proof.MlKem.bytesAt_length]; exact hcl'), o₅ .r3 (by decide)
        (by decide)]
      simp only [verifyInternal, Proof.MlKem.bytesAt_length]
      exact r₄
  · have hcl' : ¬ (s.gpr .r7).toNat < 256 := of_decide_eq_false hcl
    refine WP.cons (exec_li (d := .r3) (imm := 2) (by decide)) (WP.block_nil ⟨⟨fun r hr => ?_, rfl, rfl⟩, ?_⟩)
    · rw [(Upd.write _ _ _).other _ (Proof.Sha3.PPC64LE.Pieces.pres_ne hr).2.1,
        hu.other _ (by revert hr; cases r <;> decide)]
    · cases q <;> simp only [msgVK]
      all_goals
        sig_post [verifyMessageCachedContract, verifyMessageCachedSig, matrixVerifyMessageContract,
          matrixVerifyMessageSig, PPC64LE.abi, PPC64LE.argRegs]
        rw [Proof.MlDsa.Message.formatMessage_none (by rw [Proof.MlKem.bytesAt_length]; omega_arith)]
        rfl

end VG.Proof.MlDsa.PPC64LE.Message

end

/-!
# ML-DSA on PPC64LE, `verify_message_cached`: constant time

As signing's (`SignCT.lean`): two runs from states that satisfy `MCPre` and
agree on the arguments in registers, the stack pointer and the inputs, the
leakage of `verifyMessageCachedContract` (`MCPub`), leak the same trace
(`verifyMessageCached_ct`). The hash of `μ` is related by `hash_ct`, and the
call of the verification function on `μ` by its own constant time, whose
leakage is its inputs: the key and the signature, and `μ`, which both runs
compute from the same inputs. The leakage leaves out `tr`, which both runs
hold equal to `H(pk, 64)`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Message

open VG VG.PPC64LE
open VG.Impl.MlDsa.PPC64LE.Message
open VG.Impl.Sha3.PPC64LE.Pieces (Piece hash)
open VG.Proof.Sha3.PPC64LE.Pieces (HashOk PieceOk hash_ct)
open VG.Proof.MlKem.PPC64LE.Sample (relct_wp)
open VG.Proof.X25519.PPC64LE (Upd WP.cons)
open VG.Proof.MlDsa.PPC64LE.KeyGen (Callee)
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The argument registers of `verify_message_cached` but `tr` (`r10`). -/
abbrev vArgs : List Reg := [.r3, .r4, .r5, .r6, .r7, .r8, .r9]

/-- The registers the invariant keeps, which the arguments, `tr` (`r10`) among
them, determine. -/
theorem verifyV_eq {p : Params} {q : KeyForm} {s₁ s₂ : State} (h : ∀ r ∈ vArgs, s₁.gpr r = s₂.gpr r)
    (h10 : s₁.gpr .r10 = s₂.gpr .r10) : ∀ r ∈ cachedRegs, verifyV p q s₁ r = verifyV p q s₂ r := by
  intro r hr
  simp only [cachedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 exact h _ (by decide)
  · exact h10
  · exact h _ (by decide)
  show eAt (verifyWords p q) (s₁.gpr .r9) = eAt (verifyWords p q) (s₂.gpr .r9)
  rw [h .r9 (by decide)]

theorem vinv_regs {p : Params} {q : KeyForm} {STK : Nat} {s₁ s₂ a b : State} (h : ∀ r ∈ vArgs, s₁.gpr r = s₂.gpr r)
    (h10 : s₁.gpr .r10 = s₂.gpr .r10) (ha : VInv p q STK s₁ a) (hb : VInv p q STK s₂ b) :
    ∀ r ∈ cachedRegs, a.gpr r = b.gpr r := fun r hr =>
  (ha.regs r hr).trans ((verifyV_eq h h10 r hr).trans (hb.regs r hr).symm)

section
variable {p : Params} {q : KeyForm} {STK : Nat} {s t : State} (hF : MFacts p) (hp : MVPre p q STK s) (h48 : 48 ≤ STK)
include hF hp h48

omit hF in
/-- The hash of `μ`, from the piece `tr`. -/
theorem mu_hashOk {tr : Piece} (hi : VInv p q STK s t) (htr : PieceOk 840 (eAt (verifyWords p q) (s.gpr .r9)) t tr) :
    HashOk 840 64 .r30 .r30 oMU (tr :: fmtPieces) t := by
  have g30 := v_e hi
  exact ⟨by decide, by decide, by decide, by decide, by simp, by rw [g30]; exact vke hp h48 hi,
    by rw [g30]; exact muHash_ins hp h48 hi htr, by rw [g30]; exact ve_cov hp hi.wr (by decide),
    by rw [g30]; exact (e_e0 (by decide) (by decide)).symm,
    by rw [g30, hi.sp]; exact (hp.bx.sub_left (vbelow48 hp h48)).sub_right (e_sub (by decide))⟩

end

/-- The argument registers of `verify_message_cached`. -/
abbrev cArgs : List Reg := [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10]

theorem center_taint (p : Params) (q : KeyForm) : (VG.PPC64LE.taint.check (Taint.ofRegs cArgs)
    (.block (enter .r9 (verifyWords p q) cachedRegs cachedMs))
    (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs cArgs) (.block (enter .r9 (verifyWords mlDsa44 q) cachedRegs cachedMs)))).isSome =
    true := rfl

/-- What two runs agree on: `verifyMessageCachedContract`'s public part. -/
def MCPub (p : Params) (q : KeyForm) (s₁ s₂ : State) : Prop :=
  s₁.sp = s₂.sp ∧ keyFlag p.pkLen q s₁.mem (s₁.gpr .r3) = keyFlag p.pkLen q s₂.mem (s₂.gpr .r3) ∧
    leakBytes (pkB p s₁ ++ msgB s₁ ++ ctxB s₁ ++ vsigB p s₁) = leakBytes (pkB p s₂ ++ msgB s₂ ++ ctxB s₂ ++ vsigB p s₂) ∧
    ∀ r ∈ cArgs, s₁.gpr r = s₂.gpr r

theorem verifyMessageCached_ct {p : Params} {q : KeyForm} {STK S : Nat} (hF : MFacts p) (h48 : 48 ≤ STK) {f : Prog isa}
    (hf : Callee f (fun stk => verifyK p q PPC64LE.abi stk) S) (hS : S ≤ STK) {n : String} :
    ConstantTime isa (MCPre p q STK) (MCPub p q) (verifyMessageCached n f p q) := by
  obtain ⟨stk, hstk, hver⟩ := hf.verified
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ x : State × State, a = x.1 ∧ b = x.2 ∧ MCPre p q STK x.1 ∧ MCPre p q STK x.2 ∧
    MCPub p q x.1 x.2) (RelCT.exists_ fun ⟨s₁, s₂⟩ => ?_) (fun a b h => ⟨(a, b), rfl, rfl, h⟩) (fun _ _ h => h)
  by_cases hH : MCPre p q STK s₁ ∧ MCPre p q STK s₂ ∧ MCPub p q s₁ s₂
  swap
  · exact RelCT.of_false fun a b h => hH h.2.2
  obtain ⟨hp₁, hp₂, psp, pf, pl, pc⟩ := hH
  have preg : ∀ r ∈ vArgs, s₁.gpr r = s₂.gpr r := fun r hr => pc r (show r ∈ vArgs ++ [.r10] from List.mem_append_left _ hr)
  have p10 : s₁.gpr .r10 = s₂.gpr .r10 := pc _ (by decide)
  refine RelCT.mono (P := fun a b => a = s₁ ∧ b = s₂) ?_ (fun a b h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  have p7 : s₁.gpr .r7 = s₂.gpr .r7 := preg _ (by decide)
  obtain ⟨ek, em, ec, eg⟩ := Proof.MlDsa.Message.leak4 (by simp [Proof.MlKem.bytesAt_length])
    (by simp [Proof.MlKem.bytesAt_length, preg .r5 (by decide)]) (by simp [Proof.MlKem.bytesAt_length, p7]) pl
  unfold verifyMessageCached top
  -- The length check.
  refine RelCT.seq (R := fun a b => a = s₁.write .r11 (s₁.gpr .r7 >>> 8) ∧ b = s₂.write .r11 (s₂.gpr .r7 >>> 8))
    (RelCT.mono (relct_wp (ct_prog [.r7] (fun a b hab => by rw [hab.1, hab.2, psp])
      (fun a b hab r hr => by rw [List.mem_singleton.mp hr, hab.1, hab.2, p7]) (by taint_decide)) fun a b hab =>
      ⟨by rw [hab.1]; exact WP.cons (exec_lsr_d (by decide)) (WP.block_nil rfl),
       by rw [hab.2]; exact WP.cons (exec_lsr_d (by decide)) (WP.block_nil rfl)⟩) (fun _ _ h => h)
      fun _ _ h => h) ?_
  refine RelCT.ite (fun a b hab => by
    rw [hab.1, hab.2, eval_zero, eval_zero, (Upd.write _ _ _).gpr, (Upd.write _ _ _).gpr, p7]) ?_ ?_
  · have hu₁ := Upd.write s₁ .r11 (s₁.gpr .r7 >>> 8)
    have hu₂ := Upd.write s₂ .r11 (s₂.gpr .r7 >>> 8)
    -- The setup.
    refine RelCT.seq (R := fun a b => MV1 p q STK s₁ a ∧ MV1 p q STK s₂ b)
      (RelCT.mono (relct_wp (ct_prog cArgs (fun a b hab => by
          rw [hab.1.1, hab.1.2, hu₁.sp, hu₂.sp, psp]) (fun a b hab r hr => by
          rw [hab.1.1, hab.1.2, hu₁.other _ (by revert r; decide), hu₂.other _ (by revert r; decide)]
          exact pc r hr) (center_taint p q)) fun a b hab => by
          rw [hab.1.1, hab.1.2]
          exact ⟨cachedSetup_ok hF hp₁ hu₁.other hu₁.rd hu₁.wr hu₁.sp rfl hu₁.mem,
            cachedSetup_ok hF hp₂ hu₂.other hu₂.rd hu₂.wr hu₂.sp rfl hu₂.mem⟩) (fun _ _ h => h) fun _ _ h => h) ?_
    -- `μ`.
    refine RelCT.seq (R := fun a b => MV3 p q STK s₁ a ∧ MV3 p q STK s₂ b)
      (relct_wp (hash_ct (by taint_decide) fun a b h =>
          ⟨mu_hashOk hp₁.toMVPre h48 h.1.inv (cachedTr_ok hp₁ h48 h.1.inv),
          mu_hashOk hp₂.toMVPre h48 h.2.inv (cachedTr_ok hp₂ h48 h.2.inv),
          h.1.inv.sp.trans (psp.trans h.2.inv.sp.symm), fun r hr => vinv_regs preg p10 h.1.inv h.2.inv r
            (by revert r hr; decide)⟩)
        fun a b hab => ⟨cachedHash_ok hp₁ h48 hab.1, cachedHash_ok hp₂ h48 hab.2⟩) ?_
    -- The call.
    refine RelCT.seq (R := fun a b => VInv p q STK s₁ a ∧ VInv p q STK s₂ b)
      (relct_wp ?_ fun a b hab => ⟨WP.mono (verifyCall_ok hF hp₁.toMVPre hf hS hab.1 hp₁.x) fun _ h => h.1,
        WP.mono (verifyCall_ok hF hp₂.toMVPre hf hS hab.2 hp₂.x) fun _ h => h.1⟩)
      (ct_prog [.r30] (fun a b hab => hab.1.sp.trans (psp.trans hab.2.sp.symm))
        (fun a b hab r hr => by
          rw [List.mem_singleton.mp hr]; exact vinv_regs preg p10 hab.1 hab.2 _ (by decide))
        (by taint_decide))
    refine RelCT.seq (R := fun a b => VA p q STK s₁ a ∧ VA p q STK s₂ b)
      (relct_wp (ct_prog [.r22, .r27, .r29, .r30] (fun a b hab => hab.1.inv.sp.trans (psp.trans hab.2.inv.sp.symm))
        (fun a b hab r hr => vinv_regs preg p10 hab.1.inv hab.2.inv r (by revert r hr; decide))
        (by taint_decide))
        fun a b hab => ⟨verifyArgs_ok hab.1, verifyArgs_ok hab.2⟩) ?_
    refine RelCT.call hver.1 hver.2.1 (vRd p q s₁) (vWr p q s₁) fun a b hab => ?_
    have hpre₁ := verifyCall_pre hF hp₁.toMVPre (Nat.le_trans hstk hS) hab.1 hp₁.x
    have hpre₂ := verifyCall_pre hF hp₂.toMVPre (Nat.le_trans hstk hS) hab.2 hp₂.x
    have eRd : vRd p q s₂ = vRd p q s₁ := by simp only [vRd, pkR, vsigR, preg _ (by decide : Reg.r3 ∈ vArgs),
      preg _ (by decide : Reg.r8 ∈ vArgs), preg _ (by decide : Reg.r9 ∈ vArgs)]
    have eWr : vWr p q s₂ = vWr p q s₁ := by simp only [vWr, preg _ (by decide : Reg.r9 ∈ vArgs)]
    rw [eRd, eWr] at hpre₂
    refine ⟨hpre₁.1, hpre₂.1, ?_, hpre₁.2.1, hpre₁.2.2, hpre₂.2.1, hpre₂.2.2⟩
    have k₁ := hab.1.ms.inv
    have k₂ := hab.2.ms.inv
    refine verify_pub (by simp only [State.withRegions_sp, State.callEntry_sp, k₁.sp, k₂.sp, psp]) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), hab.1.r3, hab.2.r3, preg _ (by decide)]
    · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), hab.1.r4, hab.2.r4, preg _ (by decide)]
    · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), hab.1.r5, hab.2.r5, preg _ (by decide)]
    · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), hab.1.r6, hab.2.r6, preg _ (by decide)]
    · simp only [State.withRegions_mem, State.callEntry_mem, ce_gpr _ _ _ (show Reg.r3 ∉ linkRegs by decide),
        hab.1.r3, hab.2.r3]
      exact (keyFlag_congr (p := p) (v_keep k₁ (hF.klv q) hp₁.kc hp₁.bk)).trans (pf.trans (keyFlag_congr (p := p) (v_keep k₂ (hF.klv q) hp₂.kc hp₂.bk)).symm)
    · simp only [State.withRegions_mem, State.callEntry_mem, ce_gpr _ _ _ (show Reg.r3 ∉ linkRegs by decide),
        ce_gpr _ _ _ (show Reg.r4 ∉ linkRegs by decide), ce_gpr _ _ _ (show Reg.r5 ∉ linkRegs by decide),
        hab.1.r3, hab.1.r4, hab.1.r5, hab.2.r3, hab.2.r4, hab.2.r5]
      rw [v_keep k₁ (R := ⟨s₁.gpr .r3, p.pkLen⟩) (by have := hF.pk; show p.pkLen < 2 ^ 64; omega_using [this])
          (hp₁.kc.sub_left hp₁.subK) (hp₁.bk.sub_right hp₁.subK),
        hab.1.ms.mu, v_keep k₁ (R := vsigR p s₁) (by have := hF.sgl; show p.sigLen < 2 ^ 64; omega_using [this]) hp₁.gc hp₁.bg,
        v_keep k₂ (R := ⟨s₂.gpr .r3, p.pkLen⟩) (by have := hF.pk; show p.pkLen < 2 ^ 64; omega_using [this])
          (hp₂.kc.sub_left hp₂.subK) (hp₂.bk.sub_right hp₂.subK),
        hab.2.ms.mu, v_keep k₂ (R := vsigR p s₂) (by have := hF.sgl; show p.sigLen < 2 ^ 64; omega_using [this]) hp₂.gc hp₂.bg]
      simp only [pkB, vsigB, fmtB, ctxB, msgB] at ek em ec eg ⊢
      rw [ek, em, ec, eg, p7]
  · -- `ctx_len ≥ 256`.
    exact ct_prog [] (fun a b hab => by rw [hab.1.1, hab.1.2, (Upd.write _ _ _).sp, (Upd.write _ _ _).sp, psp])
      (fun _ _ _ r hr => absurd hr List.not_mem_nil) (by taint_decide)

end VG.Proof.MlDsa.PPC64LE.Message
