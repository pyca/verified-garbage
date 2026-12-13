module

public import VerifiedGarbage.Proof.RsaOaep.AArch64.Label
public import VerifiedGarbage.Proof.RsaOaep.AArch64.Loops
public import VerifiedGarbage.Proof.RsaOaep.AArch64.MgfT
public import VerifiedGarbage.Proof.RsaOaep.Encode
public import VerifiedGarbage.Spec.RsaPss
public import VerifiedGarbage.Spec.RsaPss.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mgf1.Bytes
import VerifiedGarbage.Proof.RsaOaep.AArch64.Args
import VerifiedGarbage.Proof.RsaOaep.AArch64.DecEntry
import VerifiedGarbage.Proof.RsaOaep.AArch64.LabelT
import VerifiedGarbage.Proof.RsaOaep.AArch64.Mgf
import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncCall
import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncEntry


/-!
# RSAES-OAEP encryption on AArch64: `EM` before masking

The pieces that write `EM` to our working space (as on x86-64,
`Proof/RsaOaep/X86_64/EncEm.lean`): its place cleared (`clearEm_ok`), the
seed (`copySeed_ok`) and `lHash` (`copyLh_ok`) copied to it, and `0x01` and
the message (`putMsg_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64

open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Proof.Mgf1 (ifp ifn)

section
variable {u : State} {F S : Addr} (L : Lay u F S) {V : Nat → Byte} {W : Nat → BitVec 64}
  (R : Rep u.mem F S V W)
include L R

theorem clearEm_ok : WP isa clearEm u fun u' => Lay u' F S ∧ Step F S [] u u' ∧ Rep u'.mem F S (zV V oEm 1024) W := by
  have h96 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 96) 8 := L.ld (d := 96) (by decide)
  have hs : u.mem.read (F + BitVec.ofNat 64 96) 8 = S := L.slot
  refine WP.seq (WP.mono (Q := fun (u' : State) => u'.mem = u.mem ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧ u'.sp = u.sp ∧
      u'.v = u.v ∧ (∀ r ∈ preserved, r ≠ .x30 → u'.gpr r = u.gpr r) ∧ u'.gpr .x11 = off S oEm ∧
      u'.gpr .x12 = BitVec.ofNat 64 128 ∧ u'.gpr .x13 = 0) ?_ fun u1 ⟨hm, hrd, hwr, hsp, hv, hcs, x11, x12, x13⟩ => ?_)
  · oaep_run [clearEm, scr, Mgf1.scr, lay, sScr, oEm, h96, L.sp, hs]
    oaep_fin
  have S1 : Step F S [] u u1 := Step.blk _ hrd hwr hsp hv hcs hm
  refine WP.mono (clearLoop_ok (L.congr hsp hwr (by rw [hm])) (hm ▸ R) (o := oEm) (n := 128) (by decide)
    (by decide) x11 x12 x13 []) fun u2 ⟨L2, S2, R2⟩ => ⟨L2, S1.trans S2, R2⟩

/-- The seed (`D` bytes at `sd`, in the slot of `seed`) to `EM + 1`. -/
theorem copySeed_ok {D : Nat} (h11 : W 11 = BitVec.ofNat 64 D) {sd : Addr} (hsd : W 29 = sd) (hD : 0 < D) (hD' : D ≤ 64)
    (hA : ∀ i < D, InRegions (u.rd ++ u.wr) (off sd i) 1)
    (hne : ∀ i < D, ∀ j < D, off sd i ≠ off S (oEm + 1 + j)) :
    WP isa (copySeed) u fun u' => Lay u' F S ∧ Step F S [] u u' ∧
      Rep u'.mem F S (cpV V (oEm + 1) D fun i => u.mem (off sd i)) W := by
  have h96 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 96) 8 := L.ld (d := 96) (by decide)
  have h232 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 232) 8 := L.ld (d := 232) (by decide)
  have hs : u.mem.read (F + BitVec.ofNat 64 96) 8 = S := L.slot
  have h88 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 88) 8 := L.ld (d := 88) (by decide)
  have rD := R.rdD h11
  have rsd := R.rd8 (d := 232) (k := 29) rfl (by decide) hsd
  refine WP.seq (WP.mono (Q := fun (u' : State) => u'.mem = u.mem ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧ u'.sp = u.sp ∧
      u'.v = u.v ∧ (∀ r ∈ preserved, r ≠ .x30 → u'.gpr r = u.gpr r) ∧ u'.gpr .x11 = sd ∧
      u'.gpr .x12 = off S (oEm + 1) ∧ u'.gpr .x13 = BitVec.ofNat 64 D) ?_
    fun u1 ⟨hm, hrd, hwr, hsp, hv, hcs, x11, x12, x13⟩ => ?_)
  · oaep_run [copySeed, scr, Mgf1.scr, lay, sScr, sSeed, sH, h88, h96, h232, L.sp, hs, rsd, rD,
      show oEm + 1 < 4096 by decide]
    oaep_fin
  have S1 : Step F S [] u u1 := Step.blk _ hrd hwr hsp hv hcs hm
  refine WP.mono (copyLoop_ok (L.congr hsp hwr (by rw [hm])) (hm ▸ R) (A := sd) (b := oEm + 1) (n := D) hD
    (by unfold oEm oRsa; omega_arith) (fun i hi => by rw [hrd, hwr]; exact hA i hi) hne x11 x12 x13 [])
    fun u2 ⟨L2, S2, R2⟩ => ⟨L2, S1.trans S2, by rw [hm] at R2; exact R2⟩

/-- `lHash` (the digest at `scratch + oDig`) to `EM + 1 + D`. -/
theorem copyLh_ok {D : Nat} (h11 : W 11 = BitVec.ofNat 64 D) (hD : 0 < D) (hD' : D ≤ 64) :
    WP isa (copyLh) u fun u' => Lay u' F S ∧ Step F S [] u u' ∧
      Rep u'.mem F S (cpV V (oEm + 1 + D) D fun i => V (oDig + i)) W := by
  have h96 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 96) 8 := L.ld (d := 96) (by decide)
  have h88 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 88) 8 := L.ld (d := 88) (by decide)
  have rD := R.rdD h11
  have hs : u.mem.read (F + BitVec.ofNat 64 96) 8 = S := L.slot
  refine WP.seq (WP.mono (Q := fun (u' : State) => u'.mem = u.mem ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧ u'.sp = u.sp ∧
      u'.v = u.v ∧ (∀ r ∈ preserved, r ≠ .x30 → u'.gpr r = u.gpr r) ∧ u'.gpr .x11 = off S oDig ∧
      u'.gpr .x12 = off S (oEm + 1 + D) ∧ u'.gpr .x13 = BitVec.ofNat 64 D) ?_
    fun u1 ⟨hm, hrd, hwr, hsp, hv, hcs, x11, x12, x13⟩ => ?_)
  · oaep_run [copyLh, scr, Mgf1.scr, lay, sScr, sH, h88, h96, L.sp, hs, rD, show oDig < 4096 by decide,
      show oEm + 1 < 4096 by decide, Offset.add_add]
    oaep_fin
  have S1 : Step F S [] u u1 := Step.blk _ hrd hwr hsp hv hcs hm
  have L1 : Lay u1 F S := L.congr hsp hwr (by rw [hm])
  have c : oRsa = 8192 := rfl
  have hA : ∀ i < D, InRegions (u1.rd ++ u1.wr) (off (off S oDig) i) 1 := fun i hi => by
    rw [off_off]; exact L1.sld (by unfold oDig; omega_arith)
  have hne : ∀ i < D, ∀ j < D, off (off S oDig) i ≠ off S (oEm + 1 + D + j) := fun i hi j hj => by
    rw [off_off]; exact Offset.add_ofNat_ne S (by unfold oDig; omega_arith) (by unfold oEm; omega_arith)
      (by unfold oDig oEm; omega_arith)
  refine WP.mono (copyLoop_ok L1 (hm ▸ R) (A := off S oDig) (b := oEm + 1 + D) (n := D) hD
    (by unfold oEm; omega_arith) hA hne x11 x12 x13 [])
    fun u2 ⟨L2, S2, R2⟩ => ⟨L2, S1.trans S2, ?_⟩
  refine (congrArg (fun V' => Rep u2.mem F S V' W) (funext fun x => ?_)).mp R2
  simp only [cpV]
  split
  · rw [off_off, hm, R.scr _ (by unfold oDig; omega_arith)]
  · rfl

/-- `0x01` at `EM + k - mLen - 1`, and the message (`mLen` bytes at `msg`)
after it. -/
theorem putMsg_ok {k mLen : Nat} {msg : Addr} (hk : W 21 = BitVec.ofNat 64 k) (hml : W 28 = BitVec.ofNat 64 mLen)
    (hmsg : W 27 = msg) (hkm : mLen + 1 ≤ k) (hk' : k ≤ 1024)
    (hA : ∀ i < mLen, InRegions (u.rd ++ u.wr) (off msg i) 1)
    (hne : ∀ i < mLen, ∀ j < oRsa, off msg i ≠ off S j) :
    WP isa putMsg u fun u' => Lay u' F S ∧ Step F S [] u u' ∧
      Rep u'.mem F S (cpV (upd V (k - mLen - 1) 1) (k - mLen) mLen fun i => u.mem (off msg i)) W := by
  have G' := L.geo
  have h96 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 96) 8 := L.ld (d := 96) (by decide)
  have h168 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 168) 8 := L.ld (d := 168) (by decide)
  have h216 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 216) 8 := L.ld (d := 216) (by decide)
  have h224 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 224) 8 := L.ld (d := 224) (by decide)
  have hs : u.mem.read (F + BitVec.ofNat 64 96) 8 = S := L.slot
  have rk := R.rdK hk
  have rml := R.rd8 (d := 224) (k := 28) rfl (by decide) hml
  have rmsg := R.rd8 (d := 216) (k := 27) rfl (by decide) hmsg
  have c : oRsa = 8192 := rfl
  have hsub : ∀ x y : BitVec 64, S + x - y = S + (x - y) := fun x y => by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have e1 : S + BitVec.ofNat 64 oEm + BitVec.ofNat 64 k - BitVec.ofNat 64 mLen - BitVec.ofNat 64 1 =
      off S (k - mLen - 1) := by
    rw [show oEm = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hsub, hsub,
      Offset.ofNat_sub_ofNat (by omega_arith), Offset.ofNat_sub_ofNat (by omega_arith)]
  have w1 : InRegions u.wr (off S (k - mLen - 1)) 1 := L.sst (by omega_arith)
  have R1 : Rep (u.mem.write (off S (k - mLen - 1)) 1
      (BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.ofNat 64 1)))) F S (upd V (k - mLen - 1) 1) W :=
    R.wb G' (by omega_arith) _
  refine WP.seq (WP.mono (Q := fun (u' : State) => u'.mem = u.mem.write (off S (k - mLen - 1)) 1
      (BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.ofNat 64 1))) ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧
      u'.sp = u.sp ∧ u'.v = u.v ∧ (∀ r ∈ preserved, r ≠ .x30 → u'.gpr r = u.gpr r) ∧ u'.gpr .x11 = msg ∧
      u'.gpr .x12 = off (off S (k - mLen - 1)) 1 ∧ u'.gpr .x13 = BitVec.ofNat 64 mLen) ?_
    fun u1 ⟨hm, hrd, hwr, hsp, hv, hcs, x11, x12, x13⟩ => ?_)
  · oaep_run [putMsg, scr, Mgf1.scr, lay, sScr, sK, sMsgLen, sMsg, h96, h168, h216, h224, L.sp, hs, rk, rml,
      rmsg, e1, w1, BitVec.add_zero, show oEm < 4096 by decide,
      show BitVec.setWidth 64 (1 : BitVec 16) <<< 0 = BitVec.ofNat 64 1 by decide]
    oaep_fin
  have R1' : Rep u1.mem F S (upd V (k - mLen - 1) 1) W := by rw [hm]; exact R1
  have L1 : Lay u1 F S := L.congr hsp hwr (by rw [show sScr = 8 * 12 from rfl, R1'.fr 12 (by decide),
    R.fr 12 (by decide)])
  have S1 : Step F S [] u u1 := ⟨hrd, hwr, hsp, hcs, fun r _ => by rw [hv], by
    rw [hm]; exact frame_wb (Frame.refl _ _) (by omega_arith) _⟩
  have hmA : ∀ i < mLen, u1.mem (off msg i) = u.mem (off msg i) := fun i hi => by
    rw [hm, write1_apply, ifn (hne i hi _ (by omega_arith))]
  have e0 : cpV (upd V (k - mLen - 1) 1) (k - mLen) mLen (fun i => u.mem (off msg i)) =
      cpV (upd V (k - mLen - 1) 1) (k - mLen) mLen (fun i => u1.mem (off msg i)) := by
    funext x; simp only [cpV]; split
    · rw [hmA _ (by omega_arith)]
    · rfl
  rw [e0]
  refine WP.ite _ (eval_nonzero u1 .x13) (fun hb => ?_) (fun hb => ?_)
  · have hm0 : 0 < mLen := by
      rw [x13] at hb
      have h0 : BitVec.ofNat 64 mLen ≠ 0 := by simpa using hb
      by_contra h; exact h0 (by rw [show mLen = 0 by omega]; rfl)
    refine WP.mono (copyLoop_ok L1 R1' (A := msg) (b := k - mLen) (n := mLen) hm0 (by omega_arith)
      (fun i hi => by rw [hrd, hwr]; exact hA i hi) (fun i hi j hj => hne i hi _ (by omega_arith)) x11
      (by rw [x12, off_off, show k - mLen - 1 + 1 = k - mLen by omega_arith]) x13 [])
      fun u2 ⟨L2, S2, R2⟩ => ⟨L2, S1.trans S2, R2⟩
  · have hm0 : mLen = 0 := by
      rw [x13] at hb
      by_contra h
      have : BitVec.ofNat 64 mLen ≠ 0 := fun e => h (by
        have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)] at this; exact this)
      simp at hb
      exact this hb
    subst hm0
    refine WP.block_nil ⟨L1, S1, ?_⟩
    refine (congrArg (fun V' => Rep u1.mem F S V' W) (funext fun x => ?_)).mp R1'
    simp only [cpV]; rw [ifn (by omega_arith)]

end

end VG.Proof.RsaOaep.AArch64

end

/-! ### `RsaOaep.AArch64.EncLay`, which this module and modules that import it used -/

section

/-!
# RSAES-OAEP encryption on AArch64: where everything is

As for decryption (`DecLay.lean`, `DecEntry.lean`): the function's buffers
(with `pre`, `X`) and its stack, from the inner frame's base `Q` (`ELay`), what the shared
contract says of them (`ELay.Ok`, `lay_ok`), `Ctx` between the frames'
pushes and pops, the pieces' `Lay`, `LabAt` and `Apart` from it, and the
prologue (`prologue_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64.Enc

open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Proof.RsaPkcs1Enc.AArch64.Enc (q_add add_add read8 write8 toNat_sub_k preserved_ne)
open VG.Proof.RsaOaep.AArch64.Dec (moveMem MoveOk moveMem_frame moveMem_read moveMem_moved moves_ok sub_trans)

/-- The arguments, the inner frame's base `Q`, the bytes `P` below it the
calls use, the buffers `X` read beyond those (`pre`) and the bytes `al` of
stack arguments. -/
structure ELay where
  out : Addr
  ol : BitVec 64
  n : Addr
  k : BitVec 64
  e : Addr
  el : BitVec 64
  lab : Addr
  labl : BitVec 64
  msg : Addr
  ml : BitVec 64
  sd : Addr
  sdl : BitVec 64
  scr : Addr
  sl : BitVec 64
  D : Nat
  Q : Addr
  P : Nat
  X : List Region
  al : Nat

namespace ELay

variable (L : ELay)

abbrev OUT : Region := ⟨L.out, L.k.toNat⟩
abbrev N : Region := ⟨L.n, L.k.toNat⟩
abbrev E : Region := ⟨L.e, L.el.toNat⟩
abbrev LAB : Region := ⟨L.lab, L.labl.toNat⟩
abbrev MSG : Region := ⟨L.msg, L.ml.toNat⟩
abbrev SD : Region := ⟨L.sd, L.D⟩
abbrev SCR : Region := ⟨L.scr, L.sl.toNat * 8⟩
abbrev FR : Region := ⟨L.Q, frameBytes⟩
abbrev LR : Region := ⟨L.Q + BitVec.ofNat 64 272, 16⟩
abbrev ARGS : Region := ⟨L.Q + BitVec.ofNat 64 288, L.al⟩
abbrev LOW : Region := ⟨L.Q - BitVec.ofNat 64 L.P, L.P⟩
abbrev STK : Region := ⟨L.Q - BitVec.ofNat 64 L.P, L.P + 288⟩

/-- The buffers the function only reads. -/
def ro : List Region := [L.N, L.E, L.LAB, L.MSG, L.SD]

/-- What the contract says of where the buffers and the stack are, and of
the lengths. -/
structure Ok : Prop where
  oS : L.OUT.Disjoint L.SCR
  oR : ∀ R ∈ L.ro, L.OUT.Disjoint R
  sR : ∀ R ∈ L.ro, L.SCR.Disjoint R
  oA : L.OUT.Disjoint L.ARGS
  sA : L.SCR.Disjoint L.ARGS
  kO : L.STK.Disjoint L.OUT
  kS : L.STK.Disjoint L.SCR
  kR : ∀ R ∈ L.ro, L.STK.Disjoint R
  bO : L.out.toNat + L.k.toNat ≤ 2 ^ 64
  bS : L.scr.toNat + L.sl.toNat * 8 ≤ 2 ^ 64
  bR : ∀ R ∈ L.ro, R.base.toNat + R.len ≤ 2 ^ 64
  nQ : L.Q.toNat + 328 ≤ 2 ^ 64
  pQ : L.P ≤ L.Q.toNat
  kv : Spec.Rsa.lenValid L.k.toNat
  olk : L.ol.toNat = L.k.toNat
  el1 : 1 ≤ L.el.toNat
  elk : L.el.toNat ≤ L.k.toNat
  slk : Spec.RsaPss.publicScratchWords L.k.toNat ≤ L.sl.toNat
  al40 : 40 ≤ L.al
  al80 : L.al ≤ 80
  nQa : L.Q.toNat + 288 + L.al ≤ 2 ^ 64
  xO : ∀ R ∈ L.X, R.Disjoint L.OUT
  xS : ∀ R ∈ L.X, R.Disjoint L.SCR
  xK : ∀ R ∈ L.X, L.STK.Disjoint R
  xw : ∀ R ∈ L.X, R.base.toNat + R.len ≤ 2 ^ 64

end ELay

theorem ro_E (L : ELay) : L.E ∈ L.ro := by simp [ELay.ro]
theorem ro_LAB (L : ELay) : L.LAB ∈ L.ro := by simp [ELay.ro]
theorem ro_MSG (L : ELay) : L.MSG ∈ L.ro := by simp [ELay.ro]
theorem ro_SD (L : ELay) : L.SD ∈ L.ro := by simp [ELay.ro]

/-- A range within a writable buffer. -/
def InW (L : ELay) (R : Region) : Prop := Region.Sub R L.OUT ∨ Region.Sub R L.SCR

namespace ELay.Ok

variable {L : ELay} (h : L.Ok)
include h

theorem k64 : 64 ≤ L.k.toNat := h.kv.1
theorem k1024 : L.k.toNat ≤ 1024 := h.kv.2

theorem s8192 : 8192 + Spec.Rsa.publicScratchWords L.k.toNat * 8 ≤ L.sl.toNat * 8 := by
  have := h.slk; unfold Spec.RsaPss.publicScratchWords at this; omega_using [this]

omit h in
theorem sub_stk {d n : Nat} (hd : d + n ≤ 288) : Region.Sub ⟨L.Q + BitVec.ofNat 64 d, n⟩ L.STK := by
  rw [q_add L.Q L.P d]; exact Offset.sub_base _ (by omega_using [hd])

omit h in
theorem low_stk : Region.Sub L.LOW L.STK := Region.sub_prefix (by omega_using [])

theorem fr_low {d n : Nat} (hd : d + n ≤ 328) : Region.Disjoint ⟨L.Q + BitVec.ofNat 64 d, n⟩ L.LOW :=
  Offset.disjoint_below _ (by have := h.nQ; have := h.pQ; omega_arith)

theorem fr_sep {d n d' n' : Nat} (hs : d + n ≤ d' ∨ d' + n' ≤ d) (h₁ : d + n ≤ 328) (h₂ : d' + n' ≤ 328) :
    Region.Disjoint ⟨L.Q + BitVec.ofNat 64 d, n⟩ ⟨L.Q + BitVec.ofNat 64 d', n'⟩ :=
  Offset.disjoint _ hs (by have := h.nQ; omega_using [h₁]) (by have := h.nQ; omega_using [h₂])

theorem stk_buf {d n : Nat} (hd : d + n ≤ 288) {R : Region} (hR : InW L R) :
    Region.Disjoint ⟨L.Q + BitVec.ofNat 64 d, n⟩ R := by
  have hs := sub_stk (L := L) hd
  rcases hR with hR | hR
  · exact (h.kO.sub_left hs).sub_right hR
  · exact (h.kS.sub_left hs).sub_right hR

theorem args_buf {d n : Nat} (h₁ : 288 ≤ d) (h₂ : d + n ≤ 328) {R : Region} (hR : InW L R) :
    Region.Disjoint ⟨L.Q + BitVec.ofNat 64 d, n⟩ R := by
  have hs : Region.Sub ⟨L.Q + BitVec.ofNat 64 d, n⟩ L.ARGS :=
    Offset.sub _ h₁ (by have := h.al40; omega_using [h₂, this])
  rcases hR with hR | hR
  · exact (h.oA.symm.sub_left hs).sub_right hR
  · exact (h.sA.symm.sub_left hs).sub_right hR

theorem ours_scr : Region.Sub ⟨L.scr, oRsa⟩ L.SCR := Region.sub_prefix (by have := h.s8192; unfold oRsa; omega_using [this])

omit h in
theorem ret_low (hP : 16 ≤ L.P) : Region.Sub (retR L.Q) L.LOW := Offset.sub_below _ hP (by omega_using [hP])

theorem geo (hP : 16 ≤ L.P) : Geo L.Q L.scr where
  F16 := by have := h.pQ; omega_using [hP, this]
  Fw := by have := h.nQ; unfold frameBytes; omega_using [this]
  Sw := by have := h.bS; have := h.s8192; unfold oRsa; omega_arith
  dFS := by
    have hf := sub_stk (L := L) (d := 0) (n := frameBytes) (by decide)
    rw [BitVec.add_zero] at hf
    exact (h.kS.sub_left hf).sub_right h.ours_scr
  dRS := (h.kS.sub_left (sub_trans (ELay.Ok.ret_low (L := L) hP) low_stk)).sub_right h.ours_scr
  dRF := by
    have := h.fr_low (d := 0) (n := frameBytes) (by decide)
    rw [BitVec.add_zero] at this
    exact (this.sub_right (ELay.Ok.ret_low (L := L) hP)).symm

end ELay.Ok

/-! ## Between the frames' pushes and pops -/

/-- Our stack argument `j`. -/
def ourArg (L : ELay) : Nat → BitVec 64
  | 0 => L.msg | 1 => L.ml | 2 => L.sd | 3 => L.sdl | _ => L.scr

structure Ctx (L : ELay) (g : Reg → BitVec 64) (vv : VReg → BitVec 128) (m₀ : Mem) (t : State) :
    Prop where
  rd : t.rd = [L.N, L.E, L.LAB, L.MSG, L.SD] ++ L.X ++ [L.ARGS]
  wr : t.wr = [L.FR, L.LR, L.OUT, L.SCR]
  sp : t.sp = L.Q
  cs : ∀ r ∈ preserved, r ≠ .x30 → t.gpr r = g r
  vs : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (vv r).extractLsb' 0 64
  lr : t.mem.readW (L.Q + BitVec.ofNat 64 272) 64 = g .x30
  args : ∀ j < 5, t.mem.readW (L.Q + BitVec.ofNat 64 (288 + 8 * j)) 64 = ourArg L j
  frame : Frame [L.OUT, L.SCR, L.STK] m₀ t.mem

/-- The slots of our arguments, as the frame's words `W`. -/
structure Slots (L : ELay) (W : Nat → BitVec 64) : Prop where
  scr : W 12 = L.scr
  out : W 19 = L.out
  n : W 20 = L.n
  k : W 21 = L.k
  e : W 22 = L.e
  el : W 23 = L.el
  sl : W 24 = L.sl
  lab : W 25 = L.lab
  labl : W 26 = L.labl
  msg : W 27 = L.msg
  ml : W 28 = L.ml
  sd : W 29 = L.sd

theorem Slots.of {L : ELay} {W W' : Nat → BitVec 64} (h : Slots L W)
    (hW : ∀ j, 12 ≤ j → j ≤ 29 → (j = 12 ∨ 19 ≤ j) → W' j = W j) : Slots L W' :=
  ⟨(hW 12 (by decide) (by decide) (by decide)).trans h.scr, (hW 19 (by decide) (by decide) (by decide)).trans h.out,
    (hW 20 (by decide) (by decide) (by decide)).trans h.n, (hW 21 (by decide) (by decide) (by decide)).trans h.k,
    (hW 22 (by decide) (by decide) (by decide)).trans h.e, (hW 23 (by decide) (by decide) (by decide)).trans h.el,
    (hW 24 (by decide) (by decide) (by decide)).trans h.sl, (hW 25 (by decide) (by decide) (by decide)).trans h.lab,
    (hW 26 (by decide) (by decide) (by decide)).trans h.labl, (hW 27 (by decide) (by decide) (by decide)).trans h.msg,
    (hW 28 (by decide) (by decide) (by decide)).trans h.ml, (hW 29 (by decide) (by decide) (by decide)).trans h.sd⟩

namespace Ctx

variable {L : ELay} {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {t t' : State}
  (hc : Ctx L g vv m₀ t) (hL : L.Ok)
include hc hL

omit hc in
theorem kept_apart (hP : 16 ≤ L.P) {ws : List Region} (hws : ∀ r ∈ ws, Region.Sub r L.OUT) {d : Nat}
    (hd : 272 ≤ d) (hd₂ : d + 8 ≤ 288 ∨ 288 ≤ d) (hd' : d + 8 ≤ 328) :
    ∀ r ∈ ⟨L.Q, frameBytes⟩ :: ⟨L.scr, oRsa⟩ :: retR L.Q :: ws, Region.Disjoint ⟨L.Q + BitVec.ofNat 64 d, 8⟩ r := by
  have hb : ∀ R, InW L R → Region.Disjoint ⟨L.Q + BitVec.ofNat 64 d, 8⟩ R := fun R hR =>
    hd₂.elim (fun h₁ => hL.stk_buf h₁ hR) fun h₁ => hL.args_buf h₁ hd' hR
  intro r hr
  simp only [List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · have := hL.fr_sep (d := d) (n := 8) (d' := 0) (n' := frameBytes) (by unfold frameBytes; omega_using [hd]) hd'
      (by decide)
    rwa [BitVec.add_zero] at this
  · exact hb _ (.inr hL.ours_scr)
  · exact (hL.fr_low hd').sub_right (ELay.Ok.ret_low (L := L) hP)
  · exact hb _ (.inl (hws r hr))

/-- A piece's `Step`, writing only within `out` outside the frame and our
working space, keeps `Ctx`. -/
theorem step (hP : 16 ≤ L.P) {ws : List Region} (hS : Step L.Q L.scr ws t t')
    (hws : ∀ r ∈ ws, Region.Sub r L.OUT) : Ctx L g vv m₀ t' := by
  have hk : ∀ d, 272 ≤ d → (d + 8 ≤ 288 ∨ 288 ≤ d) → d + 8 ≤ 328 →
      t'.mem.readW (L.Q + BitVec.ofNat 64 d) 64 = t.mem.readW (L.Q + BitVec.ofNat 64 d) 64 :=
    fun d h₁ h₂ h₃ => hS.frame.readW (Region.contains_self _ _) (kept_apart hL hP hws h₁ h₂ h₃) (by decide)
  refine ⟨hS.rd.trans hc.rd, hS.wr.trans hc.wr, hS.sp.trans hc.sp,
    fun r hr h30 => (hS.cs r hr h30).trans (hc.cs r hr h30), fun r hr => (hS.vec r hr).trans (hc.vs r hr),
    (hk 272 (by decide) (by decide) (by decide)).trans hc.lr,
    fun j hj => (hk _ (by omega_using []) (by omega_using []) (by omega_using [hj])).trans (hc.args j hj),
    hc.frame.trans (hS.frame.sub fun r hr => ?_)⟩
  simp only [List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · have hf := ELay.Ok.sub_stk (L := L) (d := 0) (n := frameBytes) (by decide)
    rw [BitVec.add_zero] at hf
    exact ⟨L.STK, by simp, hf⟩
  · exact ⟨L.SCR, by simp, hL.ours_scr⟩
  · exact ⟨L.STK, by simp, sub_trans (ELay.Ok.ret_low (L := L) hP) ELay.Ok.low_stk⟩
  · exact ⟨L.OUT, by simp, hws r hr⟩

theorem lay (hP : 16 ≤ L.P) {V : Nat → Byte} {W : Nat → BitVec 64} (R : Rep t.mem L.Q L.scr V W)
    (hW : W 12 = L.scr) : Lay t L.Q L.scr where
  sp := hc.sp
  fr := Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨L.FR, by rw [hc.wr]; simp, 0, (BitVec.add_zero _).symm, by simp⟩
  sc := Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨L.SCR, by rw [hc.wr]; simp, 0, (BitVec.add_zero _).symm, by
      have := hL.s8192; show 0 + oRsa ≤ L.sl.toNat * 8; unfold oRsa; omega_using [this]⟩
  slot := by
    have := R.fr 12 (by decide)
    rw [hW] at this
    exact this
  geo := hL.geo hP

theorem labAt (hP : 16 ≤ L.P) {W : Nat → BitVec 64} (hS : Slots L W) :
    LabAt t L.Q L.scr W L.lab L.labl.toNat where
  hl := hS.lab
  hll := by rw [hS.labl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  len := L.labl.isLt
  cov := Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨L.LAB, by rw [hc.rd]; simp, 0, (BitVec.add_zero _).symm, by simp⟩
  dS := ((hL.sR _ (ro_LAB L)).sub_left hL.ours_scr).symm
  dF := by
    have hf := ELay.Ok.sub_stk (L := L) (d := 0) (n := frameBytes) (by decide)
    rw [BitVec.add_zero] at hf
    exact ((hL.kR _ (ro_LAB L)).sub_left hf).symm
  dK := (hL.kR _ (ro_LAB L)).sub_left (sub_trans (ELay.Ok.ret_low (L := L) hP) ELay.Ok.low_stk)

/-- A read-only buffer's byte, as on entry. -/
theorem byte_ro {R : Region} (hR : R ∈ L.ro) {i : Nat} (hi : i < R.len) :
    t.mem (R.base + BitVec.ofNat 64 i) = m₀ (R.base + BitVec.ofNat 64 i) :=
  hc.frame.bytes (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [(hL.oR R hR).symm, (hL.sR R hR).symm, (hL.kR R hR).symm])
    (by have := hL.bR R hR; omega_using [this]) hi

theorem bytes_ro {R : Region} (hR : R ∈ L.ro) :
    Spec.Rsa.bytesAt t.mem R.base R.len = Spec.Rsa.bytesAt m₀ R.base R.len :=
  RsaPkcs1Enc.AArch64.Enc.bytesAt_eq fun _ hi => hc.byte_ro hL hR hi

end Ctx

end VG.Proof.RsaOaep.AArch64.Enc

end

end

/-!
# RSAES-OAEP encryption on AArch64: `EM`

`encEm` (`encEm_ok`): `EM` before masking, `0x00 ‖ seed ‖ lHash ‖ 0…0 ‖ 0x01
‖ M`, in our working space (`EmAt`), from the seed, the label and the
message as on entry, with `lHash` by the hash function of the table that is
our stack argument 8, whose address it leaves in its slot.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64.Enc

open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Impl.RsaOaep.AArch64.Mgf1 (seqs)
open VG.Proof.Mgf1 (ifp ifn)
open VG.Impl.Pbkdf2.Md.AArch64 (Hash)
open VG.Proof.Pbkdf2.Md.AArch64.Calls (StreamOK)
open VG.Impl.RsaOaep.AArch64.Mgf1.Table (Fns)

theorem nil_ws {L : ELay} : ∀ r ∈ ([] : List Region), Region.Sub r L.OUT :=
  fun _ h => absurd h List.not_mem_nil

theorem bytesAt_getD (m : Mem) (p : Addr) {n i : Nat} (hi : i < n) :
    (Spec.Rsa.bytesAt m p n).getD i 0 = m (p + BitVec.ofNat 64 i) := by
  simp [Spec.Rsa.bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

variable {Hl : Hash} (hH : StreamOK Hl.stream)

include hH in
theorem encEm_ok {Hs : Spec.Mgf1.Hash} (hHh : ∀ x, Hs.hash x = hH.SH.H.hash x) {f : Fns} {L : ELay} (hL : L.Ok)
    (hP : 16 ≤ L.P) (hD : L.D = Hl.D) {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {t : State}
    (hc : Ctx L g vv m₀ t) {V : Nat → Byte} {W : Nat → BitVec 64} (R : Rep t.mem L.Q L.scr V W)
    (hS : Slots L W) (h11 : W 11 = BitVec.ofNat 64 Hl.D) (hk : 2 * Hl.D + 2 + L.ml.toNat ≤ L.k.toNat) {p : Addr}
    (T : Table.Tab Hl.stream f L.Q L.scr p (arg 8) t) :
    WP isa (encEm f) t fun t' => Ctx L g vv m₀ t' ∧ ∃ V', Rep t'.mem L.Q L.scr V' (upd W 32 p) ∧
      EmAt V' L.k.toNat Hl.D (Spec.Rsa.bytesAt m₀ L.sd Hl.D)
        (Hs.hash (Spec.Rsa.bytesAt m₀ L.lab L.labl.toNat)) (Spec.Rsa.bytesAt m₀ L.msg L.ml.toNat) L.ml.toNat := by
  obtain ⟨-, hzF, -, hzDF, hD0⟩ := sizes hH
  have hD64 : Hl.D ≤ 64 := Nat.le_trans hzDF hzF
  replace hD0 : 0 < Hl.D := hD0
  have hk1024 := hL.k1024
  have c0 : oEm = 0 := rfl
  have cR : oRsa = 8192 := rfl
  have hS' : Slots L (upd W 32 p) := hS.of fun j _ h2 _ => by simp only [upd]; rw [ifn (by omega_arith)]
  have hk3 : (upd W 32 p) 21 = BitVec.ofNat 64 L.k.toNat := by rw [hS'.k, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm3 : (upd W 32 p) 28 = BitVec.ofNat 64 L.ml.toNat := by rw [hS'.ml, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The seed's and the message's bytes are apart from our working space.
  have hsdS : ∀ i < Hl.D, ∀ j < oRsa, off L.sd i ≠ off L.scr j := fun i hi j hj
      (h' : L.sd + BitVec.ofNat 64 i = L.scr + BitVec.ofNat 64 j) =>
    (hL.sR _ (ro_SD L)) _ (hL.ours_scr _ (Offset.contains_base L.scr (d := j) (n := 1) (by omega_arith) (by omega_arith)))
      (h' ▸ Offset.contains_base L.sd (d := i) (n := 1) (k := L.D) (by omega_arith)
        (by have := hL.bR _ (ro_SD L); simp only at this; omega_arith))
  have hmsS : ∀ i < L.ml.toNat, ∀ j < oRsa, off L.msg i ≠ off L.scr j := fun i hi j hj
      (h' : L.msg + BitVec.ofNat 64 i = L.scr + BitVec.ofNat 64 j) =>
    (hL.sR _ (ro_MSG L)) _ (hL.ours_scr _ (Offset.contains_base L.scr (d := j) (n := 1) (by omega_arith) (by omega_arith)))
      (h' ▸ Offset.contains_base L.msg (d := i) (n := 1) (k := L.ml.toNat) (by omega_arith)
        (by have := hL.bR _ (ro_MSG L); simp only at this; omega_arith))
  have inRd : ∀ {u : State} {R : Region}, Ctx L g vv m₀ u → R ∈ [L.N, L.E, L.LAB, L.MSG, L.SD] ++ L.X ++ [L.ARGS] →
      ∀ {a : Addr} {n : Nat}, R.Contains a n → InRegions (u.rd ++ u.wr) a n := fun hcu hR _ _ h3 =>
    ⟨_, List.mem_append_left _ (by rw [hcu.rd]; exact hR), h3⟩
  unfold encEm seqs seqs seqs seqs seqs
  -- `EM`'s place cleared.
  refine WP.seq (WP.mono (Table.wp_sy (clearEm_ok (hc.lay hL hP R hS.scr) R)) fun t1 ⟨⟨_, S1, R1⟩, sy1⟩ => ?_)
  have hc1 := hc.step hL hP S1 nil_ws
  -- The seed.
  refine WP.seq (WP.mono (Table.wp_sy (copySeed_ok (hc1.lay hL hP R1 hS.scr) R1 h11 hS.sd hD0 hD64
    (fun i hi => inRd hc1 (by simp) (Offset.contains_base L.sd (d := i) (n := 1) (k := L.D) (by omega_arith)
      (by have := hL.bR _ (ro_SD L); simp only at this; omega_arith)))
    (fun i hi j hj => hsdS i hi _ (by unfold oEm; omega_arith)))) fun t2 ⟨⟨_, S2, R2⟩, sy2⟩ => ?_)
  have hc2 := hc1.step hL hP S2 nil_ws
  -- The table's address to its slot.
  have T2 := (T.step S1 sy1).step S2 sy2
  refine WP.seq (WP.mono (Table.wp_sy (tabSlot_ok (by decide) (hc2.lay hL hP R2 hS.scr) R2 T2))
    fun t2' ⟨⟨L2', S2', R2', _⟩, sy2'⟩ => ?_)
  have hc2' := hc2.step hL hP S2' nil_ws
  -- The label's hash.
  refine WP.seq (WP.mono (hashLabelT_ok hH (Hs := Hs) hHh (T2.step S2' sy2') L2' R2' (by simp [upd])
    (hc2'.labAt hL hP hS') (o := oDig) (.inl rfl)) fun t3 ⟨_, S3, V3, R3, hV3, hV3'⟩ => ?_)
  have hc3 := hc2'.step hL hP S3 nil_ws
  have hlab := hc2'.bytes_ro hL (ro_LAB L)
  simp only at hlab
  rw [hlab] at hV3'
  -- `lHash` after the seed.
  refine WP.seq (WP.mono (copyLh_ok (hc3.lay hL hP R3 hS'.scr) R3 (D := Hl.D) (by simp [upd, h11]) hD0 hD64) fun t4 ⟨_, S4, R4⟩ => ?_)
  have hc4 := hc3.step hL hP S4 nil_ws
  -- `0x01` and the message.
  refine WP.mono (putMsg_ok (hc4.lay hL hP R4 hS'.scr) R4 hk3 hm3 hS'.msg (by omega_arith) hk1024
    (fun i hi => inRd hc4 (by simp) (Offset.contains_base L.msg (d := i) (n := 1) (k := L.ml.toNat) (by omega_arith)
      (by have := hL.bR _ (ro_MSG L); simp only at this; omega_arith)))
    hmsS) fun t5 ⟨_, S5, R5⟩ => ⟨hc4.step hL hP S5 nil_ws, _, R5, ?_⟩
  have nl : ∀ x, x < oSt → ¬ inR (labR oDig) x := fun x hx => by
    simp only [labR, inR_cons, inR_nil, or_false]; unfold oSt oDig oW at *; omega_arith
  have bsd : ∀ i < Hl.D, t1.mem (off L.sd i) = (Spec.Rsa.bytesAt m₀ L.sd Hl.D).getD i 0 := fun i hi => by
    rw [bytesAt_getD _ _ hi]
    exact hc1.byte_ro hL (ro_SD L) (by simp only; omega_arith)
  have bms : ∀ i < L.ml.toNat, t4.mem (off L.msg i) = (Spec.Rsa.bytesAt m₀ L.msg L.ml.toNat).getD i 0 :=
    fun i hi => by
      rw [bytesAt_getD _ _ hi]
      exact hc4.byte_ro hL (ro_MSG L) (by simp only; omega_arith)
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i h1 h2 => ?_, ?_, fun i hi => ?_⟩
  · simp only [cpV, upd]
    rw [ifn (by omega_arith), ifn (by omega_arith), ifn (by unfold oEm; omega_arith), hV3 _ (nl _ (by unfold oSt; omega_arith))]
    simp only [cpV, zV]
    rw [ifn (by unfold oEm; omega_arith), ifp (by unfold oEm; omega_arith)]
  · simp only [cpV, upd]
    rw [ifn (by omega_arith), ifn (by omega_arith), ifn (by unfold oEm; omega_arith), hV3 _ (nl _ (by unfold oSt; omega_arith))]
    simp only [cpV]
    rw [ifp (by unfold oEm; omega_arith), show 1 + i - (oEm + 1) = i by unfold oEm; omega_arith, bsd i hi]
  · simp only [cpV, upd]
    rw [ifn (by omega_arith), ifn (by omega_arith), ifp (by unfold oEm; omega_arith),
      show 1 + Hl.D + i - (oEm + 1 + Hl.D) = i by unfold oEm; omega_arith, hV3' i hi]
  · simp only [cpV, upd]
    rw [ifn (by omega_arith), ifn (by omega_arith), ifn (by unfold oEm; omega_arith), hV3 _ (nl _ (by unfold oSt; omega_arith))]
    simp only [cpV, zV]
    rw [ifn (by unfold oEm; omega_arith), ifp (by unfold oEm; omega_arith)]
  · simp only [cpV, upd]
    rw [ifn (by omega_arith)]; rfl
  · simp only [cpV]
    rw [ifp (by omega_arith), show L.k.toNat - L.ml.toNat + i - (L.k.toNat - L.ml.toNat) = i by omega_arith, bms i hi]

end VG.Proof.RsaOaep.AArch64.Enc
