module

public import VerifiedGarbage.Proof.RsaOaep.AArch64.DecEntry
import VerifiedGarbage.Proof.RsaOaep.AArch64.Mgf
public import VerifiedGarbage.Proof.HashTable.AArch64
import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncCorrect
import VerifiedGarbage.Proof.Mgf1.Bytes
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.RsaOaep.AArch64.LabelT
import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncCall
public import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.DecCallee
import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncEntry
import VerifiedGarbage.Proof.Framework.Offset

/-! ### `RsaOaep.AArch64.DecPriv`, which this module and modules that import it used -/

section

/-!
# RSAES-OAEP decryption on AArch64: the private-key operation

`privArgs` (`privW_ok`, `privR_ok`) puts the rest of `scratch` in the frame's
words 10 and 11 and `vg_rsa_private_checked`'s registers: `EM`'s place at
the start of our working space (`k` bytes), `n`, `e` and the ciphertext.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64.Dec

open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Proof.Mgf1 (ifp ifn)
open VG.Proof.RsaPkcs1Enc.AArch64 (PrivImpl privK)
open VG.Proof.RsaPkcs1Enc.AArch64.Enc (gpr_ce stackArg_ce bytesAt_eq read8 write8)

namespace Ctx

variable {L : DLay} {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {t : State}
  (hc : Ctx L g vv m₀ t) (hL : L.Ok)
include hc hL

/-- A byte of a buffer the function only reads, as on entry. -/
theorem byte_ro {R : Region} (hR : R ∈ L.ro) {i : Nat} (hi : i < R.len) :
    t.mem (R.base + BitVec.ofNat 64 i) = m₀ (R.base + BitVec.ofNat 64 i) :=
  hc.frame.bytes (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [(hL.oR R hR).symm, (hL.mR R hR).symm, (hL.sR R hR).symm, (hL.kR R hR).symm])
    (by have := hL.bR R hR; omega_arith) hi

/-- The bytes of a buffer the function only reads, as on entry. -/
theorem bytes_ro {R : Region} (hR : R ∈ L.ro) :
    Spec.Rsa.bytesAt t.mem R.base R.len = Spec.Rsa.bytesAt m₀ R.base R.len :=
  bytesAt_eq fun _ hi => hc.byte_ro hL hR hi

end Ctx

/-! ## The arguments -/

/-- The frame's words with the rest of `scratch` in words 10 and 11. -/
def privW (L : DLay) (W : Nat → BitVec 64) : Nat → BitVec 64 :=
  upd (upd W 10 (L.scr + BitVec.ofNat 64 8192)) 11 (L.sl - BitVec.ofNat 64 1024)

theorem privArgs_eq : privArgs = (scrRsa .x10 ++ ([.ldrSp .x11 sScrLen, .subImm .x .x11 .x11 1024,
    .str .x .x10 .x9 80, .str .x .x11 .x9 88] : List Instr)) ++ (scr .x0 oEm ++ ([.ldrSp .x1 sK, .ldrSp .x2 sN,
    .ldrSp .x3 sK, .ldrSp .x4 sE, .ldrSp .x5 sEl, .ldrSp .x6 (arg 11), .ldrSp .x7 sK] : List Instr)) := rfl

section
variable {L : DLay} {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {t : State}

theorem privW_ok (hL : L.Ok) (hP : 16 ≤ L.P) (hc : Ctx L g vv m₀ t) (h9 : t.gpr .x9 = L.Q) {V : Nat → Byte}
    {W : Nat → BitVec 64} (R : Rep t.mem L.Q L.scr V W) (hS : Slots L W) :
    WP isa (.block (scrRsa .x10 ++ ([.ldrSp .x11 sScrLen, .subImm .x .x11 .x11 1024, .str .x .x10 .x9 80,
      .str .x .x11 .x9 88] : List Instr))) t fun u =>
        Ctx L g vv m₀ u ∧ u.gpr .x9 = L.Q ∧ Rep u.mem L.Q L.scr V (privW L W) := by
  obtain Ly := hc.lay hL hP R hS.scr
  have G' := Ly.geo
  obtain h96 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 96) 8 := Ly.ld (d := 96) (by decide)
  obtain h192 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 192) 8 := Ly.ld (d := 192) (by decide)
  obtain w80 : InRegions t.wr (L.Q + BitVec.ofNat 64 80) 8 := Ly.st (d := 80) (by decide)
  obtain w88 : InRegions t.wr (L.Q + BitVec.ofNat 64 88) 8 := Ly.st (d := 88) (by decide)
  have hs : t.mem.read (L.Q + BitVec.ofNat 64 96) 8 = L.scr := Ly.slot
  obtain hsl := R.rd8 (d := 192) (k := 24) rfl (by decide) hS.sl
  refine WP.mono (Q := fun (u : State) => u.mem = (t.mem.write (off L.Q 80) 8 (L.scr + BitVec.ofNat 64 8192)).write
      (off L.Q 88) 8 (L.sl - BitVec.ofNat 64 1024) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.sp = t.sp ∧ u.v = t.v ∧
      u.gpr .x9 = t.gpr .x9 ∧ (∀ r ∈ preserved, r ≠ .x30 → u.gpr r = t.gpr r)) ?_
    fun u ⟨hm, hrd, hwr, hsp, hv, hx9, hcs⟩ => ?_
  · oaep_run [scrRsa, sScr, sScrLen, oRsa, h9, h96, h192, w80, w88, Ly.sp, hs, hsl,
      imm16 (show 8192 < 65536 by decide)]
    oaep_fin
  obtain R' : Rep u.mem L.Q L.scr V (privW L W) := by
    rw [hm]; exact (R.wq G' (k := 10) (by decide) _).wq G' (k := 11) (by decide) _
  obtain S : Step L.Q L.scr [] t u := ⟨hrd, hwr, hsp, hcs, fun r _ => by rw [hv], by
    rw [hm]
    exact Frame.write (Frame.write (Frame.refl _ _) (List.mem_cons_self ..) _ (cF L.Q (by decide)))
      (List.mem_cons_self ..) _ (cF L.Q (by decide))⟩
  exact ⟨hc.step hL hP S fun r h => absurd h List.not_mem_nil, hx9.trans h9, R'⟩

/-- The call's registers. -/
structure Ready (L : DLay) (t : State) : Prop where
  x0 : t.gpr .x0 = L.scr + BitVec.ofNat 64 0
  x1 : t.gpr .x1 = L.k
  x2 : t.gpr .x2 = L.n
  x3 : t.gpr .x3 = L.k
  x4 : t.gpr .x4 = L.e
  x5 : t.gpr .x5 = L.el
  x6 : t.gpr .x6 = L.ct
  x7 : t.gpr .x7 = L.k

theorem privR_ok (hL : L.Ok) (hP : 16 ≤ L.P) (hc : Ctx L g vv m₀ t) {V : Nat → Byte} {W : Nat → BitVec 64}
    (R : Rep t.mem L.Q L.scr V W) (hS : Slots L W) :
    WP isa (.block (scr .x0 oEm ++ ([.ldrSp .x1 sK, .ldrSp .x2 sN, .ldrSp .x3 sK, .ldrSp .x4 sE, .ldrSp .x5 sEl,
      .ldrSp .x6 (arg 11), .ldrSp .x7 sK] : List Instr))) t fun u =>
        Ctx L g vv m₀ u ∧ u.mem = t.mem ∧ Ready L u := by
  obtain Ly := hc.lay hL hP R hS.scr
  obtain h96 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 96) 8 := Ly.ld (d := 96) (by decide)
  obtain h160 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 160) 8 := Ly.ld (d := 160) (by decide)
  obtain h168 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 168) 8 := Ly.ld (d := 168) (by decide)
  obtain h176 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 176) 8 := Ly.ld (d := 176) (by decide)
  obtain h184 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 184) 8 := Ly.ld (d := 184) (by decide)
  obtain h376 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 376) 8 :=
    ⟨L.ARGS, by rw [hc.rd]; simp, Offset.contains _ (by decide) (by have := hL.al136; omega_arith)
      (by have := hL.al152; omega_arith)⟩
  have hs : t.mem.read (L.Q + BitVec.ofNat 64 96) 8 = L.scr := Ly.slot
  obtain rk := R.rd8 (d := 168) (k := 21) rfl (by decide) hS.k
  obtain rn := R.rd8 (d := 160) (k := 20) rfl (by decide) hS.n
  obtain re := R.rd8 (d := 176) (k := 22) rfl (by decide) hS.e
  obtain rel := R.rd8 (d := 184) (k := 23) rfl (by decide) hS.el
  obtain rct : t.mem.read (L.Q + BitVec.ofNat 64 376) 8 = L.ct := by rw [read8]; exact hc.args 11 (by decide)
  refine WP.mono (Q := fun (u : State) => u.mem = t.mem ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.sp = t.sp ∧ u.v = t.v ∧
      (∀ r ∈ preserved, r ≠ .x30 → u.gpr r = t.gpr r) ∧ Ready L u) ?_
    fun u ⟨hm, hrd, hwr, hsp, hv, hcs, hr⟩ =>
      ⟨hc.step hL hP (Step.blk [] hrd hwr hsp hv hcs hm) fun r h => absurd h List.not_mem_nil, hm, hr⟩
  oaep_run [scr, Mgf1.scr, Impl.RsaOaep.AArch64.lay, sScr, sK, sN, sE, sEl, arg, frameBytes, oEm, h96, h160, h168, h176, h184, h376,
    Ly.sp, hs, rk, rn, re, rel, rct]
  refine ⟨trivial, trivial, trivial, trivial, trivial, cs_rfl, ?_⟩
  constructor <;> simp only [RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, Size.bits, BitVec.setWidth_eq]

end

/-! ## The call -/

abbrev privWr (L : DLay) : List Region :=
  [⟨L.scr + BitVec.ofNat 64 0, L.k.toNat⟩, ⟨L.scr + BitVec.ofNat 64 8192, (L.sl - BitVec.ofNat 64 1024).toNat * 8⟩]

/-- What the private-key operation gives, from the buffers on entry. -/
def privOut (L : DLay) (m₀ : Mem) : Spec.Rsa.Outcome :=
  Spec.Rsa.privateChecked (Spec.Rsa.bytesAt m₀ L.n L.k.toNat) (Spec.Rsa.bytesAt m₀ L.e L.el.toNat)
    (Spec.Rsa.bytesAt m₀ L.ct L.k.toNat) (Spec.Rsa.bytesAt m₀ L.p L.pl.toNat)
    (Spec.Rsa.bytesAt m₀ L.q L.ql.toNat) (Spec.Rsa.bytesAt m₀ L.dp L.pl.toNat)
    (Spec.Rsa.bytesAt m₀ L.dq L.ql.toNat) (Spec.Rsa.bytesAt m₀ L.qi L.pl.toNat)

/-- The private-key operation's stack arguments in the frame's first twelve
words. -/
structure CallArgs (L : DLay) (W : Nat → BitVec 64) : Prop where
  p : W 0 = L.p
  args : ∀ j < 9, W (j + 1) = ourArg L j
  s10 : W 10 = L.scr + BitVec.ofNat 64 8192
  s11 : W 11 = L.sl - BitVec.ofNat 64 1024

section
variable {L : DLay} {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {t : State}

theorem sl_sub (hL : L.Ok) : (L.sl - BitVec.ofNat 64 1024).toNat = L.sl.toNat - 1024 :=
  RsaPkcs1Enc.AArch64.Enc.toNat_sub_k (by have := hL.s8192; omega_arith)

theorem scr8192 (hL : L.Ok) : (L.scr + BitVec.ofNat 64 8192).toNat = L.scr.toNat + 8192 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8192) (by decide)]
  have := hL.k64
  exact Nat.mod_eq_of_lt (by have := hL.bS; have := hL.s8192; unfold Spec.Rsa.scratchWords at *; omega_arith)

/-- After the call. -/
structure Called (L : DLay) (g : Reg → BitVec 64) (vv : VReg → BitVec 128) (m₀ : Mem) (W : Nat → BitVec 64)
    (t' : State) : Prop where
  ctx : Ctx L g vv m₀ t'
  rep : Rep t'.mem L.Q L.scr (fun o => t'.mem (off L.scr o)) W
  out : Spec.Rsa.writtenOutcome t'.mem (L.scr + BitVec.ofNat 64 0) L.k.toNat ((t'.gpr .x0).setWidth 32)
    (privOut L m₀)

end

end VG.Proof.RsaOaep.AArch64.Dec

end

end

/-!
# RSAES-OAEP decryption on AArch64: correctness

The frames' pushes, the prologue (`prologue_ok`), the private-key operation
(`privW_ok`, `privR_ok`), its result to its slot and the check
of `k` (`resK_ok`): zeros to `out` and `*msg_len` if `k` is too small
(`decFail_ok`), the decoding otherwise (`decMain_ok`); and the pops:
`dec_ok`, for every implementation of the hash functions and of
`vg_rsa_private_checked`, against the shared contract.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64.Dec

open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Proof.Mgf1 (ifp ifn)
open VG.Impl.Pbkdf2.Md.AArch64 (Hash Stream)
open VG.Impl.RsaOaep.AArch64.Mgf1.Table (Fns)
open VG.Proof.Pbkdf2.Md.AArch64 (MdHash)
open VG.Proof.HashTable.AArch64 (tables fnsOf Coh tabOK_of held_tableOf hashAt_tableOf)
open VG.Proof.Pbkdf2.Md.AArch64.Calls (StreamOK)
open VG.Proof.RsaPkcs1Enc.AArch64 (PrivImpl)
open VG.Proof.RsaPkcs1Enc.AArch64.Enc (add_add)

/-- The private-key operation's result to its slot, zero-extended, and the
check of `k`: `x11` all ones iff `k < 2 hLen + 2`. -/
theorem resK_ok {D : Nat} {u : State} {F S : Addr} (Ly : Lay u F S) {V : Nat → Byte} {W : Nat → BitVec 64}
    (R : Rep u.mem F S V W) (h11 : W 11 = BitVec.ofNat 64 D) {k : Nat} (hk : W 21 = BitVec.ofNat 64 k) (hk' : k ≤ 1024)
    (hD : 2 * D + 2 < 65536) :
    WP isa (.block (([.logic .orr .w .x0 .x0 .x0, .addSp .x9 0, .str .x .x0 .x9 sR] : List Instr) ++ chkK)) u
      fun u' => Lay u' F S ∧ Step F S [] u u' ∧
        Rep u'.mem F S V (upd W 28 (((u.gpr .x0).setWidth 32).setWidth 64)) ∧
        u'.gpr .x11 = if 2 * D + 2 ≤ k then 0 else BitVec.allOnes 64 := by
  have G' := Ly.geo
  have h168 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 168) 8 := Ly.ld (d := 168) (by decide)
  have w224 : InRegions u.wr (F + BitVec.ofNat 64 224) 8 := Ly.st (d := 224) (by decide)
  have R1 : Rep (u.mem.write (off F 224) 8 (((u.gpr .x0).setWidth 32).setWidth 64)) F S V
      (upd W 28 (((u.gpr .x0).setWidth 32).setWidth 64)) := R.wq G' (k := 28) (by decide) _
  have h88 : InRegions (u.rd ++ u.wr) (F + BitVec.ofNat 64 88) 8 := Ly.ld (d := 88) (by decide)
  have rD : (u.mem.write (off F 224) 8 (((u.gpr .x0).setWidth 32).setWidth 64)).read
      (F + BitVec.ofNat 64 88) 8 = BitVec.ofNat 64 D :=
    R1.rd8 (d := 88) (k := 11) rfl (by decide) (by simp only [upd]; exact h11)
  have rk : (u.mem.write (off F 224) 8 (((u.gpr .x0).setWidth 32).setWidth 64)).read
      (F + BitVec.ofNat 64 168) 8 = BitVec.ofNat 64 k :=
    R1.rd8 (d := 168) (k := 21) rfl (by decide) (by simp only [upd]; exact hk)
  refine WP.mono (Q := fun (u' : State) => u'.mem = u.mem.write (off F 224) 8 (((u.gpr .x0).setWidth 32).setWidth 64) ∧
      u'.rd = u.rd ∧ u'.wr = u.wr ∧ u'.sp = u.sp ∧ u'.v = u.v ∧ (∀ r ∈ preserved, r ≠ .x30 → u'.gpr r = u.gpr r) ∧
      u'.gpr .x11 = if 2 * D + 2 ≤ k then 0 else BitVec.allOnes 64) ?_
    fun u' ⟨hm, hrd, hwr, hsp, hv, hcs, x11⟩ => ?_
  · oaep_run [chkK, sR, sK, sH, h88, h168, w224, Ly.sp, rk, rD, BitVec.ofNat_add_ofNat, ← Nat.two_mul, sbc_self,
      BitVec.add_zero, BitVec.or_self]
    refine ⟨trivial, trivial, trivial, trivial, trivial, cs_rfl, ?_⟩
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega_arith),
      Nat.mod_eq_of_lt (show 2 * D + 2 < 2 ^ 64 by omega_arith)]
  have R' : Rep u'.mem F S V (upd W 28 (((u.gpr .x0).setWidth 32).setWidth 64)) := by rw [hm]; exact R1
  have S' : Step F S [] u u' := ⟨hrd, hwr, hsp, hcs, fun r _ => by rw [hv], by
    rw [hm]; exact Frame.write (Frame.refl _ _) (List.mem_cons_self ..) _ (cF F (by decide))⟩
  refine ⟨Ly.congr hsp hwr ?_, S', R', x11⟩
  rw [show sScr = 8 * 12 from rfl, R'.fr 12 (by decide), R.fr 12 (by decide)]
  rfl

/-! ## After the prologue -/

/-- What the body leaves: `Ctx`, and `out`, `*msg_len` and the result as
decryption with the private-key operation's outcome says. -/
def Fin (Hs Gs : Spec.Mgf1.Hash) (L : DLay) (g : Reg → BitVec 64) (vv : VReg → BitVec 128) (m₀ : Mem)
    (u : State) : Prop :=
  Ctx L g vv m₀ u ∧ Spec.RsaOaep.writtenDecrypt u.mem L.out L.ml L.k.toNat ((u.gpr .x0).setWidth 32)
    (decOut Hs Gs (Spec.Rsa.bytesAt m₀ L.lab L.labl.toNat) (privOut L m₀))

/-- The result in its slot and `EM` in our working space, from the call. -/
theorem resD_of {L : DLay} {m₀ : Mem} {u : State} {W : Nat → BitVec 64}
    (hw : Spec.Rsa.writtenOutcome u.mem (L.scr + BitVec.ofNat 64 0) L.k.toNat ((u.gpr .x0).setWidth 32)
      (privOut L m₀)) :
    ResD (fun o => u.mem (off L.scr o)) (upd W 28 (((u.gpr .x0).setWidth 32).setWidth 64)) L.k.toNat
      (privOut L m₀) := by
  have e28 : upd W 28 (((u.gpr .x0).setWidth 32).setWidth 64) 28 = ((u.gpr .x0).setWidth 32).setWidth 64 := by
    simp [upd]
  revert hw
  cases privOut L m₀ with
  | ok em =>
    rintro ⟨hr, hb⟩
    refine ⟨by rw [e28, hr]; rfl, ?_⟩
    rw [← hb]
    refine List.map_congr_left fun i _ => ?_
    show u.mem (L.scr + BitVec.ofNat 64 (0 + i)) = u.mem (L.scr + BitVec.ofNat 64 0 + BitVec.ofNat 64 i)
    rw [Nat.zero_add, BitVec.add_zero]
  | invalid => rintro ⟨hr, -⟩; show _ = _; rw [e28, hr]; rfl
  | fault => rintro ⟨hr, -⟩; show _ = _; rw [e28, hr]; rfl

theorem resD_len {V : Nat → Byte} {W : Nat → BitVec 64} {k : Nat} {o : Spec.Rsa.Outcome} (h : ResD V W k o) :
    ∀ em, o = .ok em → em.length = k := by
  intro em ho
  subst ho
  rw [← h.2]; simp

variable {Hl : Hash} {Gm : Stream} (hH : StreamOK Hl.stream) (hG : StreamOK Gm) {f : Fns}

include hH hG in
/-- After the private-key operation, with the frame's words `W` (our
arguments in their slots): the table of the label's hash function to its
slot, its digest length, the check of `k`, and the decoding or the failure. -/
theorem after_ok {Hs Gs : Spec.Mgf1.Hash} (hHh : ∀ x, Hs.hash x = hH.SH.H.hash x) (hHl : Hs.len = Hl.D)
    (hHv : Proof.Mgf1.Valid Hs) (hGh : ∀ x, Gs.hash x = hG.SH.H.hash x) (hGl : Gs.len = Gm.D)
    (hGv : Proof.Mgf1.Valid Gs) {L : DLay} (hL : L.Ok) (hP16 : 16 ≤ L.P)
    {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {W : Nat → BitVec 64} {u3 : State}
    (hS1 : Slots L W) (hcl : Called L g vv m₀ W u3)
    (okL : Table.TabOK Hl.stream f u3.syms) (hmL : Table.TabMem Hl.stream u3.syms L.tabL m₀)
    (hDL : m₀.readW (L.tabL + BitVec.ofNat 64 48) 64 = BitVec.ofNat 64 Hl.stream.D)
    (ok : Table.TabOK Gm f u3.syms) (hm : Table.TabMem Gm u3.syms L.tab m₀)
    (hD : m₀.readW (L.tab + BitVec.ofNat 64 48) 64 = BitVec.ofNat 64 Gm.D) :
    WP isa (.seq (.block (tabSlot 15)) (.seq (.block lenSlot) (decTail f))) u3
      (Fin Hs Gs L g vv m₀) := by
  obtain ⟨-, hzF, -, hzDF, hD0⟩ := sizes hH
  have hD64 : Hl.D ≤ 64 := Nat.le_trans hzDF hzF
  have hk64 := hL.k64
  have hk1024 := hL.k1024
  have Ly3 := hcl.ctx.lay hL hP16 hcl.rep hS1.scr
  -- The table of the label's hash function to its slot, and its digest length to its own.
  have TL3 := hcl.ctx.tabL hL hP16 okL hmL hDL
  refine WP.seq (WP.mono (Table.wp_sy (tabSlot_ok (by decide) Ly3 hcl.rep TL3)) fun ua ⟨⟨La, Sa, Ra, x0a⟩, sya⟩ => ?_)
  have TLa := TL3.step Sa sya
  have hDa : ua.mem.readW (L.tabL + BitVec.ofNat 64 48) 64 = BitVec.ofNat 64 Hl.stream.D :=
    (TLa.mem _ (Frame.refl _ _)).2.1
  refine WP.seq (WP.mono (Table.wp_sy (lenSlot_ok La Ra (by simp [upd]) TLa.rdD hDa))
    fun uc ⟨⟨Lc, Sb, Rc, x0b⟩, syb⟩ => ?_)
  have x0c : uc.gpr .x0 = u3.gpr .x0 := x0b.trans x0a
  have Sac := Sa.trans Sb
  have syc' : uc.syms = u3.syms := syb.trans sya
  have h11 : (upd (upd W 32 L.tabL) 11 (BitVec.ofNat 64 Hl.stream.D)) 11 = BitVec.ofNat 64 Hl.D := by
    simp [upd]; rfl
  have hS2 : Slots L (upd (upd W 32 L.tabL) 11 (BitVec.ofNat 64 Hl.stream.D)) :=
    hS1.of fun j _ h2 _ => by simp only [upd]; rw [ifn (by omega_arith), ifn (by omega_arith)]
  have hk3 : (upd (upd W 32 L.tabL) 11 (BitVec.ofNat 64 Hl.stream.D)) 21 = BitVec.ofNat 64 L.k.toNat := by
    rw [hS2.k, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold decTail Impl.RsaOaep.AArch64.Mgf1.seqs
  refine WP.seq (WP.mono (Table.wp_sy (resK_ok Lc Rc h11 hk3 hk1024 (by omega_arith)))
    fun u4 ⟨⟨Ly4, S4, R4, x11⟩, sy4⟩ => ?_)
  have hc4 := (hcl.ctx.step hL hP16 Sac fun r h => absurd h List.not_mem_nil).step hL hP16 S4
    fun r h => absurd h List.not_mem_nil
  rw [x0c] at R4
  generalize hW4 : upd (upd (upd W 32 L.tabL) 11 (BitVec.ofNat 64 Hl.stream.D)) 28
    (((u3.gpr .x0).setWidth 32).setWidth 64) = W4 at R4
  have hres : ResD (fun o => u3.mem (off L.scr o)) W4 L.k.toNat (privOut L m₀) := by
    rw [← hW4]; exact resD_of hcl.out
  have hS4 : Slots L W4 := hW4 ▸ hS2.of fun j _ _ h3 => by simp only [upd]; rw [ifn (by omega_arith)]
  have hk4 : W4 21 = BitVec.ofNat 64 L.k.toNat := by rw [hS4.k, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h32 : W4 32 = L.tabL := by rw [← hW4]; simp [upd]
  have h11' : W4 11 = BitVec.ofNat 64 Hl.D := by rw [← hW4]; simp only [upd] at h11 ⊢; rw [ifn (by decide)]; exact h11
  have O4 := hc4.outAt hL hP16 hS4
  have hws : ∀ r ∈ [L.OUT, L.ML], r = L.OUT ∨ r = L.ML := fun r hr => by simpa using hr
  refine WP.ite _ (eval_nonzero u4 .x11) (fun hb => ?_) (fun hb => ?_)
  · -- `k < 2 hLen + 2`: zeros.
    have hkD : L.k.toNat < 2 * Hl.D + 2 := by
      by_contra hc; rw [x11, ifp (by omega_arith)] at hb; exact absurd hb (by decide)
    refine WP.mono (decFail_ok Ly4 R4 O4.ho O4.hml hk4 (by omega_arith) hk1024 O4.hw O4.hnw O4.ha O4.hwm O4.ham O4.hom)
      fun u5 ⟨_, S5, hz5, hm5, hx5⟩ => ⟨hc4.step hL hP16 S5 hws, ?_⟩
    rw [decOut_short (resD_len hres) (by rw [hHl]; exact hkD)]
    have hzs := out_zero (m := u5.mem) (o := L.out) (k := L.k.toNat) hz5
    revert hres
    cases privOut L m₀ with
    | ok em => intro hr; exact ⟨by rw [hx5, fltW, hr.1]; rfl, hzs, hm5⟩
    | invalid => intro hr; exact ⟨by rw [hx5, fltW, show W4 28 = 0 from hr]; rfl, hzs, hm5⟩
    | fault => intro hr; exact ⟨by rw [hx5, fltW, show W4 28 = 2 from hr]; rfl, hzs, hm5⟩
  · -- The decoding.
    have hkD : 2 * Hl.D + 2 ≤ L.k.toNat := by
      by_contra hc; rw [x11, ifn (by omega_arith)] at hb; exact absurd hb (by decide)
    have sy : u4.syms = u3.syms := sy4.trans syc'
    have T4 := hc4.tab hL hP16 (sy ▸ ok) (sy ▸ hm) hD
    have TL4 := hc4.tabL hL hP16 (sy ▸ okL) (sy ▸ hmL) hDL
    refine WP.mono (decMain_ok hH hG hHh hHl hHv hGh hGl hGv TL4 T4 Ly4 R4 h32 h11' hk4 hkD hk1024
      (hc4.labAt hL hP16 hS4) O4 hres)
      fun u5 ⟨_, S5, hw5⟩ => ⟨hc4.step hL hP16 S5 hws, ?_⟩
    have hlab := hc4.bytes_ro hL (ro_LAB L)
    simp only at hlab
    rw [hlab] at hw5
    exact hw5

/-! ## The whole function -/

/-- `writtenDecrypt` reads the memory only in the output and its length. -/
theorem writtenDecrypt_congr {m m' : Mem} {out len : Addr} {k : Nat} {r : BitVec 32}
    {o} (hb : Spec.Rsa.bytesAt m' out k = Spec.Rsa.bytesAt m out k)
    (hl : m'.readW len 64 = m.readW len 64) (h : Spec.RsaOaep.writtenDecrypt m out len k r o) :
    Spec.RsaOaep.writtenDecrypt m' out len k r o := by
  cases o <;> simp only [Spec.RsaOaep.writtenDecrypt, hb, hl] at h ⊢ <;> exact h

end VG.Proof.RsaOaep.AArch64.Dec
