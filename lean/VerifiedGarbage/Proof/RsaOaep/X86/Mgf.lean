module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.Vp
public import VerifiedGarbage.Proof.Framework.ICall
public import VerifiedGarbage.Proof.Framework.X86.CallLoad
public import VerifiedGarbage.Impl.RsaOaep.X86
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.RsaPss.X86.CtMgf
import VerifiedGarbage.Proof.RsaPss.X86.CtXor
import VerifiedGarbage.Proof.RsaPss.X86.CtInit
public import VerifiedGarbage.Proof.RsaPss.X86.CtBase
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.Loops
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.RsaPss.X86.Base
public import VerifiedGarbage.Proof.RsaOaep.X86.Base
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.RsaPss.MgfBytes
meta import VerifiedGarbage.Proof.RsaOaep.X86.Base
public meta import VerifiedGarbage.Proof.Framework.X86.Taint

/-! ### `RsaOaep.X86.Taint`, which this module and modules that import it used -/

section

/-! # RSAES-OAEP on x86: the taint checks of the pieces that do not depend on the hash functions

Each block from states in which only `esp` (or `esp` and a register set before) are
known to agree, and each loop body from states in which its pointers and its
count agree (`Certs.lean` has those of the pieces whose immediates depend on
the hash function).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86

open VG VG.X86 VG.Impl.RsaOaep.X86
open VG.Impl.RsaPss.X86 (ld mi arg clrArgs)
open VG.Proof.RsaPss.X86 (TaintOk)

/-- The taint checks of MGF1's blocks, which read `scratch` from argument
`sj`: 20 when signing, 10 when verifying, 12 when encrypting and 21 when
decrypting. -/
structure MCerts (sj : Nat) : Prop where
  initArgs : TaintOk [.esp] (.block (initArgs sj))
  updSrcArgs : TaintOk [.esp] (.block (updSrcArgs sj))
  ctrSet : TaintOk [.esp] (.block (ctrSet sj))
  updCtrArgs : TaintOk [.esp, .edx] (.block (updCtrArgs sj))
  finArgs : TaintOk [.esp] (.block (finArgs sj))
  xorSet : TaintOk [.esp] (.block (xorSet sj))

theorem mcerts20 : MCerts 20 := by constructor <;> exact ⟨_, by taint_decide⟩
theorem mcerts10 : MCerts 10 := by constructor <;> exact ⟨_, by taint_decide⟩
theorem mcerts12 : MCerts 12 := by constructor <;> exact ⟨_, by taint_decide⟩
theorem mcerts21 : MCerts 21 := by constructor <;> exact ⟨_, by taint_decide⟩

theorem updLab6_taint : TaintOk [.esp] (.block (updLabArgs 12 6)) := ⟨_, by taint_decide⟩
theorem updLab17_taint : TaintOk [.esp] (.block (updLabArgs 21 17)) := ⟨_, by taint_decide⟩
theorem finLab6_taint : TaintOk [.esp] (.block (finLabArgs 12 6 Impl.RsaPss.X86.oDig)) := ⟨_, by taint_decide⟩
theorem finLab17_taint : TaintOk [.esp] (.block (finLabArgs 21 17 oLh)) := ⟨_, by taint_decide⟩
theorem encFailArgs_taint : TaintOk [.esp] (.block [ld .esi (arg 0), ld .ecx (arg 3), mi .eax 0]) :=
  ⟨_, by taint_decide⟩
theorem ret0_taint : TaintOk [.esp] (.block [mi .eax 0]) := ⟨_, by taint_decide⟩
theorem clrEm_taint : TaintOk [.esp] (.block clrEm) := ⟨_, by taint_decide⟩
theorem msgPos_taint : TaintOk [.esp] (.block msgPos) := ⟨_, by taint_decide⟩
theorem put1_taint : TaintOk [.esp, .ebx] (.block put1) := ⟨_, by taint_decide⟩
theorem pubArgs_taint : TaintOk [.esp] (.block pubArgs) := ⟨_, by taint_decide⟩
theorem privArgs_taint : TaintOk [.esp] (.block privArgs) := ⟨_, by taint_decide⟩
theorem outClr_taint : TaintOk [.esp] (.block outClr) := ⟨_, by taint_decide⟩
theorem mlZeroHead_taint : TaintOk [.esp] (.block ((mlZero ++ faultBit).take 1)) := ⟨_, by taint_decide⟩
theorem mlZeroRest_taint : TaintOk [.esp, .esi] (.block ((mlZero ++ faultBit).drop 1)) := ⟨_, by taint_decide⟩
theorem accLoad_taint : TaintOk [.esp] (.block accLoad) := ⟨_, by taint_decide⟩
theorem accPut_taint : TaintOk [.esp, .esi] (.block accPut) := ⟨_, by taint_decide⟩
theorem scanEnd_taint : TaintOk [.esp] (.block scanEnd) := ⟨_, by taint_decide⟩
theorem clrBuf_taint : TaintOk [.esp] (.block (clrArgs 21 oBuf 2048)) := ⟨_, by taint_decide⟩
theorem passSet_taint : TaintOk [.esp] (.block passSet) := ⟨_, by taint_decide⟩
theorem okMask_taint : TaintOk [.esp] (.block okMask) := ⟨_, by taint_decide⟩
theorem outSet_taint : TaintOk [.esp] (.block outSet) := ⟨_, by taint_decide⟩
theorem outBody_taint : TaintOk [.esi, .edi, .ecx] (.block outBody) := ⟨_, by taint_decide⟩
theorem mlRest_taint : TaintOk [.esp, .esi] (.block (mlSet.drop 7)) := ⟨_, by taint_decide⟩
theorem decRet_taint : TaintOk [.esp] (.block decRet) := ⟨_, by taint_decide⟩

/-! ## MGF1 with its table -/

theorem tabArg15_taint : TaintOk [.esp] (.block [ld .eax (arg 15), Impl.RsaPss.X86.st .eax sTab]) :=
  ⟨_, by taint_decide⟩
theorem tabArg23_taint : TaintOk [.esp] (.block [ld .eax (arg 23), Impl.RsaPss.X86.st .eax sTab]) :=
  ⟨_, by taint_decide⟩
theorem tabArg17_taint : TaintOk [.esp] (.block [ld .eax (arg 17), Impl.RsaPss.X86.st .eax sTab]) :=
  ⟨_, by taint_decide⟩
theorem tabArg24_taint : TaintOk [.esp] (.block [ld .eax (arg 24), Impl.RsaPss.X86.st .eax sTab]) :=
  ⟨_, by taint_decide⟩

/-! ## The label's hash function's table -/

theorem tabSlot16_taint : TaintOk [.esp] (.block (tabSlot 16)) := ⟨_, by taint_decide⟩
theorem tabSlot23_taint : TaintOk [.esp] (.block (tabSlot 23)) := ⟨_, by taint_decide⟩
theorem lenArg16_taint : TaintOk [.esp] (.block [ld .edx (arg 16)]) := ⟨_, by taint_decide⟩
theorem lenArg23_taint : TaintOk [.esp] (.block [ld .edx (arg 23)]) := ⟨_, by taint_decide⟩
theorem lenWord_taint : TaintOk [.esp, .edx] (.block [.mov .edx (.mem (Impl.RsaPkcs1Sig.X86.at_ .edx 24))]) :=
  ⟨_, by taint_decide⟩
theorem ecxArg16_taint : TaintOk [.esp] (.block [ld .ecx (arg 16)]) := ⟨_, by taint_decide⟩
theorem ecxArg23_taint : TaintOk [.esp] (.block [ld .ecx (arg 23)]) := ⟨_, by taint_decide⟩
theorem ecxWord_taint : TaintOk [.esp, .ecx] (.block [.mov .ecx (.mem (Impl.RsaPkcs1Sig.X86.at_ .ecx 24))]) :=
  ⟨_, by taint_decide⟩
theorem tabHead_taint : TaintOk [.esp, .eax]
    (.block (([.mov .eax (.mem (Impl.RsaPkcs1Sig.X86.at_ .eax 24)), Impl.RsaPss.X86.st .eax sHl] : List Instr) ++
      Impl.RsaPss.X86.mgfInit)) := ⟨_, by taint_decide⟩
theorem tload_taint : TaintOk [.esp] (.block [ld .esi sTab]) := ⟨_, by taint_decide⟩
theorem tword_taint {k : Nat} (hk : k < 3) :
    TaintOk [.esp, .esi] (.block [.mov .esi (.mem (Impl.RsaPkcs1Sig.X86.at_ .esi (4 * k)))]) := by
  rcases k with _ | _ | _ | k
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · omega
theorem mgfNext_taint : TaintOk [.esp] (.block mgfNext) := ⟨_, by taint_decide⟩

end VG.Proof.RsaOaep.X86

end

end

/-! ### `RsaPss.X86.CtMgfLoop`, which this module and modules that import it used -/

section

/-!
# RSASSA-PSS on x86: `DB ⊕= MGF1(H, dbLen)`

The digest of the seed and the counter at `oDig` (`Dg`), and `min(hLen, x)`
by a mask (`minSel`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.X86

open VG VG.X86.Wp VG.Impl.RsaPss.X86 VG.Proof.RsaPkcs1Sig.X86
open VG.X86 hiding frameBytes
open VG.Proof.MdStream (Md)

variable {L : Lay} {sj : Nat} {scr : BitVec 32} (h : PssHash)
variable {lo db : Nat} {seed : State → List Byte} {Inv : State → Mem → Prop} {dbv : State → Nat → Byte}

/-- The digest of the seed and the counter at `oDig`. -/
abbrev Dg (scr : BitVec 32) (x : List Byte) (m : Mem) : Prop :=
  ∀ i < h.D, m (sa scr (oDig + i)) = (h.ok.hH.SH.H.hash x).getD i 0

/-- `min(hLen, x)`, by a mask. -/
theorem minSel {x D : Nat} (hx : x < 2 ^ 32) (hD : D < 2 ^ 32) :
    ((BitVec.ofNat 32 x - BitVec.ofNat 32 D) &&&
        (if decide ((BitVec.ofNat 32 x).toNat < (BitVec.ofNat 32 D).toNat) = true then BitVec.allOnes 32 else 0)) +
      BitVec.ofNat 32 D = BitVec.ofNat 32 (min D x) := by
  rw [toNat_ofNat_lt hx, toNat_ofNat_lt hD]
  by_cases e : x < D
  · rw [ite_eq_left (by simp [e]), BitVec.and_allOnes, BitVec.sub_add_cancel, Nat.min_eq_right (by omega_arith)]
  · rw [ite_eq_right (by simp [e]), Nat.min_eq_left (by omega_arith)]
    simp

end VG.Proof.RsaPss.X86

end

end

/-! ### `RsaOaep.X86.Calls`, which this module and modules that import it used -/

section

/-!
# RSAES-OAEP on x86: the calls of the streaming hash functions

In the setting of the x86 RSASSA-PSS proofs (`Proof/RsaPss/X86/Base.lean`:
`Ctx L scr σ s`, a state of the body with our part of `scratch` at `scr`,
its argument word), the streaming `init` (`initArgs_vp`, `initCall_vp`), `update` in its
frame (`upd_vp`, of any public range of bytes the body may read) and `finalize` in its frame
(`fin_vp`) of a hash function `G` (a `Pbkdf2.Stream.X86.HashOK`), on the
state at `scratch + oSt` with the working space at `scratch` itself: each
keeps any fact about memory (`Inv`) that its writes (the state, the working
space, the digest and the stack below the frame) do not reach, and is
constant time when its arguments are public.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86

open VG VG.X86.Wp VG.Impl.RsaOaep.X86 VG.Proof.RsaPkcs1Sig.X86 VG.Proof.RsaPss.X86
open VG.X86 hiding frameBytes
open VG.Impl.RsaPss.X86 (oCW oSt oRsa frameBytes)
open VG.Impl.Pbkdf2.Stream.X86 (Hash)
open VG.Proof.Pbkdf2.Stream.X86 (HashOK InitArgs UpdArgs FinArgs init_frameB init_relB upd_frameB upd_relB
  fin_frameB fin_relB initK updK finK stk zero_append_ofNat)

variable {L : Lay} {sj : Nat} {scr : BitVec 32}

section
variable (hg : Geo L sj scr)
include hg

/-- A range of our part of `scratch` may be written, as one range. -/
theorem covS {σ s : State} (hs : L.St σ s) {o n : Nat} (ho : o < oRsa) (h : o + n ≤ oRsa) :
    Covers [⟨(scr + BitVec.ofNat 32 o).setWidth 64, n⟩] s.wr := by
  rw [hg.scrA ho]
  exact Covers.one (hg.wr hs h)

/-- The working space at `scratch` itself may be written. -/
theorem covW {σ s : State} (hs : L.St σ s) {n : Nat} (h : n ≤ oRsa) : Covers [⟨scr.setWidth 64, n⟩] s.wr := by
  rw [← sR0]
  exact Covers.one (hg.wr hs (o := 0) (by omega_using [h]))

theorem fitS {o n : Nat} (h : o + n ≤ oRsa) : (scr + BitVec.ofNat 32 o).toNat + n ≤ 2 ^ 32 := by
  rw [hg.scr_lt (by omega_using [h])]; have := hg.fit; unfold oRsa at *; omega_using [h, this]

theorem fitW {n : Nat} (h : n ≤ oRsa) : scr.toNat + n ≤ 2 ^ 32 := by
  have := hg.fit; unfold oRsa at *; omega_using [h, this]

/-- The stack below the frame misses a range of our part of `scratch`. -/
theorem stkS {σ s : State} (hc : Ctx L scr σ s) {o n : Nat} (ho : o < oRsa) (h : o + n ≤ oRsa) :
    (stk s).Disjoint ⟨(scr + BitVec.ofNat 32 o).setWidth 64, n⟩ := by
  rw [hg.scrA ho]
  exact (hg.low hc.st.ok h).symm.sub_left (stk_low hg hc)

theorem stkW {σ s : State} (hc : Ctx L scr σ s) {n : Nat} (h : n ≤ oRsa) :
    (stk s).Disjoint ⟨scr.setWidth 64, n⟩ := by
  rw [← sR0]
  exact (hg.low hc.st.ok (o := 0) (by omega_using [h])).symm.sub_left (stk_low hg hc)

theorem sp48 {σ s : State} (hc : Ctx L scr σ s) : 48 ≤ (s.gpr .esp).toNat := by
  rw [hc.st.sp]; have := hc.st.ok.BC; have := hg.C48; omega_arith

/-- A write to ranges of our part of `scratch` and of the stack below the
frame keeps `Ctx`. -/
theorem ctxW {σ s t : State} (hc : Ctx L scr σ s) {rs : List Region} (hf : Frame rs s.mem t.mem)
    (hs : ∀ r ∈ rs, (∃ o n, o + n ≤ oRsa ∧ r = sR scr o n) ∨ r = L.LOW)
    (rd : t.rd = s.rd) (wr : t.wr = s.wr) (sp : t.gpr .esp = s.gpr .esp) :
    Ctx L scr σ t :=
  hc.write hf (fun r hr => by
    rcases hs r hr with ⟨o, n, h, rfl⟩ | rfl
    · exact hg.inW h
    · exact ⟨L.LOW, by simp [Lay.W], fun _ h => h⟩) rd wr sp

end

/-- The bytes `[p, p + n)` the body may read, as one range. -/
theorem rbufCov {p : BitVec 32} {n : Nat} (hb : RBuf L p n) {σ s : State} (hs : L.St σ s) :
    Covers [⟨p.setWidth 64, n⟩] (s.rd ++ s.wr) := by
  obtain ⟨R, hR, hc⟩ := hb.r
  refine Covers.one ⟨R, ?_, hc⟩
  rw [hs.rd, hs.wr]
  rcases List.mem_append.mp hR with hR | hR
  · exact List.mem_append_left _ (hs.ok.rd _ hR)
  · rcases List.mem_cons.mp hR with rfl | hR
    · exact List.mem_append_right _ (hs.ok.wr _ List.mem_cons_self)
    · exact List.mem_append_right _ (hs.ok.wr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR)))

/-! ## `init` -/

/-- `init`'s frame, with the state's address in `ebx`, for any body that
runs as its call (`hb`, `hr`). -/
theorem initCall_vp (hg : Geo L sj scr) (G : Hash) (hG : HashOK G) {Inv : State → Mem → Prop}
    (hI : ∀ σ m m', Inv σ m → Frame [sR scr oSt G.S, L.LOW] m m' → Inv σ m') {body : Prog isa}
    (hb : ∀ σ s, (Ctx L scr σ s ∧ Inv σ s.mem ∧ s.gpr .ebx = scr + BitVec.ofNat 32 oSt) ∧ s.syms = σ.syms →
      CallBody (initK G.S hG.SH.Repr) G.initC [.ebx] body s)
    (hr : ∀ σ₁ σ₂, CallRel (initK G.S hG.SH.Repr) [.ebx] body fun s₁ s₂ =>
      ((Ctx L scr σ₁ s₁ ∧ Inv σ₁ s₁.mem ∧ s₁.gpr .ebx = scr + BitVec.ofNat 32 oSt) ∧ s₁.syms = σ₁.syms) ∧
      ((Ctx L scr σ₂ s₂ ∧ Inv σ₂ s₂.mem ∧ s₂.gpr .ebx = scr + BitVec.ofNat 32 oSt) ∧ s₂.syms = σ₂.syms)) :
    VP (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧ s.gpr .ebx = scr + BitVec.ofNat 32 oSt) ∧ s.syms = σ.syms)
      (.frame (.push [.ebx]) body (.pop .eax 1))
      (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧ hG.SH.Repr s.mem (sa scr oSt) []) ∧ s.syms = σ.syms) := by
  have hS := hG.hSB
  have args : ∀ σ s, Ctx L scr σ s → s.gpr .ebx = scr + BitVec.ofNat 32 oSt →
      InitArgs (H := G) s .ebx (scr + BitVec.ofNat 32 oSt) := fun σ s hc bx =>
    ⟨bx, by decide, sp48 hg hc, covS hg hc.st (by oomega) (by oomega), stkS hg hc (by oomega) (by oomega),
      fitS hg (by oomega)⟩
  refine VP.of_ct (fun σ₁ σ₂ => init_relB hG (hr σ₁ σ₂) (sp := L.B) fun a b hab =>
    ⟨args _ _ hab.1.1.1 hab.1.1.2.2, args _ _ hab.2.1.1 hab.2.1.2.2, hab.1.1.1.st.sp, hab.2.1.1.st.sp⟩) ?_
  rintro σ s ⟨⟨hc, hi, bx⟩, sy⟩
  refine WP.mono_syms (Q := fun s' => Ctx L scr σ s' ∧ Inv σ s'.mem ∧ hG.SH.Repr s'.mem (sa scr oSt) [])
    (init_frameB hG (hb σ s ⟨⟨hc, hi, bx⟩, sy⟩) (args σ s hc bx) fun s' af rp => ?_) fun _ h e => ⟨h, e.trans sy⟩
  have aS : (scr + BitVec.ofNat 32 oSt).setWidth 64 = sa scr oSt := hg.scrA (by oomega)
  have fr : Frame [sR scr oSt G.S, L.LOW] s.mem s'.mem := by
    refine af.frame.sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, by rw [aS]; exact fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, stk_low hg hc⟩
  refine ⟨ctxW hg hc fr (fun r hr => ?_) af.rd af.wr af.esp, hI σ _ _ hi fr,
    by rw [← aS]; exact rp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl ⟨oSt, G.S, by oomega, rfl⟩
  · exact .inr rfl

/-- The state's address to `ebx`, for `init`. -/
theorem initArgs_vp (hg : Geo L sj scr) (hm : MCerts sj) {Inv : State → Mem → Prop} :
    VP (fun σ s => Ctx L scr σ s ∧ Inv σ s.mem) (.block (initArgs sj))
      (fun σ s => Ctx L scr σ s ∧ Inv σ s.mem ∧ s.gpr .ebx = scr + BitVec.ofNat 32 oSt) := by
  refine VP.taint [.esp] hm.initArgs (sp_bp fun _ _ h => h.1) fun σ s ⟨hc, hi⟩ => ?_
  simp only [initArgs, Impl.RsaPss.X86.atS, Impl.RsaPss.X86.ld, Impl.RsaPss.X86.addi, Impl.RsaPkcs1Sig.X86.stk]
  exact hc.wp_scr hg (by decide) fun t1 c1 u1 => wp_addi fun t2 u2 => WP.block_nil ⟨c1.upd u2
    (by decide), by rw [u2.mem, u1.mem]; exact hi, by rw [u2.gpr, u1.gpr]⟩

/-! ## `update`, in its frame -/

/-- What `update`'s frame needs: the state (`ebx`), the data `[d, d + len)`
(in `edx`, `ecx`) and the count `c` (`edi`, `eax`); the working space is
`scratch` itself, in `esi`. -/
structure UArgs (scr d : BitVec 32) (len c : Nat) (s : State) : Prop where
  ebx : s.gpr .ebx = scr + BitVec.ofNat 32 oSt
  edi : s.gpr .edi = BitVec.ofNat 32 c
  eax : s.gpr .eax = 0
  edx : s.gpr .edx = d
  ecx : s.gpr .ecx = BitVec.ofNat 32 len
  esi : s.gpr .esi = scr

theorem upd_vp (hg : Geo L sj scr) (G : Hash) (hG : HashOK G) {d : BitVec 32} {len c : Nat}
    (hd : RBuf L d len) (dS : Region.Disjoint ⟨d.setWidth 64, len⟩ (sR scr oSt G.S))
    (dW : Region.Disjoint ⟨d.setWidth 64, len⟩ (sR scr oCW hG.Wb)) (dL : Region.Disjoint ⟨d.setWidth 64, len⟩ L.LOW)
    (hc32 : c < 2 ^ 32) {Inv : State → Mem → Prop}
    (hI : ∀ σ m m', Inv σ m → Frame [sR scr oSt G.S, sR scr oCW hG.Wb, L.LOW] m m' → Inv σ m')
    {msg dat : State → List Byte} {body : Prog isa}
    (hb : ∀ σ s, (Ctx L scr σ s ∧ Inv σ s.mem ∧ hG.SH.Repr s.mem (sa scr oSt) (msg σ) ∧ (msg σ).length = c ∧
        Spec.Sha256.bytesAt s.mem (d.setWidth 64) len = dat σ ∧ UArgs scr d len c s) ∧ s.syms = σ.syms →
      CallBody (updK G.S hG.Wb hG.SH.Repr) G.updC upd6 body s)
    (hr : ∀ σ₁ σ₂, CallRel (updK G.S hG.Wb hG.SH.Repr) upd6 body fun s₁ s₂ =>
      ((Ctx L scr σ₁ s₁ ∧ Inv σ₁ s₁.mem ∧ hG.SH.Repr s₁.mem (sa scr oSt) (msg σ₁) ∧ (msg σ₁).length = c ∧
        Spec.Sha256.bytesAt s₁.mem (d.setWidth 64) len = dat σ₁ ∧ UArgs scr d len c s₁) ∧ s₁.syms = σ₁.syms) ∧
      ((Ctx L scr σ₂ s₂ ∧ Inv σ₂ s₂.mem ∧ hG.SH.Repr s₂.mem (sa scr oSt) (msg σ₂) ∧ (msg σ₂).length = c ∧
        Spec.Sha256.bytesAt s₂.mem (d.setWidth 64) len = dat σ₂ ∧ UArgs scr d len c s₂) ∧ s₂.syms = σ₂.syms)) :
    VP (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧ hG.SH.Repr s.mem (sa scr oSt) (msg σ) ∧ (msg σ).length = c ∧
        Spec.Sha256.bytesAt s.mem (d.setWidth 64) len = dat σ ∧ UArgs scr d len c s) ∧ s.syms = σ.syms)
      (.frame (.push upd6) body (.pop .eax 6))
      (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧ hG.SH.Repr s.mem (sa scr oSt) (msg σ ++ dat σ)) ∧
        s.syms = σ.syms) := by
  have hS := hG.hSB
  have hWb : hG.Wb ≤ 512 := by have := hG.hWb; have := hG.hW; omega_arith
  have aS : (scr + BitVec.ofNat 32 oSt).setWidth 64 = sa scr oSt := hg.scrA (by oomega)
  have eW : (⟨scr.setWidth 64, hG.Wb⟩ : Region) = sR scr oCW hG.Wb := (sR0 scr _).symm
  have ua : ∀ σ s, Ctx L scr σ s → UArgs scr d len c s →
      UpdArgs hG s .edi .ebx (scr + BitVec.ofNat 32 oSt) d scr (BitVec.ofNat 32 c) len .esi := by
    intro σ s hc u
    refine ⟨u.ebx, u.edi, u.eax, u.ecx, u.edx, u.esi, by decide, by decide, hd.n32, sp48 hg hc, rbufCov hd hc.st,
      Covers.cons (covS hg hc.st (by oomega) (by oomega)) (covW hg hc.st (by oomega)), ?_, by rw [aS]; exact dS,
      by rw [eW]; exact dW, stkS hg hc (by oomega) (by oomega), dL.symm.sub_left (stk_low hg hc), stkW hg hc (by oomega),
      fitS hg (by oomega), hd.fit, fitW hg (by oomega), by decide⟩
    rw [aS, eW]; exact Geo.sep (by oomega) (by oomega) (by oomega)
  refine VP.of_ct (fun σ₁ σ₂ => upd_relB hG (hr σ₁ σ₂) (sp := L.B) fun a b hab =>
    ⟨ua _ _ hab.1.1.1 hab.1.1.2.2.2.2.2, ua _ _ hab.2.1.1 hab.2.1.2.2.2.2.2, hab.1.1.1.st.sp, hab.2.1.1.st.sp⟩) ?_
  rintro σ s ⟨⟨hc, hi, rp, hl, hdat, u⟩, sy⟩
  refine WP.mono_syms (Q := fun s' => Ctx L scr σ s' ∧ Inv σ s'.mem ∧ hG.SH.Repr s'.mem (sa scr oSt) (msg σ ++ dat σ))
    (upd_frameB hG (hb σ s ⟨⟨hc, hi, rp, hl, hdat, u⟩, sy⟩) (ua σ s hc u) fun s' af hr => ?_)
    fun _ h e => ⟨h, e.trans sy⟩
  have fr : Frame [sR scr oSt G.S, sR scr oCW hG.Wb, L.LOW] s.mem s'.mem := by
    refine af.frame.sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, by rw [aS]; exact fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [eW]; exact fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), stk_low hg hc⟩
  refine ⟨ctxW hg hc fr (fun r hr => ?_) af.rd af.wr af.esp, hI σ _ _ hi fr, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inl ⟨oSt, G.S, by oomega, rfl⟩
    · exact .inl ⟨oCW, hG.Wb, by oomega, rfl⟩
    · exact .inr rfl
  have := hr (msg σ) (by rw [aS]; exact rp) (by rw [hl, zero_append_ofNat hc32])
  rw [aS, hdat] at this
  exact this

/-! ## `finalize`, in its frame -/

/-- What `finalize`'s frame needs: the state (`ebx`), the count `c` (`eax`,
`ecx`) and `out` at `scratch + o` (`edx`); the working space is `scratch`
itself, in `esi`. -/
structure FArgs (scr : BitVec 32) (o c : Nat) (s : State) : Prop where
  ebx : s.gpr .ebx = scr + BitVec.ofNat 32 oSt
  eax : s.gpr .eax = BitVec.ofNat 32 c
  ecx : s.gpr .ecx = 0
  edx : s.gpr .edx = scr + BitVec.ofNat 32 o
  esi : s.gpr .esi = scr

theorem fin_vp (hg : Geo L sj scr) (G : Hash) (hG : HashOK G) {o c : Nat} (ho1 : o + G.F ≤ oSt ∨ oSt + G.S ≤ o)
    (ho2 : oCW + hG.Wb ≤ o) (hoR : o + G.F ≤ oRsa) (hc32 : c < 2 ^ 32) {Inv : State → Mem → Prop}
    (hI : ∀ σ m m', Inv σ m → Frame [sR scr oSt G.S, sR scr o G.F, sR scr oCW hG.Wb, L.LOW] m m' → Inv σ m')
    {msg : State → List Byte} {body : Prog isa}
    (hb : ∀ σ s, (Ctx L scr σ s ∧ Inv σ s.mem ∧ hG.SH.Repr s.mem (sa scr oSt) (msg σ) ∧ (msg σ).length = c ∧
        FArgs scr o c s) ∧ s.syms = σ.syms →
      CallBody (finK G.S hG.Wb G.F G.D hG.SH.Repr hG.SH.H.hash) G.finC fin5 body s)
    (hr : ∀ σ₁ σ₂, CallRel (finK G.S hG.Wb G.F G.D hG.SH.Repr hG.SH.H.hash) fin5 body fun s₁ s₂ =>
      ((Ctx L scr σ₁ s₁ ∧ Inv σ₁ s₁.mem ∧ hG.SH.Repr s₁.mem (sa scr oSt) (msg σ₁) ∧ (msg σ₁).length = c ∧
        FArgs scr o c s₁) ∧ s₁.syms = σ₁.syms) ∧
      ((Ctx L scr σ₂ s₂ ∧ Inv σ₂ s₂.mem ∧ hG.SH.Repr s₂.mem (sa scr oSt) (msg σ₂) ∧ (msg σ₂).length = c ∧
        FArgs scr o c s₂) ∧ s₂.syms = σ₂.syms)) :
    VP (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧ hG.SH.Repr s.mem (sa scr oSt) (msg σ) ∧ (msg σ).length = c ∧
        FArgs scr o c s) ∧ s.syms = σ.syms)
      (.frame (.push fin5) body (.pop .eax 5))
      (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧
        (Spec.Sha256.bytesAt s.mem (sa scr o) G.F).take G.D = hG.SH.H.hash (msg σ)) ∧ s.syms = σ.syms) := by
  have hS := hG.hSB
  have hF := hG.hF
  have hF0 : 0 < G.F := by have := hG.hD0; have := hG.hDF; omega_arith
  have hWb : hG.Wb ≤ 512 := by have := hG.hWb; have := hG.hW; omega_arith
  have aS : (scr + BitVec.ofNat 32 oSt).setWidth 64 = sa scr oSt := hg.scrA (by oomega)
  have aO : (scr + BitVec.ofNat 32 o).setWidth 64 = sa scr o := hg.scrA (by oomega)
  have eW : (⟨scr.setWidth 64, hG.Wb⟩ : Region) = sR scr oCW hG.Wb := (sR0 scr _).symm
  have fa : ∀ σ s, Ctx L scr σ s → FArgs scr o c s →
      FinArgs hG s .ebx (scr + BitVec.ofNat 32 oSt) (scr + BitVec.ofNat 32 o) scr (BitVec.ofNat 32 c) 0 .esi := by
    intro σ s hc f
    refine ⟨f.ebx, f.eax, f.ecx, f.edx, f.esi, by decide, sp48 hg hc,
      Covers.cons (covS hg hc.st (by oomega) (by oomega))
        (Covers.cons (covS hg hc.st (by oomega) hoR) (covW hg hc.st (by oomega))),
      ?_, ?_, ?_, stkS hg hc (by oomega) (by oomega), stkS hg hc (by oomega) hoR, stkW hg hc (by oomega),
      fitS hg (by oomega), fitS hg hoR, fitW hg (by oomega), by decide⟩
    · rw [aS, aO]; exact Geo.sep (by omega_using [ho1]) (by oomega) hoR
    · rw [aS, eW]; exact Geo.sep (by oomega) (by oomega) (by oomega)
    · rw [aO, eW]; exact Geo.sep (.inr ho2) hoR (by oomega)
  refine VP.of_ct (fun σ₁ σ₂ => fin_relB hG (hr σ₁ σ₂) (sp := L.B) fun a b hab =>
    ⟨fa _ _ hab.1.1.1 hab.1.1.2.2.2.2, fa _ _ hab.2.1.1 hab.2.1.2.2.2.2, hab.1.1.1.st.sp, hab.2.1.1.st.sp⟩) ?_
  rintro σ s ⟨⟨hc, hi, rp, hl, f⟩, sy⟩
  refine WP.mono_syms (Q := fun s' => Ctx L scr σ s' ∧ Inv σ s'.mem ∧
      (Spec.Sha256.bytesAt s'.mem (sa scr o) G.F).take G.D = hG.SH.H.hash (msg σ))
    (fin_frameB hG (hb σ s ⟨⟨hc, hi, rp, hl, f⟩, sy⟩) (fa σ s hc f) fun s' af hr => ?_) fun _ h e => ⟨h, e.trans sy⟩
  have fr : Frame [sR scr oSt G.S, sR scr o G.F, sR scr oCW hG.Wb, L.LOW] s.mem s'.mem := by
    refine af.frame.sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, by rw [aS]; exact fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [aO]; exact fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by rw [eW]; exact fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        stk_low hg hc⟩
  refine ⟨ctxW hg hc fr (fun r hr => ?_) af.rd af.wr af.esp, hI σ _ _ hi fr, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inl ⟨oSt, G.S, by oomega, rfl⟩
    · exact .inl ⟨o, G.F, hoR, rfl⟩
    · exact .inl ⟨oCW, hG.Wb, by oomega, rfl⟩
    · exact .inr rfl
  have := hr (msg σ) (by rw [aS]; exact rp) (by rw [hl]; omega_using [hc32]) (by rw [hl, zero_append_ofNat hc32])
  rw [aO] at this
  exact this

end VG.Proof.RsaOaep.X86

end

end

/-!
# RSAES-OAEP on x86: the statics' addresses through a piece

`VP.syms`: a piece keeps the addresses of the statics, which the calls
through a table need to know which function the table's address names.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86

open VG VG.X86 VG.Proof.RsaPkcs1Sig.X86
open VG.Impl.RsaOaep.X86 (tcall sTab)
open VG.Impl.RsaPss.X86 (ld)
open VG.Impl.RsaPkcs1Sig.X86 (at_)

/-- A piece keeps the addresses of the statics. -/
theorem VP.syms {F G : State → State → Prop} {c : Prog isa} (h : VP F c G) :
    VP (fun σ s => F σ s ∧ s.syms = σ.syms) c (fun σ s => G σ s ∧ s.syms = σ.syms) := by
  refine ⟨fun σ s hs => WP.mono_syms (h.wp σ s hs.1) fun _ hq sy => ⟨hq, sy.trans hs.2⟩, ?_⟩
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨σ₁, σ₂, ⟨h₁, y₁⟩, ⟨h₂, y₂⟩⟩ e₁ e₂
  obtain r := ((h.ct.mono (P' := fun a b => F σ₁ a ∧ F σ₂ b) (fun a b hab => ⟨σ₁, σ₂, hab⟩) fun _ _ q => q).wp
    (F₁ := G σ₁) (F₂ := G σ₂) fun _ _ hh => ⟨h.wp _ _ hh.1, h.wp _ _ hh.2⟩) _ _ _ _ _ _ ⟨h₁, h₂⟩ e₁ e₂
  exact ⟨r.1, σ₁, σ₂, ⟨r.2.2.1, (Exec.syms e₁).trans y₁⟩, ⟨r.2.2.2, (Exec.syms e₂).trans y₂⟩⟩

end VG.Proof.RsaOaep.X86

/-!
# RSAES-OAEP on x86: `dst ⊕= MGF1(src, dstLen)`, with MGF1's table

`mgf_vp`: with `src` (`sl` bytes at `so`) and `dst` (`dl` bytes at `dOff`)
in `EM`'s place in our part of `scratch` (from `oEm` to `oBuf`), their
addresses and lengths in their slots, `mgfXor f j` XORs MGF1's mask of
`src` into `dst`, one digest of `src ‖ C` (by the streaming `init`, two
`update`s and `finalize`) at a time, as on ARMv7
(`Proof/RsaOaep/Arm/Mgf.lean`), with the hash function `g` of the table
that is our argument `j` (at `p`, `L.argv`'s word `j`): in every run, the
table holds `g`'s functions' addresses (`ai`, `au`, `af`, the same in both
runs) and its digest length (`TabFacts`), and an indirect call of `f`'s
functions to their address reaches them (`TabOK`), so each call through the
table, which loads the function's address after the push of its arguments
(`tloads`), runs as `g`'s (`tcallB`, `tcallR`). The table's address and
digest length are in their slots (`sTab`, `sHl`) during the rounds, and
every stage keeps the addresses of the statics (`VP.syms`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86

open VG VG.X86.Wp VG.Impl.RsaOaep.X86 VG.Proof.RsaPkcs1Sig.X86 VG.Proof.RsaPss.X86
open VG.X86 hiding frameBytes
open VG.Impl.RsaPss.X86 (oCW oSt oDig oEm oRsa frameBytes countLoop sCtr sDone xorBody mgfInit)
open VG.Proof.RsaPss.X86.Sg (vpAssoc)
open VG.Proof.Pbkdf2.Stream.X86 (initK_view updK_view finK_view)

open VG.Impl.RsaOaep.X86 (Fns tcall sTab sHl tabArgs)

/-! ## The table -/

/-- At `p` in `m`, the addresses `sy` gives `G`'s `init`, `update` and
`finalize`. -/
def TabMem (G : Impl.Pbkdf2.Stream.X86.Hash) (sy : String → BitVec 32) (p : BitVec 32) (m : Mem) : Prop :=
  m.readW (VG.X86.addr p 0) 32 = sy G.initN ∧ m.readW (VG.X86.addr p 4) 32 = sy G.updN ∧
    m.readW (VG.X86.addr p 8) 32 = sy G.finN

/-- An indirect call of `f`'s functions, at the addresses `sy` gives, to the
address of one of `G`'s functions reaches it. -/
structure TabOK (G : Impl.Pbkdf2.Stream.X86.Hash) (f : Fns) (sy : String → BitVec 32) : Prop where
  i : f.init.find? (fun q => (sy q.1).setWidth 64 == (sy G.initN).setWidth 64) = some (G.initN, G.initC)
  u : f.upd.find? (fun q => (sy q.1).setWidth 64 == (sy G.updN).setWidth 64) = some (G.updN, G.updC)
  f : f.fin.find? (fun q => (sy q.1).setWidth 64 == (sy G.finN).setWidth 64) = some (G.finN, G.finC)

/-- What MGF1 needs of its table at `p`, in the run from `σ`: an indirect
call reaches `G`'s functions, at `ai`, `au` and `af`, whose addresses the
table holds, then its digest length. -/
structure TabFacts (G : Impl.Pbkdf2.Stream.X86.Hash) (f : Fns) (p ai au af : BitVec 32) (σ : State) : Prop where
  ok : TabOK G f σ.syms
  mem : TabMem G σ.syms p σ.mem
  d : σ.mem.readW (VG.X86.addr p 24) 32 = BitVec.ofNat 32 G.D
  ai : σ.syms G.initN = ai
  au : σ.syms G.updN = au
  af : σ.syms G.finN = af

/-- An access a region contains is a sub-region of it. -/
theorem sub_of_contains {r : Region} {a : Addr} {n : Nat} (h : r.Contains a n) :
    Region.Sub ⟨a, n⟩ r := fun x hx => by
  obtain ⟨r', hr', hc⟩ := Covers.one (rs := [r]) ⟨r, List.mem_singleton_self _, h⟩ x 1
    ⟨_, List.mem_singleton_self _, hx⟩
  rw [List.mem_singleton] at hr'
  exact hr' ▸ hc

/-- A word of a buffer only read, as on entry. -/
theorem St_roW {L : Lay} {σ s : State} (h : L.St σ s) {R : Region} (hR : R ∈ L.ro) {a : Addr}
    (hc : R.Contains a 4) : s.mem.readW a 32 = σ.mem.readW a 32 := by
  refine h.frame.readW hc (fun r hr => ?_) (by decide)
  simp only [Lay.W, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | hr | rfl
  · exact ((h.ok.stk R (List.mem_append_left _ hR)).sub_left Lay.FR_stk).symm
  · exact (h.ok.wro r hr R (List.mem_append_left _ hR)).symm
  · exact ((h.ok.stk R (List.mem_append_left _ hR)).sub_left Lay.low_stk).symm

/-- `sub d, [b + o]`, and the carry flag. -/
theorem wp_subm_cf {is : List Instr} {s : State} {Q : State → Prop} {d b : Reg} {B : BitVec 32} {o : Nat}
    (hb : s.gpr b = B) (hin : InRegions (s.rd ++ s.wr) (addr B o) 4)
    (k : ∀ s', Upd s s' d (s.gpr d - s.mem.readW (addr B o) 32) →
      s'.cf = some (decide ((s.gpr d).toNat < (s.mem.readW (addr B o) 32).toNat)) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.mem ⟨b, o⟩) :: is)) s Q :=
  cons (by simp [exec, execAlu, readSrc_mem hb hin]; rfl) (k _ (Upd.flags _ _ _ _ _ _) rfl)

variable {L : Lay} {sj : Nat} {scr : BitVec 32} (g : OHash) {f : Fns} {j : Nat} {ai au af : BitVec 32}

/-- The bytes at `scr + o` as a list. -/
theorem bytesAt_scr (hg : Geo L sj scr) {m : Mem} {o n : Nat} (h : o + n ≤ oRsa) (hn : 0 < n) {xs : List Byte}
    (hl : xs.length = n) (hx : ∀ i < n, m (sa scr (o + i)) = xs.getD i 0) :
    Spec.Sha256.bytesAt m ((scr + BitVec.ofNat 32 o).setWidth 64) n = xs := by
  apply List.ext_getElem (by simp [Spec.Sha256.bytesAt, hl])
  intro i h1 h2
  simp only [Spec.Sha256.bytesAt, List.length_map, List.length_range] at h1
  simp only [Spec.Sha256.bytesAt, List.getElem_map, List.getElem_range]
  obtain e := hx i h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e
  rw [← e, hg.scrA (by omega_arith), sa, sa, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-! ## The parameters -/

/-- What `mgfXor` writes. -/
abbrev mgfW (L : Lay) (scr : BitVec 32) (dOff dl : Nat) : List Region :=
  [sR scr oSt g.H.S, sR scr oCtr 4, sR scr oDig g.H.F, sR scr oCW g.ok.Wb, L.LOW, sR scr dOff dl, slotR L sCtr,
    slotR L sDone, slotR L sTab, slotR L sHl]

/-- The parameters of `mgfXor f j`: `src` (`sl` bytes at `so`) and `dst`
(`dl` bytes at `dOff`), apart, in `EM`'s place; their slots, what the caller
keeps (`Inv`), and the table that is our argument `j`: in a buffer only
read (`tR`), with what MGF1 needs of it in every run (`tab`). -/
structure MP (sj : Nat) (L : Lay) (scr : BitVec 32) (so sl dOff dl : Nat) (seed : State → List Byte)
    (Inv : State → Mem → Prop) (f : Fns) (j : Nat) (ai au af : BitVec 32) : Prop where
  hg : Geo L sj scr
  mc : MCerts sj
  sl0 : 0 < sl
  dl0 : 0 < dl
  so0 : oEm ≤ so
  do0 : oEm ≤ dOff
  fs : so + sl ≤ oBuf
  fd : dOff + dl ≤ oBuf
  sep : so + sl ≤ dOff ∨ dOff + dl ≤ so
  sd : ∀ σ, (seed σ).length = sl
  I : ∀ σ m m', Inv σ m → Frame (mgfW g L scr dOff dl) m m' → Inv σ m'
  src : ∀ σ m, Inv σ m → m.readW (L.fr sSrc) 32 = scr + BitVec.ofNat 32 so
  srcL : ∀ σ m, Inv σ m → m.readW (L.fr sSrcLen) 32 = BitVec.ofNat 32 sl
  dst : ∀ σ m, Inv σ m → m.readW (L.fr sDst) 32 = scr + BitVec.ofNat 32 dOff
  dstL : ∀ σ m, Inv σ m → m.readW (L.fr sDstLen) 32 = BitVec.ofNat 32 dl
  hj : j < L.argv.length
  tbl : ∃ R ∈ L.ro, ∀ o, o + 4 ≤ 44 → R.Contains (VG.X86.addr (L.argv.getD j 0) o) 4
  cA : TaintOk [.esp] (.block [Impl.RsaPss.X86.ld .eax (Impl.RsaPss.X86.arg j), Impl.RsaPss.X86.st .eax sTab])
  tab : ∀ σ m, Inv σ m → TabFacts g.H f (L.argv.getD j 0) ai au af σ
  fne : f.init ≠ [] ∧ f.upd ≠ [] ∧ f.fin ≠ []

/-- The memory before iteration `c`: the counter, the bytes masked, `dst`
masked up to `c hLen` bytes, and `src`. -/
structure MB (L : Lay) (scr : BitVec 32) (so sl dOff dl c : Nat) (dstv : Nat → Byte) (seed : List Byte) (m : Mem) :
    Prop where
  tabS : m.readW (L.fr sTab) 32 = L.argv.getD j 0
  hlS : m.readW (L.fr sHl) 32 = BitVec.ofNat 32 g.H.D
  ctr : m.readW (L.fr sCtr) 32 = BitVec.ofNat 32 c
  done : m.readW (L.fr sDone) 32 = BitVec.ofNat 32 (c * g.H.D)
  dx : ∀ i < dl, m (sa scr (dOff + i)) =
    if i < c * g.H.D then dstv i ^^^ (Spec.Mgf1.mgf1 g.G seed dl).getD i 0 else dstv i
  sd : ∀ i < sl, m (sa scr (so + i)) = seed.getD i 0

variable {so sl dOff dl : Nat} {seed : State → List Byte} {Inv : State → Mem → Prop} {dstv : State → Nat → Byte}

/-- What the caller keeps, and the memory before iteration `c`. -/
abbrev MI (L : Lay) (scr : BitVec 32) (so sl dOff dl c : Nat) (dstv : State → Nat → Byte)
    (seed : State → List Byte) (Inv : State → Mem → Prop) (σ : State) (m : Mem) : Prop :=
  Inv σ m ∧ MB g (j := j) L scr so sl dOff dl c (dstv σ) (seed σ) m

/-- What misses the slots of the counter and of the bytes masked, `dst` and `src`. -/
abbrev Away (L : Lay) (scr : BitVec 32) (so sl dOff dl : Nat) (r : Region) : Prop :=
  (slotR L sCtr).Disjoint r ∧ (slotR L sDone).Disjoint r ∧ (sR scr dOff dl).Disjoint r ∧ (sR scr so sl).Disjoint r ∧
    (slotR L sTab).Disjoint r ∧ (slotR L sHl).Disjoint r

namespace MP

variable {g} (P : MP g sj L scr so sl dOff dl seed Inv f j ai au af)
include P

theorem keepB {c : Nat} {dv : Nat → Byte} {sd : List Byte} {m m' : Mem} {rs : List Region}
    (hm : MB g (j := j) L scr so sl dOff dl c dv sd m) (hf : Frame rs m m')
    (hs : ∀ r ∈ rs, Away L scr so sl dOff dl r) : MB g (j := j) L scr so sl dOff dl c dv sd m' := by
  have := P.fs; have := P.fd
  exact ⟨slot_keep hf (fun r hr => (hs r hr).2.2.2.2.1) hm.tabS, slot_keep hf (fun r hr => (hs r hr).2.2.2.2.2) hm.hlS,
    slot_keep hf (fun r hr => (hs r hr).1) hm.ctr, slot_keep hf (fun r hr => (hs r hr).2.1) hm.done,
    sbytes_keep hf (fun r hr => (hs r hr).2.2.1) (by oomega) hm.dx,
    sbytes_keep hf (fun r hr => (hs r hr).2.2.2.1) (by oomega) hm.sd⟩

theorem keep {c : Nat} {σ : State} {m m' : Mem} {rs : List Region}
    (hm : MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ m) (hf : Frame rs m m')
    (hsub : ∀ r ∈ rs, r ∈ mgfW g L scr dOff dl) (hs : ∀ r ∈ rs, Away L scr so sl dOff dl r) :
    MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ m' :=
  ⟨P.I σ m m' hm.1 (hf.mono hsub), P.keepB hm.2 hf hs⟩

/-- A range of our part of `scratch` before `EM` misses them. -/
theorem away_lo {o n : Nat} (hn : o + n ≤ oEm) : Away L scr so sl dOff dl (sR scr o n) := by
  have := P.fs; have := P.fd; have := P.so0; have := P.do0
  obtain ⟨σ', ok⟩ := P.hg.ok
  exact ⟨P.hg.slot ok (by oomega) (by rw [P.hg.F]; decide), P.hg.slot ok (by oomega) (by rw [P.hg.F]; decide),
    Geo.sep (by oomega) (by oomega) (by oomega), Geo.sep (by oomega) (by oomega) (by oomega),
    P.hg.slot ok (by oomega) (by rw [P.hg.F]; decide), P.hg.slot ok (by oomega) (by rw [P.hg.F]; decide)⟩

theorem away_low : Away L scr so sl dOff dl L.LOW := by
  have := P.fs; have := P.fd
  obtain ⟨σ', ok⟩ := P.hg.ok
  obtain hC : L.C ≤ 2 ^ 32 := by have := ok.BC; have := L.B.isLt; omega_arith
  exact ⟨Lay.fr_low (by decide) hC, Lay.fr_low (by decide) hC, P.hg.low ok (by oomega), P.hg.low ok (by oomega),
    Lay.fr_low (by decide) hC, Lay.fr_low (by decide) hC⟩

end MP

/-- The counter's bytes at `oCtr`. -/
abbrev Cb (scr : BitVec 32) (c : Nat) (m : Mem) : Prop := ∀ i < 4, m (sa scr (oCtr + i)) = (Spec.Rsa.i2osp c 4).getD i 0

/-- The digest of `src ‖ C` at `oDig`. -/
abbrev Dg (scr : BitVec 32) (x : List Byte) (m : Mem) : Prop :=
  ∀ i < g.H.D, m (sa scr (oDig + i)) = (g.ok.SH.H.hash x).getD i 0

/-- The memory after the XOR of iteration `c`. -/
structure DX (L : Lay) (scr : BitVec 32) (so sl dOff dl c : Nat) (dstv : Nat → Byte) (seed : List Byte) (m : Mem) :
    Prop where
  tabS : m.readW (L.fr sTab) 32 = L.argv.getD j 0
  hlS : m.readW (L.fr sHl) 32 = BitVec.ofNat 32 g.H.D
  ctr : m.readW (L.fr sCtr) 32 = BitVec.ofNat 32 c
  done : m.readW (L.fr sDone) 32 = BitVec.ofNat 32 (c * g.H.D)
  dx : ∀ i < dl, m (sa scr (dOff + i)) =
    if i < c * g.H.D + g.H.D then dstv i ^^^ (Spec.Mgf1.mgf1 g.G seed dl).getD i 0 else dstv i
  sd : ∀ i < sl, m (sa scr (so + i)) = seed.getD i 0

/-! ## A call through the table -/

section TCall

variable {g} (P : MP g sj L scr so sl dOff dl seed Inv f j ai au af) (c : Nat)
include P

/-- What the loads of the table's word `k` after the push of `rs` need: the
table's address in its slot, its word `k` in a buffer only read, holding `a`,
the address of `n`. -/
theorem tloads {k : Nat} (hk3 : k < 3) {ts : List (String × Prog isa)} {rs : List Reg} (hr6 : rs.length ≤ 6)
    {n : String} {cn : Prog isa} {a : BitVec 32}
    (ha : ∀ σ, TabFacts g.H f (L.argv.getD j 0) ai au af σ →
      σ.mem.readW (VG.X86.addr (L.argv.getD j 0) (4 * k)) 32 = a ∧ σ.syms n = a ∧
        ts.find? (fun q => (σ.syms q.1).setWidth 64 == (σ.syms n).setWidth 64) = some (n, cn))
    {σ s : State} (hc : Ctx L scr σ s) (hm : MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem)
    (sy : s.syms = σ.syms) : LoadsTo rs sTab k ts n cn (L.argv.getD j 0) a s := by
  have hg := P.hg
  obtain ⟨σ', ok⟩ := hg.ok
  obtain hk : 4 * k + 4 ≤ 44 := by omega_using [hk3]
  obtain ⟨tR, tRo, tC⟩ := P.tbl
  obtain T := P.tab σ _ hm.1
  obtain ⟨hw, hn, hf⟩ := ha σ T
  obtain e48 := sp48 hg hc
  obtain aT : VG.X86.addr (s.gpr .esp) sTab = L.fr sTab := by rw [hc.st.sp]; exact hg.aFr ok sTab (by decide)
  obtain hlow : Region.Sub (below (s.gpr .esp) (4 * rs.length)) L.LOW := fun x hx =>
    stk_low hg hc x (below_sub (by omega_using [hr6]) e48 x hx)
  obtain hC : L.C ≤ 2 ^ 32 := by have := ok.BC; have := L.B.isLt; omega_arith
  exact
    { n4 := by omega_using [hr6, e48]
      in₁ := by rw [aT]; exact hc.rFr hg sTab (by decide)
      d₁ := by rw [aT]; exact (Lay.fr_low (by decide) hC).sub_right hlow
      w₁ := by rw [aT]; exact hm.2.tabS
      in₂ := ⟨tR, hc.st.inRo tRo, tC _ hk⟩
      d₂ := ((ok.low_buf (.inl tRo)).symm.sub_left (sub_of_contains (tC _ hk))).sub_right hlow
      w₂ := by rw [St_roW hc.st tRo (tC _ hk), hw]
      hf := by
        show ts.find? (fun q => (s.syms q.1).setWidth 64 == a.setWidth 64) = some (n, cn)
        rw [sy, ← hn]; exact hf }

/-- The call through the table, from a stage with `Ctx`, MGF1's memory
before iteration `c` and `X`, runs as the call of `n`. -/
theorem tcallB {X : State → State → Prop} {k : Nat} (hk3 : k < 3) {ts : List (String × Prog isa)} {rs : List Reg}
    (hr6 : rs.length ≤ 6) {n : String} {cn : Prog isa} {a : BitVec 32}
    (ha : ∀ σ, TabFacts g.H f (L.argv.getD j 0) ai au af σ →
      σ.mem.readW (VG.X86.addr (L.argv.getD j 0) (4 * k)) 32 = a ∧ σ.syms n = a ∧
        ts.find? (fun q => (σ.syms q.1).setWidth 64 == (σ.syms n).setWidth 64) = some (n, cn))
    {K : Contract isa} (hv : ∀ s, K.pre s → ∃ t s', Exec isa cn s t s' ∧ abiPreserved s s' ∧ K.post s s')
    (hsp : NoSp cn) (hvo : ViewOnly K) (hne : rs ≠ []) (hrs : Reg.esp ∉ rs) :
    ∀ σ s, (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧ X σ s) ∧ s.syms = σ.syms →
      CallBody K cn rs (loadCall rs sTab k ts) s :=
  fun _ _ ⟨⟨hc, hm, _⟩, sy⟩ => CallBody.load hv hsp hvo hne hrs (tloads P c hk3 hr6 ha hc hm sy)

/-- Two runs of the call through the table. -/
theorem tcallR {X : State → State → Prop} {k : Nat} (hk3 : k < 3) {ts : List (String × Prog isa)} {rs : List Reg}
    (hr6 : rs.length ≤ 6) {n : String} {cn : Prog isa} {a : BitVec 32}
    (ha : ∀ σ, TabFacts g.H f (L.argv.getD j 0) ai au af σ →
      σ.mem.readW (VG.X86.addr (L.argv.getD j 0) (4 * k)) 32 = a ∧ σ.syms n = a ∧
        ts.find? (fun q => (σ.syms q.1).setWidth 64 == (σ.syms n).setWidth 64) = some (n, cn))
    {K : Contract isa} (hv : ∀ s, K.pre s → ∃ t s', Exec isa cn s t s' ∧ abiPreserved s s' ∧ K.post s s')
    (hct : ConstantTime isa K.pre K.pub cn) (hvo : ViewOnly K) (hrs : Reg.esp ∉ rs) (hts : ts ≠ []) :
    ∀ σ₁ σ₂, CallRel K rs (loadCall rs sTab k ts) fun s₁ s₂ =>
      ((Ctx L scr σ₁ s₁ ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ₁ s₁.mem ∧ X σ₁ s₁) ∧
        s₁.syms = σ₁.syms) ∧
      ((Ctx L scr σ₂ s₂ ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ₂ s₂.mem ∧ X σ₂ s₂) ∧
        s₂.syms = σ₂.syms) :=
  fun _ _ => CallRel.load_ne hv hct hvo hrs hts fun _ _ ⟨⟨⟨c₁, m₁, _⟩, y₁⟩, ⟨⟨c₂, m₂, _⟩, y₂⟩⟩ =>
    ⟨_, _, tloads P c hk3 hr6 ha c₁ m₁ y₁, tloads P c hk3 hr6 ha c₂ m₂ y₂⟩

end TCall

/-! ## The stages of an iteration -/

section Iter

variable {g} (P : MP g sj L scr so sl dOff dl seed Inv f j ai au af) (c : Nat)
include P

/-- The state set to the empty message. -/
theorem mgfA_vp :
    VP (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem) ∧ s.syms = σ.syms)
      (.seq (.block (initArgs sj)) (callInit f))
      (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) []) ∧ s.syms = σ.syms) := by
  have := g.S_le
  obtain hI : ∀ σ m m', MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ m → Frame [sR scr oSt g.H.S, L.LOW] m m' →
      MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ m' := fun σ m m' hm hf =>
    P.keep hm hf (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact P.away_lo (by oomega)
      · exact P.away_low
  refine VP.seq (VP.syms (initArgs_vp P.hg P.mc)) ?_
  exact initCall_vp P.hg g.H g.ok hI
    (tcallB P c (X := fun _ s => s.gpr .ebx = scr + BitVec.ofNat 32 oSt) (k := 0) (by decide) (by decide) (a := ai)
      (fun σ T => ⟨T.mem.1.trans T.ai, T.ai, T.ok.i⟩) g.ok.init.1 g.ok.initSp (initK_view _ _) (by decide)
      (by decide))
    (tcallR P c (X := fun _ s => s.gpr .ebx = scr + BitVec.ofNat 32 oSt) (k := 0) (by decide) (by decide) (a := ai)
      (fun σ T => ⟨T.mem.1.trans T.ai, T.ai, T.ok.i⟩) g.ok.init.1 g.ok.init.2.1 (initK_view _ _) (by decide)
      P.fne.1)

/-- `update(state, 0, src, sl)`'s arguments. -/
theorem mgfB_vp :
    VP (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) [])
      (.block (updSrcArgs sj))
      (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) [] ∧ ([] : List Byte).length = 0 ∧
        Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 so).setWidth 64) sl = seed σ ∧
        UArgs scr (scr + BitVec.ofNat 32 so) sl 0 s) := by
  have hg := P.hg
  have := P.fs
  refine VP.taint [.esp] P.mc.updSrcArgs (sp_bp fun _ _ h => h.1) fun σ s ⟨hc, hm, rp⟩ => ?_
  simp only [updSrcArgs, Impl.RsaPss.X86.atS, Impl.RsaPss.X86.ld, Impl.RsaPss.X86.mi, Impl.RsaPss.X86.addi,
    Impl.RsaPkcs1Sig.X86.stk, List.cons_append, List.nil_append]
  refine hc.wp_scr hg (by decide) fun t1 c1 u1 => wp_addi fun t2 u2 => wp_movi fun t3 u3 => wp_movi fun t4 u4 => ?_
  obtain c4 : Ctx L scr σ t4 := ((c1.upd u2 (by decide)).upd u3 (by decide)).upd u4 (by decide)
  obtain m4 : t4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  refine c4.wp_slot hg (by decide) (by decide) fun t5 c5 u5 =>
    c5.wp_slot hg (by decide) (by decide) fun t6 c6 u6 => c6.wp_scr hg (by decide) fun t7 c7 u7 => WP.block_nil ?_
  obtain m7 : t7.mem = s.mem := by rw [u7.mem, u6.mem, u5.mem, m4]
  refine ⟨c7, m7 ▸ hm, m7 ▸ rp, rfl, by rw [m7]; exact bytesAt_scr hg (by oomega) P.sl0 (P.sd σ) hm.2.sd,
    ⟨?_, ?_, ?_, ?_, ?_, u7.gpr⟩⟩
  · simp (disch := decide) only [u7.other, u6.other, u5.other, u4.other, u3.other, u2.gpr, u1.gpr]
  · simp (disch := decide) only [u7.other, u6.other, u5.other, u4.other, u3.gpr]
  · rw [u7.other _ (by decide), u6.other _ (by decide), u5.other _ (by decide), u4.gpr]; rfl
  · rw [u7.other _ (by decide), u6.other _ (by decide), u5.gpr, m4, P.src σ _ hm.1]
  · rw [u7.other _ (by decide), u6.gpr, u5.mem, m4, P.srcL σ _ hm.1]

/-- `update` absorbs `src`. -/
theorem mgfC_vp :
    VP (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) [] ∧ ([] : List Byte).length = 0 ∧
        Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 so).setWidth 64) sl = seed σ ∧
        UArgs scr (scr + BitVec.ofNat 32 so) sl 0 s) ∧ s.syms = σ.syms)
      (callUpd f)
      (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ)) ∧ s.syms = σ.syms) := by
  have hg := P.hg
  have := P.fs; have := P.so0; have := g.S_le; have := g.Wb_le
  obtain ⟨σ', ok⟩ := hg.ok
  obtain aS : (scr + BitVec.ofNat 32 so).setWidth 64 = sa scr so := hg.scrA (by have := P.sl0; oomega)
  refine upd_vp hg g.H g.ok (msg := fun _ => []) (dat := seed) (c := 0) (Inv := MI g (j := j) L scr so sl dOff dl c dstv seed Inv)
    (hb := tcallB P c (X := fun σ s => g.ok.SH.Repr s.mem (sa scr oSt) [] ∧ ([] : List Byte).length = 0 ∧
      Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 so).setWidth 64) sl = seed σ ∧
      UArgs scr (scr + BitVec.ofNat 32 so) sl 0 s) (k := 1) (by decide) (by decide) (a := au)
      (fun σ T => ⟨T.mem.2.1.trans T.au, T.au, T.ok.u⟩) g.ok.upd.1 g.ok.updSp (updK_view _ _ _) (by decide)
      (by decide))
    (hr := tcallR P c (X := fun σ s => g.ok.SH.Repr s.mem (sa scr oSt) [] ∧ ([] : List Byte).length = 0 ∧
      Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 so).setWidth 64) sl = seed σ ∧
      UArgs scr (scr + BitVec.ofNat 32 so) sl 0 s) (k := 1) (by decide) (by decide) (a := au)
      (fun σ T => ⟨T.mem.2.1.trans T.au, T.au, T.ok.u⟩) g.ok.upd.1 g.ok.upd.2.1 (updK_view _ _ _) (by decide)
      P.fne.2.1)
    (hg.rbuf (o := so) (n := sl) (by oomega) P.sl0)
    (by rw [aS]; exact Geo.sep (by oomega) (by oomega) (by oomega))
    (by rw [aS]; exact Geo.sep (by oomega) (by oomega) (by oomega)) (by rw [aS]; exact hg.low ok (by oomega))
    (by decide) fun σ m m' hm hf => P.keep hm hf (fun r hr => ?_) fun r hr => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact P.away_lo (by oomega)
    · exact P.away_lo (by oomega)
    · exact P.away_low

/-- The counter, big-endian, in `eax`, and `scratch` in `edx`. -/
theorem mgfD_vp :
    VP (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ))
      (.block (ctrSet sj))
      (fun σ s => Ctx L scr σ s ∧ (MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ)) ∧ s.gpr .eax = bswap (BitVec.ofNat 32 c) ∧
        s.gpr .edx = scr) := by
  have hg := P.hg
  refine VP.taint [.esp] P.mc.ctrSet (sp_bp fun _ _ h => h.1) fun σ s ⟨hc, hm, rp⟩ => ?_
  simp only [ctrSet, Impl.RsaPss.X86.ld, Impl.RsaPkcs1Sig.X86.stk]
  refine hc.wp_slot hg (by decide) (by decide) fun t1 c1 u1 => wp_bswap fun t2 u2 => ?_
  refine (c1.upd u2 (by decide)).wp_scr hg (by decide) fun t3 c3 u3 => WP.block_nil ?_
  obtain m3 : t3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
  exact ⟨c3, ⟨m3 ▸ hm, m3 ▸ rp⟩, by rw [u3.other _ (by decide), u2.gpr, u1.gpr, hm.2.ctr], u3.gpr⟩

/-- The counter to `scratch + oCtr`, then
`update(state, sl, scratch + oCtr, 4)`'s arguments. -/
theorem mgfE_vp (hc32 : c < 2 ^ 32) :
    VP (fun σ s => Ctx L scr σ s ∧ (MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ)) ∧ s.gpr .eax = bswap (BitVec.ofNat 32 c) ∧
        s.gpr .edx = scr)
      (.block (updCtrArgs sj))
      (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ) ∧ ([] ++ seed σ).length = sl ∧
        Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 oCtr).setWidth 64) 4 = Spec.Rsa.i2osp c 4 ∧
        UArgs scr (scr + BitVec.ofNat 32 oCtr) 4 sl s) := by
  have hg := P.hg
  have := P.fs; have := g.S_le
  have fit := hg.fit
  unfold oRsa at fit
  refine VP.taint [.esp, .edx] P.mc.updCtrArgs (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => ?_)
    fun σ s ⟨hc, ⟨hm, rp⟩, hea, hed⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.1.st.sp, h₂.1.st.sp]
    · rw [h₁.2.2.2, h₂.2.2.2]
  simp only [updCtrArgs, Impl.RsaPss.X86.atS, Impl.RsaPss.X86.ld, Impl.RsaPss.X86.mi, Impl.RsaPss.X86.addi,
    Impl.RsaPkcs1Sig.X86.stk, Impl.RsaPkcs1Sig.X86.at_, List.cons_append, List.nil_append]
  obtain aW : VG.X86.addr scr oCtr = sa scr oCtr := hg.scrA (by oomega)
  refine wp_stm (B := scr) hed (by rw [aW]; exact hg.wr hc.st (by oomega)) fun t1 u1 => ?_
  obtain m1 : t1.mem = s.mem.writeW (sa scr oCtr) (bswap (BitVec.ofNat 32 c)) := by rw [u1.mem, aW, hea]
  obtain fr : Frame [sR scr oCtr 4] s.mem t1.mem := by
    rw [m1]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by oomega) (by oomega) (by oomega))
  obtain c1 : Ctx L scr σ t1 := ctxW hg hc fr (fun r hr => .inl ⟨oCtr, 4, by oomega, by simpa using hr⟩)
    (by rw [u1.rd]) (by rw [u1.wr]) (by rw [u1.gpr])
  obtain hm1 : MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ t1.mem :=
    P.keep hm fr (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp)
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact P.away_lo (by oomega)
  obtain rp1 : g.ok.SH.Repr t1.mem (sa scr oSt) ([] ++ seed σ) :=
    g.ok.repr _ _ _ _ _ (fun i hi => fr.bytes (R := sR scr oSt g.H.S) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Geo.sep (by oomega) (by oomega) (by oomega))
      (by show g.H.S ≤ 2 ^ 64; omega_arith) hi) rp
  obtain cb : Cb scr c t1.mem := fun i hi => by
    rw [m1, sa_writeW32 scr _ _ (by oomega) (by oomega), ite_eq_left (by omega_arith),
      show oCtr + i - oCtr = i by omega_arith, ctrByte hc32 hi, i2osp4_getD c _ hi]
  refine c1.wp_scr hg (by decide) fun t2 c2 u2 => wp_addi fun t3 u3 => ?_
  refine (c2.upd u3 (by decide)).wp_slot hg (by decide) (by decide) fun t4 c4 u4 => wp_movi fun t5 u5 => ?_
  refine (c4.upd u5 (by decide)).wp_scr hg (by decide) fun t6 c6 u6 => wp_addi fun t7 u7 => wp_movi fun t8 u8 => ?_
  refine ((c6.upd u7 (by decide)).upd u8 (by decide)).wp_scr hg (by decide) fun t9 c9 u9 => WP.block_nil ?_
  obtain m9 : t9.mem = t1.mem := by
    rw [u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem]
  refine ⟨c9, m9 ▸ hm1, m9 ▸ rp1, by rw [P.sd σ],
    by rw [m9]; exact bytesAt_scr hg (by oomega) (by decide) (i2osp4_length c) cb, ⟨?_, ?_, ?_, ?_, ?_, u9.gpr⟩⟩
  · simp (disch := decide) only [u9.other, u8.other, u7.other, u6.other, u5.other, u4.other, u3.gpr, u2.gpr]
  · rw [u9.other _ (by decide), u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide),
      u5.other _ (by decide), u4.gpr, u3.mem, u2.mem, P.srcL σ _ hm1.1]
  · rw [u9.other _ (by decide), u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide), u5.gpr]; rfl
  · simp (disch := decide) only [u9.other, u8.other, u7.gpr, u6.gpr]
  · rw [u9.other _ (by decide), u8.gpr]

/-- `update` absorbs the counter. -/
theorem mgfF_vp :
    VP (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ) ∧ ([] ++ seed σ).length = sl ∧
        Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 oCtr).setWidth 64) 4 = Spec.Rsa.i2osp c 4 ∧
        UArgs scr (scr + BitVec.ofNat 32 oCtr) 4 sl s) ∧ s.syms = σ.syms)
      (callUpd f)
      (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ ++ Spec.Rsa.i2osp c 4)) ∧ s.syms = σ.syms) := by
  have hg := P.hg
  have := P.fs; have := g.S_le; have := g.Wb_le
  obtain ⟨σ', ok⟩ := hg.ok
  obtain aC : (scr + BitVec.ofNat 32 oCtr).setWidth 64 = sa scr oCtr := hg.scrA (by oomega)
  refine upd_vp hg g.H g.ok (msg := fun σ => [] ++ seed σ) (dat := fun _ => Spec.Rsa.i2osp c 4) (c := sl)
    (Inv := MI g (j := j) L scr so sl dOff dl c dstv seed Inv)
    (hb := tcallB P c (X := fun σ s => g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ) ∧ ([] ++ seed σ).length = sl ∧
      Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 oCtr).setWidth 64) 4 = Spec.Rsa.i2osp c 4 ∧
      UArgs scr (scr + BitVec.ofNat 32 oCtr) 4 sl s) (k := 1) (by decide) (by decide) (a := au)
      (fun σ T => ⟨T.mem.2.1.trans T.au, T.au, T.ok.u⟩) g.ok.upd.1 g.ok.updSp (updK_view _ _ _) (by decide)
      (by decide))
    (hr := tcallR P c (X := fun σ s => g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ) ∧ ([] ++ seed σ).length = sl ∧
      Spec.Sha256.bytesAt s.mem ((scr + BitVec.ofNat 32 oCtr).setWidth 64) 4 = Spec.Rsa.i2osp c 4 ∧
      UArgs scr (scr + BitVec.ofNat 32 oCtr) 4 sl s) (k := 1) (by decide) (by decide) (a := au)
      (fun σ T => ⟨T.mem.2.1.trans T.au, T.au, T.ok.u⟩) g.ok.upd.1 g.ok.upd.2.1 (updK_view _ _ _) (by decide)
      P.fne.2.1)
    (hg.rbuf (o := oCtr) (n := 4) (by oomega) (by decide))
    (by rw [aC]; exact Geo.sep (by oomega) (by oomega) (by oomega))
    (by rw [aC]; exact Geo.sep (by oomega) (by oomega) (by oomega)) (by rw [aC]; exact hg.low ok (by oomega))
    (by oomega) fun σ m m' hm hf => P.keep hm hf (fun r hr => ?_) fun r hr => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact P.away_lo (by oomega)
    · exact P.away_lo (by oomega)
    · exact P.away_low

/-- `finalize(state, sl + 4, scratch + oDig)`'s arguments. -/
theorem mgfG_vp :
    VP (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ ++ Spec.Rsa.i2osp c 4))
      (.block (finArgs sj))
      (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ ++ Spec.Rsa.i2osp c 4) ∧
        ([] ++ seed σ ++ Spec.Rsa.i2osp c 4).length = sl + 4 ∧ FArgs scr oDig (sl + 4) s) := by
  have hg := P.hg
  refine VP.taint [.esp] P.mc.finArgs (sp_bp fun _ _ h => h.1) fun σ s ⟨hc, hm, rp⟩ => ?_
  simp only [finArgs, Impl.RsaPss.X86.atS, Impl.RsaPss.X86.ld, Impl.RsaPss.X86.mi, Impl.RsaPss.X86.addi,
    Impl.RsaPkcs1Sig.X86.stk, List.cons_append, List.nil_append]
  refine hc.wp_scr hg (by decide) fun t1 c1 u1 => wp_addi fun t2 u2 => ?_
  refine (c1.upd u2 (by decide)).wp_slot hg (by decide) (by decide) fun t3 c3 u3 =>
    wp_addi fun t4 u4 => wp_movi fun t5 u5 => ?_
  refine ((c3.upd u4 (by decide)).upd u5 (by decide)).wp_scr hg (by decide) fun t6 c6 u6 =>
    wp_addi fun t7 u7 => ?_
  refine (c6.upd u7 (by decide)).wp_scr hg (by decide) fun t8 c8 u8 => WP.block_nil ?_
  obtain m8 : t8.mem = s.mem := by rw [u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
  refine ⟨c8, m8 ▸ hm, m8 ▸ rp, by rw [List.length_append, P.sd σ, i2osp4_length],
    ⟨?_, ?_, ?_, ?_, u8.gpr⟩⟩
  · simp (disch := decide) only [u8.other, u7.other, u6.other, u5.other, u4.other, u3.other, u2.gpr, u1.gpr]
  · rw [u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide), u5.other _ (by decide), u4.gpr,
      u3.gpr, u2.mem, u1.mem, P.srcL σ _ hm.1, BitVec.ofNat_add_ofNat]
  · rw [u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide), u5.gpr]; rfl
  · simp (disch := decide) only [u8.other, u7.gpr, u6.gpr]

/-- `finalize` writes the digest. -/
theorem mgfH_vp :
    VP (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ ++ Spec.Rsa.i2osp c 4) ∧
        ([] ++ seed σ ++ Spec.Rsa.i2osp c 4).length = sl + 4 ∧ FArgs scr oDig (sl + 4) s) ∧ s.syms = σ.syms)
      (callFin f)
      (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        Dg g scr (seed σ ++ Spec.Rsa.i2osp c 4) s.mem) ∧ s.syms = σ.syms) := by
  have hg := P.hg
  have := P.fs; have := g.S_le; have := g.Wb_le; have := g.F_le; have := g.DF
  refine (fin_vp hg g.H g.ok (o := oDig) (c := sl + 4) (msg := fun σ => [] ++ seed σ ++ Spec.Rsa.i2osp c 4)
    (Inv := MI g (j := j) L scr so sl dOff dl c dstv seed Inv)
    (hb := tcallB P c (X := fun σ s => g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ ++ Spec.Rsa.i2osp c 4) ∧
      ([] ++ seed σ ++ Spec.Rsa.i2osp c 4).length = sl + 4 ∧ FArgs scr oDig (sl + 4) s) (k := 2) (by decide) (by decide) (a := af)
      (fun σ T => ⟨T.mem.2.2.trans T.af, T.af, T.ok.f⟩) g.ok.fin.1 g.ok.finSp (finK_view _ _ _ _ _ _) (by decide)
      (by decide))
    (hr := tcallR P c (X := fun σ s => g.ok.SH.Repr s.mem (sa scr oSt) ([] ++ seed σ ++ Spec.Rsa.i2osp c 4) ∧
      ([] ++ seed σ ++ Spec.Rsa.i2osp c 4).length = sl + 4 ∧ FArgs scr oDig (sl + 4) s) (k := 2) (by decide) (by decide) (a := af)
      (fun σ T => ⟨T.mem.2.2.trans T.af, T.af, T.ok.f⟩) g.ok.fin.1 g.ok.fin.2.1 (finK_view _ _ _ _ _ _) (by decide)
      P.fne.2.2)
    (.inr (by oomega)) (by oomega) (by oomega) (by oomega) fun σ m m' hm hf =>
      P.keep hm hf (fun r hr => ?_) fun r hr => ?_).mono
    (fun _ _ h => h) fun σ s ⟨⟨hc, hm, hd⟩, sy⟩ => ⟨⟨hc, hm, fun i hi => ?_⟩, sy⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact P.away_lo (by oomega)
    · exact P.away_lo (by oomega)
    · exact P.away_lo (by oomega)
    · exact P.away_low
  · have e := congrArg (fun l => l.getD i 0) hd
    simp only [List.nil_append] at e
    rw [← e, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, Spec.Sha256.bytesAt,
      List.getElem?_map, List.getElem?_range (by omega_arith)]
    simp only [Option.map_some, Option.getD_some, sa, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The XOR's registers. -/
theorem mgfI_vp (hcd : c * g.H.D < dl) :
    VP (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        Dg g scr (seed σ ++ Spec.Rsa.i2osp c 4) s.mem)
      (.block (xorSet sj))
      (fun σ s => Ctx L scr σ s ∧ (MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        Dg g scr (seed σ ++ Spec.Rsa.i2osp c 4) s.mem) ∧
        s.gpr .edi = scr + BitVec.ofNat 32 (dOff + c * g.H.D) ∧ s.gpr .esi = scr + BitVec.ofNat 32 oDig ∧
        s.gpr .ecx = BitVec.ofNat 32 (min g.H.D (dl - c * g.H.D))) := by
  have hD := g.D_le
  have hfd := P.fd
  have hg := P.hg
  obtain ⟨σ', ok⟩ := hg.ok
  refine VP.taint [.esp] P.mc.xorSet (sp_bp fun _ _ h => h.1) fun σ s ⟨hc, hm, hd⟩ => ?_
  simp only [xorSet, Impl.RsaPss.X86.atS, Impl.RsaPss.X86.addSlot, Impl.RsaPss.X86.ld,
    Impl.RsaPkcs1Sig.X86.stk, List.cons_append, List.nil_append]
  obtain rS : ∀ {t : State} (d : Nat), Ctx L scr σ t → d + 4 ≤ frameBytes →
      InRegions (t.rd ++ t.wr) (VG.X86.addr L.B d) 4 := fun d ct hd => by
    rw [hg.aFr ok d hd]; exact ct.rFr hg d hd
  obtain hD8 : ∀ t : State, t.mem = s.mem → t.mem.readW (VG.X86.addr L.B sHl) 32 = BitVec.ofNat 32 g.H.D :=
    fun t ht => by rw [ht, hg.aFr ok sHl (by decide)]; exact hm.2.hlS
  refine hc.wp_slot hg (by decide) (by decide) fun t1 c1 u1 => ?_
  refine wp_addm (B := L.B) (by rw [c1.st.sp]) (rS sDone c1 (by decide)) fun t2 u2 => ?_
  obtain c2 : Ctx L scr σ t2 := c1.upd u2 (by decide)
  refine c2.wp_scr hg (by decide) fun t3 c3 u3 => wp_addi fun t4 u4 => ?_
  obtain c4 : Ctx L scr σ t4 := c3.upd u4 (by decide)
  refine c4.wp_slot hg (by decide) (by decide) fun t5 c5 u5 => ?_
  refine wp_subm (B := L.B) (by rw [c5.st.sp]) (rS sDone c5 (by decide)) fun t6 u6 => ?_
  obtain c6 : Ctx L scr σ t6 := c5.upd u6 (by decide)
  refine wp_mov fun t7 u7 => ?_
  obtain c7 : Ctx L scr σ t7 := c6.upd u7 (by decide)
  obtain m5 : t5.mem = s.mem := by rw [u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
  obtain m7 : t7.mem = s.mem := by rw [u7.mem, u6.mem, m5]
  refine wp_subm_cf (B := L.B) (by rw [c7.st.sp]) (rS sHl c7 (by decide)) fun t8 u8 c8 => ?_
  rw [hD8 t7 m7] at c8
  refine wp_sbb_self c8 fun t9 u9 => wp_and fun t10 u10 => ?_
  obtain c10 : Ctx L scr σ t10 := ((c7.upd u8 (by decide)).upd u9 (by decide)).upd u10
    (by decide)
  obtain m10 : t10.mem = s.mem := by rw [u10.mem, u9.mem, u8.mem, m7]
  refine wp_addm (B := L.B) (by rw [c10.st.sp]) (rS sHl c10 (by decide)) fun t11 u11 => wp_mov fun t12 u12 =>
    WP.block_nil ?_
  obtain m12 : t12.mem = s.mem := by rw [u12.mem, u11.mem, m10]
  obtain hx : dl - c * g.H.D < 2 ^ 32 := by oomega
  obtain e6 : t6.gpr .ecx = BitVec.ofNat 32 (dl - c * g.H.D) := by
    rw [u6.gpr, u5.gpr, m5, u4.mem, u3.mem, u2.mem, u1.mem, hg.aFr ok sDone (by decide),
      P.dstL σ _ hm.1, hm.2.done, sub_ofNat (by omega_arith)]
  refine ⟨(c10.upd u11 (by decide)).upd u12 (by decide), by rw [m12]; exact ⟨hm, hd⟩,
    ?_, ?_, ?_⟩
  · simp (disch := decide) only [u12.other, u11.other, u10.other, u9.other, u8.other, u7.other, u6.other,
      u5.other, u4.other, u3.other, u2.gpr, u1.gpr, u1.mem, hg.aFr ok sDone (by decide), P.dst σ _ hm.1,
      hm.2.done, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · simp (disch := decide) only [u12.other, u11.other, u10.other, u9.other, u8.other, u7.other, u6.other,
      u5.other, u4.gpr, u3.gpr]
  · rw [u12.gpr, u11.gpr, hD8 t10 m10, u10.gpr, u9.gpr, u9.other .eax (by decide), u8.gpr, hD8 t7 m7, u7.gpr, e6,
      minSel hx (by omega_arith)]

/-- The XOR of the digest into `dst`. -/
theorem mgfJ_vp (hcd : c * g.H.D < dl) :
    VP (fun σ s => Ctx L scr σ s ∧ (MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem ∧
        Dg g scr (seed σ ++ Spec.Rsa.i2osp c 4) s.mem) ∧
        s.gpr .edi = scr + BitVec.ofNat 32 (dOff + c * g.H.D) ∧ s.gpr .esi = scr + BitVec.ofNat 32 oDig ∧
        s.gpr .ecx = BitVec.ofNat 32 (min g.H.D (dl - c * g.H.D)))
      (countLoop xorBody)
      (fun σ s => Ctx L scr σ s ∧ Inv σ s.mem ∧ DX g (j := j) L scr so sl dOff dl c (dstv σ) (seed σ) s.mem) := by
  have hD := g.D_le
  have hD0 := g.D_pos
  have hfd := P.fd
  have hfs := P.fs
  have := P.do0; have := P.so0
  have hg := P.hg
  obtain ⟨σ', ok⟩ := hg.ok
  generalize hn : min g.H.D (dl - c * g.H.D) = n
  obtain hn0 : 0 < n := by omega_arith
  obtain hnD : n ≤ g.H.D := by omega_arith
  obtain hnd : c * g.H.D + n ≤ dl := by omega_arith
  refine (xor_vp hg (od := dOff + c * g.H.D) (os := oDig) (n := n) hn0 (by oomega) (by oomega) (by oomega)
    (X := fun σ m => MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ m ∧ Dg g scr (seed σ ++ Spec.Rsa.i2osp c 4) m)).mono
    (fun _ _ h => h) fun σ s ⟨hc, m₀, ⟨hm, hd⟩, hf, hx⟩ => ⟨hc, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_⟩
  · refine P.I σ _ _ hm.1 (Frame.sub hf fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨sR scr dOff dl, by simp, Offset.sub _ (by omega_arith) (by omega_arith)⟩
  · exact slot_keep hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hg.slot ok (by oomega) (by rw [hg.F]; decide)) hm.2.tabS
  · exact slot_keep hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hg.slot ok (by oomega) (by rw [hg.F]; decide)) hm.2.hlS
  · exact slot_keep hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hg.slot ok (by oomega) (by rw [hg.F]; decide)) hm.2.ctr
  · exact slot_keep hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hg.slot ok (by oomega) (by rw [hg.F]; decide)) hm.2.done
  · have old := hm.2.dx i hi
    by_cases h1 : i < c * g.H.D
    · rw [ite_eq_left (by omega_arith)]
      rw [ite_eq_left h1] at old
      rw [← old]
      exact hf _ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Geo.sep (scr := scr) (o := dOff + i) (n := 1) (by oomega) (by oomega) (by oomega) _
          (Region.contains_self _ _)
    rw [ite_eq_right h1] at old
    by_cases h2 : i < c * g.H.D + n
    · rw [ite_eq_left (by omega_arith), g.mask_byte (c := c) hi (by omega_arith) (by omega_arith), ← hd _ (by omega_arith), ← old]
      obtain e := hx (i - c * g.H.D) (by omega_arith)
      rw [show dOff + c * g.H.D + (i - c * g.H.D) = dOff + i by omega_arith] at e
      exact e
    · rw [ite_eq_right (by omega_arith), ← old]
      exact hf _ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Geo.sep (scr := scr) (o := dOff + i) (n := 1) (by oomega) (by oomega) (by oomega) _
          (Region.contains_self _ _)
  · exact sbytes_keep hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rcases P.sep with h | h
      · exact Geo.sep (by oomega) (by oomega) (by oomega)
      · exact Geo.sep (by oomega) (by oomega) (by oomega)) (by oomega) hm.2.sd

/-- The next counter and bytes masked. -/
theorem mgfK_vp (hcd : c * g.H.D < dl) :
    VP (fun σ s => Ctx L scr σ s ∧ Inv σ s.mem ∧ DX g (j := j) L scr so sl dOff dl c (dstv σ) (seed σ) s.mem)
      (.block mgfNext)
      (fun σ s => Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl (c + 1) dstv seed Inv σ s.mem ∧
        s.cf = some (decide (c * g.H.D + g.H.D < dl))) := by
  have hD := g.D_le
  have hfd := P.fd
  have hfs := P.fs
  have hg := P.hg
  obtain ⟨σ', ok⟩ := hg.ok
  refine VP.taint [.esp] mgfNext_taint (sp_bp fun _ _ h => h.1) fun σ s ⟨hc, hi, hm⟩ => ?_
  simp only [mgfNext, Impl.RsaPss.X86.ld, Impl.RsaPss.X86.st, Impl.RsaPss.X86.addi, Impl.RsaPkcs1Sig.X86.stk]
  refine hc.wp_slot hg (by decide) (by decide) fun t1 c1 u1 => wp_addi fun t2 u2 => ?_
  refine (c1.upd u2 (by decide)).wp_st hg (by decide) fun t3 c3 u3 => ?_
  refine c3.wp_slot hg (by decide) (by decide) fun t4 c4 u4 => ?_
  refine wp_addm (B := L.B) (by rw [c4.st.sp]) (by rw [hg.aFr ok sHl (by decide)]; exact c4.rFr hg sHl (by decide))
    fun t5 u5 => ?_
  refine (c4.upd u5 (by decide)).wp_st hg (by decide) fun t6 c6 u6 => ?_
  refine wp_cmpm (B := L.B) (by rw [c6.st.sp]) (by rw [hg.aFr ok sDstLen (by decide)]; exact c6.rFr hg sDstLen (by decide))
    fun t7 u7 cf _ => WP.block_nil ?_
  obtain e2 : t2.gpr .eax = BitVec.ofNat 32 (c + 1) := by rw [u2.gpr, u1.gpr, hm.ctr, BitVec.ofNat_add_ofNat]
  obtain m3 : t3.mem = s.mem.writeW (L.fr sCtr) (BitVec.ofNat 32 (c + 1)) := by rw [u3.mem, e2, u2.mem, u1.mem]
  obtain e5 : t5.gpr .eax = BitVec.ofNat 32 (c * g.H.D + g.H.D) := by
    rw [u5.gpr, u4.gpr, u4.mem, m3, hg.aFr ok sHl (by decide),
      Lay.readW_fr_other (d := sDone) (e := sCtr) L _ _ (by decide) (by decide) (by decide),
      Lay.readW_fr_other (d := sHl) (e := sCtr) L _ _ (by decide) (by decide) (by decide), hm.done, hm.hlS,
      BitVec.ofNat_add_ofNat]
  obtain m7 : t7.mem = (s.mem.writeW (L.fr sCtr) (BitVec.ofNat 32 (c + 1))).writeW (L.fr sDone)
      (BitVec.ofNat 32 (c * g.H.D + g.H.D)) := by rw [u7.mem, u6.mem, e5, u5.mem, u4.mem, m3]
  obtain fr : Frame [slotR L sCtr, slotR L sDone] s.mem t7.mem := by
    rw [m7]
    exact (slot_frame L _ _ _).mono (by simp) |>.trans ((slot_frame L _ _ _).mono (by simp))
  obtain dis : ∀ r ∈ [slotR L sCtr, slotR L sDone], ∀ o n, o + n ≤ oRsa → (sR scr o n).Disjoint r := by
    intro r hr o n hon
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hg.slot ok hon (by rw [hg.F]; decide)).symm
    · exact (hg.slot ok hon (by rw [hg.F]; decide)).symm
  rw [u6.gpr, e5, u6.mem, e5, u5.mem, u4.mem, m3, hg.aFr ok sDstLen (by decide),
    Lay.readW_fr_other (d := sDstLen) (e := sDone) L _ _ (by decide) (by decide) (by decide),
    Lay.readW_fr_other (d := sDstLen) (e := sCtr) L _ _ (by decide) (by decide) (by decide), P.dstL σ _ hi,
    toNat_ofNat_lt (by oomega), toNat_ofNat_lt (by oomega)] at cf
  refine ⟨c6.fupd u7, ⟨P.I σ _ _ hi (fr.mono (by simp)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, cf⟩
  · rw [m7, Lay.readW_fr_other (d := sTab) (e := sDone) L _ _ (by decide) (by decide) (by decide),
      Lay.readW_fr_other (d := sTab) (e := sCtr) L _ _ (by decide) (by decide) (by decide), hm.tabS]
  · rw [m7, Lay.readW_fr_other (d := sHl) (e := sDone) L _ _ (by decide) (by decide) (by decide),
      Lay.readW_fr_other (d := sHl) (e := sCtr) L _ _ (by decide) (by decide) (by decide), hm.hlS]
  · rw [m7, Lay.readW_fr_other (d := sCtr) (e := sDone) L _ _ (by decide) (by decide) (by decide),
      Mem.readW_writeW_self32]
  · rw [m7, Mem.readW_writeW_self32, Nat.succ_mul]
  · intro i hi'
    rw [Nat.succ_mul]
    exact sbytes_keep fr (fun r hr => dis r hr _ _ (by oomega)) (by oomega) hm.dx i hi'
  · exact sbytes_keep fr (fun r hr => dis r hr _ _ (by oomega)) (by oomega) hm.sd

/-- An iteration of `mgfXor`. -/
theorem mgfIter_vp (hcd : c * g.H.D < dl) :
    VP (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl c dstv seed Inv σ s.mem) ∧ s.syms = σ.syms)
      (mgfRound f sj)
      (fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl (c + 1) dstv seed Inv σ s.mem ∧
        s.cf = some (decide (c * g.H.D + g.H.D < dl))) ∧ s.syms = σ.syms) := by
  obtain hc32 : c < 2 ^ 32 := by
    have := P.fd
    have : c ≤ c * g.H.D := Nat.le_mul_of_pos_right c g.D_pos
    oomega
  show VP _ (.seq (.block (initArgs sj)) (.seq (callInit f) (.seq (.block (updSrcArgs sj)) (.seq (callUpd f)
    (.seq (.block (ctrSet sj)) (.seq (.block (updCtrArgs sj)) (.seq (callUpd f) (.seq (.block (finArgs sj))
      (.seq (callFin f) (.seq (.block (xorSet sj)) (.seq (countLoop xorBody)
        (.block mgfNext)))))))))))) _
  exact vpAssoc (VP.seq (mgfA_vp P c) (VP.seq (VP.syms (mgfB_vp P c)) (VP.seq (mgfC_vp P c)
    (VP.seq (VP.syms (mgfD_vp P c)) (VP.seq (VP.syms (mgfE_vp P c hc32)) (VP.seq (mgfF_vp P c)
      (VP.seq (VP.syms (mgfG_vp P c)) (VP.seq (mgfH_vp P c) (VP.seq (VP.syms (mgfI_vp P c hcd))
        (VP.seq (VP.syms (mgfJ_vp P c hcd)) (VP.syms (mgfK_vp P c hcd))))))))))))

end Iter

/-- `dst ⊕= MGF1(src, dl)`. -/
theorem mgf_vp (P : MP g sj L scr so sl dOff dl seed Inv f j ai au af) :
    VP (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧ (∀ i < dl, s.mem (sa scr (dOff + i)) = dstv σ i) ∧
        ∀ i < sl, s.mem (sa scr (so + i)) = (seed σ).getD i 0) ∧ s.syms = σ.syms)
      (mgfXor f sj j)
      (fun σ s => (Ctx L scr σ s ∧ Inv σ s.mem ∧
        (∀ i < dl, s.mem (sa scr (dOff + i)) = dstv σ i ^^^ (Spec.Mgf1.mgf1 g.G (seed σ) dl).getD i 0) ∧
        ∀ i < sl, s.mem (sa scr (so + i)) = (seed σ).getD i 0) ∧ s.syms = σ.syms) := by
  have hD := g.D_le
  have hD0 := g.D_pos
  have hfd := P.fd
  have hfs := P.fs
  have hdl := P.dl0
  have hg := P.hg
  obtain ⟨σ', ok⟩ := hg.ok
  generalize hK : (dl + g.H.D - 1) / g.H.D = K
  obtain hK0 : 0 < K := by
    rw [← hK]; exact (Nat.le_div_iff_mul_le hD0).2 (by omega_arith)
  obtain dis : ∀ d, d + 4 ≤ frameBytes → ∀ o n, o + n ≤ oRsa → (sR scr o n).Disjoint (slotR L d) :=
    fun d hd o n hon => (hg.slot ok hon (by rw [hg.F]; omega_arith)).symm
  -- The table's address to its slot, then its digest length, the counter and `done` set to 0.
  let p := L.argv.getD j 0
  show VP _ (.seq (.block ([Impl.RsaPss.X86.ld .eax (Impl.RsaPss.X86.arg j), Impl.RsaPss.X86.st .eax sTab] ++
    ([.mov .eax (.mem (Impl.RsaPkcs1Sig.X86.at_ .eax 24)), Impl.RsaPss.X86.st .eax sHl] ++
      Impl.RsaPss.X86.mgfInit))) (.loop (mgfRound f sj) .b)) _
  refine VP.seq (G := fun σ s => (Ctx L scr σ s ∧ MI g (j := j) L scr so sl dOff dl 0 dstv seed Inv σ s.mem) ∧
    s.syms = σ.syms) (VP.block_append (G := fun σ s => ((Ctx L scr σ s ∧ Inv σ s.mem ∧
      (∀ i < dl, s.mem (sa scr (dOff + i)) = dstv σ i) ∧ ∀ i < sl, s.mem (sa scr (so + i)) = (seed σ).getD i 0) ∧
      s.syms = σ.syms) ∧ s.mem.readW (L.fr sTab) 32 = p ∧ s.gpr .eax = p)
    (VP.taint [.esp] P.cA (sp_bp fun _ _ h => h.1.1) fun σ s ⟨⟨hc, hi, hd, hs⟩, sy⟩ => ?_)
    (VP.taint [.esp, .eax] tabHead_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => ?_)
      fun σ s ⟨⟨⟨hc, hi, hd, hs⟩, sy⟩, ht, he⟩ => ?_)) ?_
  · simp only [Impl.RsaPss.X86.ld, Impl.RsaPss.X86.st, Impl.RsaPss.X86.arg, Impl.RsaPkcs1Sig.X86.stk]
    refine hc.wp_arg hg P.hj (by decide) fun t1 c1 u1 => c1.wp_st hg (by decide) fun t2 c2 u2 =>
      WP.block_nil ?_
    obtain fr : Frame [slotR L sTab] s.mem t2.mem := by rw [u2.mem, u1.mem]; exact slot_frame L _ _ _
    refine ⟨⟨⟨c2, P.I σ _ _ hi (fr.mono (by simp)), fun i hi' => ?_, ?_⟩, u2.syms.trans (u1.syms.trans sy)⟩, ?_, ?_⟩
    · exact sbytes_keep fr (fun r hr => by rw [List.mem_singleton.mp hr]; exact dis _ (by decide) _ _ (by oomega))
        (by oomega) hd i hi'
    · exact sbytes_keep fr (fun r hr => by rw [List.mem_singleton.mp hr]; exact dis _ (by decide) _ _ (by oomega))
        (by oomega) hs
    · rw [u2.mem, Mem.readW_writeW_self32, u1.gpr]
    · rw [u2.gpr, u1.gpr]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.1.1.1.st.sp, h₂.1.1.1.st.sp]
    · rw [h₁.2.2, h₂.2.2]
  · have T := P.tab σ _ hi
    obtain ⟨tR, tRo, tC⟩ := P.tbl
    simp only [Impl.RsaPss.X86.st, Impl.RsaPss.X86.mgfInit, Impl.RsaPss.X86.mi, Impl.RsaPkcs1Sig.X86.at_,
      Impl.RsaPkcs1Sig.X86.stk, List.cons_append, List.nil_append]
    refine wp_ldm (B := p) he ⟨tR, hc.st.inRo tRo, tC 24 (by decide)⟩ fun t1 u1 => ?_
    obtain c1 : Ctx L scr σ t1 := hc.upd u1 (by decide)
    refine c1.wp_st hg (by decide) fun t2 c2 u2 => wp_movi fun t3 u3 => ?_
    refine (c2.upd u3 (by decide)).wp_st hg (by decide) fun t4 c4 u4 =>
      c4.wp_st hg (by decide) fun t5 c5 u5 => WP.block_nil ?_
    obtain eD : t1.gpr .eax = BitVec.ofNat 32 g.H.D := by
      rw [u1.gpr, St_roW hc.st tRo (tC 24 (by decide)), T.d]
    obtain m5 : t5.mem = ((s.mem.writeW (L.fr sHl) (BitVec.ofNat 32 g.H.D)).writeW (L.fr sCtr) (0 : BitVec 32)).writeW
        (L.fr sDone) (0 : BitVec 32) := by
      rw [u5.mem, u4.gpr, u4.mem, u3.gpr, u3.mem, u2.mem, u1.mem, eD]; rfl
    obtain fr : Frame [slotR L sHl, slotR L sCtr, slotR L sDone] s.mem t5.mem := by
      rw [m5]
      exact (((slot_frame L _ _ _).mono (by simp)).trans ((slot_frame L _ _ _).mono (by simp))).trans
        ((slot_frame L _ _ _).mono (by simp))
    obtain dis3 : ∀ r ∈ [slotR L sHl, slotR L sCtr, slotR L sDone], ∀ o n, o + n ≤ oRsa → (sR scr o n).Disjoint r := by
      intro r hr o n hon
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact dis _ (by decide) _ _ hon
    refine ⟨⟨c5, P.I σ _ _ hi (fr.mono (by simp)), ⟨?_, ?_, ?_, ?_, fun i hi' => ?_, ?_⟩⟩,
      u5.syms.trans (u4.syms.trans (u3.syms.trans (u2.syms.trans (u1.syms.trans sy))))⟩
    · rw [m5, Lay.readW_fr_other (d := sTab) (e := sDone) L _ _ (by decide) (by decide) (by decide),
        Lay.readW_fr_other (d := sTab) (e := sCtr) L _ _ (by decide) (by decide) (by decide),
        Lay.readW_fr_other (d := sTab) (e := sHl) L _ _ (by decide) (by decide) (by decide), ht]
    · rw [m5, Lay.readW_fr_other (d := sHl) (e := sDone) L _ _ (by decide) (by decide) (by decide),
        Lay.readW_fr_other (d := sHl) (e := sCtr) L _ _ (by decide) (by decide) (by decide),
        Mem.readW_writeW_self32]
    · rw [m5, Lay.readW_fr_other (d := sCtr) (e := sDone) L _ _ (by decide) (by decide) (by decide),
        Mem.readW_writeW_self32]; rfl
    · rw [m5, Mem.readW_writeW_self32, Nat.zero_mul]; rfl
    · rw [ite_eq_right (by omega_arith)]
      exact sbytes_keep fr (fun r hr => dis3 r hr _ _ (by oomega)) (by oomega) hd i hi'
    · exact sbytes_keep fr (fun r hr => dis3 r hr _ _ (by oomega)) (by oomega) hs
  refine (VP.loop (I := fun k σ s => k ≤ K ∧ (Ctx L scr σ s ∧
      MI g (j := j) L scr so sl dOff dl (K - k) dstv seed Inv σ s.mem) ∧ s.syms = σ.syms)
    (fun k => ?_) (K - 1)).mono (fun σ s hs => ⟨by omega_arith, by rw [show K - (K - 1 + 1) = 0 by omega_arith]; exact hs⟩)
    fun _ _ h => h
  by_cases hk : k + 1 ≤ K
  swap
  · exact VP.empty fun σ s ⟨h, _⟩ => hk h
  generalize hc : K - (k + 1) = c
  obtain key : ∀ x, (dl + g.H.D - 1) / g.H.D ≤ x + 1 ↔ dl ≤ x * g.H.D + g.H.D := fun x => by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hD0, Nat.succ_mul, Nat.succ_mul]
    omega_arith
  obtain hcd : c * g.H.D < dl := by
    have := (Nat.le_div_iff_mul_le hD0).1 (show c + 1 ≤ (dl + g.H.D - 1) / g.H.D by omega_arith)
    rw [Nat.succ_mul] at this
    omega_arith
  refine (mgfIter_vp P c hcd).mono (fun σ s ⟨_, hs⟩ => hs) fun σ s ⟨⟨hc', hm, z⟩, sy⟩ =>
    ⟨?_, fun h0 => ?_, fun hp => ?_⟩
  · show eval .b s = _
    simp only [eval, z]
    obtain e := key c
    rw [hK] at e
    by_cases hz : k = 0
    · rw [decide_eq_false (fun h' => by have := e.2 (by omega_arith); omega_arith), hz]; rfl
    · rw [decide_eq_true (by by_contra h'; have := e.2 (by omega_arith); omega_arith), decide_eq_true (by omega_arith)]
  · have e := (key c).1 (by omega_arith)
    refine ⟨⟨hc', hm.1, fun i hi => ?_, hm.2.sd⟩, sy⟩
    rw [hm.2.dx i hi, ite_eq_left (by rw [Nat.succ_mul]; omega_arith)]
  · exact ⟨by omega_arith, ⟨hc', by rw [show K - k = c + 1 by omega_arith]; exact hm⟩, sy⟩

end VG.Proof.RsaOaep.X86
