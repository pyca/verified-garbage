module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.AddSub
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Ntt
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.NttInv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.SmallTable
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.T0
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Tables
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Windows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Bits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.NormLt
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.RowPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.W1
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Mask8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksLanes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShort
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Streams
public import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
public import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
public import VerifiedGarbage.Proof.Sha3.Seed66
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mxcsr
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.AddSub
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.NttInv
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShort
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
meta import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
meta import VerifiedGarbage.Proof.MlKem.X86_64.VLay
meta import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Sha3.Seed66

/-! ### `MlDsa.X86_64.Arith.AddSub`, which this module and modules that import it used -/

section

/-!
# ML-DSA on x86-64: `vg_mldsa_sub`

Each iteration of the loop stores four coefficients to `f` (`subBody_ok`),
each `caddL` of the difference, whose value is `subD_toNat`; the loop leaves `f` with all 256
(`AddSub.fn_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep WP.keep writesOnly gprPreserved_of ifp ifn ptr_step GOnly wp_rcxLoop xmm_setXmm
  add_ofNat_zero)
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs)

/-! ## Four coefficients -/

/-- What an iteration of `add` stores. -/
def addV (x y : BitVec 128) : BitVec 128 := csubV (XBinOp.eval .paddd x y)

/-- What an iteration of `sub` stores. -/
def subV (x y : BitVec 128) : BitVec 128 := caddV (XBinOp.eval .psubd x y)

theorem dword_subV (x y : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (subV x y) i = caddL (dword x i - dword y i) := by
  rw [subV, dword_caddV _ hi, dword_psubd _ _ hi]

/-- The body of `add` or `sub`: the store of `F x y` of the vectors at `rdi`
and `rsi`, and the counts. -/
theorem accBody_ok {op : XBinOp} {fix : List Instr} {F : BitVec 128 → BitVec 128 → BitVec 128}
    (hF : ∀ (s : State), s.xmm .xmm15 = qV →
      WP isa (.block (xb op .xmm0 .xmm1 :: fix)) s fun s' =>
        s'.xmm .xmm0 = F (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
          s'.wr = s.wr ∧ s'.xmm .xmm15 = qV)
    (s : State) (hq : s.xmm .xmm15 = qV) (h1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 16)
    (h2 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 16) (h3 : InRegions s.wr (s.gpr .rdi) 16) :
    WP isa (.block (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++
        ((xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr))))) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rdi) (F (s.mem.readW (s.gpr .rdi) 128) (s.mem.readW (s.gpr .rsi) 128)) ∧
        s'.gpr .rdi = s.gpr .rdi + 16 ∧ s'.gpr .rsi = s.gpr .rsi + 16 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
        s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm .xmm15 = qV ∧
        Keep [.rdi, .rsi, .rcx] s s' := by
  rw [WP.block_append_iff]
  vrund [h1, h2]
  rw [show Instr.xop (.bin op .xmm0 .xmm1) :: (fix ++ (accTail ++ [.alu .sub .rcx (.imm 1)])) =
    (xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr)) from rfl,
    WP.block_append_iff]
  refine WP.mono (hF _ (by simp only [xmm_setXmm, reduceCtorEq, ite_false]; exact hq))
    fun s2 ⟨h0, g2, m2, r2, w2, q2⟩ => ?_
  simp only [accTail]
  vrund [g2, m2, r2, w2, h3, h0, q2]
  refine ⟨fun r hr => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2, ite_false]

theorem subFix_ok (s : State) (hq : s.xmm .xmm15 = qV) :
    WP isa (.block (xb .psubd .xmm0 .xmm1 :: vcadd .xmm0 .xmm2)) s fun s' =>
      s'.xmm .xmm0 = subV (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ s'.xmm .xmm15 = qV := by
  simp only [vcadd, xmov, xb]
  vrun [eval_movdqa]
  rw [hq]
  exact ⟨rfl, trivial, trivial, trivial, trivial, rfl⟩

/-! ## The loop -/

namespace AddSub

/-- After `i` vectors, each coefficient before `4i` is `v k`. -/
structure Inv (s₀ : State) (v : Nat → BitVec 32) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (16 * i)
  rsi : s.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (16 * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  q : s.xmm .xmm15 = qV
  frame : Frame [pR (s₀.gpr .rdi)] s₀.mem s.mem
  coeff : ∀ k < 256, coeffAt s.mem (s₀.gpr .rdi) k = if k < 4 * i then v k else coeffAt s₀.mem (s₀.gpr .rdi) k

section
variable {t : Poly → Poly → Poly} {s₀ : State} (hp : (accK t).pre s₀)
include hp

/-- An iteration, which stores `F` of the vectors of `f` and `g`, whose
doublewords are `L` of theirs. -/
theorem step {op : XBinOp} {fix : List Instr} {F : BitVec 128 → BitVec 128 → BitVec 128}
    {L : BitVec 32 → BitVec 32 → BitVec 32}
    (hF : ∀ (s : State), s.xmm .xmm15 = qV →
      WP isa (.block (xb op .xmm0 .xmm1 :: fix)) s fun s' =>
        s'.xmm .xmm0 = F (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
          s'.wr = s.wr ∧ s'.xmm .xmm15 = qV)
    (hL : ∀ x y : BitVec 128, ∀ e < 4, dword (F x y) e = L (dword x e) (dword y e))
    {i : Nat} (hi : i < 64) {s : State}
    (hI : Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) i s) :
    WP isa (.block (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++
        ((xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr))))) s fun s' =>
      Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have j0 : 4 * i + 4 ≤ 256 := by omega_using [hi]
  have hw : pR (s₀.gpr .rdi) ∈ s.wr := by rw [hI.wr, hp.2.1]; simp
  have hr : pR (s₀.gpr .rsi) ∈ s.rd ++ s.wr := by rw [hI.rd, hI.wr, hp.1]; simp
  have e1 : s.gpr .rdi = coeffAddr (s₀.gpr .rdi) (4 * i) := by rw [hI.rdi]; congr 2; omega_using []
  have e2 : s.gpr .rsi = coeffAddr (s₀.gpr .rsi) (4 * i) := by rw [hI.rsi]; congr 2; omega_using []
  refine WP.mono (accBody_ok hF s hI.q (by rw [e1]; exact f_in (List.mem_append_right _ hw) j0)
    (by rw [e2]; exact ⟨_, hr, pR_contains _ j0⟩) (by rw [e1]; exact f_in hw j0))
    fun s' ⟨hm, hdi, hsi, hcx, hz, hrd, hwr, hq, _⟩ => ⟨?_, hcx, hz⟩
  refine ⟨by rw [hdi, hI.rdi]; exact ptr_step _ i 16, by rw [hsi, hI.rsi]; exact ptr_step _ i 16,
    hrd.trans hI.rd, hwr.trans hI.wr, hq, ?_, fun k hk => ?_⟩
  · rw [hm, e1]; exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains _ j0)
  · rw [hm, e1, coeffAt_write128 _ _ j0 _ hk]
    split
    · rename_i h
      rw [ifp (show k < 4 * (i + 1) by omega_using [h]), hL _ _ _ (by omega_using [h]), e2, dword_readW _ _ (by omega_using [h]),
        dword_readW _ _ (by omega_using [h]), coeffAddr_add, coeffAddr_add, ← coeffAt_eq, ← coeffAt_eq,
        show 4 * i + (k - 4 * i) = k by omega_using [h], hI.coeff k hk, ifn (by omega_using [h]),
        coeffAt_frame hI.frame (by simpa using hp.2.2.1.symm) (by rw [n_eq]; exact hk)]
    · rename_i h
      rw [hI.coeff k hk]
      by_cases h' : k < 4 * i
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h, h'])]

/-- The whole function, from its precondition. -/
theorem fn_ok {op : XBinOp} {fix : List Instr} {F : BitVec 128 → BitVec 128 → BitVec 128}
    {L : BitVec 32 → BitVec 32 → BitVec 32}
    (hF : ∀ (s : State), s.xmm .xmm15 = qV →
      WP isa (.block (xb op .xmm0 .xmm1 :: fix)) s fun s' =>
        s'.xmm .xmm0 = F (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
          s'.wr = s.wr ∧ s'.xmm .xmm15 = qV)
    (hL : ∀ x y : BitVec 128, ∀ e < 4, dword (F x y) e = L (dword x e) (dword y e))
    (hv : ∀ k < 256, (L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)).toNat =
      ((t (polyAt s₀.mem (s₀.gpr .rdi)) (polyAt s₀.mem (s₀.gpr .rsi)))[k]!).val)
    (hc : Code.allInstrs (writesIn [.rax, .rdi, .rsi, .rcx]) (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
      (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
        accTail))) = true)
    (hm : Code.allInstrs (fun i => !loadsMxcsr i) (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
      (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
        accTail)) : Prog isa) = true) :
    ∃ tr s', Exec isa (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
        (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
          accTail))) s₀ tr s' ∧ abiPreserved s₀ s' ∧ (accK t).post s₀ s' := by
  have hw : pR (s₀.gpr .rdi) ∈ s₀.wr := by rw [hp.2.1]; simp
  have hW : WP isa (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
      (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
        accTail))) s₀
      (Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) 64) := by
    refine WP.seq (WP.mono (Q := fun (w : State) => w.xmm .xmm15 = qV ∧ Keep [.rax] s₀ w ∧ w.mem = s₀.mem)
      (by
        simp only [qPro]
        vrund
        refine ⟨fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_singleton] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr, ite_false]) fun w ⟨hq, k1, m1⟩ => ?_)
    refine wp_rcxLoop (N := 64) (by decide) (by decide) _ (fun u o _ => ⟨?_, ?_, by rw [o.keep.2.1, k1.2.1],
      by rw [o.keep.2.2, k1.2.2], by rw [o.xmm]; exact hq, by rw [o.mem, m1]; exact Frame.refl _ _,
      fun k _ => by rw [o.mem, m1, ifn (by omega_using [])]⟩) fun i hi u hI => ?_
    · rw [o.keep.gpr (by decide), k1.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
    · rw [o.keep.gpr (by decide), k1.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
    · rw [show [Instr.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] ++
          (xb op .xmm0 .xmm1 :: fix) ++ accTail ++ [.alu .sub .rcx (.imm 1)] =
          [.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] ++
          ((xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) by
        simp only [List.append_assoc]]
      exact step hp hF hL hi hI
  obtain ⟨tr, s', he, hI, hk⟩ := WP.keep _ hW (writesOnly_of hc)
  refine ⟨tr, s', he, abiPreserved_of_exec hm he (gprPreserved_of hk (by decide) hI.frame ?_),
    polyIs_of_toNat fun k hk => ?_⟩
  · simpa using hp.2.2.2.1
  · rw [n_eq] at hk
    rw [hI.coeff k hk, ifp (by omega_using [hk])]
    exact hv k hk

end

end AddSub

/-! ## The functions -/

theorem sub_correct (s : State) (hs : (accK Spec.MlDsa.sub).pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Arith.sub s t s' ∧ abiPreserved s s' ∧ (accK Spec.MlDsa.sub).post s s' :=
  AddSub.fn_ok hs (op := .psubd) (fix := vcadd .xmm0 .xmm2) (L := fun a b => caddL (a - b)) subFix_ok
    (fun x y e he => dword_subV x y he)
    (fun k hk => by
      have hk' : k < n := by rw [n_eq]; exact hk
      rw [sub_get _ _ hk', subD_toNat (by rw [← polyAt_val hs.2.2.2.2.2.1 hk']; exact val_lt _)
          (by rw [← polyAt_val hs.2.2.2.2.2.2 hk']; exact val_lt _),
        ← polyAt_val hs.2.2.2.2.2.1 hk', ← polyAt_val hs.2.2.2.2.2.2 hk', val_sub])
    (by decide +kernel) (by decide +kernel)

/-- The pointers and `rsp` are public. -/
def accτ : X86_64.Taint.T := X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]

theorem acc_agree {t : Poly → Poly → Poly} (s₁ s₂ : State) (_ : (accK t).pre s₁) (_ : (accK t).pre s₂)
    (hp : (accK t).pub s₁ s₂) : X86_64.Taint.Agree accτ s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2]

theorem sub_ct :
    ConstantTime isa (accK Spec.MlDsa.sub).pre (accK Spec.MlDsa.sub).pub Impl.MlDsa.X86_64.Arith.sub :=
  VG.Taint.constantTime (A := taint) accτ acc_agree (by taint_decide)

/-- A state satisfying the precondition. -/
def accSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x2000, 1024⟩]
  wr := [⟨0x1000, 1024⟩]

theorem sub_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Arith.sub (Proof.MlDsa.subContract X86_64.abi) :=
  Verified.of_correct sub_correct sub_ct (by
    mldsa_implies [Proof.MlDsa.subContract, Proof.MlDsa.accSig, accK, X86_64.abi, X86_64.argRegs]
      [accSat] using accSat)

end VG.Proof.MlDsa.X86_64.Arith

end

end

/-! ### `MlDsa.X86_64.Arith.Dot`, which only this module used -/

section

/-!
# ML-DSA on x86-64: `vg_mldsa_dot{c}`

As `vg_mldsa_dot{c}_avx2` (`YDot.lean`) on four coefficients at a
time in SSE2 registers: each of the 64 iterations sums the `c` products in
quadwords (`macs_ok`) and reduces them (`dot_lane`) to the sum times `2⁻³²`,
which `dotPlain` multiplies by `2³²` (`plain_dw`), storing the sums modulo `q`
(`step`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.DotS

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep XOnly WP.keep writesOnly gprPreserved_of ifp ifn GOnly
  wp_rcxLoop add_ofNat_zero mxR xmm_setXmm)
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs montgomeryRInv)

/-- A 128-bit load. -/
theorem xld_ok {s : State} {p : Reg} {off : Nat} {d : XReg}
    (h : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 off) 16) :
    WP isa (.block [.movdquLoad d (at_ p off)]) s fun s' =>
      s'.xmm d = s.mem.readW (s.gpr p + BitVec.ofNat 64 off) 128 ∧ XOnly [d] s s' := by
  vrund [h]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr => ?_⟩
  rw [xmm_setXmm, ifn (by simpa using hr)]

/-- The sums of the first `n` products of the four coefficients `Av j t`,
`Bv j t` (`t < 4`) in the quadwords of `xmm5` (even `t`) and `xmm6` (odd), or
for `n = 0` anything. -/
def AccS (s : State) (Av Bv : Nat → Nat → Nat) (n : Nat) : Prop :=
  ∀ k < 2,
    (qword (acc n (s.xmm .xmm5)) k).toNat = dsum (fun j => Av j (2 * k)) (fun j => Bv j (2 * k)) n ∧
    (qword (acc n (s.xmm .xmm6)) k).toNat = dsum (fun j => Av j (2 * k + 1)) (fun j => Bv j (2 * k + 1)) n

/-- The first `n` products. -/
theorem macs_ok {c : Nat} (hc : c ≤ 8) {Av Bv : Nat → Nat → Nat} (hA : ∀ j < c, ∀ t < 4, Av j t < 3 * q)
    (hB : ∀ j < c, ∀ t < 4, Bv j t < 3 * q) {s : State}
    (hr : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 16)
    (hr' : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 16)
    (ha : ∀ j < c, ∀ e < 4,
      (dword (s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 128) e).toNat = Av j e)
    (hb : ∀ j < c, ∀ e < 4,
      (dword (s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 128) e).toNat = Bv j e) :
    ∀ n ≤ c, WP isa (.block ((List.range n).flatMap fun j => dotLoadsS j ++ dotOp j)) s fun s' =>
      AccS s' Av Bv n ∧ XOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm5, .xmm6] s s'
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    vrund
    exact ⟨fun _ _ => ⟨by simp [acc, qword, dsum], by simp [acc, qword, dsum]⟩, XOnly.refl _ s⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WP.block_append_iff]
    refine WP.mono (macs_ok hc hA hB hr hr' ha hb n (by omega_using [hn])) fun s1 ⟨A1, o1⟩ => ?_
    rw [dotLoadsS, show ∀ (x y : Instr) (l : List Instr), [x, y] ++ l = [x] ++ ([y] ++ l) from fun _ _ _ => rfl,
      WP.block_append_iff]
    refine WP.mono (xld_ok (by rw [o1.rd, o1.wr, o1.gpr]; exact hr n (by omega_using [hn]))) fun s2 ⟨L2, o2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (xld_ok (by rw [o2.rd, o2.wr, o2.gpr, o1.rd, o1.wr, o1.gpr]; exact hr' n (by omega_using [hn])))
      fun s3 ⟨L3, o3⟩ => ?_
    refine WP.mono (dotOp_ok s3 n) fun s4 ⟨M5, M6, o4⟩ => ⟨fun k hk => ?_, (((o1.trans o2).trans o3).trans o4).mono (by simp)⟩
    have x0 : s3.xmm .xmm0 = s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * n)) 128 := by
      rw [o3.xmm _ (by decide), L2, o1.mem, o1.gpr]
    have x1 : s3.xmm .xmm1 = s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * n)) 128 := by
      rw [L3, o2.mem, o2.gpr, o1.mem, o1.gpr]
    have x5 : s3.xmm .xmm5 = s1.xmm .xmm5 := by rw [o3.xmm _ (by decide), o2.xmm _ (by decide)]
    have x6 : s3.xmm .xmm6 = s1.xmm .xmm6 := by rw [o3.xmm _ (by decide), o2.xmm _ (by decide)]
    have a0 := ha n (by omega_using [hn]) (2 * k) (by omega_using [hk])
    have a1 := ha n (by omega_using [hn]) (2 * k + 1) (by omega_using [hk])
    have b0 := hb n (by omega_using [hn]) (2 * k) (by omega_using [hk])
    have b1 := hb n (by omega_using [hn]) (2 * k + 1) (by omega_using [hk])
    rw [← x0] at a0 a1
    rw [← x1] at b0 b1
    refine ⟨?_, ?_⟩
    · rw [M5, acc_succ, qword_macE hk (by rw [x5, (A1 k hk).1, a0, b0]; exact prod_bound hc hA hB (by omega_using [hn]) (by omega_using [hk])), x5,
        (A1 k hk).1, a0, b0]
      rfl
    · rw [M6, acc_succ, qword_macO hk (by rw [x6, (A1 k hk).2, a1, b1]; exact prod_bound hc hA hB (by omega_using [hn]) (by omega_using [hk])), x6,
        (A1 k hk).2, a1, b1]
      rfl

theorem dotPlain_ok {s : State} (hc : VConsts s) :
    WP isa (.block dotPlain) s fun s' => s'.xmm .xmm5 = csubV (montV (s.xmm .xmm5) (s.xmm .xmm11) (s.xmm .xmm11)) ∧
      XOnly [.xmm2, .xmm4, .xmm5] s s' := by
  simp only [dotPlain, vmont, vredc, vcsub, vcadd, xmov, xb, List.cons_append, List.nil_append]
  vrun [eval_movdqa]
  rw [hc.q, hc.qinv]
  exact ⟨rfl, by xonly⟩

theorem mulPro_ok (s : State) :
    WP isa (.block mulPro) s fun s' => VConsts s' ∧ s'.xmm .xmm11 = r2V ∧ s'.xmm .xmm6 = s.xmm .xmm6 ∧
      Keep [.rax] s s' ∧ s'.mem = s.mem := by
  simp only [mulPro, vconsts, List.cons_append, List.nil_append]
  vrund
  refine ⟨⟨?_, ?_⟩, ⟨fun r hr => ?_, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setReg, xmm_setXmm, ite_true, ite_false, reduceCtorEq]; decide
  · simp only [RegUpd.xmm_setReg, xmm_setXmm, ite_true, ite_false, reduceCtorEq]; decide
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr, ite_false]

/-- The sum times `2⁻³²`, times `2⁶⁴` times `2⁻³²`: the sum modulo `q`. -/
theorem plain_dw {x : BitVec 128} {P : Nat} {e : Nat} (he : e < 4)
    (hx : (dword x e).toNat % q = (Fin.ofNat q P * montgomeryRInv).val) :
    (dword (csubV (montV x r2V r2V)) e).toNat = (Fin.ofNat q P : Zq).val := by
  have hzo : ∀ j < 2, dword r2V (2 * j) = dword r2V (2 * j + 1) := fun j hj => by
    rw [dword_r2V (by omega_using [hj]), dword_r2V (by omega_using [hj])]
  have hb : ∀ i < 4, (dword x i).toNat * (dword r2V i).toNat < q * 2 ^ 32 := fun i hi => by
    rw [dword_r2V hi]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (dword x i).isLt (Nat.le_refl _) (by decide)) (by decide)
  have hm := dword_montV hzo hb he
  rw [dword_csubV _ he, csubL_toNat (by rw [hm]; exact mont_lt (hb e he)), hm, condSub_mont (hb e he), mont_inverse,
    dword_r2V he, Nat.mul_assoc, ← Nat.mod_mul_mod, hx, ← Nat.mul_assoc]
  have h3 : ∀ (z : Zq) (a b : Nat), a < q → b < q → (z.val * a * b) % q = (z * Fin.ofNat q a * Fin.ofNat q b).val :=
    fun z a b ha hb => by
      rw [Fin.val_mul, Fin.val_mul, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.mod_mul_mod]
  rw [show (2365951#32).toNat = 2365951 from rfl, h3 _ _ _ (by decide) (by decide), Fin.mul_assoc, Fin.mul_assoc,
    show montgomeryRInv * (Fin.ofNat q 2365951 * Fin.ofNat q 8265825) = 1 by decide, Fin.mul_one]

/-- Coefficient `k` of the sum of the products. -/
def dotP (m : VG.Mem) (a b : Addr) (c k : Nat) : Zq :=
  Fin.ofNat q (dsum (fun j => famV m a j k) (fun j => famV m b j k) c)

/-- After `i` iterations of the loop, from `s₀`. -/
structure DI (o a b : Addr) (c : Nat) (s₀ : State) (i : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = coeffAddr o (4 * i)
  r10 : s.gpr .r10 = coeffAddr a (4 * i)
  rdx : s.gpr .rdx = coeffAddr b (4 * i)
  keep : Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s
  vc : VConsts s
  x11 : s.xmm .xmm11 = r2V
  frame : Frame [pR o] s₀.mem s.mem
  done : ∀ k < 4 * i, (coeffAt s.mem o k).toNat = (dotP s₀.mem a b c k).val

section
variable {o a b : Addr} {c : Nat} {s₀ : State} (hc0 : 0 < c) (hc8 : c ≤ 8) (hwo : pR o ∈ s₀.wr)
  (hra : ∀ j < c, ∀ k, k + 4 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (a + BitVec.ofNat 64 (1024 * j)) k) 16)
  (hrb : ∀ j < c, ∀ k, k + 4 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (b + BitVec.ofNat 64 (1024 * j)) k) 16)
  (hda : ∀ j < c, (pR (a + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hdb : ∀ j < c, (pR (b + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hA : ∀ j < c, ∀ k < 256, famV s₀.mem a j k < 3 * q) (hB : ∀ j < c, ∀ k < 256, famV s₀.mem b j k < 3 * q)
include hc0 hc8 hwo hra hrb hda hdb hA hB

theorem step {i : Nat} (hi : i < 64) {s : State} (hI : DI o a b c s₀ i s) :
    WP isa (.block (dotBodyS c ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      DI o a b c s₀ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have j0 : 4 * i + 4 ≤ 256 := by omega_using [hi]
  have hv : ∀ (p : Addr), (∀ j < c, (pR (p + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o)) → ∀ j < c,
      ∀ e < 4, (dword (s.mem.readW (coeffAddr p (4 * i) + BitVec.ofNat 64 (1024 * j)) 128) e).toNat =
        famV s₀.mem p j (4 * i + e) := fun p hd j hj e he => by
    rw [addr_fam, dword_readW _ _ he, coeffAddr_add, ← coeffAt_eq, famV,
      coeffAt_frame hI.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd j hj) (by rw [n_eq]; omega_using [hi, he])]
  simp only [dotBodyS, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (macs_ok hc8 (Av := fun j t => famV s₀.mem a j (4 * i + t)) (Bv := fun j t => famV s₀.mem b j (4 * i + t))
    (fun j hj t ht => hA j hj _ (by omega_using [hi, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, ht]))
    (fun j hj => by
      rw [hI.r10, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hra j hj _ j0)
    (fun j hj => by
      rw [hI.rdx, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hrb j hj _ j0)
    (fun j hj e he => by rw [hI.r10]; exact hv a hda j hj e he)
    (fun j hj e he => by rw [hI.rdx]; exact hv b hdb j hj e he)
    c (Nat.le_refl _)) fun s2 ⟨A2, o12⟩ => ?_
  simp only [AccS, acc_pos hc0] at A2
  rw [WP.block_append_iff]
  refine WP.mono (dotRed_ok (xonly_vconsts o12 hI.vc (by decide) (by decide))) fun s3 ⟨R3, o3⟩ => ?_
  have o13 := o12.trans o3
  rw [WP.block_append_iff]
  refine WP.mono (dotPlain_ok (xonly_vconsts o13 hI.vc (by decide) (by decide))) fun s4 ⟨P4, o4⟩ => ?_
  have o14 := o13.trans o4
  have x11 : s3.xmm .xmm11 = r2V := by rw [o13.xmm _ (by decide), hI.x11]
  have hres : ∀ e < 4, (dword (s4.xmm .xmm5) e).toNat = (dotP s₀.mem a b c (4 * i + e)).val := by
    intro e he
    rw [P4, x11]
    refine plain_dw he ?_
    rw [R3, (dot_lane (A := fun j t => famV s₀.mem a j (4 * i + t)) (B := fun j t => famV s₀.mem b j (4 * i + t)) hc8
      (fun j hj t ht => hA j hj _ (by omega_using [hi, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, ht]))
      (fun k hk => (A2 k hk).1) (fun k hk => (A2 k hk).2) he).2]
  have g4 : s4.gpr .r8 = coeffAddr o (4 * i) := by rw [o14.gpr, hI.r8]
  have w0 : InRegions s4.wr (coeffAddr o (4 * i)) 16 := by rw [o14.wr, hI.keep.2.2]; exact f_in hwo j0
  vrund [g4, w0]
  rw [o14.mem]
  have p16 : ∀ p : Addr, coeffAddr p (4 * i) + 16 = coeffAddr p (4 * (i + 1)) := fun p => by
    rw [show (16 : BitVec 64) = BitVec.ofNat 64 (4 * 4) from rfl, coeffAddr_add, show 4 * i + 4 = 4 * (i + 1) by omega_using []]
  refine ⟨⟨?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, ?_, ?_, fun k hk => ?_⟩, by rw [o14.gpr], by rw [o14.gpr]⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    exact p16 o
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [o14.gpr, hI.r10]; exact p16 a
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [o14.gpr, hI.rdx]; exact p16 b
  · have hr0 := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ite_false]
    rw [o14.gpr, hI.keep.1 r hr0]
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; rw [o14.rd, hI.keep.2.1]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; rw [o14.wr, hI.keep.2.2]
  · exact ⟨by simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags]; rw [o14.xmm _ (by decide)]; exact hI.vc.q,
      by simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags]; rw [o14.xmm _ (by decide)]; exact hI.vc.qinv⟩
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags]; rw [o14.xmm _ (by decide), hI.x11]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains o j0)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    rw [coeffAt_write128 _ _ j0 _ (by omega_using [hi, hk])]
    split
    · rw [hres _ (by omega_using [hk]), show 4 * i + (k - 4 * i) = k by omega_arith]
    · exact hI.done k (by omega_arith)

/-- The loop, from the constants and the pointers, in `s₀`. -/
theorem pass_ok (h8 : s₀.gpr .r8 = o) (h10 : s₀.gpr .r10 = a) (hdx : s₀.gpr .rdx = b) (hc : VConsts s₀)
    (h11 : s₀.xmm .xmm11 = r2V) :
    WP isa (rcxLoop 64 (dotBodyS c)) s₀ fun s' => PolyIs s'.mem o (Vector.ofFn fun k => dotP s₀.mem a b c k.val) ∧
      Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s' ∧ Frame [pR o] s₀.mem s'.mem := by
  refine WP.mono (wp_rcxLoop (N := 64) (by decide) (by decide) (DI o a b c s₀)
    (fun u og _ => ⟨by rw [og.keep.gpr (by decide), h8, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), h10, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), hdx, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      og.keep.mono (by simp), ⟨by rw [og.xmm]; exact hc.q, by rw [og.xmm]; exact hc.qinv⟩,
      by rw [og.xmm]; exact h11, by rw [og.mem]; exact Frame.refl _ _, fun k hk => absurd hk (by omega_using [])⟩)
    (fun i hi u hI => step hc0 hc8 hwo hra hrb hda hdb hA hB hi hI)) fun u hI => ⟨⟨fun k hk => ?_, ?_⟩, hI.keep, hI.frame⟩
  · rw [n_eq] at hk
    rw [hI.done k (by omega_using [hk])]; exact (dotP s₀.mem a b c k).isLt
  · apply Vector.ext; intro k hk
    rw [polyAt, Vector.getElem_ofFn, Vector.getElem_ofFn]
    apply Fin.ext
    rw [Fin.val_ofNat, hI.done k (by rw [n_eq] at hk; omega_using [hk]), Nat.mod_eq_of_lt (dotP s₀.mem a b c k).isLt]

end

/-! ## The function -/

/-- The result: the sums. -/
theorem dotP_eq {m m' : VG.Mem} {a b : Addr} {c : Nat}
    (ha : ∀ j < c, ∀ k < 256, coeffAt m' (a + BitVec.ofNat 64 (1024 * j)) k = coeffAt m (a + BitVec.ofNat 64 (1024 * j)) k)
    (hb : ∀ j < c, ∀ k < 256, coeffAt m' (b + BitVec.ofNat 64 (1024 * j)) k = coeffAt m (b + BitVec.ofNat 64 (1024 * j)) k) :
    (Vector.ofFn fun k => dotP m' a b c k.val) = Proof.MlDsa.dotNTT
      (fun j => polyAt m (a + BitVec.ofNat 64 (1024 * j))) (fun j => polyAt m (b + BitVec.ofNat 64 (1024 * j))) c := by
  apply Vector.ext; intro k hk
  rw [Vector.getElem_ofFn, ← getElem!_pos (Proof.MlDsa.dotNTT _ _ c) k hk,
    dotNTT_get (A := fun j => famV m' a j k) (B := fun j => famV m' b j k) hk
    (fun j hj => by rw [polyAt_get _ _ hk, famV, ha j hj k hk]) (fun j hj => by rw [polyAt_get _ _ hk, famV, hb j hj k hk])]
  rfl

theorem sum_correct {c : Nat} (hc0 : 0 < c) (hc8 : c ≤ 8)
    (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r10]) (dotSse2 c) = true)
    (hctl : ctlOk (dotSse2 c) = true) (s : State) (hs : (sumK false c).pre s) :
    ∃ t s', Exec isa (dotSse2 c) s t s' ∧ abiPreserved s s' ∧ (sumK false c).post s s' := by
  simp only [sumK, Representation.row_false] at hs ⊢
  obtain ⟨hrd, hwr, d1, d2, r1, pa, pb⟩ := hs
  have hW : WP isa (dotSse2 c) s fun s' => PolyIs s'.mem (s.gpr .rdi) (Representation.encode false (Proof.MlDsa.dotNTT
      (fun j => polyAt s.mem (s.gpr .rsi + BitVec.ofNat 64 (1024 * j)))
      (fun j => polyAt s.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j))) c)) ∧
      Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (mulPro_ok s) fun s2 ⟨c2, x2, _, k2, m2⟩ => ?_
    refine WP.mono (Q := fun (s3 : State) => s3.gpr .r8 = s.gpr .rdi ∧ s3.gpr .r10 = s.gpr .rsi ∧ GOnly [.r8, .r10] s2 s3)
      (by vrund [k2.gpr (r := .rdi) (by decide), k2.gpr (r := .rsi) (by decide)]; gonlyd) fun s3 ⟨h8, h10, og⟩ => ?_
    have c3 : VConsts s3 := ⟨by rw [og.xmm]; exact c2.q, by rw [og.xmm]; exact c2.qinv⟩
    have x3 : s3.xmm .xmm11 = r2V := by rw [og.xmm]; exact x2
    have k3 : Keep [.rax, .r8, .r10] s s3 := (k2.trans og.keep).mono (by simp)
    have m3 : s3.mem = s.mem := by rw [og.mem, m2]
    have hr : ∀ p : Addr, famR p c ∈ s.rd → ∀ j < c, ∀ k, k + 4 ≤ 256 →
        InRegions (s3.rd ++ s3.wr) (coeffAddr (p + BitVec.ofNat 64 (1024 * j)) k) 16 := fun p hp j hj k hk =>
      ⟨famR p c, by rw [k3.2.1]; exact List.mem_append_left _ hp, by
        rw [coeffAddr, VG.Offset.add_add]; exact VG.Offset.contains_base _ (by omega_using [hj, hk]) (by omega_using [hc8, hj, hk])⟩
    refine WP.mono (pass_ok (s₀ := s3) hc0 hc8 (by rw [k3.2.2, hwr]; exact List.mem_singleton_self _)
      (hr _ (by rw [hrd]; simp)) (hr _ (by rw [hrd]; simp))
      (fun j hj => (d1.sub_right (fam_sub _ hj)).symm) (fun j hj => (d2.sub_right (fam_sub _ hj)).symm)
      (fun j hj k hk => by rw [famV, m3]; exact Nat.lt_trans (pa j hj k (by rw [n_eq]; exact hk)) (by decide))
      (fun j hj k hk => by rw [famV, m3]; exact Nat.lt_trans (pb j hj k (by rw [n_eq]; exact hk)) (by decide))
      h8 h10 (k3.gpr (by decide)) c3 x3) fun u ⟨hP, _, fu⟩ => ⟨?_, by rw [← m3]; exact fu⟩
    rw [dotP_eq (m := s.mem) (fun _ _ _ _ => by rw [m3]) (fun _ _ _ _ => by rw [m3])] at hP
    exact hP
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r10] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using r1)), hP⟩

theorem sum_verified4 : Verified X86_64.target (dotSse2 4) (Representation.dotContract 4 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 4) (by taint_decide)) (by sum_implies 4)

theorem sum_verified5 : Verified X86_64.target (dotSse2 5) (Representation.dotContract 5 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 5) (by taint_decide)) (by sum_implies 5)

theorem sum_verified6 : Verified X86_64.target (dotSse2 6) (Representation.dotContract 6 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 6) (by taint_decide)) (by sum_implies 6)

theorem sum_verified7 : Verified X86_64.target (dotSse2 7) (Representation.dotContract 7 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 7) (by taint_decide)) (by sum_implies 7)

theorem sum_verified8 : Verified X86_64.target (dotSse2 8) (Representation.dotContract 8 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 8) (by taint_decide)) (by sum_implies 8)

end VG.Proof.MlDsa.X86_64.Arith.DotS

end

end

/-!
# ML-DSA on x86-64: what the callers of the polynomial arithmetic need of it

An `ArithImpl` is an implementation of the polynomial arithmetic
(`Impl.MlDsa.X86_64.Arith.Backend`) with what key generation, signing and
verification need of each of its functions (`FnOk`): it meets its contract
without using the stack, never writes `rsp`, calls no deeper than twice, and
loads MXCSR only to restore it. Each is a variant of the interface `MlDsaArith`
on x86-64 (`Variants/MlDsaArith/X86_64/`), and the functions that call it are
proven once for all of them (`Generic/MlDsaArith/X86_64/`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith

/-- What a caller needs of a function with the contract `k` (given the
stack its calls use) and the code `c`. -/
structure FnOk (k : Nat → Contract isa) (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (k 0)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 2
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_rej_ntt_poly8`, which calls three deep
and takes 24 bytes of stack. -/
structure Rej8Ok (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Proof.MlDsa.rejNTT8Contract X86_64.abi 24)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true
  /-- Its result is whether each seed has 256 coefficients in its first 1008 bytes of output, as
  every implementation's, which its callers branch on. -/
  ret : ∀ s t s', (Proof.MlDsa.rejNTT8Contract X86_64.abi 24).pre s → Exec isa c s t s' →
    (s'.gpr .rax).setWidth 32 = Rej8.rej8Res s.mem (s.gpr .rdi)

/-- The result depends only on the seeds, which are public. -/
theorem Rej8Ok.retPub {c : Prog isa} (h : Rej8Ok c) : RetPub (Proof.MlDsa.rejNTT8Contract X86_64.abi 24) c := by
  exact (fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
    ⟨h.ver.2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂,
      show _ = _ by rw [h.ret _ _ _ h₁ e₁, h.ret _ _ _ h₂ e₂]; exact Rej8.rej8Res_congr (Rej8.r8_pub s₁ s₂ hp)⟩)

/-- What a caller needs of `vg_mldsa_rej_ntt_poly7_absorb` or `_poly3_absorb`, for each number `m` of blocks to absorb. -/
structure RejhOk (N : Impl.MlDsa.X86_64.Sample.Rej8.Count) (c : Prog isa) : Prop where
  ok : ∀ m, m ≠ 0 → ∀ s, (Rej8.gK m N).pre s →
    ∃ t s', Exec isa c s t s' ∧ X86_64.abiPreserved s s' ∧ (Rej8.gK m N).post s s'
  ct : ∀ m, m ≠ 0 → ConstantTime isa (Rej8.gK m N).pre (Rej8.gK m N).pub c
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_expand_mask_poly4`, which calls three
deep and takes 24 bytes of stack. -/
structure Mask4Ok (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Proof.MlDsa.expandMask4Contract X86_64.abi 24)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_expand_mask_poly8`, which calls three
deep and takes 24 bytes of stack. -/
structure Mask8Ok (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Proof.MlDsa.expandMask8Contract X86_64.abi 24)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_rej_bounded_poly`, which takes 16 bytes of stack. -/
structure BoundedOk (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Sample.rejBoundedContract X86_64.abi 16)
  /-- Whether it succeeds depends only on what it may leak, and its callers branch on it. -/
  ret : RetPub (Sample.rejBoundedContract X86_64.abi 16) c
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 2
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- Each function of the backend `B` meets its contract, and is safe to call. -/
structure BackendOk (B : Backend) : Prop where
  /-- One of the two transforms may call the other. -/
  ntt : FnOk (fun S => Proof.MlDsa.Arith.Representation.nttContract B.montgomery X86_64.abi (S + 8)) B.ntt
  nttFrom : FnOk (fun S => Proof.MlDsa.Arith.Representation.nttFromContract B.montgomery X86_64.abi (S + 8)) B.nttFrom
  invNtt : FnOk (fun S => Proof.MlDsa.Arith.Representation.inverseContract B.montgomery X86_64.abi S) B.invNtt
  sub : FnOk (fun S => Proof.MlDsa.subContract X86_64.abi S) B.sub
  highPack : FnOk (fun S => Proof.MlDsa.w1HighContract X86_64.abi S) B.highPack
  lowBits : FnOk (fun S => Proof.MlDsa.lowBitsContract X86_64.abi S) B.lowBits
  normLt : FnOk (fun S => Proof.MlDsa.normLtContract X86_64.abi S) B.normLt
  hintT0 : FnOk (fun S => Proof.MlDsa.HintT0.hintContract X86_64.abi S) B.hintT0
  useHintPack : FnOk (fun S => Proof.MlDsa.w1HintContract X86_64.abi S) B.useHintPack
  rej8 : Rej8Ok B.rej8
  expandMask4 : Mask4Ok B.expandMask4
  streams : ∃ v, FnOk (fun _ => Proof.MlDsa.X86_64.Sample.streamsContract v X86_64.abi 8) B.streams
  dot : ∀ c, c = 4 ∨ c = 5 ∨ c = 7 →
    FnOk (fun S => Proof.MlDsa.Arith.Representation.dotContract c B.montgomery X86_64.abi S) (B.dot c)
  dotV : ∀ c, c = 5 ∨ c = 6 ∨ c = 8 →
    FnOk (fun S => Proof.MlDsa.Arith.Representation.dotContract c B.montgomery X86_64.abi S) (B.dotV c)
  addWin : FnOk (fun S => Half.addContract B.tables X86_64.abi S) B.addWin
  bitUnpack : FnOk (fun S => Proof.MlDsa.bitUnpackContract X86_64.abi S) B.bitUnpack
  unpackT1 : FnOk (fun S => Proof.MlDsa.unpackT1Contract X86_64.abi S) B.unpackT1
  rowPack : FnOk (fun S => Proof.MlDsa.rowPackContract X86_64.abi S) B.rowPack
  bitPack : FnOk (fun S => Proof.MlDsa.bitPackContract X86_64.abi S) B.bitPack
  rejBounded : BoundedOk B.rejBounded
  expandMask8 : Mask8Ok B.expandMask8
  ahead : ∀ ℓ c, B.ahead ℓ = some c → FnOk (fun _ => Sample.Lanes.aheadKOf (B.ballState && ℓ == 5) ℓ) c
  rej7 : RejhOk .eight B.rej7
  rej3 : RejhOk .four B.rej3
  smallTable : ∀ η, η = 2 ∨ η = 4 → FnOk (fun S => Half.tabContract B.tables η X86_64.abi S) (B.smallTable η)
  windows : FnOk (fun S => Half.winContract B.tables X86_64.abi S) B.windows

/-- What the cleanup of a function that calls the functions of the backend
`B` needs of each, at the level `k`: at most 24 bytes of stack, vector
instructions of at most that level, no load of MXCSR and no indirect call
(`X86_64.Scrub.calleeSide`). -/
structure ArithSides (B : Impl.MlDsa.X86_64.Arith.Backend) (k : Nat) : Prop where
  ntt : X86_64.Scrub.calleeSide B.ntt k 24 = true
  invNtt : X86_64.Scrub.calleeSide B.invNtt k 24 = true
  sub : X86_64.Scrub.calleeSide B.sub k 24 = true
  highPack : X86_64.Scrub.calleeSide B.highPack k 24 = true
  lowBits : X86_64.Scrub.calleeSide B.lowBits k 24 = true
  normLt : X86_64.Scrub.calleeSide B.normLt k 24 = true
  hintT0 : X86_64.Scrub.calleeSide B.hintT0 k 24 = true
  useHintPack : X86_64.Scrub.calleeSide B.useHintPack k 24 = true
  rej8 : X86_64.Scrub.calleeSide B.rej8 k 24 = true
  expandMask4 : X86_64.Scrub.calleeSide B.expandMask4 k 24 = true
  streams : X86_64.Scrub.calleeSide B.streams k 24 = true
  dot4 : X86_64.Scrub.calleeSide B.dot4 k 24 = true
  dot5 : X86_64.Scrub.calleeSide B.dot5 k 24 = true
  dot6 : X86_64.Scrub.calleeSide B.dot6 k 24 = true
  dot7 : X86_64.Scrub.calleeSide B.dot7 k 24 = true
  dot8 : X86_64.Scrub.calleeSide B.dot8 k 24 = true
  addWin : X86_64.Scrub.calleeSide B.addWin k 24 = true
  bitUnpack : X86_64.Scrub.calleeSide B.bitUnpack k 24 = true
  unpackT1 : X86_64.Scrub.calleeSide B.unpackT1 k 24 = true
  rowPack : X86_64.Scrub.calleeSide B.rowPack k 24 = true
  bitPack : X86_64.Scrub.calleeSide B.bitPack k 24 = true
  rejBounded : X86_64.Scrub.calleeSide B.rejBounded k 24 = true
  expandMask8 : X86_64.Scrub.calleeSide B.expandMask8 k 24 = true
  ahead : ∀ ℓ c, B.ahead ℓ = some c → X86_64.Scrub.calleeSide c k 24 = true
  rej7 : X86_64.Scrub.calleeSide B.rej7 k 24 = true
  rej3 : X86_64.Scrub.calleeSide B.rej3 k 24 = true
  smallTable2 : X86_64.Scrub.calleeSide (B.smallTable 2) k 24 = true
  smallTable4 : X86_64.Scrub.calleeSide (B.smallTable 4) k 24 = true
  windows : X86_64.Scrub.calleeSide B.windows k 24 = true
  nttFrom : X86_64.Scrub.calleeSide B.nttFrom k 24 = true
  zero : X86_64.Scrub.calleeSide B.zero.code k 24 = true

/-- All that `FnOk` and `ArithSides` ask of the instructions of code that calls no
deeper than `d`, at the level `k`: for the kernel, in one walk of the code. -/
noncomputable def fnB (d k : Nat) (c : Prog isa) : Bool :=
  Nat.ble c.depth d && Nat.ble (X86_64.Scrub.depthK c) 24 &&
    CodeWalk.sideAll (fun i => hasBits (bMx + bSp + bNs) i && X86_64.Scrub.lvOk k i) [] c

theorem fnB_spec {d k : Nat} {c : Prog isa} (h : fnB d k c = true) :
    NoSp c ∧ c.allInstrs (fun i => !touchesMxcsr i) = true ∧ c.depth ≤ d ∧ ctlOk c = true ∧
      c.all (fun i => !isa.writesSp i) = true := by
  simp only [fnB, Bool.and_eq_true, Nat.ble_eq, CodeWalk.sideAll_iff] at h
  have hb : c.allInstrs (hasBits (bMx + bSp + bNs)) = true :=
    Code.allInstrs_mono (fun _ h => (Bool.and_eq_true_iff.mp h).1) h.2.1
  exact ⟨Proof.MlKem.X86_64.nosp_of (Code.noRsp_of_bits (m := bMx + bSp + bNs) rfl hb),
    Code.noTouchMx_of_bits (m := bMx + bSp + bNs) rfl hb, h.1.1,
    ctlOk_of_noLoad (Code.noMx_of_bits (m := bMx + bSp + bNs) rfl hb),
    Code.spSafe_of_bits (m := bMx + bSp + bNs) rfl hb⟩

theorem fnB_side {d k : Nat} {c : Prog isa} (h : fnB d k c = true) : X86_64.Scrub.calleeSide c k 24 = true := by
  simp only [fnB, Bool.and_eq_true, CodeWalk.sideAll_iff] at h
  rw [X86_64.Scrub.calleeSide, Bool.and_eq_true, CodeWalk.sideAll_iff]
  exact ⟨h.1.2, Code.allInstrs_mono (fun _ h => (Bool.and_eq_true_iff.mp h).2) h.2.1, h.2.2⟩

/-- `fnB` of the functions of the backend `B`, evaluated once, in one declaration: the kernel
remembers what it finds of an instruction, and of code that several functions share. -/
noncomputable def bitsB (B : Backend) (k : Nat) : Bool :=
  fnB 2 k B.ntt && fnB 2 k B.nttFrom && fnB 2 k B.invNtt && fnB 2 k B.sub &&
    fnB 2 k B.highPack && fnB 2 k B.lowBits && fnB 2 k B.normLt && fnB 2 k B.hintT0 &&
    fnB 2 k B.useHintPack && fnB 3 k B.rej8 && fnB 3 k B.expandMask4 && fnB 2 k B.streams &&
    fnB 2 k B.dot4 && fnB 2 k B.dot5 && fnB 2 k B.dot6 && fnB 2 k B.dot7 &&
    fnB 2 k B.dot8 && fnB 2 k B.addWin && fnB 2 k B.bitUnpack && fnB 2 k B.unpackT1 &&
    fnB 2 k B.rowPack && fnB 2 k B.bitPack && fnB 2 k B.rejBounded && fnB 3 k B.expandMask8 &&
    fnB 3 k B.rej7 && fnB 3 k B.rej3 && fnB 2 k B.windows

/-- What `bitsB` says of each function, with those that depend on a number. -/
structure BackendBits (B : Backend) (k : Nat) : Prop where
  ntt : fnB 2 k B.ntt = true
  nttFrom : fnB 2 k B.nttFrom = true
  invNtt : fnB 2 k B.invNtt = true
  sub : fnB 2 k B.sub = true
  highPack : fnB 2 k B.highPack = true
  lowBits : fnB 2 k B.lowBits = true
  normLt : fnB 2 k B.normLt = true
  hintT0 : fnB 2 k B.hintT0 = true
  useHintPack : fnB 2 k B.useHintPack = true
  rej8 : fnB 3 k B.rej8 = true
  expandMask4 : fnB 3 k B.expandMask4 = true
  streams : fnB 2 k B.streams = true
  dot4 : fnB 2 k B.dot4 = true
  dot5 : fnB 2 k B.dot5 = true
  dot6 : fnB 2 k B.dot6 = true
  dot7 : fnB 2 k B.dot7 = true
  dot8 : fnB 2 k B.dot8 = true
  addWin : fnB 2 k B.addWin = true
  bitUnpack : fnB 2 k B.bitUnpack = true
  unpackT1 : fnB 2 k B.unpackT1 = true
  rowPack : fnB 2 k B.rowPack = true
  bitPack : fnB 2 k B.bitPack = true
  rejBounded : fnB 2 k B.rejBounded = true
  expandMask8 : fnB 3 k B.expandMask8 = true
  rej7 : fnB 3 k B.rej7 = true
  rej3 : fnB 3 k B.rej3 = true
  windows : fnB 2 k B.windows = true
  smallTable2 : fnB 2 k (B.smallTable 2) = true
  smallTable4 : fnB 2 k (B.smallTable 4) = true
  ahead : ∀ ℓ c, B.ahead ℓ = some c → fnB 2 k c = true

theorem BackendBits.of {B : Backend} {k : Nat} (h : bitsB B k = true)
    (hs : fnB 2 k (B.smallTable 2) = true ∧ fnB 2 k (B.smallTable 4) = true)
    (ha : ∀ ℓ c, B.ahead ℓ = some c → fnB 2 k c = true) : BackendBits B k := by
  simp only [bitsB, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hs.1, hs.2, ha⟩

/-- `ArithSides`, from the same tests. -/
theorem BackendBits.sides {B : Backend} {k : Nat} (h : BackendBits B k)
    (hz : X86_64.Scrub.calleeSide B.zero.code k 24 = true) : ArithSides B k where
  ntt := fnB_side h.ntt
  nttFrom := fnB_side h.nttFrom
  invNtt := fnB_side h.invNtt
  sub := fnB_side h.sub
  highPack := fnB_side h.highPack
  lowBits := fnB_side h.lowBits
  normLt := fnB_side h.normLt
  hintT0 := fnB_side h.hintT0
  useHintPack := fnB_side h.useHintPack
  rej8 := fnB_side h.rej8
  expandMask4 := fnB_side h.expandMask4
  streams := fnB_side h.streams
  dot4 := fnB_side h.dot4
  dot5 := fnB_side h.dot5
  dot6 := fnB_side h.dot6
  dot7 := fnB_side h.dot7
  dot8 := fnB_side h.dot8
  addWin := fnB_side h.addWin
  bitUnpack := fnB_side h.bitUnpack
  unpackT1 := fnB_side h.unpackT1
  rowPack := fnB_side h.rowPack
  bitPack := fnB_side h.bitPack
  rejBounded := fnB_side h.rejBounded
  expandMask8 := fnB_side h.expandMask8
  rej7 := fnB_side h.rej7
  rej3 := fnB_side h.rej3
  windows := fnB_side h.windows
  smallTable2 := fnB_side h.smallTable2
  smallTable4 := fnB_side h.smallTable4
  ahead := fun ℓ c e => fnB_side (h.ahead ℓ c e)
  zero := hz

/-- An implementation of the polynomial arithmetic on x86-64. -/
structure ArithImpl where
  code : Backend
  ok : BackendOk code
  /-- The CPU features its code requires, which its callers require too. -/
  features : List String
  /-- The level of the vector instructions of its functions. -/
  level : Impl.Scrub.X86_64.VecLevel
  /-- What the cleanup of their callers needs of them, evaluated here, once. -/
  sides : ArithSides code level.level
  /-- What the names of the key generation functions end with. -/
  keyGenSfx : String := code.sfx

/-- `RejhOk` of `rejh`, from `fnB`. -/
theorem RejhOk.of {n : Nat} {w : Option Bool} {N : Impl.MlDsa.X86_64.Sample.Rej8.Count}
    (hb : fnB 3 n (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N) = true) : RejhOk N (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N) := by
  have h' := fnB_spec hb
  have e : ∀ m, m ≠ 0 → Impl.MlDsa.X86_64.Sample.Rej8.rejh w N = Impl.MlDsa.X86_64.Sample.Rej8.rejs w (m != 0) N := fun m h => by
    rw [show (m != 0) = true by simpa using h]; rfl
  exact ⟨fun m h s hp => by rw [e m h]; exact Rej8.gcorrect s hp, fun m h => by rw [e m h]; exact Rej8.gct,
    h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩

/-- `FnOk` of code verified without stack, from `fnB`. -/
theorem FnOk.of {n : Nat} {k : Nat → Contract isa} {c : Prog isa} (h : Verified X86_64.target c (k 0))
    (hb : fnB 2 n c = true) : FnOk k c :=
  have h' := fnB_spec hb
  ⟨h, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩

/-- `BoundedOk` of verified code, from `fnB`. -/
theorem BoundedOk.of {n : Nat} {c : Prog isa} (h : Verified X86_64.target c (Sample.rejBoundedContract X86_64.abi 16))
    (hr : RetPub (Sample.rejBoundedContract X86_64.abi 16) c) (hb : fnB 2 n c = true) : BoundedOk c :=
  have h' := fnB_spec hb
  ⟨h, hr, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩

/-- `Rej8Ok` of verified code, from `fnB`. -/
theorem Rej8Ok.of {n : Nat} {c : Prog isa} (h : Verified X86_64.target c (Proof.MlDsa.rejNTT8Contract X86_64.abi 24))
    (hr : ∀ s t s', (Proof.MlDsa.rejNTT8Contract X86_64.abi 24).pre s → Exec isa c s t s' →
      (s'.gpr .rax).setWidth 32 = Rej8.rej8Res s.mem (s.gpr .rdi)) (hb : fnB 3 n c = true) : Rej8Ok c :=
  have h' := fnB_spec hb
  ⟨h, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2, hr⟩

/-- `Mask4Ok` of verified code, from `fnB`. -/
theorem Mask4Ok.of {n : Nat} {c : Prog isa} (h : Verified X86_64.target c (Proof.MlDsa.expandMask4Contract X86_64.abi 24))
    (hb : fnB 3 n c = true) : Mask4Ok c :=
  have h' := fnB_spec hb
  ⟨h, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩

/-- `Mask8Ok` of verified code, from `fnB`. -/
theorem Mask8Ok.of {n : Nat} {c : Prog isa} (h : Verified X86_64.target c (Proof.MlDsa.expandMask8Contract X86_64.abi 24))
    (hb : fnB 3 n c = true) : Mask8Ok c :=
  have h' := fnB_spec hb
  ⟨h, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩

/-- The tests of the SSE2 code's functions. -/
theorem sse2_bits : BackendBits .sse2 Impl.Scrub.X86_64.VecLevel.sse.level :=
  .of (by lit_decide) (by lit_decide) (fun _ _ h => nomatch h)

theorem sse2_from_ct : ConstantTime isa (Arith.fromK .canonical (Proof.MlDsa.Arith.Representation.hat false) Spec.MlDsa.ntt).pre
    (Arith.fromK .canonical (Proof.MlDsa.Arith.Representation.hat false) Spec.MlDsa.ntt).pub (fromCopy "vg_mldsa_ntt" Impl.MlDsa.X86_64.Arith.ntt) :=
  VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) Arith.from_agree (by taint_decide)

def ArithImpl.sse2 : ArithImpl where
  code := .sse2
  ok :=
    { ntt := FnOk.of (Arith.verified8 (mont := false) Arith.ntt_correct Arith.ntt_ct) sse2_bits.ntt
      nttFrom := FnOk.of (Verified.of_correct (Arith.fromCopy_correct (F := .canonical) (t := Spec.MlDsa.ntt) (G := Proof.MlDsa.Arith.Representation.hat false) Arith.ntt_correct
        (fnB_spec sse2_bits.ntt).1 (by lit_decide) (by decide +kernel) (by decide +kernel)) sse2_from_ct Arith.from_implies) sse2_bits.nttFrom
      invNtt := FnOk.of Arith.nttInv_verified sse2_bits.invNtt
      sub := FnOk.of Arith.sub_verified sse2_bits.sub
      highPack := FnOk.of (Round.W1.high_verified false) sse2_bits.highPack
      lowBits := FnOk.of Round.lowBits_verified sse2_bits.lowBits
      normLt := FnOk.of Round.normLt_verified sse2_bits.normLt
      hintT0 := FnOk.of (Arith.T0.verified .sse) sse2_bits.hintT0
      useHintPack := FnOk.of (Round.W1.hint_verified false) sse2_bits.useHintPack
      rej8 := .of Rej8.rej8_verified (fun _ _ _ => Rej8.rej8_ret) sse2_bits.rej8
      expandMask4 := .of Mask4.expandMask4_verified sse2_bits.expandMask4
      streams := ⟨false, FnOk.of Streams.streamsNone_verified sse2_bits.streams⟩
      dot := fun c hc => by
        rcases hc with rfl | rfl | rfl
        · exact FnOk.of Arith.DotS.sum_verified4 sse2_bits.dot4
        · exact FnOk.of Arith.DotS.sum_verified5 sse2_bits.dot5
        · exact FnOk.of Arith.DotS.sum_verified7 sse2_bits.dot7
      dotV := fun c hc => by
        rcases hc with rfl | rfl | rfl
        · exact FnOk.of Arith.DotS.sum_verified5 sse2_bits.dot5
        · exact FnOk.of Arith.DotS.sum_verified6 sse2_bits.dot6
        · exact FnOk.of Arith.DotS.sum_verified8 sse2_bits.dot8
      addWin := FnOk.of (Arith.AddWindows.verified false) sse2_bits.addWin
      bitUnpack := FnOk.of Pack.bitUnpack_verified sse2_bits.bitUnpack
      unpackT1 := FnOk.of Pack.unpackT1_verified sse2_bits.unpackT1
      rowPack := FnOk.of (Round.RowPack.row_verified false) sse2_bits.rowPack
      bitPack := FnOk.of Pack.bitPack_verified sse2_bits.bitPack
      rejBounded := .of Sample.RejBoundedShort.verified Sample.RejBoundedShort.verified_ret sse2_bits.rejBounded
      expandMask8 := .of (Mask8.expandMask8_verified Pack.UnpackY.unpackerOk (by lit_decide)) sse2_bits.expandMask8
      ahead := fun _ _ h => nomatch h
      rej7 := .of sse2_bits.rej7
      rej3 := .of sse2_bits.rej3
      smallTable := fun η hη => by
        rcases hη with rfl | rfl
        exacts [FnOk.of (Arith.SmallF.smallTable_verified (.inl rfl)) sse2_bits.smallTable2, FnOk.of (Arith.SmallF.smallTable_verified (.inr rfl)) sse2_bits.smallTable4]
      windows := FnOk.of Arith.SmallF.windows_verified sse2_bits.windows }
  features := []
  level := .sse
  sides := sse2_bits.sides (by decide +kernel)

end VG.Proof.MlDsa.X86_64
