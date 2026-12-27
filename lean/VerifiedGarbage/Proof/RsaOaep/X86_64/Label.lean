module
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Calls
public import VerifiedGarbage.Proof.RsaOaep.X86_64.Basic
public import VerifiedGarbage.Spec.Mgf1

import VerifiedGarbage.Proof.RsaOaep.X86_64.Mgf
import VerifiedGarbage.Proof.RsaOaep.X86_64.Hash
import VerifiedGarbage.Proof.Framework.Offset

/-!
# RSAES-OAEP on x86-64: the label's hash

`hashLabel H o` writes the label's hash `H(label)` to `scratch + o`:
 `init`, `update` with the label (from its slots, in the
caller's memory), and `finalize`. The working space changes only within the
hash function's ranges and the digest's 64 bytes at `o`.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64

open VG VG.X86_64 VG.Impl.RsaOaep.X86_64
open VG.Impl.Mgf1.X86_64 (sp ix at_ step byteLoop seqs)
open VG.Proof.MlKem.X86_64 (Keep WP.keep writesOnly ifp ifn)
open VG.Proof.Bignum (off word off_off)
open VG.Proof.Bignum.X86_64 (Scr)
open VG.Impl.Pbkdf2.Md.X86_64 (Stream)
open VG.Proof.Pbkdf2.Md.X86_64.Calls (StreamOK)

variable {G : Stream} (hG : StreamOK G)

/-- Where the label is: its slots, and its bytes apart from our working
space and the stack below the frame. -/
structure LabAt (t : State) (F S : Addr) (W : Nat → BitVec 64) (lab : Addr) (labLen : Nat) : Prop where
  hl : W 27 = lab
  hll : W 28 = BitVec.ofNat 64 labLen
  len : labLen < 2 ^ 64
  cov : Covers [⟨lab, labLen⟩] (t.rd ++ t.wr)
  dS : Region.Disjoint ⟨lab, labLen⟩ ⟨S, oRsa⟩
  dK : (below F 16).Disjoint ⟨lab, labLen⟩

theorem LabAt.congr {t t' : State} {F S : Addr} {W W' : Nat → BitVec 64} {lab : Addr} {labLen : Nat}
    (h : LabAt t F S W lab labLen) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (h27 : W' 27 = W 27)
    (h28 : W' 28 = W 28) : LabAt t' F S W' lab labLen :=
  ⟨h27.trans h.hl, h28.trans h.hll, h.len, by rw [hrd, hwr]; exact h.cov, h.dS, h.dK⟩

theorem labA_ok {u : State} {F S : Addr} (L : Lay u F S) {V : Nat → Byte} {W : Nat → BitVec 64}
    (R : Rep u.mem F S V W) {lab : Addr} {labLen : Nat} (A : LabAt u F S W lab labLen) :
    WP isa (.block (scr .rdi oSt ++ ([.alu32 .xor .rsi (.reg .rsi), .mov .rdx (.mem (sp sLab)),
      .mov .rcx (.mem (sp sLabLen))] : List Instr) ++ scr .r8 oW)) u fun u' => u'.gpr .rdi = off S oSt ∧
      u'.gpr .rsi = BitVec.ofNat 64 0 ∧ u'.gpr .rdx = lab ∧ u'.gpr .rcx = BitVec.ofNat 64 labLen ∧
      u'.gpr .r8 = off S oW ∧ u'.mem = u.mem ∧ Keep [.rdi, .rsi, .rdx, .rcx, .r8] u u' := by
  have hs := L.slot
  simp only [Bignum.word] at hs
  refine WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx, .r8] (Q := fun u' => u'.gpr .rdi = off S oSt ∧
      u'.gpr .rsi = BitVec.ofNat 64 0 ∧ u'.gpr .rdx = lab ∧ u'.gpr .rcx = BitVec.ofNat 64 labLen ∧
      u'.gpr .r8 = off S oW ∧ u'.mem = u.mem) ?_ rfl) fun u' ⟨⟨a, b, c, d, e, f⟩, k⟩ => ⟨a, b, c, d, e, f, k⟩
  xrun [scr, Impl.Mgf1.X86_64.scr, lay, List.cons_append, List.nil_append, ea_sp, L.rsp,
    L.ld (d := sScr) (by decide), L.ld (d := sLab) (by decide), L.ld (d := sLabLen) (by decide), hs,
    R.slot (d := sLab) (k := 27) rfl (by decide) A.hl, R.slot (d := sLabLen) (k := 28) rfl (by decide) A.hll,
    VG.Proof.MlKem.X86_64.sx_ofNat (show oSt < 2 ^ 31 by decide),
    VG.Proof.MlKem.X86_64.sx_ofNat (show oW < 2 ^ 31 by decide)]

theorem labF_ok {u : State} {F S : Addr} (L : Lay u F S) {V : Nat → Byte} {W : Nat → BitVec 64}
    (R : Rep u.mem F S V W) {labLen : Nat} (hll : W 28 = BitVec.ofNat 64 labLen) {o : Nat} (ho : o < 2 ^ 31) :
    WP isa (.block (scr .rdi oSt ++ ([.mov .rsi (.mem (sp sLabLen))] : List Instr) ++ scr .rdx o ++ scr .rcx oW)) u fun u' =>
      u'.gpr .rdi = off S oSt ∧ u'.gpr .rsi = BitVec.ofNat 64 labLen ∧ u'.gpr .rdx = off S o ∧
      u'.gpr .rcx = off S oW ∧ u'.mem = u.mem ∧ Keep [.rdi, .rsi, .rdx, .rcx] u u' := by
  have hs := L.slot
  simp only [Bignum.word] at hs
  refine WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx] (Q := fun u' => u'.gpr .rdi = off S oSt ∧
      u'.gpr .rsi = BitVec.ofNat 64 labLen ∧ u'.gpr .rdx = off S o ∧ u'.gpr .rcx = off S oW ∧
      u'.mem = u.mem) ?_ rfl) fun u' ⟨⟨a, b, c, d, e⟩, k⟩ => ⟨a, b, c, d, e, k⟩
  xrun [scr, Impl.Mgf1.X86_64.scr, lay, List.cons_append, List.nil_append, ea_sp, L.rsp,
    L.ld (d := sScr) (by decide), L.ld (d := sLabLen) (by decide), hs,
    R.slot (d := sLabLen) (k := 28) rfl (by decide) hll,
    VG.Proof.MlKem.X86_64.sx_ofNat (show oSt < 2 ^ 31 by decide), VG.Proof.MlKem.X86_64.sx_ofNat ho,
    VG.Proof.MlKem.X86_64.sx_ofNat (show oW < 2 ^ 31 by decide)]

/-- The ranges the label's hashing writes, with its digest at `o`. -/
def labR (o : Nat) : List (Nat × Nat) := [(oSt, 256), (o, 64), (oW, 2048)]

/-- A hash call only changes its scratch allocation and call stack. -/
theorem hash_frame_large {F S : Addr} {rgs : List (Nat × Nat)} {m m' : Mem}
    (hr : ∀ r ∈ rgs, r.1 + r.2 ≤ oRsa)
    (hf : Frame (regs S rgs ++ [retR F]) m m') :
    Frame [⟨S, oRsa⟩, retR F] m m' := by
  apply hf.sub
  intro r h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨S, oRsa⟩, by simp, Offset.sub_base S (hr p hp)⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨retR F, by simp, fun _ h => h⟩

end VG.Proof.RsaOaep.X86_64
