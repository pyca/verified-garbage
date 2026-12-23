module

public import VerifiedGarbage.Proof.Bignum.X86_64.AdxHeaderSave
import VerifiedGarbage.Proof.Bignum.X86_64.AdxRotate8ProductStep
import VerifiedGarbage.Proof.Bignum.X86_64.AdxBlock

/-! ## AdxHeaderRestore -/

@[expose] public section

section

namespace VG.Proof.Bignum.X86_64.AdxHeader
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.Bignum.X86_64
open VG.Proof.Bignum.X86_64.AdxRotate8
open VG.Impl.Bignum.X86_64.AdxRotate8 (at_)
open VG.Proof.MlKem.X86_64 (Keep)

theorem clearHigh_ok {s : State} {B : Addr} {Z e : Nat}
    (hs : Scr s B Z) (hp : s.gpr .r9 = off B e) (he : e+16 ≤ Z) :
    WP isa (.block AdxHeader.clearHigh) s fun t =>
      (∀ q < 2, word t.mem B (e+8*q) = 0) ∧ Outside B e 16 s.mem t.mem ∧ Keep [.rax] s t := by
  have nowrap := hs.nowrap
  unfold AdxHeader.clearHigh
  rw [show ([.alu32 .xor .rax (.reg .rax),.store (at_ .r9 0) .rax,.store (at_ .r9 8) .rax] : List Instr) =
    [.alu32 .xor .rax (.reg .rax)] ++ ([.store (at_ .r9 0) .rax] ++ [.store (at_ .r9 8) .rax]) from rfl,
    WP.block_append_iff]
  refine WP.mono (xorZero_ok s .rax) fun a ⟨za,ka⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeAt_ok (hs.congr ka.2.2.2) ((ka.gpr (by decide)).trans hp) (by omega_using [he] : e+0+8 ≤ Z))
    fun b ⟨vb,ob,kb⟩ => ?_
  have kab := ka.keep.trans kb
  refine WP.mono (storeAt_ok (hs.congr kab.2.2) ((kab.gpr (by decide)).trans hp) he)
    fun t ⟨vt,ot,kt⟩ => ?_
  simp only [Nat.add_zero] at vb ob
  rw [za] at vb
  rw [kb.gpr (r := .rax) (by simp),za] at vt
  rw [ka.2.1] at ob
  refine ⟨?_,(ob.mono (o' := e) (n' := 16) (by omega_using []) (by omega_using [])).trans
    (ot.mono (o' := e) (n' := 16) (by omega_using []) (by omega_using [])),(kab.trans kt).mono (by simp)⟩
  intro q hq
  rcases (show q=0 ∨ q=1 by omega_using [hq]) with rfl | rfl
  · simp only [Nat.mul_zero,Nat.add_zero]
    rw [ot.word (by omega_using []) (by omega_using [he, nowrap])]; exact vb
  · simpa only [Nat.mul_one] using vt

end VG.Proof.Bignum.X86_64.AdxHeader

end

/-! ## AdxHeaderFrame -/
section

/-! Restoring the borrowed words removes the header from the final write frame. -/
namespace VG.Proof.Bignum.X86_64.AdxHeader
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.Bignum.X86_64

end VG.Proof.Bignum.X86_64.AdxHeader

end

/-! ## AdxHeaderClear -/
section

/-! Clearing the high pad, for callers that keep the borrowed words elsewhere. -/
namespace VG.Proof.Bignum.X86_64.AdxHeader
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep)

theorem clear_ok {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64}
    (hs : Scr s B Z) (hd : s.gpr .rdi = B) (hh : Hdr s.mem B w mi) (hZ : slot w 8 ≤ Z) :
    WP isa AdxHeader.clear s fun t =>
      (∀ q < 2, word t.mem B (highPad w+8*q) = 0) ∧
      Outside B (highPad w) 16 s.mem t.mem ∧ Keep [.rax,.r8,.r9] s t := by
  have pads := pads_bound hZ
  unfold AdxHeader.clear
  refine WP.seq (WP.mono (bases_ok hs hd hh hZ) fun a ⟨_,hi,ma,ka⟩ => ?_)
  refine WP.mono (clearHigh_ok (hs.congr ka.2.2) hi pads.2) fun t ⟨zt,ot,kt⟩ => ?_
  rw [ma] at ot
  exact ⟨zt,ot,(ka.trans kt).mono (by simp)⟩

/-- A change in two ranges, as one in the second followed by one in the first. -/
theorem frm_split {B : Addr} {a n b k : Nat} {m m' : Mem} (h : Frm B [(a,n),(b,k)] m m') :
    ∃ m₁, Outside B b k m m₁ ∧ Outside B a n m₁ m' := by
  refine ⟨fun x => if b ≤ ofs B x ∧ ofs B x < b+k then m' x else m x, fun x hx => ?_, fun x hx => ?_⟩
  · simp only []
    split
    · rename_i hc; exact absurd hc (by omega_using [hx])
    · rfl
  · simp only []
    split
    · rfl
    · exact h x fun r hr => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> simp only [] <;> omega_arith

/-- The header, after changes from `sFn 0` on. -/
theorem _root_.VG.Proof.Bignum.Hdr.of_outside_fn {m m' : Mem} {B : Addr} {w : Nat} {minv : BitVec 64}
    (hH : Hdr m B w minv) {o n : Nat} (h : Outside B o n m m') (ho : 8 * sFn 0 ≤ o) : Hdr m' B w minv :=
  ⟨(h.word (Or.inl (by unfold sW sFn at *; omega_using [ho])) (by unfold sW; omega_using [])).trans hH.hw,
    (h.word (Or.inl (by unfold sMinv sFn at *; omega_using [ho])) (by unfold sMinv; omega_using [])).trans hH.hminv,
    fun j hj => (h.word (Or.inl (by unfold sArr sFn at *; omega_using [ho, hj])) (by unfold sArr; omega_using [hj])).trans (hH.harr j hj)⟩

end VG.Proof.Bignum.X86_64.AdxHeader

end
