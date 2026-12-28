module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.EncodeTiming
public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignEncoding
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignPrivateCall

import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignEraseTiming
import VerifiedGarbage.Proof.Rsa.X86.PrivSetupTiming
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignBlocksTiming
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignCallPublic
import VerifiedGarbage.Proof.Rsa.X86.PrivVerified
import VerifiedGarbage.Proof.Rsa.X86.PrivReleaseTiming
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Dsa.X86.RandomFinish
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignEncArgs
/-! # Signing traces agree for independent secret digests and CRT components -/

-- Formerly `VerifiedGarbage/Proof/RsaPkcs1Sig/X86/SignStages.lean`, which only this module imported.
section

/-! # Intermediate signing states for relating independent secret digests -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Sgn
open VG VG.X86 VG.Impl.RsaPkcs1Sig.X86.Sign

structure EncodeReady (g : Geometry) (bs : Fin 8 → List Byte) (s : State) : Prop where
  context : Context g bs s
  dst : s.gpr .edi = g.temporary
  len : s.gpr .ecx = BitVec.ofNat 32 g.length
  hash : s.gpr .edx = g.hash
  src : s.gpr .esi = g.sources 2
  count : s.gpr .eax = BitVec.ofNat 32 g.digestLength

structure EncodeDone (g : Geometry) (bs : Fin 8 → List Byte) (s : State) : Prop where
  context : Context g bs s
  encoded : Encoded g bs s

structure CallReady (g : Geometry) (bs : Fin 8 → List Byte) (s : State) : Prop where
  context : Context g bs s
  args : PrivateArgs g s

theorem encArgs_ready {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) : WP isa (.block encArgs) s (EncodeReady g bs) := by
  refine WP.mono (encArgs_ok h) ?_
  rintro t ⟨ht, _, _, dst, len, hash, src, count⟩
  exact ⟨ht, dst, len, hash, src, count⟩

theorem encode_done {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : EncodeReady g bs s) : WP isa VG.Impl.RsaPkcs1Sig.X86.encode s (EncodeDone g bs) := by
  refine WP.mono (encoding_ok h.context h.dst h.len h.hash h.src h.count) ?_
  rintro t ⟨ht, _, _, enc⟩
  exact ⟨ht, enc⟩

theorem callArgs_ready {g : Geometry} {bs : Fin 8 → List Byte} {s : State}
    (h : Context g bs s) : WP isa (.block callArgs) s (CallReady g bs) := by
  refine WP.mono (callArgs_ok h) ?_
  rintro t ⟨ht, args, _, _⟩
  exact ⟨ht, args⟩

theorem encoded_status {g : Geometry} {bs1 bs2 : Fin 8 → List Byte} {s t : State}
    (hs : EncodeDone g bs1 s) (ht : EncodeDone g bs2 t) : s.gpr .eax = t.gpr .eax := by
  have lengths : (bs1 2).length = (bs2 2).length :=
    (hs.context.sources 2).length.trans (ht.context.sources 2).length.symm
  have option : (encodeId g.hash (bs1 2) g.length).isSome = (encodeId g.hash (bs2 2) g.length).isSome := by
    unfold encodeId
    cases id : Spec.RsaPkcs1Sig.Hash.ofId g.hash.toNat with
    | none => rfl
    | some hv =>
      simp only [Option.bind_some, Spec.RsaPkcs1Sig.encode, Spec.RsaPkcs1Sig.digestInfo,
        List.length_append, lengths]
      split <;> rfl
  have left := hs.encoded
  have right := ht.encoded
  unfold Encoded at left right
  cases e1 : encodeId g.hash (bs1 2) g.length <;>
    cases e2 : encodeId g.hash (bs2 2) g.length <;>
    simp only [e1, e2, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Bool.true_eq_false] at option left right
  · exact left.trans right.symm
  · exact left.1.trans right.1.symm

end VG.Proof.RsaPkcs1Sig.X86.Sgn
end

end

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Sgn
open VG VG.X86 VG.X86.Wp VG.Proof.Bignum.X86 VG.Proof.Mont.X86 VG.Impl.RsaPkcs1Sig.X86.Sign VG.Proof.Dsa.X86
open VG.Proof.Rsa.X86.PrivChecked (CrtImpl privCode sp_agree pair_seq_ct)

structure Compared (g : Geometry) (bs : Fin 8 → List Byte) (s : State) : Prop extends EncodeDone g bs s where
  flag : s.zf = some (s.gpr .eax == 0)

theorem compare_ready {g : Geometry} {bs : Fin 8 → List Byte} {s : State} (h : EncodeDone g bs s) :
    WP isa (.block [.alu .cmp .eax (.imm 0)]) s (Compared g bs) := by
  refine wp_cmpS rfl fun t F Z => WP.block_nil ?_
  refine ⟨⟨h.context.after (by rw [F.mem]; exact Frame.refl _ _) (F.keeps []) (by rw [F.gpr]), ?_⟩, ?_⟩
  · simpa only [Encoded, F.gpr, F.mem] using h.encoded
  · rw [Z, F.gpr]
    exact congrArg some (by change (s.gpr .eax - 0#32 == 0#32) = _; rw [BitVec.sub_zero]; rfl)

theorem cmp_relCT : RelCT isa (VG.X86.Taint.Agree (τr [.esp, .eax]))
    (.block [.alu .cmp .eax (.imm 0)]) (fun _ _ => True) :=
  (checkedBlockInvariant rfl rfl).mono (fun _ _ h => h) (fun _ _ _ => trivial)

theorem encodeReady_agree {g : Geometry} {bs1 bs2 : Fin 8 → List Byte} {s t : State}
    (hs : EncodeReady g bs1 s) (ht : EncodeReady g bs2 t) : VG.X86.Taint.Agree encodeTaint s t := by
  apply agree_regs
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.dst.trans ht.dst.symm
  · exact hs.len.trans ht.len.symm
  · exact hs.hash.trans ht.hash.symm
  · exact hs.src.trans ht.src.symm
  · exact hs.count.trans ht.count.symm
  · exact hs.context.sp.trans ht.context.sp.symm

end VG.Proof.RsaPkcs1Sig.X86.Sgn
