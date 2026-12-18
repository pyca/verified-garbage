module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.Sha3.PPC64LE.Pieces
public import VerifiedGarbage.Proof.Sha3.PPC64LE.PiecesCT
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.Pieces
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.PiecesCT

/-!
# SLH-DSA (SHAKE) on PPC64LE: `H_msg` and `PRF_msg`

`Shake.hashM' p xs dst o len` (`Impl/SlhDsa/PPC64LE/Shake.lean`) is
`SHAKE256` of the pieces `xs`, then of `M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its
header at `oHdr`, `ctx` and its length in `r22` and `r23`, `M` and its length
in `r20` and `r21`), `len` bytes to `o(dst)`, with the Keccak state and the
sponge functions' working space, 840 bytes, at `oStream`, whose address is
in `r28`: the hash of pieces of `Proof/Sha3/PPC64LE/Pieces.lean`, correct
(`hashM_ok`, from `Pieces.hash_ok`) and constant time (`hashM_ct`, from
`Pieces.hash_ct`). It changes only that working space, the output and the
48 bytes below the stack pointer, and registers that are not callee-saved.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Top

open VG VG.PPC64LE
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE
open VG.Impl.Sha3.PPC64LE.Pieces (Piece Len)
open VG.Proof.Sha3.PPC64LE.Pieces (KEnv PieceOk Kept kW HashOk hashRegs)

/-- The Keccak state of the hashes and the sponge functions' working space,
840 bytes at `oStream`. -/
abbrev stR (S : Addr) : Region := ⟨at' S Layout.oStream, 840⟩

/-- `M′`'s pieces: its header, the context string, the message. -/
abbrev mPieces : List Piece := [⟨.r19, Layout.oHdr, .imm 2⟩, ⟨.r22, 0, .reg .r23⟩, ⟨.r20, 0, .reg .r21⟩]

theorem hashM'_eq (xs : List Piece) (dst : Reg) (o len : Nat) :
    Shake.hashM' xs dst o len = Impl.Sha3.PPC64LE.Pieces.hash .r28 (xs ++ mPieces) dst o len := rfl

/-- `hashM' xs dst o len`: `SHAKE256` of the pieces `xs` and `M′`, `len`
bytes, to `out = o(dst)`. -/
theorem hashM_ok {xs : List Piece} {dst : Reg} {o len : Nat} {s : State} {S out : Addr}
    (hdst : dst ∈ preserved) (ho : o < 2 ^ 15) (hlen : len < 2 ^ 15)
    (h28 : s.gpr .r28 = at' S Layout.oStream) (hout : s.gpr dst + BitVec.ofNat 64 o = out)
    (he : KEnv 840 (at' S Layout.oStream) s) (hin : ∀ q ∈ xs ++ mPieces, PieceOk 840 (at' S Layout.oStream) s q)
    (hw : PPC64LE.Covers [⟨out, len⟩] s.wr) (dsc : Region.Disjoint ⟨out, len⟩ (stR S))
    (dsp : (below s.sp 48).Disjoint ⟨out, len⟩) :
    WP isa (Shake.hashM' xs dst o len) s fun s' =>
      Kept ([⟨out, len⟩] ++ kW 840 (at' S Layout.oStream) s.sp) s s' ∧
      bytesAt s'.mem out len = Spec.Sha3.shake256 ((xs ++ mPieces).map (Piece.bytes s.mem s.gpr)).flatten len :=
  Proof.Sha3.PPC64LE.Pieces.hash_ok (by decide) hdst ho hlen h28 hout he (by simp) hin hw dsc dsp

/-- The zeroing of the Keccak state, through `r28`, from `r28` public. -/
theorem zero28 : ∃ h, (VG.PPC64LE.taint.check (Taint.ofRegs [.r28])
    (.block (Impl.MlKem.PPC64LE.zeroState .r28)) h).isSome = true := ⟨_, by taint_decide⟩

/-- Two runs of `hashM' xs dst o len` that may run and agree on the
registers the hash reads. -/
theorem hashM_ct {xs : List Piece} {dst : Reg} {o len : Nat} {P : State → State → Prop}
    (hP : ∀ a b, P a b → HashOk 840 len .r28 dst o (xs ++ mPieces) a ∧ HashOk 840 len .r28 dst o (xs ++ mPieces) b ∧
      a.sp = b.sp ∧ ∀ r ∈ hashRegs .r28 dst (xs ++ mPieces), a.gpr r = b.gpr r) :
    RelCT isa P (Shake.hashM' xs dst o len) fun _ _ => True :=
  let ⟨_, hz⟩ := zero28
  Proof.Sha3.PPC64LE.Pieces.hash_ct hz hP

end VG.Proof.SlhDsa.PPC64LE.Top
