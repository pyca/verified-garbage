module

public import VerifiedGarbage.Impl.RsaPss.X86
public import VerifiedGarbage.Impl.RsaPss.X86.Table
public import VerifiedGarbage.Impl.MdHashTable.X86
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Block
public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Spec.Mgf1

/-!
# RSASSA-PSS on x86: what the proofs need of the hash function

The proofs are generic over a `PssHash`: the code of a Merkle–Damgård hash
function (`Impl.Pbkdf2.Md.X86.Hash`: its streaming functions, its
compression function and its digest code), what the proofs know of it
(`Proof.Pbkdf2.Md.X86.MdOk`, with which HMAC and PBKDF2 call its
compression function), the hash function as RSA's padding takes it (`G`),
that the length field `Impl.MdStream.X86.len64Of` writes in the last 8
bytes of a block is the end of its own (`lenBytes`, after zeros), that
MGF1's message `H ‖ C` and its padding fit one block, and the taint checks
of the pieces of code whose immediates depend on the hash function's sizes
(`Certs`), evaluated once for each hash function.
-/

@[expose] public section

namespace VG.Proof.RsaPss.X86

open VG VG.X86 VG.Impl.RsaPss.X86
open VG.Impl.Pbkdf2.Md.X86 (Hash)
open VG.Impl.RsaPkcs1Sig.X86 (argOff)

/-- The taint analysis proves `c` constant time from states that agree on `rs`. -/
abbrev TaintOk (rs : List Reg) (c : Prog isa) : Prop :=
  ∃ hc, (VG.Taint.check VG.X86.taint (τr rs) c hc).isSome = true

/-- The blocks that read `scratch` from argument `sj`: none writes `esp`
(`SjCerts.sp`). -/
def sjBlocks (H : Hash) (sj : Nat) : Prog isa :=
  seqs [.block (initArgs sj), .block (scrEbx sj), .block (clrArgs sj oLen H.B), .block (padArgs H sj),
    .block (blkSet H sj), .block (cmpSet H sj), .block (selSet H sj), .block (outSet sj), .block (mgfArgsT sj),
    .block (topSet sj), .block (clrArgs sj oY 2048)]

/-- The taint checks of the hashing pieces that read `scratch` from argument
`sj` (20 when signing, 10 when verifying), from states where only `esp` is
known to agree. -/
structure SjCerts (H : Hash) (sj : Nat) : Prop where
  initArgs : TaintOk [.esp] (.block (initArgs sj))
  scrEbx : TaintOk [.esp] (.block (scrEbx sj))
  clrB : TaintOk [.esp] (.block (clrArgs sj oLen H.B))
  padArgs : TaintOk [.esp] (.block (padArgs H sj))
  blkSet : TaintOk [.esp] (.block (blkSet H sj))
  cmpSet : TaintOk [.esp] (.block (cmpSet H sj))
  selSet : TaintOk [.esp] (.block (selSet H sj))
  outSet : TaintOk [.esp] (.block (outSet sj))
  mgfArgs : TaintOk [.esp] (.block (mgfArgsT sj))
  topSet : TaintOk [.esp] (.block (topSet sj))
  clrY : TaintOk [.esp] (.block (clrArgs sj oY 2048))
  sp : NoSp (sjBlocks H sj)

/-- The blocks whose immediates depend on the hash function, and its digest
code: none writes `esp` (`Certs.sp`). -/
def spBlocks (H : Hash) : Prog isa :=
  seqs [.block (lenSet H), .block (padBody H), .block (params), .block (cpDig 20 16),
    .block (cpDig 10 4), .block (lenArgs H 19), .block (lenArgs H 8), .block (cpSalt), .block (putH),
    .block (fxSalt), .block (cpDb), .block (passSet), .block (anyLen H), .block (cmpArgs)]

/-- The taint checks of the pieces whose immediates depend on the hash
function: the blocks from states where only `esp` is known to agree, and
the padding loop's body. -/
structure Certs (H : Hash) : Prop where
  lenSet : TaintOk [.esp, .ebx] (.block (lenSet H))
  padBody : TaintOk [.esp, .esi, .edi, .ebx] (.block (padBody H))
  params : TaintOk [.esp, .esi, .ecx, .edx] (.block (params))
  cpDig16 : TaintOk [.esp] (.block (cpDig 20 16))
  cpDig4 : TaintOk [.esp] (.block (cpDig 10 4))
  lenArgs19 : TaintOk [.esp] (.block (lenArgs H 19))
  lenArgs8 : TaintOk [.esp] (.block (lenArgs H 8))
  cpSalt : TaintOk [.esp] (.block (cpSalt))
  putH : TaintOk [.esp] (.block (putH))
  fxSalt : TaintOk [.esp] (.block (fxSalt))
  cpDb : TaintOk [.esp] (.block (cpDb))
  passSet : TaintOk [.esp] (.block (passSet))
  anyLen : TaintOk [.esp] (.block (anyLen H))
  cmpArgs : TaintOk [.esp] (.block (cmpArgs))
  digCt : TaintOk [.esp, .ebx, .eax] (Impl.MdHashTable.X86.digest H.out)
  digSp : NoSp (Impl.MdHashTable.X86.digest H.out)
  sp : NoSp (spBlocks H)
  /-- Signing's pieces. -/
  s20 : SjCerts H 20
  /-- Verification's pieces. -/
  s10 : SjCerts H 10

/-- What the pieces of code `Certs` checks read of a hash function: its
sizes and its digest code. The taint checks need closed code, so they are
evaluated at a hash function's shape, which is the same for all its
implementations (`Certs.of_shape`). -/
def shapeOf (H : Hash) : Hash :=
  ⟨⟨H.B, 0, H.D, 0, 0, "", .block [], "", .block [], "", .block []⟩, H.N, H.L, H.be, 0, "", .block [], H.out⟩

theorem SjCerts.of_shape {H : Hash} {sj : Nat} (h : SjCerts (shapeOf H) sj) : SjCerts H sj :=
  ⟨h.initArgs, h.scrEbx, h.clrB, h.padArgs, h.blkSet, h.cmpSet, h.selSet, h.outSet, h.mgfArgs, h.topSet, h.clrY, h.sp⟩

theorem Certs.of_shape {H : Hash} (h : Certs (shapeOf H)) : Certs H :=
  ⟨h.lenSet, h.padBody, h.params, h.cpDig16, h.cpDig4, h.lenArgs19, h.lenArgs8, h.cpSalt, h.putH,
    h.fxSalt, h.cpDb, h.passSet, h.anyLen, h.cmpArgs, h.digCt, h.digSp, h.sp, h.s20.of_shape, h.s10.of_shape⟩

/-- A hash function, as RSASSA-PSS on x86 uses it. -/
structure PssHash where
  /-- Its code. -/
  H : Hash
  /-- What the proofs know of its code as a Merkle–Damgård hash function. -/
  ok : Proof.Pbkdf2.Md.X86.MdOk H
  /-- The length field of `n` bytes: zeros, then the 64-bit bit count that
  `len64Of` writes. -/
  len : ∀ n, n < 2 ^ 29 →
    ok.md.lenBytes n = List.replicate (H.L - 8) 0 ++ Proof.MdStream.bytes64 H.be (BitVec.ofNat 64 (8 * n))
  L8 : 8 ≤ H.L
  L16 : H.L ≤ 16
  NLB : H.N + H.L ≤ H.B
  /-- The hash function as RSA's padding takes it. -/
  G : Spec.Mgf1.Hash
  hash : ∀ x, G.hash x = ok.hH.SH.H.hash x
  glen : G.len = H.D
  /-- MGF1's message `H ‖ C`, `0x80` and the length field fit one block. -/
  one : H.D + 5 + H.L ≤ H.B
  /-- The taint checks. -/
  certs : Certs H

end VG.Proof.RsaPss.X86
