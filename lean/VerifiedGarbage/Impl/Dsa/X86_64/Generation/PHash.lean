module

public import VerifiedGarbage.Impl.Dsa.X86_64.Generation.SeedAdd
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.WitnessCut
public import VerifiedGarbage.Impl.RsaOaep.X86_64
public import VerifiedGarbage.Impl.Dsa.X86_64.Generation.Hash

/-! # Native hash contributions for DSA parameter generation

In addition to the streaming hash slots, frame words 1–4 hold the original
seed pointer, current search offset, wrapped-seed buffer, and concatenated
hash buffer. The wrapped seed and concatenated hashes lie outside the
hash function's first 8192 scratch bytes.

Contribution j is placed at (count-j)*len, so the highest-index digest is
first in memory. The p-candidate shaper consumes the final L/8 bytes.
-/

@[expose] public section
namespace VG.Impl.Dsa.X86_64.Generation
open VG VG.X86_64
open VG.Impl.Pbkdf2.Md.X86_64 (Stream)
open VG.Impl.RsaOaep.X86_64
open VG.Impl.Mgf1.X86_64 (sp seqs)

/-- The seed, the wrapped seed's place and `offset + r12`. -/
def seedInputArgs : List Instr :=
  [.mov .rsi (.mem (sp 8)), .mov .rdi (.mem (sp 24)),
   .mov .rax (.mem (sp 16)), .alu .add .rax (.reg .r12)]

/-- The digest, and its place `(count - r12) * len` octets into the contributions. -/
def hashCopyArgs (len count : Nat) : List Instr :=
  [.mov .rsi (.mem (sp sScr)), .alu .add .rsi (.imm oDig), .mov .rdi (.mem (sp 32)),
   .mov32 .rdx (.imm (BitVec.ofNat 32 count)), .alu .sub .rdx (.reg .r12),
   .imul3 .rdx .rdx (BitVec.ofNat 32 len), .alu .add .rdi (.reg .rdx),
   .mov32 .rcx (.imm len), .mov32 .rdx (.imm (8 * len))]

def pSeedHash (H : Stream) (len : Nat) : Prog isa :=
  .seq (.block seedInputArgs) (.seq (seedAdd len) (hashLabelI H oDig))

/-- The contribution `r12`. -/
def pHashOne (H : Stream) (len count : Nat) : Prog isa :=
  .seq (pSeedHash H len)
    (.seq (.block (hashCopyArgs len count)) Ffdh.X86_64.ParameterCandidate.witnessCut)

/-- The next contribution, and whether it was the last. -/
def pHashNext (count : Nat) : List Instr :=
  [.alu .add .r12 (.imm 1), .alu .cmp .r12 (.imm (BitVec.ofNat 32 (count + 1)))]

/-- The contributions 0 to `count`, counted by `r12`, which the entry saves and the hash keeps. -/
def pHashes (H : Stream) (len count : Nat) : Prog isa :=
  .seq (.block [.mov32 .r12 (.imm 0)])
    (.loop (.seq (pHashOne H len count) (.block (pHashNext count))) .ne)

end VG.Impl.Dsa.X86_64.Generation
