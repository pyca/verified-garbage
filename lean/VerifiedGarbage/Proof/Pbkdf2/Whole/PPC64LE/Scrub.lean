module

public import VerifiedGarbage.Impl.Hmac.Stream.PPC64LE.Fn
public import VerifiedGarbage.Impl.Md5.PPC64LE.Stream
public import VerifiedGarbage.Impl.Sha1.PPC64LE.Stream
public import VerifiedGarbage.Impl.Sha256.PPC64LE
public import VerifiedGarbage.Impl.Sha256.PPC64LE.Md
public import VerifiedGarbage.Impl.Sha512.PPC64LE.Md
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.TaintBatch
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Md5
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha1
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha224
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha384
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512_224
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512_256
public import VerifiedGarbage.Proof.Md5.Md
public import VerifiedGarbage.Proof.Md5.PPC64LE.Compress
public import VerifiedGarbage.Proof.Pbkdf2.Contract
public import VerifiedGarbage.Proof.Pbkdf2.PPC64LE.Correct
public import VerifiedGarbage.Proof.Pbkdf2.Whole.PPC64LE.Instance
public import VerifiedGarbage.Proof.Pbkdf2.Whole.PPC64LE.Sha256
public import VerifiedGarbage.Proof.Sha1.Md
public import VerifiedGarbage.Proof.Sha1.PPC64LE.Compress
public import VerifiedGarbage.Proof.Sha256.Md
public import VerifiedGarbage.Proof.Sha256.PPC64LE.Md
public import VerifiedGarbage.Proof.Sha512.Md
public import VerifiedGarbage.Proof.Sha512.PPC64LE.Md
public import VerifiedGarbage.Spec.Pbkdf2.Generic
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Hmac.Generic.Common
import VerifiedGarbage.Proof.Md5.PPC64LE.Stream.Init
import VerifiedGarbage.Proof.Sha1.PPC64LE.Stream.Md
import VerifiedGarbage.Proof.Sha256.Digest
import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Impl.Hmac.Stream.PPC64LE.Fn
meta import VerifiedGarbage.Impl.Md5.PPC64LE.Stream
meta import VerifiedGarbage.Impl.Sha1.PPC64LE.Stream
meta import VerifiedGarbage.Impl.Sha256.PPC64LE
meta import VerifiedGarbage.Impl.Sha256.PPC64LE.Md
meta import VerifiedGarbage.Impl.Sha512.PPC64LE.Md
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Call
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Hmac.Generic.Common
meta import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Md5
meta import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha1
meta import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha224
meta import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha384
meta import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512
meta import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512_224
meta import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha512_256
meta import VerifiedGarbage.Proof.Md5.Md
meta import VerifiedGarbage.Proof.Md5.PPC64LE.Compress
meta import VerifiedGarbage.Proof.Md5.PPC64LE.Stream.Init
meta import VerifiedGarbage.Proof.Pbkdf2.Contract
meta import VerifiedGarbage.Proof.Pbkdf2.PPC64LE.Correct
meta import VerifiedGarbage.Proof.Pbkdf2.Whole.PPC64LE.Instance
meta import VerifiedGarbage.Proof.Sha1.Md
meta import VerifiedGarbage.Proof.Sha1.PPC64LE.Compress
meta import VerifiedGarbage.Proof.Sha1.PPC64LE.Stream.Md
meta import VerifiedGarbage.Proof.Sha256.Digest
meta import VerifiedGarbage.Proof.Sha256.Md
meta import VerifiedGarbage.Proof.Sha256.PPC64LE.Md
meta import VerifiedGarbage.Proof.Sha512.Md
meta import VerifiedGarbage.Proof.Sha512.PPC64LE.Md
meta import VerifiedGarbage.Spec.Pbkdf2.Generic
meta import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-! ### `Pbkdf2.PPC64LE.Md5`, which only this module used -/

section

/-!
# PBKDF2-HMAC-MD5 on PPC64LE: `iterate`

The iteration over a Merkle–Damgård hash function (`Impl/Pbkdf2/PPC64LE.lean`)
for MD5's streaming parameters and compression function: what its proof
needs of MD5 (`hashOk`), its constant time, which the kernel checks.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.PPC64LE.Md5

open VG.PPC64LE

/-- `iterate`'s code. -/
abbrev code : Prog isa :=
  Impl.Pbkdf2.PPC64LE.iterate Impl.Md5.PPC64LE.Stream.params 16 "vg_md5_compress" Impl.Md5.PPC64LE.compress

theorem hashOk : HashOk Impl.Md5.PPC64LE.Stream.params 16 (8 * Spec.Hmac.md5I.scratch) Spec.Hmac.md5S
    Proof.Md5.md Spec.Md5.H0 where
  sizes := ⟨Proof.Md5.PPC64LE.Stream.dims, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  shape := Proof.Md5.PPC64LE.Stream.shape
  reloc m m' p q h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Md5.md, Spec.Md5.stateAt, Vector.getElem_ofFn]
    exact Hmac.Generic.Common.readW_reloc (n := 16) h (by omega_using [hj])
  lenOk := trivial
  link := ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun m => by
    show Spec.Md5.hash m = _
    rw [Proof.Md5.hash_eq]
    exact (List.take_of_length_le (Nat.le_of_eq (Proof.Md5.md.digest_length _))).symm,
    by decide, by decide⟩

theorem fdepth : code.fdepth ≤ 2 := by
  rw [fdepth_of_noFrames (iterate_noFrames _ _ _ Proof.Md5.PPC64LE.Stream.callee.noFrames)]; decide

theorem pushFrames : VG.PPC64LE.pushFrames code = true :=
  pushFrames_of_noFrames (iterate_noFrames _ _ _ Proof.Md5.PPC64LE.Stream.callee.noFrames)

/-- `iterate`'s constant time, which the kernel checks. -/
theorem iterate_ct : ConstantTime isa (iterK Spec.Hmac.md5S (8 * Spec.Hmac.md5I.scratch)).pre
    (iterK Spec.Hmac.md5S (8 * Spec.Hmac.md5I.scratch)).pub code :=
  ct _ _ _ _ _ _ (by taint_decide)

end VG.Proof.Pbkdf2.PPC64LE.Md5

end

end

/-!
# PBKDF2-HMAC-MD5 on PPC64LE: the whole derivation

`pbkdf2` over MD5's streaming functions, HMAC's `init` and `finalize` and
PBKDF2's `iterate` over a Merkle–Damgård hash function (`fnsOf`); the taint checks of its pieces, which the
kernel evaluates; and `pbkdf2` against the shared contracts of
`Spec.Hmac.md5I`, with its working space as an argument (`scratch`) and in
a frame of its own (`pbkdf2`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Md5

open VG.PPC64LE
open VG.Proof.Hmac.Stream.PPC64LE.Md5 (ok)
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (md5F pbkFrame)

/-- What the proofs need of them. -/
def okF : FnsOK md5F :=
  okOf ok rfl Proof.Hmac.Stream.PPC64LE.Md5.initAny Proof.Hmac.Stream.PPC64LE.Md5.fin_ct
    (Pbkdf2.PPC64LE.correctG Pbkdf2.PPC64LE.Md5.hashOk Proof.Md5.PPC64LE.Stream.callee 96)
    (Pbkdf2.PPC64LE.ctG Pbkdf2.PPC64LE.Md5.iterate_ct 96) Pbkdf2.PPC64LE.Md5.fdepth Pbkdf2.PPC64LE.Md5.pushFrames
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)

theorem checks : Checks md5F := by
  constructor <;> refine ⟨?_, ?_⟩
  taint_decide_all

theorem scratch : Verified PPC64LE.target md5F.pbkdf2
    (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.md5I PPC64LE.abi (hmacFrame Spec.Hmac.md5I + 144)) :=
  VG.Proof.Pbkdf2.Whole.PPC64LE.scratch okF checks rfl (by decide) (by
    inst_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract,
      Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.md5I, Spec.Hmac.md5S, Spec.Hmac.md5,
      hmacFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat (8 * Spec.Hmac.md5I.pbkdf2Scratch))

theorem pbkdf2 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.md5I) .r10 md5F.pbkdf2)
    (Spec.Hmac.md5I.pbkdf2Contract PPC64LE.abi (hmacFrame Spec.Hmac.md5I + 144 + pbkFrame Spec.Hmac.md5I)) :=
  framed scratch (by decide) (by
    inst_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.md5I, Spec.Hmac.md5S, Spec.Hmac.md5, hmacFrame, pbkFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat0)

end VG.Proof.Pbkdf2.Whole.PPC64LE.Md5

end

/-! ### `Pbkdf2.PPC64LE.Sha1`, which only this module used -/

section

/-!
# PBKDF2-HMAC-SHA-1 on PPC64LE: `iterate`

The iteration over a Merkle–Damgård hash function (`Impl/Pbkdf2/PPC64LE.lean`)
for SHA-1's streaming parameters and compression function: what its proof
needs of SHA-1 (`hashOk`), its constant time, which the kernel checks.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.PPC64LE.Sha1

open VG.PPC64LE

/-- `iterate`'s code. -/
abbrev code : Prog isa :=
  Impl.Pbkdf2.PPC64LE.iterate Impl.Sha1.PPC64LE.Stream.params 20 "vg_sha1_compress" Impl.Sha1.PPC64LE.compress

theorem hashOk : HashOk Impl.Sha1.PPC64LE.Stream.params 20 (8 * Spec.Hmac.sha1I.scratch) Spec.Hmac.sha1S
    Proof.Sha1.md Spec.Sha1.H0 where
  sizes := ⟨Proof.Sha1.PPC64LE.Stream.dims, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  shape := Proof.Sha1.PPC64LE.Stream.shape
  reloc m m' p q h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha1.md, Spec.Sha1.stateAt, Vector.getElem_ofFn]
    exact Hmac.Generic.Common.readW_reloc (n := 20) h (by omega_using [hj])
  lenOk := trivial
  link := ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun m => by
    show Spec.Sha1.hash m = _
    rw [Proof.Sha1.hash_eq]
    exact (List.take_of_length_le (Nat.le_of_eq (Proof.Sha1.md.digest_length _))).symm,
    by decide, by decide⟩

theorem fdepth : code.fdepth ≤ 2 := by
  rw [fdepth_of_noFrames (iterate_noFrames _ _ _ Proof.Sha1.PPC64LE.Stream.callee.noFrames)]; decide

theorem pushFrames : VG.PPC64LE.pushFrames code = true :=
  pushFrames_of_noFrames (iterate_noFrames _ _ _ Proof.Sha1.PPC64LE.Stream.callee.noFrames)

/-- `iterate`'s constant time, which the kernel checks. -/
theorem iterate_ct : ConstantTime isa (iterK Spec.Hmac.sha1S (8 * Spec.Hmac.sha1I.scratch)).pre
    (iterK Spec.Hmac.sha1S (8 * Spec.Hmac.sha1I.scratch)).pub code :=
  ct _ _ _ _ _ _ (by taint_decide)

end VG.Proof.Pbkdf2.PPC64LE.Sha1

end

end

/-!
# PBKDF2-HMAC-SHA-1 on PPC64LE: the whole derivation

`pbkdf2` over SHA-1's streaming functions, HMAC's `init` and `finalize` and
PBKDF2's `iterate` over a Merkle–Damgård hash function (`fnsOf`); the taint checks of its pieces, which the
kernel evaluates; and `pbkdf2` against the shared contracts of
`Spec.Hmac.sha1I`, with its working space as an argument (`scratch`) and in
a frame of its own (`pbkdf2`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Sha1

open VG.PPC64LE
open VG.Proof.Hmac.Stream.PPC64LE.Sha1 (ok)
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (sha1F pbkFrame)

/-- What the proofs need of them. -/
def okF : FnsOK sha1F :=
  okOf ok rfl Proof.Hmac.Stream.PPC64LE.Sha1.initAny Proof.Hmac.Stream.PPC64LE.Sha1.fin_ct
    (Pbkdf2.PPC64LE.correctG Pbkdf2.PPC64LE.Sha1.hashOk Proof.Sha1.PPC64LE.Stream.callee 96)
    (Pbkdf2.PPC64LE.ctG Pbkdf2.PPC64LE.Sha1.iterate_ct 96) Pbkdf2.PPC64LE.Sha1.fdepth Pbkdf2.PPC64LE.Sha1.pushFrames
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)

theorem checks : Checks sha1F := by
  constructor <;> refine ⟨?_, ?_⟩
  taint_decide_all

theorem scratch : Verified PPC64LE.target sha1F.pbkdf2
    (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha1I PPC64LE.abi (hmacFrame Spec.Hmac.sha1I + 144)) :=
  VG.Proof.Pbkdf2.Whole.PPC64LE.scratch okF checks rfl (by decide) (by
    inst_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract,
      Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha1I, Spec.Hmac.sha1S, Spec.Hmac.sha1,
      hmacFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat (8 * Spec.Hmac.sha1I.pbkdf2Scratch))

theorem pbkdf2 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha1I) .r10 sha1F.pbkdf2)
    (Spec.Hmac.sha1I.pbkdf2Contract PPC64LE.abi (hmacFrame Spec.Hmac.sha1I + 144 + pbkFrame Spec.Hmac.sha1I)) :=
  framed scratch (by decide) (by
    inst_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.sha1I, Spec.Hmac.sha1S, Spec.Hmac.sha1, hmacFrame, pbkFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat0)

end VG.Proof.Pbkdf2.Whole.PPC64LE.Sha1

end

/-! ### `Pbkdf2.PPC64LE.Sha224`, which only this module used -/

section

/-!
# PBKDF2-HMAC-SHA-224 on PPC64LE: `iterate`

The iteration over a Merkle–Damgård hash function (`Impl/Pbkdf2/PPC64LE.lean`)
for SHA-224's parameters (`Impl/Sha256/PPC64LE/Md.lean`) and compression function: what its proof
needs of SHA-224 (`hashOk`), its constant time, which the kernel checks.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.PPC64LE.Sha224

open VG.PPC64LE

/-- `iterate`'s code. -/
abbrev code : Prog isa :=
  Impl.Pbkdf2.PPC64LE.iterate Impl.Sha256.PPC64LE.mdParams224 28 "vg_sha256_compress" Impl.Sha256.PPC64LE.compress

theorem hashOk : HashOk Impl.Sha256.PPC64LE.mdParams224 28 (8 * Spec.Hmac.sha224I.scratch) Spec.Hmac.sha224S
    Proof.Sha256.md Spec.Sha256.H0_224 where
  sizes := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  shape := Proof.Sha256.PPC64LE.Md.shape224
  reloc m m' p q h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha256.md, Spec.Sha256.stateAt, Vector.getElem_ofFn]
    exact Hmac.Generic.Common.readW_reloc (n := 32) h (by omega_using [hj])
  lenOk := trivial
  link := ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun m => (Proof.Sha256.sha224_eq m).symm,
    by decide, by decide⟩

theorem fdepth : code.fdepth ≤ 2 := by
  rw [fdepth_of_noFrames (iterate_noFrames _ _ _ Proof.Sha256.PPC64LE.Md.callee224.noFrames)]; decide

theorem pushFrames : VG.PPC64LE.pushFrames code = true :=
  pushFrames_of_noFrames (iterate_noFrames _ _ _ Proof.Sha256.PPC64LE.Md.callee224.noFrames)

/-- `iterate`'s constant time, which the kernel checks. -/
theorem iterate_ct : ConstantTime isa (iterK Spec.Hmac.sha224S (8 * Spec.Hmac.sha224I.scratch)).pre
    (iterK Spec.Hmac.sha224S (8 * Spec.Hmac.sha224I.scratch)).pub code :=
  ct _ _ _ _ _ _ (by taint_decide)

end VG.Proof.Pbkdf2.PPC64LE.Sha224

end

end

/-!
# PBKDF2-HMAC-SHA-224 on PPC64LE: the whole derivation

`pbkdf2` over SHA-224's streaming functions, HMAC's `init` and `finalize` and
PBKDF2's `iterate` over a Merkle–Damgård hash function (`fnsOf`); the taint checks of its pieces, which the
kernel evaluates; and `pbkdf2` against the shared contracts of
`Spec.Hmac.sha224I`, with its working space as an argument (`scratch`) and in
a frame of its own (`pbkdf2`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Sha224

open VG.PPC64LE
open VG.Proof.Hmac.Stream.PPC64LE.Sha224 (ok)
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (sha224F pbkFrame)

/-- What the proofs need of them. -/
def okF : FnsOK sha224F :=
  okOf ok rfl Proof.Hmac.Stream.PPC64LE.Sha224.initAny Proof.Hmac.Stream.PPC64LE.Sha224.fin_ct
    (Pbkdf2.PPC64LE.correctG Pbkdf2.PPC64LE.Sha224.hashOk Proof.Sha256.PPC64LE.Md.callee224 96)
    (Pbkdf2.PPC64LE.ctG Pbkdf2.PPC64LE.Sha224.iterate_ct 96) Pbkdf2.PPC64LE.Sha224.fdepth Pbkdf2.PPC64LE.Sha224.pushFrames
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)

theorem checks : Checks sha224F := by
  constructor <;> refine ⟨?_, ?_⟩
  taint_decide_all

theorem scratch : Verified PPC64LE.target sha224F.pbkdf2
    (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha224I PPC64LE.abi (hmacFrame Spec.Hmac.sha224I + 144)) :=
  VG.Proof.Pbkdf2.Whole.PPC64LE.scratch okF checks rfl (by decide) (by
    inst_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract,
      Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha224I, Spec.Hmac.sha224S, Spec.Hmac.sha224,
      hmacFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat (8 * Spec.Hmac.sha224I.pbkdf2Scratch))

theorem pbkdf2 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha224I) .r10 sha224F.pbkdf2)
    (Spec.Hmac.sha224I.pbkdf2Contract PPC64LE.abi (hmacFrame Spec.Hmac.sha224I + 144 + pbkFrame Spec.Hmac.sha224I)) :=
  framed scratch (by decide) (by
    inst_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.sha224I, Spec.Hmac.sha224S, Spec.Hmac.sha224, hmacFrame, pbkFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat0)

end VG.Proof.Pbkdf2.Whole.PPC64LE.Sha224

end

/-! ### `Pbkdf2.PPC64LE.Sha384`, which only this module used -/

section

/-!
# PBKDF2-HMAC-SHA-384 on PPC64LE: `iterate`

The iteration over a Merkle–Damgård hash function (`Impl/Pbkdf2/PPC64LE.lean`)
for SHA-384's parameters (`Impl/Sha512/PPC64LE/Md.lean`) and compression function: what its proof
needs of SHA-384 (`hashOk`), its constant time, which the kernel checks.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.PPC64LE.Sha384

open VG.PPC64LE

/-- `iterate`'s code. -/
abbrev code : Prog isa :=
  Impl.Pbkdf2.PPC64LE.iterate Impl.Sha512.PPC64LE.mdParams384 48 "vg_sha512_compress" Impl.Sha512.PPC64LE.compress

theorem hashOk : HashOk Impl.Sha512.PPC64LE.mdParams384 48 (8 * Spec.Hmac.sha384I.scratch) Spec.Hmac.sha384S
    Proof.Sha512.md Spec.Sha512.H0_384 where
  sizes := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  shape := Proof.Sha512.PPC64LE.Md.shape384
  reloc m m' p q h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha512.md, Spec.Sha512.stateAt, Vector.getElem_ofFn]
    exact Hmac.Generic.Common.readW_reloc (n := 64) h (by omega_using [hj])
  lenOk := show _ < 2 ^ 64 by decide
  link := ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ => rfl,
    by decide, by decide⟩

theorem fdepth : code.fdepth ≤ 2 := by
  rw [fdepth_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee384.noFrames)]; decide

theorem pushFrames : VG.PPC64LE.pushFrames code = true :=
  pushFrames_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee384.noFrames)

/-- `iterate`'s constant time, which the kernel checks. -/
theorem iterate_ct : ConstantTime isa (iterK Spec.Hmac.sha384S (8 * Spec.Hmac.sha384I.scratch)).pre
    (iterK Spec.Hmac.sha384S (8 * Spec.Hmac.sha384I.scratch)).pub code :=
  ct _ _ _ _ _ _ (by taint_decide)

end VG.Proof.Pbkdf2.PPC64LE.Sha384

end

end

/-!
# PBKDF2-HMAC-SHA-384 on PPC64LE: the whole derivation

`pbkdf2` over SHA-384's streaming functions, HMAC's `init` and `finalize` and
PBKDF2's `iterate` over a Merkle–Damgård hash function (`fnsOf`); the taint checks of its pieces, which the
kernel evaluates; and `pbkdf2` against the shared contracts of
`Spec.Hmac.sha384I`, with its working space as an argument (`scratch`) and in
a frame of its own (`pbkdf2`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Sha384

open VG.PPC64LE
open VG.Proof.Hmac.Stream.PPC64LE.Sha384 (ok)
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (sha384F pbkFrame)

/-- What the proofs need of them. -/
def okF : FnsOK sha384F :=
  okOf ok rfl Proof.Hmac.Stream.PPC64LE.Sha384.initAny Proof.Hmac.Stream.PPC64LE.Sha384.fin_ct
    (Pbkdf2.PPC64LE.correctG Pbkdf2.PPC64LE.Sha384.hashOk Proof.Sha512.PPC64LE.Md.callee384 96)
    (Pbkdf2.PPC64LE.ctG Pbkdf2.PPC64LE.Sha384.iterate_ct 96) Pbkdf2.PPC64LE.Sha384.fdepth Pbkdf2.PPC64LE.Sha384.pushFrames
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)

theorem checks : Checks sha384F := by
  constructor <;> refine ⟨?_, ?_⟩
  taint_decide_all

theorem scratch : Verified PPC64LE.target sha384F.pbkdf2
    (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha384I PPC64LE.abi (hmacFrame Spec.Hmac.sha384I + 144)) :=
  VG.Proof.Pbkdf2.Whole.PPC64LE.scratch okF checks rfl (by decide) (by
    inst_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract,
      Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha384I, Spec.Hmac.sha384S, Spec.Hmac.sha384,
      hmacFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat (8 * Spec.Hmac.sha384I.pbkdf2Scratch))

theorem pbkdf2 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha384I) .r10 sha384F.pbkdf2)
    (Spec.Hmac.sha384I.pbkdf2Contract PPC64LE.abi (hmacFrame Spec.Hmac.sha384I + 144 + pbkFrame Spec.Hmac.sha384I)) :=
  framed scratch (by decide) (by
    inst_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.sha384I, Spec.Hmac.sha384S, Spec.Hmac.sha384, hmacFrame, pbkFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat0)

end VG.Proof.Pbkdf2.Whole.PPC64LE.Sha384

end

/-! ### `Pbkdf2.PPC64LE.Sha512`, which only this module used -/

section

/-!
# PBKDF2-HMAC-SHA-512 on PPC64LE: `iterate`

The iteration over a Merkle–Damgård hash function (`Impl/Pbkdf2/PPC64LE.lean`)
for SHA-512's parameters (`Impl/Sha512/PPC64LE/Md.lean`) and compression function: what its proof
needs of SHA-512 (`hashOk`), its constant time, which the kernel checks.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.PPC64LE.Sha512

open VG.PPC64LE

/-- `iterate`'s code. -/
abbrev code : Prog isa :=
  Impl.Pbkdf2.PPC64LE.iterate Impl.Sha512.PPC64LE.mdParams 64 "vg_sha512_compress" Impl.Sha512.PPC64LE.compress

theorem hashOk : HashOk Impl.Sha512.PPC64LE.mdParams 64 (8 * Spec.Hmac.sha512I.scratch) Spec.Hmac.sha512S
    Proof.Sha512.md Spec.Sha512.H0_512 where
  sizes := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  shape := Proof.Sha512.PPC64LE.Md.shape
  reloc m m' p q h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha512.md, Spec.Sha512.stateAt, Vector.getElem_ofFn]
    exact Hmac.Generic.Common.readW_reloc (n := 64) h (by omega_using [hj])
  lenOk := show _ < 2 ^ 64 by decide
  link := ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun m => (List.take_of_length_le (Nat.le_of_eq (Hmac.Generic.Common.finalHash_length _ m))).symm,
    by decide, by decide⟩

theorem fdepth : code.fdepth ≤ 2 := by
  rw [fdepth_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee.noFrames)]; decide

theorem pushFrames : VG.PPC64LE.pushFrames code = true :=
  pushFrames_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee.noFrames)

/-- `iterate`'s constant time, which the kernel checks. -/
theorem iterate_ct : ConstantTime isa (iterK Spec.Hmac.sha512S (8 * Spec.Hmac.sha512I.scratch)).pre
    (iterK Spec.Hmac.sha512S (8 * Spec.Hmac.sha512I.scratch)).pub code :=
  ct _ _ _ _ _ _ (by taint_decide)

end VG.Proof.Pbkdf2.PPC64LE.Sha512

end

end

/-!
# PBKDF2-HMAC-SHA-512 on PPC64LE: the whole derivation

`pbkdf2` over SHA-512's streaming functions, HMAC's `init` and `finalize` and
PBKDF2's `iterate` over a Merkle–Damgård hash function (`fnsOf`); the taint checks of its pieces, which the
kernel evaluates; and `pbkdf2` against the shared contracts of
`Spec.Hmac.sha512I`, with its working space as an argument (`scratch`) and in
a frame of its own (`pbkdf2`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Sha512

open VG.PPC64LE
open VG.Proof.Hmac.Stream.PPC64LE.Sha512 (ok)
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (sha512F pbkFrame)

/-- What the proofs need of them. -/
def okF : FnsOK sha512F :=
  okOf ok rfl Proof.Hmac.Stream.PPC64LE.Sha512.initAny Proof.Hmac.Stream.PPC64LE.Sha512.fin_ct
    (Pbkdf2.PPC64LE.correctG Pbkdf2.PPC64LE.Sha512.hashOk Proof.Sha512.PPC64LE.Md.callee 96)
    (Pbkdf2.PPC64LE.ctG Pbkdf2.PPC64LE.Sha512.iterate_ct 96) Pbkdf2.PPC64LE.Sha512.fdepth Pbkdf2.PPC64LE.Sha512.pushFrames
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)

theorem checks : Checks sha512F := by
  constructor <;> refine ⟨?_, ?_⟩
  taint_decide_all

theorem scratch : Verified PPC64LE.target sha512F.pbkdf2
    (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512I PPC64LE.abi (hmacFrame Spec.Hmac.sha512I + 144)) :=
  VG.Proof.Pbkdf2.Whole.PPC64LE.scratch okF checks rfl (by decide) (by
    inst_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract,
      Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512I, Spec.Hmac.sha512S, Spec.Hmac.sha512,
      hmacFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat (8 * Spec.Hmac.sha512I.pbkdf2Scratch))

theorem pbkdf2 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha512I) .r10 sha512F.pbkdf2)
    (Spec.Hmac.sha512I.pbkdf2Contract PPC64LE.abi (hmacFrame Spec.Hmac.sha512I + 144 + pbkFrame Spec.Hmac.sha512I)) :=
  framed scratch (by decide) (by
    inst_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.sha512I, Spec.Hmac.sha512S, Spec.Hmac.sha512, hmacFrame, pbkFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat0)

end VG.Proof.Pbkdf2.Whole.PPC64LE.Sha512

end

/-! ### `Pbkdf2.PPC64LE.Sha512_224`, which only this module used -/

section

/-!
# PBKDF2-HMAC-SHA-512/224 on PPC64LE: `iterate`

The iteration over a Merkle–Damgård hash function (`Impl/Pbkdf2/PPC64LE.lean`)
for SHA-512/224's parameters (`Impl/Sha512/PPC64LE/Md.lean`) and compression function: what its proof
needs of SHA-512/224 (`hashOk`), its constant time, which the kernel checks.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.PPC64LE.Sha512_224

open VG.PPC64LE

/-- `iterate`'s code. -/
abbrev code : Prog isa :=
  Impl.Pbkdf2.PPC64LE.iterate Impl.Sha512.PPC64LE.mdParams512_224 28 "vg_sha512_compress" Impl.Sha512.PPC64LE.compress

theorem hashOk : HashOk Impl.Sha512.PPC64LE.mdParams512_224 28 (8 * Spec.Hmac.sha512_224I.scratch) Spec.Hmac.sha512_224S
    Proof.Sha512.md Spec.Sha512.H0_512_224 where
  sizes := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  shape := Proof.Sha512.PPC64LE.Md.shape512_224
  reloc m m' p q h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha512.md, Spec.Sha512.stateAt, Vector.getElem_ofFn]
    exact Hmac.Generic.Common.readW_reloc (n := 64) h (by omega_using [hj])
  lenOk := show _ < 2 ^ 64 by decide
  link := ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ => rfl,
    by decide, by decide⟩

theorem fdepth : code.fdepth ≤ 2 := by
  rw [fdepth_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee512_224.noFrames)]; decide

theorem pushFrames : VG.PPC64LE.pushFrames code = true :=
  pushFrames_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee512_224.noFrames)

/-- `iterate`'s constant time, which the kernel checks. -/
theorem iterate_ct : ConstantTime isa (iterK Spec.Hmac.sha512_224S (8 * Spec.Hmac.sha512_224I.scratch)).pre
    (iterK Spec.Hmac.sha512_224S (8 * Spec.Hmac.sha512_224I.scratch)).pub code :=
  ct _ _ _ _ _ _ (by taint_decide)

end VG.Proof.Pbkdf2.PPC64LE.Sha512_224

end

end

/-!
# PBKDF2-HMAC-SHA-512/224 on PPC64LE: the whole derivation

`pbkdf2` over SHA-512/224's streaming functions, HMAC's `init` and `finalize` and
PBKDF2's `iterate` over a Merkle–Damgård hash function (`fnsOf`); the taint checks of its pieces, which the
kernel evaluates; and `pbkdf2` against the shared contracts of
`Spec.Hmac.sha512_224I`, with its working space as an argument (`scratch`) and in
a frame of its own (`pbkdf2`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Sha512_224

open VG.PPC64LE
open VG.Proof.Hmac.Stream.PPC64LE.Sha512_224 (ok)
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (sha512_224F pbkFrame)

/-- What the proofs need of them. -/
def okF : FnsOK sha512_224F :=
  okOf ok rfl Proof.Hmac.Stream.PPC64LE.Sha512_224.initAny Proof.Hmac.Stream.PPC64LE.Sha512_224.fin_ct
    (Pbkdf2.PPC64LE.correctG Pbkdf2.PPC64LE.Sha512_224.hashOk Proof.Sha512.PPC64LE.Md.callee512_224 96)
    (Pbkdf2.PPC64LE.ctG Pbkdf2.PPC64LE.Sha512_224.iterate_ct 96) Pbkdf2.PPC64LE.Sha512_224.fdepth Pbkdf2.PPC64LE.Sha512_224.pushFrames
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)

theorem checks : Checks sha512_224F := by
  constructor <;> refine ⟨?_, ?_⟩
  taint_decide_all

theorem scratch : Verified PPC64LE.target sha512_224F.pbkdf2
    (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512_224I PPC64LE.abi (hmacFrame Spec.Hmac.sha512_224I + 144)) :=
  VG.Proof.Pbkdf2.Whole.PPC64LE.scratch okF checks rfl (by decide) (by
    inst_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract,
      Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512_224I, Spec.Hmac.sha512_224S, Spec.Hmac.sha512_224,
      hmacFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat (8 * Spec.Hmac.sha512_224I.pbkdf2Scratch))

theorem pbkdf2 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha512_224I) .r10 sha512_224F.pbkdf2)
    (Spec.Hmac.sha512_224I.pbkdf2Contract PPC64LE.abi (hmacFrame Spec.Hmac.sha512_224I + 144 + pbkFrame Spec.Hmac.sha512_224I)) :=
  framed scratch (by decide) (by
    inst_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.sha512_224I, Spec.Hmac.sha512_224S, Spec.Hmac.sha512_224, hmacFrame, pbkFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat0)

end VG.Proof.Pbkdf2.Whole.PPC64LE.Sha512_224

end

/-! ### `Pbkdf2.PPC64LE.Sha512_256`, which only this module used -/

section

/-!
# PBKDF2-HMAC-SHA-512/256 on PPC64LE: `iterate`

The iteration over a Merkle–Damgård hash function (`Impl/Pbkdf2/PPC64LE.lean`)
for SHA-512/256's parameters (`Impl/Sha512/PPC64LE/Md.lean`) and compression function: what its proof
needs of SHA-512/256 (`hashOk`), its constant time, which the kernel checks.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.PPC64LE.Sha512_256

open VG.PPC64LE

/-- `iterate`'s code. -/
abbrev code : Prog isa :=
  Impl.Pbkdf2.PPC64LE.iterate Impl.Sha512.PPC64LE.mdParams512_256 32 "vg_sha512_compress" Impl.Sha512.PPC64LE.compress

theorem hashOk : HashOk Impl.Sha512.PPC64LE.mdParams512_256 32 (8 * Spec.Hmac.sha512_256I.scratch) Spec.Hmac.sha512_256S
    Proof.Sha512.md Spec.Sha512.H0_512_256 where
  sizes := ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  shape := Proof.Sha512.PPC64LE.Md.shape512_256
  reloc m m' p q h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha512.md, Spec.Sha512.stateAt, Vector.getElem_ofFn]
    exact Hmac.Generic.Common.readW_reloc (n := 64) h (by omega_using [hj])
  lenOk := show _ < 2 ^ 64 by decide
  link := ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ => rfl,
    by decide, by decide⟩

theorem fdepth : code.fdepth ≤ 2 := by
  rw [fdepth_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee512_256.noFrames)]; decide

theorem pushFrames : VG.PPC64LE.pushFrames code = true :=
  pushFrames_of_noFrames (iterate_noFrames _ _ _ Proof.Sha512.PPC64LE.Md.callee512_256.noFrames)

/-- `iterate`'s constant time, which the kernel checks. -/
theorem iterate_ct : ConstantTime isa (iterK Spec.Hmac.sha512_256S (8 * Spec.Hmac.sha512_256I.scratch)).pre
    (iterK Spec.Hmac.sha512_256S (8 * Spec.Hmac.sha512_256I.scratch)).pub code :=
  ct _ _ _ _ _ _ (by taint_decide)

end VG.Proof.Pbkdf2.PPC64LE.Sha512_256

end

end

/-!
# PBKDF2-HMAC-SHA-512/256 on PPC64LE: the whole derivation

`pbkdf2` over SHA-512/256's streaming functions, HMAC's `init` and `finalize` and
PBKDF2's `iterate` over a Merkle–Damgård hash function (`fnsOf`); the taint checks of its pieces, which the
kernel evaluates; and `pbkdf2` against the shared contracts of
`Spec.Hmac.sha512_256I`, with its working space as an argument (`scratch`) and in
a frame of its own (`pbkdf2`).
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Sha512_256

open VG.PPC64LE
open VG.Proof.Hmac.Stream.PPC64LE.Sha512_256 (ok)
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (sha512_256F pbkFrame)

/-- What the proofs need of them. -/
def okF : FnsOK sha512_256F :=
  okOf ok rfl Proof.Hmac.Stream.PPC64LE.Sha512_256.initAny Proof.Hmac.Stream.PPC64LE.Sha512_256.fin_ct
    (Pbkdf2.PPC64LE.correctG Pbkdf2.PPC64LE.Sha512_256.hashOk Proof.Sha512.PPC64LE.Md.callee512_256 96)
    (Pbkdf2.PPC64LE.ctG Pbkdf2.PPC64LE.Sha512_256.iterate_ct 96) Pbkdf2.PPC64LE.Sha512_256.fdepth Pbkdf2.PPC64LE.Sha512_256.pushFrames
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)

theorem checks : Checks sha512_256F := by
  constructor <;> refine ⟨?_, ?_⟩
  taint_decide_all

theorem scratch : Verified PPC64LE.target sha512_256F.pbkdf2
    (Proof.Pbkdf2.Instance.pbkdf2ScratchContract Spec.Hmac.sha512_256I PPC64LE.abi (hmacFrame Spec.Hmac.sha512_256I + 144)) :=
  VG.Proof.Pbkdf2.Whole.PPC64LE.scratch okF checks rfl (by decide) (by
    inst_sat [Proof.Pbkdf2.Instance.pbkdf2ScratchContract, Proof.Pbkdf2.pbkdf2ScratchContract,
      Proof.Pbkdf2.pbkdf2ScratchSig, Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.Instance.pbkdf2Scratch, Spec.Hmac.sha512_256I, Spec.Hmac.sha512_256S, Spec.Hmac.sha512_256,
      hmacFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat (8 * Spec.Hmac.sha512_256I.pbkdf2Scratch))

theorem pbkdf2 : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha512_256I) .r10 sha512_256F.pbkdf2)
    (Spec.Hmac.sha512_256I.pbkdf2Contract PPC64LE.abi (hmacFrame Spec.Hmac.sha512_256I + 144 + pbkFrame Spec.Hmac.sha512_256I)) :=
  framed scratch (by decide) (by
    inst_sat [Spec.Hmac.Instance.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Contract, Spec.Pbkdf2.pbkdf2Sig,
      Spec.Pbkdf2.pbkdf2Pre, Spec.Hmac.sha512_256I, Spec.Hmac.sha512_256S, Spec.Hmac.sha512_256, hmacFrame, pbkFrame, PPC64LE.abi, PPC64LE.argRegs]
      using pbkSat0)

end VG.Proof.Pbkdf2.Whole.PPC64LE.Sha512_256

end

/-!
# PBKDF2 on PPC64LE, without secret residue

Each hash's PBKDF2 as emitted (`Impl/Hmac/Stream/PPC64LE/Fn.lean`), followed
by its cleanup (`Impl.Scrub.PPC64LE.scrubAll`, `PPC64LE.Scrub.verifiedScrubbedAll`),
which clears the volatile registers and the stack its frames used: `pbkdf2` keeps its working space in a frame it does
not wipe itself (`withStackScratch`), and calls HMAC's `init` and
`finalize`, PBKDF2's `iterate` and the hash's functions, which push frames
of their own. Its postcondition reads the memory on return only within
`out`, as on RISC-V (`Proof/Pbkdf2/Whole/RISCV64/Scrub.lean`).

What the cleanup needs of the code (`scrubSide`) is proved for each, by the
kernel's evaluation of it (`lit_decide`) when this module is built.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Whole.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub
open VG.Impl.Hmac.Stream.PPC64LE (hmacFrame)
open VG.Impl.Pbkdf2.Whole.PPC64LE (md5F sha1F sha224F sha256F sha384F sha512F sha512_224F sha512_256F
  pbkFrame)

/-- PBKDF2's postcondition reads the memory on return only within `out`, the
derived key's bytes. -/
theorem pbkdf2Out (I : Spec.Hmac.Instance) (stack : Nat) :
    PostOut (I.pbkdf2Contract abi stack) (Spec.Pbkdf2.pbkdf2Sig.retBits 64) := by
  unfold Spec.Hmac.Instance.pbkdf2Contract Spec.Pbkdf2.pbkdf2Contract
  exact postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨pw, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pwLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨salt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨saltLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨c, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Pbkdf2.pbkdf2Sig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
    have ho : ∀ i < outLen.toNat, m₂ (out + BitVec.ofNat 64 i) = m₁ (out + BitVec.ofNat 64 i) :=
      fun i hi => (hb.2.2 _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))).symm
    change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 32,
      ArgWord.addr, ArgWord.int 64] (Spec.Pbkdf2.pbkdf2Post I.S 64) _ m m₁ r at h
    change Curry.apply [ArgWord.addr, ArgWord.int 64, ArgWord.addr, ArgWord.int 64, ArgWord.int 32,
      ArgWord.addr, ArgWord.int 64] (Spec.Pbkdf2.pbkdf2Post I.S 64) _ m m₂ r
    dsimp only [Curry.apply, Spec.Pbkdf2.pbkdf2Post, ArgWord.ofRaw] at h ⊢
    rw [Sha256.Stream.bytesAt_congr fun i hi => ho i (by
      rw [BitVec.toNat_setWidth] at hi; have := Nat.mod_le outLen.toNat (2 ^ 64); omega_using [hi])]
    exact h

/-- `vg_pbkdf2_hmac_md5` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.md5`) meets its
contract in constant time and returns without secret residue. -/
theorem md5_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.md5
      (Spec.Hmac.md5I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.md5I + 144 + pbkFrame Spec.Hmac.md5I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.md5I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.md5I) .r10 md5F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Md5.pbkdf2 }
    1616 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (pbkdf2Out Spec.Hmac.md5I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

/-- `vg_pbkdf2_hmac_sha1` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.sha1`) meets its
contract in constant time and returns without secret residue. -/
theorem sha1_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.sha1
      (Spec.Hmac.sha1I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.sha1I + 144 + pbkFrame Spec.Hmac.sha1I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.sha1I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha1I) .r10 sha1F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Sha1.pbkdf2 }
    1776 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (pbkdf2Out Spec.Hmac.sha1I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

/-- `vg_pbkdf2_hmac_sha224` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.sha224`) meets its
contract in constant time and returns without secret residue. -/
theorem sha224_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.sha224
      (Spec.Hmac.sha224I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.sha224I + 144 + pbkFrame Spec.Hmac.sha224I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.sha224I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha224I) .r10 sha224F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Sha224.pbkdf2 }
    2640 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (pbkdf2Out Spec.Hmac.sha224I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

/-- `vg_pbkdf2_hmac_sha256` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.sha256`) meets its
contract in constant time and returns without secret residue. -/
theorem sha256_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.sha256
      (Spec.Hmac.sha256I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.sha256I + 144 + pbkFrame Spec.Hmac.sha256I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.sha256I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha256I) .r10 sha256F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Sha256.pbkdf2 }
    2640 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (pbkdf2Out Spec.Hmac.sha256I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

/-- `vg_pbkdf2_hmac_sha384` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.sha384`) meets its
contract in constant time and returns without secret residue. -/
theorem sha384_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.sha384
      (Spec.Hmac.sha384I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.sha384I + 144 + pbkFrame Spec.Hmac.sha384I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.sha384I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha384I) .r10 sha384F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Sha384.pbkdf2 }
    5488 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (pbkdf2Out Spec.Hmac.sha384I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

/-- `vg_pbkdf2_hmac_sha512` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.sha512`) meets its
contract in constant time and returns without secret residue. -/
theorem sha512_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.sha512
      (Spec.Hmac.sha512I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.sha512I + 144 + pbkFrame Spec.Hmac.sha512I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.sha512I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha512I) .r10 sha512F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Sha512.pbkdf2 }
    5488 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (pbkdf2Out Spec.Hmac.sha512I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

/-- `vg_pbkdf2_hmac_sha512_224` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.sha512_224`) meets its
contract in constant time and returns without secret residue. -/
theorem sha512_224_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.sha512_224
      (Spec.Hmac.sha512_224I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.sha512_224I + 144 + pbkFrame Spec.Hmac.sha512_224I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.sha512_224I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha512_224I) .r10 sha512_224F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Sha512_224.pbkdf2 }
    5488 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (pbkdf2Out Spec.Hmac.sha512_224I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

/-- `vg_pbkdf2_hmac_sha512_256` as emitted (`Impl.Pbkdf2.Whole.PPC64LE.Fn.sha512_256`) meets its
contract in constant time and returns without secret residue. -/
theorem sha512_256_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Pbkdf2.Whole.PPC64LE.Fn.sha512_256
      (Spec.Hmac.sha512_256I.pbkdf2Contract PPC64LE.abi
        (hmacFrame Spec.Hmac.sha512_256I + 144 + pbkFrame Spec.Hmac.sha512_256I + 56)) 0 :=
  framedScrubbedAll (api := Spec.Hmac.sha512_256I.pbkdf2Api) {
      code := Impl.StackScratch.PPC64LE.withStackScratch (pbkFrame Spec.Hmac.sha512_256I) .r10 sha512_256F.pbkdf2
      verified := Proof.Pbkdf2.Whole.PPC64LE.Sha512_256.pbkdf2 }
    5488 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], []⟩
    (pbkdf2Out Spec.Hmac.sha512_256I _)
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat [0, 0, 0, 0, 16])

end VG.Proof.Pbkdf2.Whole.PPC64LE.Scrub
