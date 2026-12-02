module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.CT
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Lit
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyLoop
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.CT
meta import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Lit
meta import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyLoop
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PreG
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchR.OnePass
import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Copy
import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PreG
meta import VerifiedGarbage.Proof.Gcm.X86_64.StitchR.OnePass
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Copy
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec

/-! ### `AesGcm.X86_64.Split.PrefixN`, which this module and modules that import it used -/

section

/-!
# AES-GCM `seal_split` on x86-64: the whole groups in one pass

Untrusted: everything here is checked by Lean. For the texts `nTest` takes
(`1 ≤ ⌊sl / 256⌋ < ⌊n / 256⌋`), `prefixN` copies the bytes of `src` after its
last whole group to `dst` (the gathering's `copy`), and encrypts and absorbs
the `16 ⌊sl / 256⌋` blocks at `src` and then the `16 ⌊n / 256⌋` of the data
after them at `dst` by one loop `encN` (`StitchR.encN` or
`StitchZHTo.encN`, any meeting `EncNOk`, proven from the permissions it
needs, `regionModel.wp_narrow`): the first `256 ⌊n / 256⌋` bytes of the
plaintext, and the data from them on kept (`PPostG`). Other texts take
`prefix` (`prefixNOk`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

variable {np : Nat} {hpn : 8 ≤ np ∧ np ≤ 24}

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn)
open VG.Spec.Aes (bytesAt)

/-- A loop that encrypts and absorbs the `nb` blocks at `src` and then the
blocks at `dst` after them, `N` in all (`StitchR.NPost`), from a state that
the out-of-place loops could start from (`SPreTo`) with what `StitchR.NPre`
adds. -/
def EncNOk (np : Nat) (hpn : 8 ≤ np ∧ np ≤ 24) (c : Prog isa) : Prop :=
  ∀ {s₀ : State} {N : Nat}, Gcm.X86_64.Stitch.SPreTo (CtxMode.preparedN np hpn) s₀ → Gcm.X86_64.Stitch.nb s₀ % 16 = 0 →
    Gcm.X86_64.StitchR.NPre (CtxMode.preparedN np hpn) s₀ N → WP isa c s₀ (Gcm.X86_64.StitchR.NPost s₀ N)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)
open VG.Proof.Gcm (Ctr xorKs)

theorem shr8shl8 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a >>> 8 <<< 8 = BitVec.ofNat 64 (256 * (a / 256)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_ofNat_of_lt ha, toNat_ofNat_of_lt (by omega_arith),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega_arith)]
  omega_arith

end VG.Proof.AesGcm.X86_64.Split

end

end

/-!
# AES-GCM `seal_split` on x86-64: `prefixN` in constant time

Untrusted: everything here is checked by Lean. Two runs from states with the
same public values take the same branch of `nTest` (on the lengths); on the
path in one pass, each block is checked by the taint analysis from the
registers that hold the same values in both (`W`, then the copy's
arguments, then the loop's, as `NA`–`NC` give them), and the loop
(`encN`, from its literal) addresses memory from its arguments
alone; the other path is `prefix`'s (`prefixNRel`).
-/

@[expose] public section
