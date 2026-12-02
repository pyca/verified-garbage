module

public import VerifiedGarbage.Spec.Gcm.Contract

/-!
# AES-GCM: the contracts of its internal functions

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.

`vg_aes_ctr32` XORs AES counter-mode keystream (with GCM's `inc₃₂`) into
whole blocks in place, from a key schedule that `vg_aes_expand_key`
(`VG.Spec.Aes.expandKeyContract`) wrote: the block-cipher work of AES-GCM
and of the modes built on AES. With a zero block it computes
`H = CIPH_K(0¹²⁸)`, and with `S` it computes the unmasked tag
`S ⊕ CIPH_K(J₀)`. It takes a `scratch` buffer of working space, sized for
the target that needs the most.

`vg_ghash` continues `GHASH_H` over whole blocks, with a `scratch` buffer of
working space, sized for the target that needs the most.
-/

@[expose] public section

namespace VG.Proof.Gcm

open VG.Spec VG.Spec.Gcm

/-- `cryptBlocksSig` with `words` words of `scratch`, for a target whose
code needs less working space than the most any target needs. -/
def cryptBlocksSigOf (words : Nat) : Sig where
  params := [("ctx", .array false .u64 32), ("rounds", .int .usize true),
    ("counter", .array true .u8 16), ("y", .array true .u8 16),
    ("data", .slice true (.array .u8 16) "n"), ("scratch", .array true .u64 words)]

/-- `encryptBlocksContract` with `words` words of `scratch`. -/
def encryptBlocksContractOf {M : ISA} (A : Abi M) (words : Nat) (stack : Nat := 0) : Contract M :=
  (cryptBlocksSigOf words).contract A
    (pre := fun _ctx rounds _counter _y _data _n _scratch _ =>
      rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14)
    (post := fun ctx rounds counter y data n _scratch m m' _ =>
      let c := ctr32 (ctxCiph m ctx rounds.toNat) (blockAt m counter) (blocksAt m data n.toNat)
      blocksAt m' data n.toNat = c ∧
        blockAt m' counter = Nat.repeat inc32 n.toNat (blockAt m counter) ∧
        blockAt m' y = ghashFrom (ctxH m ctx) (blockAt m y) c)
    (stack := stack)

end VG.Proof.Gcm
