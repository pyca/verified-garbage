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
