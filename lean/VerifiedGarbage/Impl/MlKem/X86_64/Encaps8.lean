module

public import VerifiedGarbage.Impl.MlKem.X86_64.Encaps16

/-!
# ML-KEM on x86-64: encapsulation hashing the key, with eight Keccak states

`kemEncaps8 K c b` is `kemEncaps16 K c p b` (`Encaps16.lean`) for `k = 4`, with the
functions of eight Keccak states (`Sample8.lean`):
entries 0 to 6 of `Â` with eight states, of which the last absorbs the first three
blocks of `pad(ek)`, and the others three at a time with the fragment `b`
(`Callee4.batchH16`), which absorbs the next three blocks. So it takes three
permutations of eight states and nine of four, rather than 15 of four. (For `k = 3`,
`ek`'s nine blocks take as many permutations as the matrix's nine entries.)
The sponge's state stays in one place: where `b` and `squeezeJ8` have it in a
working space (`kJ`) that starts 9664 bytes after the first.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- `Sample8.squeezeJ8` of the working spaces `sc oz` and `sc (oz + 8192)`, with the sponge at `sc os`. -/
def squeezeJ16 (oz os : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc oz) ++ lea .rsi (sc (oz + 8192)) ++ lea .rdx (sc os)))
    (.call "vg_mlkem16_sample8_squeeze_j_avx512" Sample8.squeezeJ8)

namespace Encaps8

open Encaps16 (oHS hzero hblk)

variable (K : Kem16)

/-- The layout with the working space of `b`, whose sponge is past the two of the
functions of eight states. -/
def kJ : Kem16 := { K with oW := K.oW + 9664 }

/-- The seeds of entries `e` to `e + 7`. -/
def seeds (e : Nat) : Prog isa := seqR (fun i => seedAt .ymm i ((e + i) / K.L.k) ((e + i) % K.L.k)) 0 8

/-- Entries `e` to `e + 6` of `Â`, and the sponge's next three blocks. -/
def seven (e : Nat) (c : Bool := false) : Prog isa :=
  .seq (seeds K e) (.seq (start16 0 (sc (K.oA + 512 * e)) K.oW) (.seq (start16 136 (sc (K.oA + 512 * (e + 4))) (K.oW + 8192))
    (.seq (squeezeJ16 K.oW (oHS (kJ K)))
      (.seq (fin16 0 (sc (K.oA + 512 * e)) K.oW c) (fin3At 136 (sc (K.oA + 512 * (e + 4))) (K.oW + 8192) c)))))

/-- Entries `e` to `e + 2` of `Â`, and the sponge's next three blocks. (The fourth seed, whose state absorbs them, stays
another entry's.) -/
def three (n : String) (b : Prog isa) (e : Nat) : Prog isa :=
  .seq (seqR (fun i => seedAt .ymm i ((e + i) / K.L.k) ((e + i) % K.L.k)) 0 3) (Encaps.sampleHAt n b (Top16.aP K e) (sc (kJ K).oW))

/-- `ρ` to `SB`, `Â` and `H(ek)` to `H`. -/
def mat (n : String) (b : Prog isa) (c : Bool := false) : Prog isa :=
  .seq (copyV (sc oSB) (.r14, 384 * K.L.k) 32) (.seq (.block (hzero (kJ K))) (.seq (hblk (kJ K) 0) (.seq (seven K 0 c)
    (.seq (seqR (fun i => .seq (hblk (kJ K) (i + 1)) (three K n b (7 + 3 * i))) 0 3) (copyV (sc oH) (sc (oHS (kJ K))) 32)))))

end Encaps8

/-- The encapsulation of the parameter set of `K`, hashing the key, with eight Keccak states, with the fragment `b`
of the implementation `c`. -/
def kemEncaps8 (K : Kem16) (c : Callee4) (b : Prog isa) : Prog isa :=
  .seq (.block Encaps.pro) (.seq (EncapsH.mCopy .rsi) (.seq (Encaps8.mat K c.hashName b c.cmp)
    (.seq (EncapsH.hashes c.keccak) (.seq (ifOk (Top16.encRest K c (.r14, 0) (.r13, 0)))
      (.seq (copyV (.r12, 0) (sc oG) 32) (.block topEpi))))))

/-- The encapsulation of an implementation with a 16-bit sampler `p` and a
fragment `b` sampling 16-bit polynomials: with eight Keccak states for `k = 4`, if
it has their functions (`Callee4.s8`), with four otherwise. -/
def kemEncapsE (K : Kem16) (c : Callee4) (p : String × Prog isa) (b : Prog isa) : Prog isa :=
  if K.L.k = 4 ∧ c.s8 = true then kemEncaps8 K c b else kemEncaps16 K c p b

/-- The encapsulation (hashing the key) of an implementation of
`vg_mlkem_sample_ntt4`: with 16-bit polynomials if it has a 16-bit sampler
and a fragment sampling them (`Callee4.s16`, `Callee4.batchH16`), with
polynomials of `u32`s otherwise. -/
def kemEncapsSel (K : Kem16) (c : Callee4) : Prog isa :=
  match c.s16, c.batchH16 with
  | some p, some b => kemEncapsE K c p b
  | _, _ => kemEncaps K.L c

/-- `vg_mlkem768_encaps`. -/
abbrev encaps (c : Callee4) : Prog isa := kemEncapsSel kem768w c

end VG.Impl.MlKem.X86_64
