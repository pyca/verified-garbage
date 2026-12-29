module

public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubCall
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Md5
public import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha1
public import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha224
public import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha256
public import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha512_256
public import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha512
import VerifiedGarbage.Proof.Framework.LitHidden
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
import VerifiedGarbage.Proof.Sha512.RISCV64.Lit

/-!
# What callers' cleanups need of the streaming hash functions on RISC-V

`StreamSide H`: each streaming function of `H` uses at most `H.F` bytes of
stack, calls nothing indirectly and leaves the frame pointer
(`RISCV64.Scrub.calleeSide`). The kernel evaluates it once, of every hash
function together (`streams`). The code that calls them (HMAC's `init` and
`finalize`, here; the RSA paddings) is evaluated with nothing in their place
(`stub`) and filled with them (`RISCV64.Scrub.Fill`).
-/

@[expose] public section

namespace VG.Proof.Hmac.Stream.RISCV64

open VG VG.RISCV64 VG.RISCV64.Scrub
open VG.Impl.Hmac.Stream.RISCV64 (Hash)

structure StreamSide (H : Hash) : Prop where
  init : calleeSide H.initC H.F = true
  upd : calleeSide H.updC H.F = true
  fin : calleeSide H.finC H.F = true

structure Streams : Prop where
  md5 : StreamSide Md5.hash
  sha1 : StreamSide Sha1.hash
  sha224 : StreamSide Sha256Family.hash224
  sha256 : StreamSide Sha256Family.hash256
  sha384 : StreamSide Sha384.hash
  sha512 : StreamSide Sha512.hash
  sha512_224 : StreamSide Sha512_224.hash
  sha512_256 : StreamSide Sha512_256.hash

theorem streams : Streams := by lit_decide_all

/-- `H` with nothing in the place of its streaming functions. -/
def stub (H : Hash) : Hash := { H with initC := .block [], updC := .block [], finC := .block [] }

theorem init_fill {H : Hash} (h : StreamSide H) : Fill H.F [] (stub H).init H.init := by
  have h1 := h.init
  have h2 := h.upd
  have h3 := h.fin
  fill_calls

theorem finalize_fill {H : Hash} (h : StreamSide H) : Fill H.F [] (stub H).finalize H.finalize := by
  have h1 := h.init
  have h2 := h.upd
  have h3 := h.fin
  fill_calls

/-- What a caller's cleanup needs of filled code, from the code with nothing in its places. -/
theorem calleeSide_of_fill {n m k : Nat} {a b : Prog isa} (hf : Fill n [] a b) (ha : calleeSide a m = true)
    (hk : m + n ≤ k) : calleeSide b k = true := by
  obtain ⟨hd, hi, hp⟩ := of_calleeSide ha
  refine calleeSide_of (Nat.le_trans hf.depth_le (Nat.le_trans (Nat.add_le_add_right hd n) hk))
    (List.eq_nil_iff_forall_not_mem.mpr fun f h => ?_) (hf.noFp hp)
  rcases hf.inames_sub f h with h | h
  · rw [hi] at h; exact absurd h List.not_mem_nil
  · exact absurd h List.not_mem_nil

theorem init_noFp {H : Hash} (h : StreamSide H) (hs : noFp (stub H).init = true) : noFp H.init = true :=
  (init_fill h).noFp hs

theorem finalize_scrubSide {H : Hash} (h : StreamSide H) (hs : scrubSide (stub H).finalize H.fbytes 0 [] = true)
    (hW : H.fbytes + H.F < 2 ^ 64 ∧ (H.fbytes + H.F) % 16 = 0) :
    scrubSide H.finalize (H.fbytes + H.F) 0 [] = true :=
  scrubSide_of_fill (finalize_fill h) hs (fun _ h => h) (fun _ h => absurd h List.not_mem_nil) ⟨Nat.le_refl _, hW⟩

end VG.Proof.Hmac.Stream.RISCV64
