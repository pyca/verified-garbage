module

public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# Returning without secret residue (64-bit little-endian PowerPC)

A function leaves nothing secret where its Rust caller cannot clear it
(`PPC64LE.NoResidue`): the stack below the stack pointer, and the volatile
registers (ELFv2 ABI §2.2.2.1, Table 2.21).

* Code that uses the stack is followed by a call of the shared
  `vg_clear_all`, which zeroes as many bytes as its caller says and every
  volatile register (`scrubAllShared`, `Impl/Scrub/PPC64LE/ClearAll.lean`), or,
  in a few functions whose time that shows in, by the same written out
  (`scrubAllInline`, `Impl/Scrub/PPC64LE/Inline.lean`).
* Code that leaves nothing on the stack is followed by the clearing of the
  registers `cl` names (`scrubAll retBits cl c`): `r0` and others of
  `r4`–`r12` with `li r, 0`, the bits of `r3`, the result, above its
  `retBits` low ones, `XER`'s carry bit CA with `addc r0, r0, r0` (of zeros,
  which carries nothing), vector registers of `v0`–`v19` with
  `vxor v, v, v`, and vector-scalar registers of `vs0`–`vs13` with
  `xxlxor vs, vs, vs`.

A register the code never writes holds on return what it held on entry, so
it needs no clearing: the proofs check that `cl` names every volatile
register the code may write (`Clear.Keeps`,
`Proof/Framework/PPC64LE/Writes.lean`). `Clear.all` names all of them.

The model has no other register a function may change (see
`TCB/PPC64LE/Residue.lean`).
-/

@[expose] public section

namespace VG.Impl.Scrub.PPC64LE

open VG.PPC64LE

/-- `li r, 0`. -/
def zeroR (r : Reg) : Instr := .li r 0

/-- `vxor v, v, v`. -/
def zeroV (v : VReg) : Instr := .vop (.logic .xor v v v)

/-- `xxlxor vs, vs, vs`. -/
def zeroF (f : FReg) : Instr := .xxlogic .xor (.f f) (.f f) (.f f)

/-- The volatile registers but `r0` and `r3`. -/
def scratchRegs : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]

/-- The vector registers, all volatile. -/
def vregs : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9,
   .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19]

/-- The vector-scalar registers `vs0`–`vs13`, all volatile. -/
def fregs : List FReg :=
  [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12, .vs13]

/-- Clear the bits of `r3` above a result of `retBits` bits: all of them
(`li`), or, for a narrower result, by a shift left then right of the same
amount. -/
def retFix (retBits : Nat) : List Instr :=
  if retBits = 0 then [zeroR .r3]
  else if retBits < 64 then [.lsl .r3 .r3 (64 - retBits), .lsr .d .r3 .r3 (64 - retBits)]
  else []

/-- `std r0, 8k(r12)` for `k` from `k₀` to `k₀ + n - 1`. -/
def stores (k₀ : Nat) : Nat → List Instr
  | 0 => []
  | n + 1 => .store .d .r0 .r12 (8 * k₀) :: stores (k₀ + 1) n

/-- `addi r12, r12, 128; dcbz r12, r0`, `k` times: from `r12 = q`, the
128-byte blocks holding `q + 128`, …, `q + 128 k` zeroed (`r0` zero). -/
def zeroBlocks : Nat → List Instr
  | 0 => []
  | k + 1 => .addi .r12 .r12 128 :: .dcbz .r12 .r0 :: zeroBlocks k

/-- Zero the `n` bytes (a multiple of 8) at `r12`, with `r0` zero: by `std`s
for fewer than 512 bytes, or by `std`s of the first 128 bytes, the `dcbz`s
of `zeroBlocks` for as long as the block ends within the `n` bytes, and
`std`s from the last `r12` to the end (see the module docs). -/
def zeroRegion (n : Nat) : List Instr :=
  if n < 512 then stores 0 (n / 8)
  else stores 0 16 ++ zeroBlocks ((n - 128) / 128) ++ stores 0 ((n - 128 * ((n - 128) / 128)) / 8)

/-- Which of the volatile registers the clearing clears: `r0` (first, as
the zero `addc` adds; so it must be when there is CA to clear), the bits of
`r3` above the result's, the scratch registers `gs` (of `scratchRegs`), CA,
the vector registers `vs`, and the vector-scalar registers `fs` of
`vs0`–`vs13`. -/
structure Clear where
  r0 : Bool
  r3 : Bool
  gs : List Reg
  ca : Bool
  vs : List VReg
  fs : List FReg

/-- Every volatile register. -/
def Clear.all : Clear := ⟨true, true, scratchRegs, true, vregs, fregs⟩

/-- The clearing: `r0` zeroed, then the result's upper bits, the scratch
registers, CA, the vector registers and the vector-scalar registers, as `cl`
says. -/
def scrubTail (retBits : Nat) (cl : Clear) : Prog isa :=
  .seq (.block (if cl.r0 then [zeroR .r0] else [])) (.seq
    (.block (if cl.r3 then retFix retBits else []))
    (.seq (.block (cl.gs.map zeroR))
      (.seq (.block ((if cl.ca then [.addc .r0 .r0 .r0] else []) ++ cl.vs.map zeroV))
        (.block (cl.fs.map zeroF)))))

/-- `c`, then the clearing of the registers `cl` names. -/
def scrubAll (retBits : Nat) (cl : Clear) (c : Prog isa) : Prog isa :=
  .seq c (scrubTail retBits cl)

end VG.Impl.Scrub.PPC64LE
