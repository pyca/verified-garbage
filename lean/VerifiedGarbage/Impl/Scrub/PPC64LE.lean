module

public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# Returning without secret residue (64-bit little-endian PowerPC)

`scrubAll retBits depth cl c` runs `c`, then clears everything `c` may have left
where its Rust caller cannot clear it (`PPC64LE.NoResidue`), as
`Impl/Scrub/X86_64.lean` and `Impl/Scrub/RISCV64.lean` do:

* the stack below the stack pointer that `c`'s frames may have written: of
  the `depth` bytes its frames use at most, all but the bottom 32 (a frame's
  region starts 32 bytes above its stack pointer, past the header of the
  ELFv2 minimum frame, which no frame makes writable: see `push` in
  `TCB/PPC64LE/Isa.lean`). The clearing's own frames have such headers too,
  so it wipes the stack in nested levels of the sizes `cs` (`wipe`): at every
  level but the last, a frame of `c + 32` bytes, whose region is the `c`
  bytes below the stack pointer, where the header of the next level's
  frame will be, then a frame of `c` bytes, inside which the next levels run;
  the last level is one frame of `c` bytes, whose header is the bottom 32
  bytes. Each frame's region is zeroed from its base, `r12` (`addi r12, r1,
  32`), with `r0` zero (`zeroRegion`): a region of fewer than 512 bytes by
  `std r0, 8k(r12)`; a larger one by `std`s of its first 128 bytes, then
  `addi r12, r12, 128; dcbz r12, r0`, each zeroing the 128-byte block that
  holds `r12` (`dcbz`, `TCB/PPC64LE/Isa.lean`), for as long as that block
  ends within the region, then `std`s from the last `r12` to the region's
  end. Whatever the region's alignment, the blocks are consecutive, start
  within the first 128 bytes and end past the last `r12`, so together they
  zero the whole region, and no block reaches outside it;
* of the volatile registers (ELFv2 ABI §2.2.2.1, Table 2.21), those `cl`
  names (`Clear`): `r0` and others of `r4`–`r12` with `li r, 0`, the bits of
  `r3`, the result, above its `retBits` low ones, `XER`'s carry bit CA with
  `addc r0, r0, r0` (of zeros, which carries nothing), vector registers
  of `v0`–`v19` with `vxor v, v, v`, and vector-scalar registers of
  `vs0`–`vs13` with `xxlxor vs, vs, vs`.

A register the code never writes holds on return what it held on entry, so
it needs no clearing: `Proof/Framework/PPC64LE/Writes.lean` computes, from
the code, which registers it may write (`Clear.of`), and `Clear.all` clears
every volatile register.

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

/-- A pass of `zeroBlocksL`'s loop: the next 128-byte block zeroed (as
`zeroBlocks` zeroes it), and the passes left, in `r11`, one fewer. -/
def blockPass : List Instr := [.addi .r12 .r12 128, .dcbz .r12 .r0, .subi .r11 .r11 1]

/-- A pass of `storesL`'s loop: the 64 bytes at `r12` zeroed with `r0`, then
`r12` past them, and the passes left, in `r11`, one fewer. -/
def storePass : List Instr := stores 0 8 ++ [.addi .r12 .r12 64, .subi .r11 .r11 1]

/-- The fewest bytes a region has that `zeroRegionL` zeroes with loops. -/
def loopMin : Nat := 128

/-- `zeroRegion n`, but from `loopMin` bytes with loops, counted in `r11`,
which they leave zero: below 512 bytes, 64 bytes a pass of `storePass`,
then the doublewords left; from 512, the `dcbz`s of `zeroBlocks` as passes
of `blockPass`. -/
def zeroRegionL (n : Nat) : Prog isa :=
  if n < loopMin then .block (stores 0 (n / 8))
  else if n < 512 then
    .seq (.block [.li .r11 (n / 64)]) (.seq (.loop (.block storePass) (.nonzero .d .r11)) (.block (stores 0 (n % 64 / 8))))
  else
    .seq (.block (stores 0 16 ++ [.li .r11 ((n - 128) / 128)]))
      (.seq (.loop (.block blockPass) (.nonzero .d .r11))
        (.block (stores 0 ((n - 128 * ((n - 128) / 128)) / 8))))

/-- Whether the wipe of the levels `cs` may loop (in a region of
`loopMin` bytes or more), and so writes `r11`, which the clearing then
zeroes. -/
def wipeLoops (cs : List Nat) : Bool := cs.any (loopMin ≤ ·)

/-- A frame of `b` bytes whose region, the `b - 32` bytes below the stack
pointer, it zeroes. -/
def wipeFrame (b : Nat) : Prog isa :=
  .frame (.alloc b) (.seq (.block [.addSp .r12 32]) (zeroRegionL (b - 32))) (.free b)

/-- Zero the stack below `r1` in levels of the sizes `cs` (see the module
docs). -/
def wipe : List Nat → Prog isa
  | [] => .block []
  | [c] => wipeFrame c
  | c :: c' :: cs => .seq (wipeFrame (c + 32)) (.frame (.alloc c) (wipe (c' :: cs)) (.free c))

/-- Levels summing to `n`, at most `fuel` of them: each at most 4048 bytes
(so that the frame of 32 bytes more is less than 4096), and each but the
first at least 64 (so that it zeroes the header the level above left). -/
def chunksAux : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 =>
    if n + 1 ≤ 4048 then [n + 1]
    else if 4032 + 64 ≤ n + 1 then 4032 :: chunksAux f (n + 1 - 4032)
    else 3968 :: chunksAux f (n + 1 - 3968)

def chunks (n : Nat) : List Nat := chunksAux (n / 3968 + 1) n

/-- Which of the volatile registers the clearing clears: `r0` (first, as
the zero the wipe stores and `addc` adds; so it must be when there are
levels or CA to clear), the bits of `r3` above the result's, the scratch
registers `gs` (of `scratchRegs`; `r12` when there are levels, which the wipe
writes), CA, the vector registers `vs`, and the vector-scalar registers
`fs` of `vs0`–`vs13`. -/
structure Clear where
  r0 : Bool
  r3 : Bool
  gs : List Reg
  ca : Bool
  vs : List VReg
  fs : List FReg

/-- Every volatile register. -/
def Clear.all : Clear := ⟨true, true, scratchRegs, true, vregs, fregs⟩

/-- The clearing: `r0` zeroed, the stack in levels of the sizes `cs`, then
the result's upper bits, the scratch registers, CA, the vector registers
and the vector-scalar registers, as `cl` says. -/
def scrubTail (retBits : Nat) (cs : List Nat) (cl : Clear) : Prog isa :=
  .seq (.block (if cl.r0 then [zeroR .r0] else [])) (.seq (wipe cs) (.seq
    (.block (if cl.r3 then retFix retBits else []))
    (.seq (.block (cl.gs.map zeroR))
      (.seq (.block ((if cl.ca then [.addc .r0 .r0 .r0] else []) ++ cl.vs.map zeroV))
        (.block (cl.fs.map zeroF))))))

/-- `c`, then the clearing of the `depth` bytes of stack its frames use and
of the registers `cl` names. -/
def scrubAll (retBits depth : Nat) (cl : Clear) (c : Prog isa) : Prog isa :=
  .seq c (scrubTail retBits (chunks depth) cl)

end VG.Impl.Scrub.PPC64LE
