module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead4`, with AVX2 or AVX-512

`masksAhead4(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8)` permutes
four Keccak states seven times. State 0 absorbs the 952 bytes at `msg` (seven
blocks of SHAKE256's 136 bytes) from the zero state, and is then written to
`st`. States 1 to 3 have 21 permutations to spare, and the first 680 bytes of
SHAKE256 of the four seeds of `ExpandMask` from the counter `κ` take 20. So one
of the seeds' states is always parked, at `st`, and changes places with one of
the three before three of the permutations (`swap`; the seeds are 0 to 3):

| Permutation | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|-------------|---|---|---|---|---|---|---|
| State 1     | 0 | 0 | 0 | 0 | 0 | 1 | 1 |
| State 2     | 1 | 1 | 1 | 2 | 2 | 2 | 2 |
| State 3     | 2 | 3 | 3 | 3 | 3 | 3 | 3 |

The 64 bytes at `rho` are `ρ″`, and the 8 bytes after them are `κ`. Permutation
`t` writes 136 bytes of state `k` to `out + 952 k + 136 t`, which leaves the
outputs of seeds 1 and 2 in two pieces: `join` copies them, so that the output
of seed `r` is at `out + off r`. What else it writes to the first 3808 bytes
at `out` means nothing.

The states, the round constants and the pointers are those of `Shake34`, with
the padded seeds of `MasksAhead`. `fast` is for the AVX-512VL permutation of the
four states, the only difference between the two.

Every address is a pointer plus a constant, and the only branches are on the
number of permutations left, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Ahead4

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb vbl ld st rcTable permute4 tr4)

/-- Where the output of seed `r` is. -/
def off (r : Nat) : Nat := [952, 0, 2176, 2992].getD r 0

/-- The bytes of the commitment hash's message that the function called for `ℓ` masks absorbs: for four,
this one, the whole of ML-DSA-44's message with its padding, and otherwise `vg_mldsa_masks_ahead`. -/
def lenOf (ℓ : Nat) : Nat := if ℓ = 4 then 952 else 680

/-- Where that function writes the output of seed `r`. -/
def offOf (ℓ r : Nat) : Nat := if ℓ = 4 then off r else 680 * (r + 1)

/-- The pointers: `r11` to the message, `r8` to the output, `r9` to `st`,
`rdi` to the states, `rsi` to the second buffer of the permutation and `rcx` to the
end of the table of the round constants, after it; `r10` to the seed. -/
def args : List Instr :=
  [.mov .r10 (.reg .rdi), .mov .r11 (.reg .rsi), .mov .r9 (.reg .rcx), .mov .rdi (.reg .r8), .mov .rsi (.reg .r8),
    .alu .add .rsi (.imm 800), .mov .rcx (.reg .r8), .alu .add .rcx (.imm 2368), .mov .r8 (.reg .rdx)]

/-- `n` times `c`, with `rdx` from `r` in steps of `s`, counted in `rax`. -/
def loopN (n s : Nat) (r : Reg) (c : List Instr) : Prog isa :=
  .seq (.block [.mov .rdx (.reg r), .mov32 .rax (.imm (BitVec.ofNat 32 n))])
    (.loop (.block (c ++ ([.alu .add .rdx (.imm (BitVec.ofNat 32 s)), .alu .sub .rax (.imm 1)] : List Instr))) .ne)

/-- `rax` to lane `i` of the seeds' states, and 0 to that of state 0. -/
def lane4 (i : Nat) : List Instr :=
  [.vop (.vmovq .xmm1 .rax), .vop (.vpbroadcastq .l256 .xmm1 .xmm1), st .rdi i .xmm1,
    .store (at_ .rdi (32 * i)) .rdx, .store (at_ .r9 (8 * i)) .rax]

/-- State 0, zero, and the padded seeds, after zeros in every lane of the three. -/
def seeds : List Instr :=
  (List.range 6).flatMap (fun i => [st .r9 i .xmm0]) ++
    ([.mov32 .rdx (.imm 0), .store (at_ .r9 192) .rdx, .movImm64 .rax 0x8000000000000000] ++ lane4 16) ++
    (List.range 8).flatMap (fun i => .mov .rax (.mem (at_ .r10 (8 * i))) :: lane4 i) ++
    [.mov .rax (.mem (at_ .r10 64)), .alu .add .rax (.imm 0x1f0000)] ++
    (List.range 3).flatMap (fun k => [.store (at_ .rdi (256 + 8 * (k + 1))) .rax, .alu .add .rax (.imm 1)]) ++
    [.store (at_ .r9 64) .rax]

/-- State `r10 / 2` changes places with the parked one. It leaves `rsi` and `rcx`, which it uses, as they were. -/
def swap : Prog isa :=
  .seq (.block [.mov .rax (.reg .r10), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rdi),
    .mov32 .rsi (.imm 25)])
  (.seq (.loop (.block [.mov .rdx (.mem (at_ .rax 0)), .mov .rcx (.mem (at_ .r9 0)), .store (at_ .rax 0) .rcx,
      .store (at_ .r9 0) .rdx, .alu .add .rax (.imm 32), .alu .add .r9 (.imm 8), .alu .sub .rsi (.imm 1)]) .ne)
    (.block [.alu .sub .r9 (.imm 200), .mov .rsi (.reg .rdi), .alu .add .rsi (.imm 800), .mov .rcx (.reg .rdi),
      .alu .add .rcx (.imm 2368)]))

/-- A block of the message to state 0: each lane with the four states', of which it changes
the first, so that the permutation loads what one store wrote. -/
def xorBlock : Prog isa :=
  loopN 17 32 .rdi [.vmovqLoad .xmm1 (at_ .r11 0), vbl .vpxor .xmm1 .xmm1 .rdx 0, st .rdx 0 .xmm1, .alu .add .r11 (.imm 8)]

/-- The first 136 bytes of each state to the block of its output at `r8`, which it advances by 128. -/
def extract : Prog isa :=
  .seq (loopN 4 128 .rdi (tr4 .rdx .r8 0 0 952 0 ++ ([.alu .add .r8 (.imm 32)] : List Instr)))
    (.block ((List.range 4).flatMap fun k => [.mov .rax (.mem (at_ .rdi (512 + 8 * k))), .store (at_ .r8 (952 * k)) .rax]))

/-- Swap states if an even number of permutations is left, absorb a block, permute the states, and write a block
of each output. -/
def block (fast : Bool) : Prog isa :=
  .seq (.block [.alu32 .test .r10 (.imm 1)]) (.seq (.ite .ne (.block []) swap)
    (.seq xorBlock (.seq (.block ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm 1600)] : List Instr))
      (.seq (permute4 fast) (.seq extract (.block ([.alu .add .r8 (.imm 8), .alu .sub .r10 (.imm 1)] : List Instr)))))))

/-- State 0 to `st`, which moves `r9`. -/
def result : Prog isa :=
  loopN 25 32 .rdi [.mov .r11 (.mem (at_ .rdx 0)), .store (at_ .r9 0) .r11, .alu .add .r9 (.imm 8)]

/-- `32 n` bytes from `out + s` to `out + d`. -/
def copy (d s n : Nat) : Prog isa :=
  loopN n 32 .r8 [.vmovdquLoad .l256 .xmm0 (at_ .rdx s), .vmovdquStore .l256 (at_ .rdx d) .xmm0]

/-- The outputs of seeds 1 and 2 in one piece each: blocks 0 to 2 and 3 to 4 of the one, and block 0 of the other
before its blocks 1 to 4, each with some bytes around it that mean nothing or are written next. -/
def join : Prog isa := .seq (copy 0 1904 13) (.seq (copy 408 1632 9) (copy 2152 2832 5))

/-- `vg_mldsa_masks_ahead4`. -/
def masksAhead4 (fast : Bool) : Prog isa :=
  .seq (.block (args ++ rcTable .rdi 50 ++ ([vb .vpxor .xmm0 .xmm0 .xmm0] : List Instr)))
    (.seq (loopN 25 32 .rdi [st .rdx 0 .xmm0])
      (.seq (.block (seeds ++ ([.mov32 .r10 (.imm 7)] : List Instr)))
        (.seq (.loop (block fast) .ne)
          (.seq result (.seq (.block ([.alu .sub .r8 (.imm 952)] : List Instr))
            (.seq join (.block ([.vop .vzeroupper] : List Instr))))))))

end VG.Impl.MlDsa.X86_64.Sample.Ahead4
