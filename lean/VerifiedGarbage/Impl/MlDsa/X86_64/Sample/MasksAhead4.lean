module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Ahead4

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb vbl ld st rcTable permute4)

/-- Rows: the states at 0, the second buffer at 25, the round constants at 50, the parked states at 74,
the mask of the hash's lane at 99. -/
def args : List Instr :=
  [.mov .r10 (.reg .rdi), .mov .r11 (.reg .rsi), .mov .r9 (.reg .rcx), .mov .rdi (.reg .r8), .mov .rsi (.reg .r8),
    .alu .add .rsi (.imm 800), .mov .rcx (.reg .r8), .alu .add .rcx (.imm 2368), .mov .r8 (.reg .rdx)]

/-- `ymm1` to lane `i` of the seeds' states, and of the states but the last. -/
def row (i : Nat) : List Instr := [st .rdi (74 + i) .xmm1, vb .vpandn .xmm1 .xmm2 .xmm1, st .rdi i .xmm1]

def bc : List Instr := [.vop (.vmovq .xmm1 .rax), .vop (.vpbroadcastq .l256 .xmm1 .xmm1)]

/-- `n` times `c`, with `rax` from `rdi` in steps of `s`. -/
def loopN (n s : Nat) (c : List Instr) : Prog isa :=
  .seq (.block [.mov .rax (.reg .rdi), .mov32 .rdx (.imm (BitVec.ofNat 32 n))])
    (.loop (.block (c ++ [.alu .add .rax (.imm (BitVec.ofNat 32 s)), .alu .sub .rdx (.imm 1)])) .ne)

def init : List Instr :=
  [vb .vpxor .xmm0 .xmm0 .xmm0, .movImm64 .rax 0xffffffffffffffff, .vop (.vmovq .xmm2 .rax),
    .vop (.vpermq .xmm2 .xmm2 0x15), st .rdi 99 .xmm2]

def seeds : List Instr :=
  (List.range 8).flatMap (fun i => [.vpbroadcastqLoad .xmm1 (at_ .r10 (8 * i))] ++ row i) ++
  .movImm64 .rax 0x8000000000000000 :: (bc ++ row 16) ++
  [.mov .rax (.mem (at_ .r10 64)), .alu .add .rax (.imm 0x1f0000)] ++
  (List.range 4).flatMap (fun k => [.store (at_ .rdi (32 * (74 + 8) + 8 * k)) .rax] ++
    if k < 3 then [.store (at_ .rdi (32 * 8 + 8 * k)) .rax, .alu .add .rax (.imm 1)] else [])

/-- The hash's state to the next lane; that lane's to the parked ones, and the parked one of the lane it was in back. -/
def rot : Prog isa :=
  .seq (.block [ld .xmm5 .rdi 99, .vop (.vpermq .xmm6 .xmm5 0x93), st .rdi 99 .xmm6, vb .vpor .xmm7 .xmm5 .xmm6])
  (loopN 25 32
    [ld .xmm0 .rax 0, vbl .vpand .xmm2 .xmm5 .rax 74, st .rax 74 .xmm0,
      .vop (.vpermq .xmm1 .xmm0 0x93), vb .vpandn .xmm0 .xmm7 .xmm0, vb .vpand .xmm1 .xmm1 .xmm6,
      vb .vpor .xmm0 .xmm0 .xmm2, vb .vpor .xmm0 .xmm0 .xmm1, st .rax 0 .xmm0])

def xorBlock : Prog isa :=
  .seq (.block [ld .xmm6 .rdi 99]) (loopN 17 32
    [.vpbroadcastqLoad .xmm1 (at_ .r11 0), vb .vpand .xmm1 .xmm1 .xmm6, vbl .vpxor .xmm1 .xmm1 .rax 0, st .rax 0 .xmm1,
      .alu .add .r11 (.imm 8)])

def stride : Nat := 952

/-- The first 17 lanes. -/
def extract : Prog isa :=
  .seq (loopN 4 128 (Impl.Sha3.X86_64.X4.tr4 .rax .r8 0 0 stride 0 ++ [.alu .add .r8 (.imm 32)]))
    (.block ((List.range 4).flatMap fun k => [.mov .rax (.mem (at_ .rdi (512 + 8 * k))), .store (at_ .r8 (stride * k)) .rax]))

def block (fast : Bool) : Prog isa :=
  .seq (.block [.alu32 .test .r10 (.imm 1)]) (.seq (.ite .ne rot (.block []))
  (.seq xorBlock (.seq (.block ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm 1600)] : List Instr))
    (.seq (permute4 fast) (.seq extract
      (.block ([.alu .add .r8 (.imm 8), .alu .sub .r10 (.imm 1)] : List Instr)))))))

/-- 136 bytes. -/
def cp (d s : Nat) : List Instr :=
  (List.range 4).flatMap (fun i => [.vmovdquLoad .l256 .xmm0 (at_ .r8 (s + 32 * i)), .vmovdquStore .l256 (at_ .r8 (d + 32 * i)) .xmm0]) ++
  [.mov .rax (.mem (at_ .r8 (s + 128))), .store (at_ .r8 (d + 128)) .rax]

/-- The hash's first 64 bytes to `st`; and the outputs in one piece. `r8` is `out + 952`. -/
def result : List Instr :=
  (List.range 8).flatMap (fun i => [.mov .rax (.mem (at_ .rdi (32 * i + 24))), .store (at_ .r9 (8 * i)) .rax]) ++
  cp 272 0 ++ cp 408 136 ++ cp (952 + 544) (952 + 816)

def masksAhead4 (fast : Bool) : Prog isa :=
  .seq (.block (args ++ rcTable .rdi 50 ++ init)) (.seq (loopN 25 32 [st .rax 0 .xmm0, st .rax 74 .xmm0])
    (.seq (.block (seeds ++ ([.mov32 .r10 (.imm 7)] : List Instr)))
    (.seq (.loop (block fast) .ne) (.block (result ++ ([.vop .vzeroupper] : List Instr))))))

end VG.Impl.MlDsa.X86_64.Sample.Ahead4
