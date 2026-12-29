module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Wots
public import VerifiedGarbage.Impl.Sha256.X86_64.ShaNi

/-!
# SLH-DSA (SHA2) on x86-64: the WOTS⁺ chains in vector registers

`wotsLeaves V` computes what `Wots.wotsLeaves4` does, for `n = 16` and
SHA2's tweakable hash functions, but for its chains: it advances those of
`V.G` chain indices, for the four key pairs, at once (`V.W = 4·V.G` chains),
one in each 32-bit lane of the vector registers. A step of a chain is one
block of SHA-256, since each hash starts from the hash value after
`PK.seed`'s block, which the caller has put at `work + 1600`.

For each group of chain indices `i` to `i + G − 1` (`group`), `prep` lays
out what the steps read, as rows of a word per lane in `work` from the
first multiple of 64 bytes (`r8`): the message (rows 0 to 15, whose first
four hold the chains' values as big-endian words before each step), the
captured values (rows 16 to 19), the key pair and chain addresses and the
digits (rows 20 to 22), and the words that every lane shares (row 23).
`step` runs 16 times: with the type `WOTS_PRF` and the message `SK.seed`,
which gives the private key values, and then with `WOTS_HASH` and the hash
addresses 0 to 14. Each time it captures the values of the lanes whose digit
is the number of steps done, under a mask. Then `out` takes the chains
one at a time: it puts the captured values in the lanes `A`, for
`Wots.capture` to select the signature's, and then the ends, for `Wots.toB`.
In the last group the lanes of chain indices from `len` on compute values
that nothing reads.

The chains are a function of their own (`Vec.chains`), which every
implementation of the same width calls, whichever `thash4` it has for the
leaves. The block of SHA-256 (`Vec.hash`) is another, which the chains of a
signature's verification call too: a loop of eight times 8, each time with
the next 8 words of the message schedule after them. The 16 words in use are
two halves of rows 0 to 15, which take turns: `rcx` and `rdx` are the offsets
of the half with the words of these rounds and of the other. The constants of
the rounds are after the shared words (row 23), copied from the table that the
implementation of SHA-256 with SHA-NI has.

Registers: as `Wots.lean`'s, and `r8` = the rows (`out`: plus 16 bytes for
each chain done), `r9` = the table of SHA-256's constants, `rax` = the offset
in it of the 8 rounds being done, `r10` = the lane in `prep`, and then the
chain index after the group; `r14` counts the steps. The vector registers 0 to 7 hold the working
variables, and 8 to 11 temporaries.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.WotsSha2

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

/-- The code of the operations on 32-bit lanes: `d`, `a`, `b`, `c` are
registers 0 to 9, and the lists use 10 and 11 as temporaries. -/
structure Vec where
  /-- Chain indices in a group: a quarter of the lanes. -/
  G : Nat
  /-- The name of the function of the chains. -/
  cname : String
  /-- The name of the function of the block of SHA-256. -/
  hname : String
  load : XReg → MemOp → Instr
  store : MemOp → XReg → Instr
  /-- The doubleword at an address, in every lane. -/
  bcst : XReg → MemOp → Instr
  add : XReg → XReg → XReg → Instr
  xor : XReg → XReg → XReg → Instr
  and : XReg → XReg → XReg → Instr
  or : XReg → XReg → XReg → Instr
  shl : XReg → XReg → Nat → Instr
  shr : XReg → XReg → Nat → Instr
  sar : XReg → XReg → Nat → Instr
  bsig0 : XReg → XReg → List Instr
  bsig1 : XReg → XReg → List Instr
  ssig0 : XReg → XReg → List Instr
  ssig1 : XReg → XReg → List Instr
  ch : XReg → XReg → XReg → XReg → List Instr
  maj : XReg → XReg → XReg → XReg → List Instr

variable (V : Vec)

/-- The size of a row, `4·W` bytes. -/
def Vec.rb : Nat := 16 * V.G

/-- The offset of lane `j` of row `r`, from `r8`. -/
def Vec.at (r j : Nat) : Nat := V.rb * r + 4 * j

/-- Row `r`. -/
def Vec.row (r : Nat) : MemOp := at_ .r8 (V.at r 0)

/-- The shared words: the first three of the message (the third with the
type), the hash address in the upper half of a word, the steps done, the
message's padding and length, and all ones. -/
def uW0 : Nat := 0
def uW1 : Nat := 1
def uW2 : Nat := 2
def uHash : Nat := 3
def uStep : Nat := 4
def uPad : Nat := 5
def uLen : Nat := 6
def uOnes : Nat := 7

def Vec.shared (u : Nat) : MemOp := at_ .r8 (V.at 23 u)

/-! ## A block of SHA-256 in every lane -/

/-- Working variable `k` (`a` is 0) before round `t`. -/
def var (t k : Nat) : XReg :=
  [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD ((k + 7 * t) % 8) .xmm0

/-- Row `i mod 16` of the message, counted from the half at `rcx`. -/
def Vec.wrow (i : Nat) : MemOp :=
  { base := .r8, index := some (if i % 16 < 8 then .rcx else .rdx), scale := 1, disp := ((V.rb * (i % 8) : Nat) : Int) }

/-- `Wₜ₊₁₆` to the row of `Wₜ`, for the round `t` of these eight. -/
def Vec.schedule (t : Nat) : List Instr :=
  [V.load .xmm9 (V.wrow (t + 14))] ++ V.ssig1 .xmm9 .xmm9 ++ [V.load .xmm8 (V.wrow (t + 9)), V.add .xmm9 .xmm9 .xmm8,
    V.load .xmm8 (V.wrow (t + 1))] ++ V.ssig0 .xmm8 .xmm8 ++
    [V.add .xmm9 .xmm9 .xmm8, V.load .xmm8 (V.wrow t), V.add .xmm9 .xmm9 .xmm8, V.store (V.wrow t) .xmm9]

/-- Round `t` of these eight. -/
def Vec.round (t : Nat) : List Instr :=
  let a := var t 0; let b := var t 1; let c := var t 2; let d := var t 3
  let e := var t 4; let f := var t 5; let g := var t 6; let h := var t 7
  [V.load .xmm9 (V.wrow t), V.add h h .xmm9, V.bcst .xmm8 (V.shared (8 + t)), V.add h h .xmm8] ++
    V.bsig1 .xmm8 e ++ [V.add h h .xmm8] ++
    V.ch .xmm8 e f g ++ [V.add h h .xmm8, V.add d d h] ++ V.bsig0 .xmm8 a ++ [V.add h h .xmm8] ++
    V.maj .xmm8 a b c ++ [V.add h h .xmm8]

/-- The constants of eight rounds, from the table to after the shared words. -/
def Vec.constants : List Instr :=
  [.vmovdquTbl .xmm10 { base := .r9, index := some .rax, scale := 1, disp := 0 } Sha256.X86_64.ShaNi.kName Sha256.X86_64.ShaNi.kTable,
    .vmovdquStore .l256 (V.shared 8) .xmm10]

/-- The next eight rounds: the halves of the rows change places, setting ZF
after the last. -/
def Vec.turn : List Instr :=
  [.alu .xor .rcx (.imm (BitVec.ofNat 32 (8 * V.rb))), .alu .xor .rdx (.imm (BitVec.ofNat 32 (8 * V.rb))),
    .alu .add .rax (.imm 32), .alu .cmp .rax (.imm 256)]

/-- Eight rounds, and the next eight words of the message schedule but after
rounds 48 and 56. -/
def Vec.rounds8 : Prog isa :=
  .seq (.block (V.constants ++ (List.range 8).flatMap V.round ++ [.alu .cmp .rax (.imm 192)]))
    (.seq (.ite .b (.block ((List.range 8).flatMap V.schedule)) (.block [])) (.block V.turn))

/-- The first eight rounds are next. -/
def Vec.first : List Instr := [.mov32 .rax (.imm 0), .mov32 .rcx (.imm 0), .mov32 .rdx (.imm (BitVec.ofNat 32 (8 * V.rb)))]

/-- Word `k` of the hash value after `PK.seed`'s block. -/
def mid (k : Nat) : MemOp := at_ .rbx (1600 + 4 * k)

def Vec.loadMid : List Instr := (List.range 8).map fun k => V.bcst (var 0 k) (mid k)

/-- The first four words of the hash value, to rows 0 to 3 (and still in
registers 0 to 3). -/
def Vec.final : List Instr :=
  (List.range 4).flatMap fun k => [V.bcst .xmm8 (mid k), V.add (var 0 k) (var 0 k) .xmm8, V.store (V.row k) (var 0 k)]

/-! ## The message -/

/-- The shared word `u` to row `r`. -/
def Vec.share (u r : Nat) : List Instr := [V.bcst .xmm8 (V.shared u), V.store (V.row r) .xmm8]

/-- `(hi ≪ 16) ∨ (lo ≫ 16)` to row `r`, for the rows `hi` and `lo` before the
message is laid out. -/
def Vec.join (r : Nat) (hi lo : XReg) : List Instr :=
  [V.shl .xmm8 hi 16, V.shr .xmm9 lo 16, V.or .xmm8 .xmm8 .xmm9, V.store (V.row r) .xmm8]

/-- The words of the message: the compressed address (`W₀` to the upper half
of `W₅`), the value (rows 0 to 3, read first), and the padding. The hash
address is the shared one or a lane's own, in the lower half of row 21: FORS's
index of a node (`ForsSha2.lean`). The other is zero. -/
def Vec.message : List Instr :=
  (List.range 4).map (fun k => V.load (var 0 k) (V.row k)) ++
  [V.shr .xmm8 .xmm0 16, V.bcst .xmm9 (V.shared uHash), V.or .xmm8 .xmm8 .xmm9, V.load .xmm9 (V.row 21), V.shl .xmm9 .xmm9 16,
    V.or .xmm8 .xmm8 .xmm9, V.store (V.row 5) .xmm8] ++
  V.join 6 .xmm0 .xmm1 ++ V.join 7 .xmm1 .xmm2 ++ V.join 8 .xmm2 .xmm3 ++
  [V.shl .xmm8 .xmm3 16, V.bcst .xmm9 (V.shared uPad), V.or .xmm8 .xmm8 .xmm9, V.store (V.row 9) .xmm8] ++
  V.share uW0 0 ++ V.share uW1 1 ++
  [V.bcst .xmm8 (V.shared uW2), V.store (V.row 2) .xmm8, V.load .xmm8 (V.row 20), V.store (V.row 3) .xmm8,
    V.load .xmm8 (V.row 21), V.shr .xmm8 .xmm8 16, V.shl .xmm8 .xmm8 16, V.store (V.row 4) .xmm8, V.xor .xmm8 .xmm8 .xmm8] ++
  (List.range 5).map (fun k => V.store (V.row (10 + k)) .xmm8) ++ V.share uLen 15

/-- The value of every lane, from its hash with the shared words and its
addresses: a function of its own, which verification's chains
(`VerifyChainsSha2.lean`) call too. -/
def Vec.hash : Prog isa :=
  .seq (.block (V.message ++ V.loadMid ++ (.leaSym .r9 Sha256.X86_64.ShaNi.kName :: V.first))) (.seq (.loop V.rounds8 .ne) (.block V.final))

/-! ## A step of the chains -/

/-- The values of the lanes whose digit is the number of steps done, to rows
16 to 19: `((digit ⊕ steps) − 1) ≫ 31`, arithmetic, is the mask. -/
def Vec.capture : List Instr :=
  [V.load .xmm9 (V.row 22), V.bcst .xmm8 (V.shared uStep), V.xor .xmm9 .xmm9 .xmm8,
    V.bcst .xmm8 (V.shared uOnes), V.add .xmm9 .xmm9 .xmm8, V.sar .xmm9 .xmm9 31] ++
  (List.range 4).flatMap fun k =>
    [V.load .xmm8 (V.row (16 + k)), V.xor (var 0 k) (var 0 k) .xmm8, V.and (var 0 k) (var 0 k) .xmm9,
      V.xor .xmm8 .xmm8 (var 0 k), V.store (V.row (16 + k)) .xmm8]

/-- The type `WOTS_HASH`, the hash address `r14` for the next step, and
`r14 + 1`, setting ZF after the 16th step. -/
def Vec.next : List Instr :=
  [.mov32 .rax (.mem (V.shared uW2)), .alu32 .and .rax (.imm 0xff000000), .store32 (V.shared uW2) .rax,
    .mov .rax (.reg .r14), .shift .shl .rax 16, .store32 (V.shared uHash) .rax,
    .alu .add .r14 (.imm 1), .store32 (V.shared uStep) .r14, .alu .cmp .r14 (.imm 16)]

def Vec.step : Prog isa :=
  .seq (.call V.hname V.hash) (.block (V.capture ++ V.next))

/-! ## A group of chain indices -/

/-- The rows at the first multiple of 64 bytes, and the shared words of the
layer and tree addresses of lane `A`, compressed, but for the last byte, which
is the lowest of `rax`: for `VerifyChainsSha2.lean` and `ForsSha2.lean`. -/
def Vec.head : List Instr :=
  let a := Layout.laneA 0 + 16
  [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm 63), .alu .and .r8 (.imm (BitVec.ofInt 32 (-64))),
    .mov .rax (.mem (at_ .rbx (a + 8))), .bswap .rax, .movzx8 .rcx (at_ .rbx (a + 3)), .shift .shl .rcx 24,
    .mov .rdx (.reg .rax), .shift .shr .rdx 40, .alu .or .rcx (.reg .rdx), .store32 (V.shared uW0) .rcx,
    .mov .rdx (.reg .rax), .shift .shr .rdx 8, .store32 (V.shared uW1) .rdx]

/-- The words that every lane shares: the layer and tree addresses of lane
`A`, compressed; the type `WOTS_PRF`; the hash address 0; no steps done. -/
def Vec.prepShared : List Instr :=
  let a := Layout.laneA 0 + 16
  [.mov .rax (.mem (at_ .rbx (a + 8))), .bswap .rax, .movzx8 .rcx (at_ .rbx (a + 3)), .shift .shl .rcx 24,
    .mov .rdx (.reg .rax), .shift .shr .rdx 40, .alu .or .rcx (.reg .rdx), .store32 (V.shared uW0) .rcx,
    .mov .rdx (.reg .rax), .shift .shr .rdx 8, .store32 (V.shared uW1) .rdx,
    .shift .shl .rax 24, .alu .or .rax (.imm 0x50000), .store32 (V.shared uW2) .rax,
    .mov32 .r14 (.imm 0), .store32 (V.shared uHash) .r14, .store32 (V.shared uStep) .r14,
    .mov32 .rax (.imm 0x8000), .store32 (V.shared uPad) .rax, .mov32 .rax (.imm 816), .store32 (V.shared uLen) .rax,
    .mov32 .rax (.imm 0xffffffff), .store32 (V.shared uOnes) .rax]

/-- Word `w` of `SK.seed`, in every lane of row `w`. -/
def Vec.prepSeed (w : Nat) : List Instr :=
  [.mov32 .rax (.mem (at_ .rbx (Layout.oSkSeed + 4 * w))), .bswap32 .rax, .store32 (V.row w) .rax,
    V.bcst .xmm8 (V.row w), V.store (V.row w) .xmm8]

/-- `[rbx + rax + oDigits]`: digit `rax`. -/
def digitOp : MemOp := { base := .rbx, index := some .rax, scale := 1, disp := (Layout.oDigits : Int) }

/-- Lane `r10` of row `r`. -/
def Vec.lane (r : Nat) : MemOp := { base := .r8, index := some .r10, scale := 4, disp := (V.at r 0 : Int) }

/-- Lane `j = r10`: the key pair address `kp + j mod 4` and the chain address
`i + j / 4`, each in the upper half of a word, and the chain's digit; and
`j + 1`, setting ZF after the last lane. -/
def Vec.prepLane : List Instr :=
  [.mov .rax (.reg .r10), .alu .and .rax (.imm 3), .alu .add .rax (.reg .r12), .shift .shl .rax 16, .store32 (V.lane 20) .rax,
    .mov .rax (.reg .r10), .shift .shr .rax 2, .alu .add .rax (.reg .r13), .movzx8 .rcx digitOp, .store32 (V.lane 22) .rcx,
    .shift .shl .rax 16, .store32 (V.lane 21) .rax,
    .alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))]

/-- The rows at the first multiple of 64 bytes, and what the steps read, but
for the lanes' addresses and digits. -/
def Vec.prep : List Instr :=
  [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm 63), .alu .and .r8 (.imm (BitVec.ofInt 32 (-64)))] ++
    V.prepShared ++ (List.range 4).flatMap V.prepSeed ++ [.mov32 .r10 (.imm 0)]

/-- The four lanes' values of the chain at `r8` in rows `r` to `r + 3`, to
the messages of the lanes `A`. -/
def Vec.toA (r : Nat) : List Instr :=
  (List.range 4).flatMap fun k => (List.range 4).flatMap fun w =>
    [.mov32 .rax (.mem (at_ .r8 (V.at (r + w) k))), .bswap32 .rax,
      .store32 (at_ .rbx (Layout.laneA k + 48 + 4 * w)) .rax]

/-- `SLH-DSA-SHA2-128s`'s layout. -/
def L : Layout := ⟨16, 35⟩

/-- Chain `i` of the four key pairs: the signature's value, the ends to the
lanes `B`, and `i + 1`, setting ZF after the group. -/
def Vec.out : List Instr :=
  [.movzx8 .r14 Wots.digitOp] ++ V.toA 16 ++ Wots.capture L ++ V.toA 0 ++ Wots.toB L ++
    [.alu .add .r8 (.imm 16), .alu .add .r13 (.imm 1), .alu .cmp .r13 (.reg .r10)]

/-- `r10 ← min(i + G, len)`. -/
def Vec.bound : List Instr :=
  [.mov .r10 (.reg .r13), .alu .add .r10 (.imm (BitVec.ofNat 32 V.G)), .mov32 .rax (.imm (BitVec.ofNat 32 L.len)),
    .alu .cmp .r10 (.reg .rax), .cmov .a .r10 (.reg .rax)]

/-- A group of chain indices, setting ZF after the last. The code after it
may use legacy SSE instructions, which are slow while the vector registers'
upper halves hold something. -/
def Vec.group : Prog isa :=
  .seq (.block V.prep)
    (.seq (.loop (.block V.prepLane) .ne)
      (.seq (.loop V.step .ne)
        (.seq (.block V.bound)
          (.seq (.loop (.block V.out) .ne) (.block [.vop .vzeroupper, .alu .cmp .r13 (.imm (BitVec.ofNat 32 L.len))])))))

/-- The prologue and the chains: a function of its own, since it is the same
for every `thash4`. -/
def Vec.chains : Prog isa := .seq (.block (Wots.pro ++ Wots.setup L)) (.loop V.group .ne)

/-- `wotsLeaves4`, calling the `thash4` named `t4name`, whose code is `t4`,
for the public keys. -/
def Vec.wotsLeaves (t4name : String) (t4 : Prog isa) : Prog isa :=
  .seq (.call V.cname V.chains) (.seq (Wots.leaves L t4name t4) (.block (restoreRegs 0)))

/-! ## The operations, with AVX-512 -/

/-- `x ⋙ i ⊕ x ⋙ j ⊕ z`, where `third` computes `z` to register 11. -/
def z3 (d x : XReg) (i j : Nat) (third : Instr) : List Instr :=
  [third, .zop (.vprold .xmm10 x (BitVec.ofNat 8 (32 - i))), .zop (.vprold d x (BitVec.ofNat 8 (32 - j))),
    .zop (.vpternlogd d .xmm10 .xmm11 0x96)]

def avx512 : Vec where
  G := 4
  cname := "vg_slhdsa_sha2_wots4_chains_n16_avx512"
  hname := "vg_slhdsa_sha2_hash_n16_avx512"
  load d m := .vmovdqu32Load d m
  store m d := .vmovdqu32Store m d
  bcst d m := .vpbroadcastdZ d m
  add d a b := .zop (.zbin .vpaddd d a b)
  xor d a b := .zop (.zbin .vpxord d a b)
  and d a b := .zop (.zbin .vpandq d a b)
  or d a b := .zop (.zbin .vporq d a b)
  shl d a n := .zop (.vshift .vpslld d a (BitVec.ofNat 8 n))
  shr d a n := .zop (.vshift .vpsrld d a (BitVec.ofNat 8 n))
  sar d a n := .zop (.vshift .vpsrad d a (BitVec.ofNat 8 n))
  bsig0 d x := z3 d x 2 13 (.zop (.vprold .xmm11 x 10))
  bsig1 d x := z3 d x 6 11 (.zop (.vprold .xmm11 x 7))
  ssig0 d x := z3 d x 7 18 (.zop (.vshift .vpsrld .xmm11 x 3))
  ssig1 d x := z3 d x 17 19 (.zop (.vshift .vpsrld .xmm11 x 10))
  ch d e f g := [.zop (.vmovdqa64 d e), .zop (.vpternlogd d f g 0xca)]
  maj d a b c := [.zop (.vmovdqa64 d a), .zop (.vpternlogd d b c 0xe8)]

/-! ## The operations, with AVX2 -/

def v2 (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l256 d a b)
def s2 (op : XShiftOp) (d a : XReg) (n : Nat) : Instr := .vop (.vshift op .l256 d a (BitVec.ofNat 8 n))

/-- `x ⋙ i ⊕ x ⋙ j ⊕ z`, where `z` is `x ⋙ k` or, if not `rot`, `x ≫ k`. -/
def y3 (d x : XReg) (i j k : Nat) (rot : Bool) : List Instr :=
  [s2 .psrld .xmm10 x i, s2 .pslld .xmm11 x (32 - i), v2 .vpxor .xmm10 .xmm10 .xmm11, s2 .psrld .xmm11 x j,
    v2 .vpxor .xmm10 .xmm10 .xmm11, s2 .pslld .xmm11 x (32 - j), v2 .vpxor .xmm10 .xmm10 .xmm11] ++
  (if rot then [s2 .pslld .xmm11 x (32 - k), v2 .vpxor .xmm10 .xmm10 .xmm11] else []) ++
  [s2 .psrld d x k, v2 .vpxor d d .xmm10]

def avx2 : Vec where
  G := 2
  cname := "vg_slhdsa_sha2_wots4_chains_n16_avx2"
  hname := "vg_slhdsa_sha2_hash_n16_avx2"
  load d m := .vmovdquLoad .l256 d m
  store m d := .vmovdquStore .l256 m d
  bcst d m := .vpbroadcastdLoad d m
  add d a b := v2 .vpaddd d a b
  xor d a b := v2 .vpxor d a b
  and d a b := v2 .vpand d a b
  or d a b := v2 .vpor d a b
  shl d a n := s2 .pslld d a n
  shr d a n := s2 .psrld d a n
  sar d a n := s2 .psrad d a n
  bsig0 d x := y3 d x 2 13 22 true
  bsig1 d x := y3 d x 6 11 25 true
  ssig0 d x := y3 d x 7 18 3 false
  ssig1 d x := y3 d x 17 19 10 false
  ch d e f g := [v2 .vpxor .xmm10 f g, v2 .vpand .xmm10 .xmm10 e, v2 .vpxor d .xmm10 g]
  maj d a b c := [v2 .vpor .xmm10 a b, v2 .vpand .xmm10 .xmm10 c, v2 .vpand .xmm11 a b, v2 .vpor d .xmm10 .xmm11]

end VG.Impl.SlhDsa.X86_64.WotsSha2
