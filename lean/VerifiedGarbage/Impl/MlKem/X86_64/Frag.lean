module

public import VerifiedGarbage.Impl.MlKem.X86_64.KpkeMul
public import VerifiedGarbage.Impl.MlKem.X86_64.Encode12
public import VerifiedGarbage.Impl.MlKem.X86_64.Decode12Avx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Cbd16Avx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Cbd512
public import VerifiedGarbage.Impl.MlKem.X86_64.Compress
public import VerifiedGarbage.Impl.MlKem.X86_64.SampleH
public import VerifiedGarbage.Impl.MlKem.X86_64.Cbd16
public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34
public import VerifiedGarbage.Impl.Sha3.X86_64.Zmm

/-!
# ML-KEM on x86-64: the pieces of the top-level functions

The key generation, encapsulation and decapsulation of each parameter set
(`Kem.lean`) are
sequences of calls of the polynomial primitives and the SHA-3 sponge
functions, on buffers in their working space `scratch` (whose address they
keep in `rbx`) and their arguments (whose addresses they keep in `rbp`,
`r12`, `r13` and `r14`): all callee-saved registers, which the functions
they call preserve. A buffer is at `p.1 + p.2` for a pointer `p` (a
register and an offset). Each call is preceded by the moves of its
arguments into their registers (`lea`, a `mov` and an `add`).

The layout of `scratch` (in bytes): the Keccak state at 0 (200 bytes) and
the sponge functions' working space at 200 (640 bytes); the caller's
callee-saved registers at 840 (48 bytes); a byte (`NB`, an index) at 896
and the seed of `SampleNTT` (`SB`, 34 bytes) at 904; the output of `G` at
1024 (64 bytes), of `H` at 1088 (32 bytes), the message of decapsulation
at 1248 (32 bytes), and its key `K̄` at 1280 (32 bytes); the outputs of
`PRF₂` at 1344 (at most 1152 bytes); and polynomials of 1024 bytes from 2560
(`P k`), where each parameter set places the matrix and the working space of
its computation (`Kem`). While `Â` is sampled, before any of those outputs or
of the first two polynomials is written, the working space of `SampleNTT` is
at 2048 (2048 bytes).
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64

open VG.X86_64

/-- A pointer: a register and an offset. -/
abbrev Ptr := Reg × Nat

/-! ## The layout of the working space -/

def oSV : Nat := 840
def oNB : Nat := 896
def oSB : Nat := 904
def oG : Nat := 1024
def oH : Nat := 1088
def oM : Nat := 1248
def oKB : Nat := 1280
def oSS : Nat := 2048
/-- Polynomial `k`. -/
def oP (k : Nat) : Nat := 2560 + 1024 * k

/-- `scratch + off`. -/
abbrev sc (off : Nat) : Ptr := (.rbx, off)

/-! ## Moves -/

/-- `d ← p.1 + p.2`. -/
def lea (d : Reg) (p : Ptr) : List Instr := [.mov d (.reg p.1), .alu .add d (.imm (BitVec.ofNat 32 p.2))]

/-- The byte `v` to `p`. -/
def setB (p : Ptr) (v : Nat) : List Instr := [loadImm .rax (BitVec.ofNat 32 v), .store8 (at_ p.1 p.2) .rax]

/-- Store the 64-bit word `v` at `p`. -/
def setW (p : Ptr) (v : Nat) : List Instr := [loadImm .rax (BitVec.ofNat 32 v), .store (at_ p.1 p.2) .rax]

/-- Copy `m` 64-bit words from `src` to `dst` through `rax`. -/
def copyWords (dst src : Ptr) (m : Nat) : List Instr :=
  (List.range m).flatMap fun i => [.mov .rax (.mem (at_ src.1 (src.2 + 8 * i))), .store (at_ dst.1 (dst.2 + 8 * i)) .rax]

/-- How many bytes of `n` one step of `copy` copies. -/
def copyLen (n : Nat) : Nat := if 512 < n ∧ n % 32 = 0 then 32 else 8

/-- Copy `n` bytes (a multiple of 8) from `src` to `dst`, eight at a time, or 32
at a time where they are many (a key or a ciphertext). -/
def copy (dst src : Ptr) (n : Nat) : Prog isa :=
  .seq (.block (lea .rdi dst ++ lea .rsi src ++ [.mov32 .rcx (.imm (BitVec.ofNat 32 (n / copyLen n)))]))
    (.loop (.block (copyWords (.rdi, 0) (.rsi, 0) (copyLen n / 8) ++
      ([.alu .add .rdi (.imm (BitVec.ofNat 32 (copyLen n))), .alu .add .rsi (.imm (BitVec.ofNat 32 (copyLen n))),
        .alu .sub .rcx (.imm 1)] : List Instr))) .ne)

/-- One step of `copyY`: 32 bytes from `rsi` to `rdi` through `ymm0`. -/
def copyYStep : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .rsi 0), .vmovdquStore .l256 (at_ .rdi 0) .xmm0, .alu .add .rdi (.imm 32),
    .alu .add .rsi (.imm 32), .alu .sub .rcx (.imm 1)]

/-- Copy `n` bytes (a multiple of 32) from `src` to `dst`, 32 at a time through `ymm0`. -/
def copyY (dst src : Ptr) (n : Nat) : Prog isa :=
  .seq (.block (lea .rdi dst ++ lea .rsi src ++ [.mov32 .rcx (.imm (BitVec.ofNat 32 (n / 32)))]))
    (.loop (.block copyYStep) .ne)

/-- Copy `32 m` bytes from `src` to `dst` through `ymm0`, with no loop. -/
def copyYs (dst src : Ptr) (m : Nat) : List Instr :=
  (List.range m).flatMap fun i =>
    [.vmovdquLoad .l256 .xmm0 (at_ src.1 (src.2 + 32 * i)), .vmovdquStore .l256 (at_ dst.1 (dst.2 + 32 * i)) .xmm0]

/-- Zero the `32 m` bytes at `dst` from `ymm0`, with no loop. -/
def zeroYs (dst : Ptr) (m : Nat) : List Instr :=
  (List.range m).flatMap fun i => [.vmovdquStore .l256 (at_ dst.1 (dst.2 + 32 * i)) .xmm0]

/-- The last `n % 32` bytes of the `n` that `copyV` copies. -/
def copyEnd (dst src : Ptr) (n : Nat) : List Instr :=
  copyWords (dst.1, dst.2 + 32 * (n / 32)) (src.1, src.2 + 32 * (n / 32)) (n % 32 / 8)

/-- Copy `n` bytes (a multiple of 8) from `src` to `dst`, 32 at a time through
`ymm0`, in a loop where they are more than 128, and the rest eight at a time. -/
def copyV (dst src : Ptr) (n : Nat) : Prog isa :=
  if n ≤ 128 then .block (copyYs dst src (n / 32) ++ copyEnd dst src n)
  else .seq (copyY dst src (32 * (n / 32))) (.block (copyEnd dst src n))

/-- The registers a copy goes through: `rax`, eight bytes at a time, or `ymm0`
(which needs AVX), 32 at a time. -/
inductive Via
  | gpr
  | ymm

/-- Copy `n` bytes (a multiple of 8) from `src` to `dst`, through `v`. -/
def copyVia : Via → Ptr → Ptr → Nat → Prog isa
  | .gpr => copy
  | .ymm => copyV

/-! ## The sponge -/

/-- Zero the Keccak state. -/
def kzero : List Instr := .alu32 .xor .rax (.reg .rax) :: zeroSt .rbx 0

/-- Absorb the `len` bytes at `src`, at position `pos` of the block of `rate` bytes. -/
def kabs (src : Ptr) (len rate pos : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), loadImm .rdx (BitVec.ofNat 32 pos)] ++
      lea .rcx src ++ [.mov32 .r8 (.imm (BitVec.ofNat 32 len))] ++ lea .r9 (sc 200)))
    (.call "vg_keccak_absorb_scratch" Impl.Sha3.X86_64.Stream.absorb)

/-- Pad, at position `pos`, with the suffix `suffix`. -/
def kpad (rate pos suffix : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .mov32 .rdx (.imm (BitVec.ofNat 32 pos)),
      .mov32 .rcx (.imm (BitVec.ofNat 32 suffix))] ++ lea .r8 (sc 200)))
    (.call "vg_keccak_pad_scratch" Impl.Sha3.X86_64.Stream.pad)

/-- Squeeze `len` bytes from position 0 to `dst`. -/
def ksqz (rate : Nat) (dst : Ptr) (len : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .alu32 .xor .rdx (.reg .rdx)] ++
      lea .rcx dst ++ [.mov32 .r8 (.imm (BitVec.ofNat 32 len))] ++ lea .r9 (sc 200)))
    (.call "vg_keccak_squeeze_scratch" Impl.Sha3.X86_64.Stream.squeeze)

/-- Absorb the pieces `ps`, from position `pos` of the block. -/
def absAll (rate : Nat) : List (Ptr × Nat) → Nat → Prog isa
  | [], _ => .block []
  | (p, l) :: ps, pos => .seq (kabs p l rate pos) (absAll rate ps ((pos + l) % rate))

/-- The total length of the pieces. -/
def totLen (ps : List (Ptr × Nat)) : Nat := (ps.map (·.2)).sum

/-- A SHA-3 function or SHAKE (of rate `rate`, with the suffix `suffix`) of
the concatenation of the pieces `ps`, `len` bytes of it to `out`. -/
def hashAt (ps : List (Ptr × Nat)) (rate suffix : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  .seq (.block kzero) (.seq (absAll rate ps 0) (.seq (kpad rate (totLen ps % rate) suffix) (ksqz rate out len)))

/-! ## The sponge, with any implementation of the permutation

The same fragments, calling the sponge functions that call the permutation
`c` by `c.via` (`Impl.Sha3.X86_64.Stream.absorbVia` and the others): `kabs` and the
others are those of `vg_keccak_f1600`, `Stream.Callee.scalar`. -/

section
open Impl.Sha3.X86_64.Stream (Callee absorbVia padVia squeezeVia)

/-- `kabs`, calling the absorption of `c`. -/
def kabsWith (c : Callee) (src : Ptr) (len rate pos : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), loadImm .rdx (BitVec.ofNat 32 pos)] ++
      lea .rcx src ++ [.mov32 .r8 (.imm (BitVec.ofNat 32 len))] ++ lea .r9 (sc 200)))
    (absorbVia c)

/-- `kpad`, calling the padding of `c`. -/
def kpadWith (c : Callee) (rate pos suffix : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .mov32 .rdx (.imm (BitVec.ofNat 32 pos)),
      .mov32 .rcx (.imm (BitVec.ofNat 32 suffix))] ++ lea .r8 (sc 200)))
    (padVia c)

/-- `ksqz`, calling the squeezing of `c`. -/
def ksqzWith (c : Callee) (rate : Nat) (dst : Ptr) (len : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 rate)), .alu32 .xor .rdx (.reg .rdx)] ++
      lea .rcx dst ++ [.mov32 .r8 (.imm (BitVec.ofNat 32 len))] ++ lea .r9 (sc 200)))
    (squeezeVia c)

/-- `absAll`, with `c`. -/
def absAllWith (c : Callee) (rate : Nat) : List (Ptr × Nat) → Nat → Prog isa
  | [], _ => .block []
  | (p, l) :: ps, pos => .seq (kabsWith c p l rate pos) (absAllWith c rate ps ((pos + l) % rate))

/-- `hashAt`, with `c`. -/
def hashAtWith (c : Callee) (ps : List (Ptr × Nat)) (rate suffix : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  .seq (.block kzero) (.seq (absAllWith c rate ps 0) (.seq (kpadWith c rate (totLen ps % rate) suffix)
    (ksqzWith c rate out len)))

end

/-! ## The polynomial primitives -/

/-- The implementations (symbols and code) of the polynomial primitives that
both the top-level functions and the K-PKE functions use: `vg_mlkem_add`,
`vg_mlkem_sub`, `vg_mlkem_decode12` and `vg_mlkem_encode12`, and the
compression and decompression that go with them; the baseline ones (`sse`),
or those with AVX2 (`avx2`), which the K-PKE functions inline. -/
structure Prims where
  addN : String
  add : Prog isa
  subN : String
  sub : Prog isa
  dec12N : String
  dec12 : Prog isa
  enc12N : String
  enc12 : Prog isa

def Prims.sse : Prims :=
  ⟨"vg_mlkem_add", X86_64.add, "vg_mlkem_sub", X86_64.sub, "vg_mlkem_decode12", decode12,
    "vg_mlkem_encode12", encode12⟩

/-- The polynomial arithmetic a top-level function with polynomials of `u32`s
calls: its primitives, `vg_mlkem_inv_ntt`, `vg_mlkem_cbd2`, the code the
products of K-PKE inline (`bodies`), and the products of encryption and
decryption (`encMul`, `decMul`); and `vg_mlkem16_cbd2`, which a top-level
function with 16-bit polynomials calls. -/
structure Arith extends Prims where
  nttInvN : String
  nttInv : Prog isa
  cbdN : String
  cbd : Prog isa
  /-- `cbd` with 16-bit coefficients (`vg_mlkem16_cbd2`). -/
  cbd16N : String
  cbd16 : Prog isa
  /-- The code `vg_mlkem*_{keygen,encrypt,decrypt}_mul` inline, and the suffix of their names. -/
  bodies : Bodies
  sfx : String
  /-- `vg_mlkem_encrypt_mul` and `vg_mlkem_decrypt_mul`, of the rank `k` they are given. -/
  encMul : Nat → Prog isa
  decMul : Nat → Prog isa

/-- The baseline: SSE2. -/
def Arith.sse : Arith where
  toPrims := .sse
  nttInvN := "vg_mlkem_inv_ntt"
  nttInv := X86_64.nttInv
  cbdN := "vg_mlkem_cbd2"
  cbd := cbd2
  cbd16N := "vg_mlkem16_cbd2"
  cbd16 := cbd2_16
  bodies := .sse
  sfx := ""
  encMul := fun _ => encryptMul .sse
  decMul := fun _ => decryptMul .sse

/-- The baseline, but for `vg_mlkem16_cbd2_avx2`: what the implementations
with AVX2 call, whose top-level functions run with 16-bit polynomials. -/
def Arith.sse16 : Arith := { Arith.sse with cbd16N := "vg_mlkem16_cbd2_avx2", cbd16 := cbd2_16Avx2 }

/-- The same with `vg_mlkem16_cbd2_avx512`. -/
def Arith.sse512 : Arith := { Arith.sse with cbd16N := "vg_mlkem16_cbd2_avx512", cbd16 := Z.cbd16 }

def addAt (A : Arith) (f g : Ptr) : Prog isa := .seq (.block (lea .rdi f ++ lea .rsi g)) (.call A.addN A.add)

def subAt (A : Arith) (f g : Ptr) : Prog isa := .seq (.block (lea .rdi f ++ lea .rsi g)) (.call A.subN A.sub)

def cbd2At (A : Arith) (b f : Ptr) : Prog isa := .seq (.block (lea .rdi b ++ lea .rsi f)) (.call A.cbdN A.cbd)

def enc12At (A : Arith) (f out : Ptr) : Prog isa :=
  .seq (.block (lea .rdi f ++ lea .rsi out)) (.call A.enc12N A.enc12)

def dec12At (A : Arith) (b f : Ptr) : Prog isa :=
  .seq (.block (lea .rdi b ++ lea .rsi f)) (.call A.dec12N A.dec12)

/-- A call of the compression `n` (code `c`, with the signature of
`vg_mlkem_compress_encode`) of `f` to width `d`, to `out`. -/
def ceCall (n : String) (c : Prog isa) (f : Ptr) (d : Nat) (out : Ptr) : Prog isa :=
  .seq (.block (lea .rdi f ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 d))] ++ lea .rdx out ++
      [.mov32 .rcx (.imm (BitVec.ofNat 32 (32 * d)))]))
    (.call n c)

/-- A call of the decompression `n` (code `c`, with the signature of
`vg_mlkem_decode_decompress`) of the `32d` bytes at `b` to `f`. -/
def ddCall (n : String) (c : Prog isa) (b : Ptr) (d : Nat) (f : Ptr) : Prog isa :=
  .seq (.block (lea .rdi b ++ [.mov32 .rsi (.imm (BitVec.ofNat 32 (32 * d))), .mov32 .rdx (.imm (BitVec.ofNat 32 d))] ++
      lea .rcx f))
    (.call n c)

/-- A call of `vg_mlkem_compress_encode`. -/
abbrev ceAt : Ptr → Nat → Ptr → Prog isa := ceCall "vg_mlkem_compress_encode" compressEncode

/-- A call of `vg_mlkem_decode_decompress`. -/
abbrev ddAt : Ptr → Nat → Ptr → Prog isa := ddCall "vg_mlkem_decode_decompress" decodeDecompress

/-- `SampleNTT` of the seed at `SB` to `a`, and `r15 ← r15 ∧ result`. -/
def sampleAt (a : Ptr) : Prog isa :=
  .seq (.block (lea .rdi (sc oSB) ++ lea .rsi a ++ lea .rdx (sc oSS)))
    (.seq (.call "vg_mlkem_sample_ntt" sampleNTT) (.block [.alu32 .and .r15 (.reg .rax)]))

/-! ## The matrix and the other polynomials -/

/-- Polynomial `k` of the working space. -/
abbrev pS (k : Nat) : Ptr := sc (oP k)

/-- `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)` to `a`, with `ρ` at `SB`. -/
def sampleIJ (a : Ptr) (i j : Nat) : Prog isa :=
  .seq (.block (setB (sc (oSB + 32)) j ++ setB (sc (oSB + 33)) i)) (sampleAt a)

/-- Seed `k` of four, `ρ ‖ j ‖ i` with `ρ` at `SB`, to `34 k` bytes into `scratch`, through `v`. -/
def seedAt (v : Via) (k i j : Nat) : Prog isa :=
  .seq (copyVia v (sc (34 * k)) (sc oSB) 32) (.block (setB (sc (34 * k + 32)) j ++ setB (sc (34 * k + 33)) i))

/-- `f a, f (a + 1), …, f (a + n - 1)`, in sequence. -/
def seqR (f : Nat → Prog isa) (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (f a) (seqR f (a + 1) n)

/-! ## `PRF₂`, several at once -/

/-- `σ` (or `r`): the second half of `G`'s output. -/
abbrev sigP : Ptr := sc (oG + 32)

/-- `PRF₂(σ, N)` (128 bytes) to `out`, with `σ` at `G + 32`, over the permutation `c`. -/
def prf1 (N : Nat) (out : Ptr) (c : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prog isa :=
  .seq (.block (setB (sc oNB) N)) (hashAtWith c [(sigP, 32), (sc oNB, 1)] 136 0x1f out 128)

/-- `PRF₂(σ, N₀ + i)` to `scratch + o + 128 i` for each `i < n`, one at a
time (the working space at lane `wl` is not used). -/
def prfsScalar (N₀ n o _wl : Nat) (c : Impl.Sha3.X86_64.Stream.Callee := .scalar) : Prog isa :=
  seqR (fun i => prf1 (N₀ + i) (sc (o + 128 * i)) c) 0 n

namespace Prf4

open VG.Impl.Sha3.X86_64.X4 (vb st)

/-! Four instances of `PRF₂` at once, in the four 64-bit elements of `ymm`
registers (`Impl/Sha3/X86_64/X4.lean`), in 1600 bytes of working space
from lane `wl` of `scratch` (byte `32 wl`): the four states (interleaved,
800 bytes) and the second buffer of the permutation (800 bytes). The input `σ ‖ N` is 33 bytes, and the
128 bytes of output fewer than the rate of SHAKE256 (136), so the padded
input is one block and the output its permutation's first 128 bytes. -/

/-- The four states, zeroed. -/
def zero (wl : Nat) : List Instr :=
  vb .vpxor .xmm0 .xmm0 .xmm0 :: (List.range 25).flatMap fun i => [st .rbx (wl + i) .xmm0]

/-- Lanes 0–3 of each state: the 32 bytes of `σ`. -/
def sigLanes (wl : Nat) : List Instr :=
  (List.range 4).flatMap fun i => .mov .rax (.mem (at_ .rbx (oG + 32 + 8 * i))) ::
    (List.range 4).flatMap fun k => [.store (at_ .rbx (32 * (wl + i) + 8 * k)) .rax]

/-- Byte 32 of state `k`: the index `N₀ + k`, for `N₀` in `r9`. -/
def nonces (wl : Nat) : List Instr :=
  .mov .rax (.reg .r9) :: (List.range 4).flatMap fun k =>
    [.store8 (at_ .rbx (32 * (wl + 4) + 8 * k)) .rax, .alu .add .rax (.imm 1)]

/-- SHAKE's suffix `0x1f` at byte 33 of each state, and the last bit of the
padding (`0x80`) at byte 135. -/
def pads (wl : Nat) : List Instr :=
  .mov32 .rax (.imm 0x1f) :: ((List.range 4).flatMap fun k => [.store8 (at_ .rbx (32 * (wl + 4) + 8 * k + 1)) .rax]) ++
    .mov32 .rax (.imm 0x80) :: (List.range 4).flatMap fun k => [.store8 (at_ .rbx (32 * (wl + 16) + 8 * k + 7)) .rax]

/-- The arguments of `permute4`. -/
def args (wl : Nat) : List Instr :=
  [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (32 * wl))), .mov .rsi (.reg .rbx),
    .alu .add .rsi (.imm (BitVec.ofNat 32 (32 * (wl + 25))))]

/-- The first 128 bytes of states `0, …, m - 1` to `r8 + 128 k`. -/
def extract (m wl : Nat) : List Instr :=
  (List.range m).flatMap fun k => (List.range 16).flatMap fun i =>
    [.mov .rax (.mem (at_ .rbx (32 * (wl + i) + 8 * k))), .store (at_ .r8 (128 * k + 8 * i)) .rax]

/-- The padded inputs and the arguments of the permutation. -/
def setup (wl : Nat) : List Instr :=
  zero wl ++ sigLanes wl ++ nonces wl ++ pads wl ++ args wl

/-- `PRF₂(σ, N₀ + k)` to `r8 + 128 k` for each `k < m` (at most four), at
once, for `N₀` in `r9`, with the states permuted by `perm` (which keeps `r8`–`r10`). After the
copies, `vzeroupper` clears the upper halves of the vector registers, so
that the SSE code that runs next does not pay for mixing them. -/
def batch (m wl : Nat) (perm : Prog isa) : Prog isa :=
  .seq (.block (setup wl)) (.seq perm (.block (extract m wl ++ [.vop .vzeroupper])))

/-- `r8 := scratch + o` and `r9 := N₀`. -/
def regs (N₀ o : Nat) : List Instr :=
  [.mov .r8 (.reg .rbx), .alu .add .r8 (.imm (BitVec.ofNat 32 o)), .mov32 .r9 (.imm (BitVec.ofNat 32 N₀))]

/-- The next four: `r8 += 512`, `r9 += 4`, `r10 -= 1` (ZF set at 0). -/
def next : List Instr := [.alu .add .r8 (.imm 512), .alu .add .r9 (.imm 4), .alu .sub .r10 (.imm 1)]

/-- `q` batches of four from `N₀` (`q ≥ 1`), to `scratch + o + 512 i`, in a
loop, which leaves `r8` and `r9` at the next. -/
def quads (N₀ q o wl : Nat) (perm : Prog isa) : Prog isa :=
  .seq (.block (regs N₀ o ++ [.mov32 .r10 (.imm (BitVec.ofNat 32 q))]))
    (.loop (.seq (batch 4 wl perm) (.block next)) .ne)

end Prf4

/-- `PRF₂(σ, N₀ + i)` to `scratch + o + 128 i` for each `i < n`, four at a
time: the batches of four in a loop (`quads`), then the last `n mod 4`
with lanes whose outputs are not copied. The states are permuted by `perm`. -/
def prfsX4With (perm : Prog isa) (N₀ n o wl : Nat) : Prog isa :=
  .seq (if n / 4 = 0 then .block [] else Prf4.quads N₀ (n / 4) o wl perm)
    (if n % 4 = 0 then .block []
      else .seq (.block (Prf4.regs (N₀ + 4 * (n / 4)) (o + 512 * (n / 4)))) (Prf4.batch (n % 4) wl perm))

/-- `prfsX4With` that calls the permutation. -/
def prfsX4 (fast : Bool) : Nat → Nat → Nat → Nat → Prog isa := prfsX4With (Impl.Sha3.X86_64.X4.permute4C fast)

/-- `prfsX4` with the permutation inlined, which its proofs are about. -/
def prfsX4I (fast : Bool) : Nat → Nat → Nat → Nat → Prog isa := prfsX4With (Impl.Sha3.X86_64.X4.permute4 fast)

/-- How many of `n` outputs `prfsAvx2` computes one at a time, first:
`n mod 4` when it is 1 or 2. (Four instances at once cost about as much as
two on their own, so this is as fast as running them with lanes whose
outputs are not copied, and the code is shorter; three are four at a time.) -/
def prfsLead (n : Nat) : Nat := if n % 4 = 1 ∨ n % 4 = 2 then n % 4 else 0

/-- The symbol of `prfsX4 fast N₀ n o wl` as a function of its own. -/
def prf4Name (N₀ n o wl : Nat) (fast : Bool) : String :=
  s!"vg_mlkem16_prf4_{N₀}_{n}_{o}_{wl}_" ++ bif fast then "avx512" else "avx2"

/-- `PRF₂(σ, N₀ + i)` to `scratch + o + 128 i` for each `i < n`, with AVX2
(and with `fast` AVX-512VL): the first `prfsLead n` one at a time, and the
others four at a time in a function of their own (`prf4Name`), which every
caller with the same outputs and working space calls: the decapsulation with
`Â` given and the one sampling it, and encapsulation, share it. -/
def prfsAvx2 (fast : Bool) (N₀ n o wl : Nat) : Prog isa :=
  .seq (prfsScalar N₀ (prfsLead n) o wl)
    (.call (prf4Name (N₀ + prfsLead n) (n - prfsLead n) (o + 128 * prfsLead n) wl fast)
      (prfsX4 fast (N₀ + prfsLead n) (n - prfsLead n) (o + 128 * prfsLead n) wl))

namespace Prf8

open VG.Impl.Sha3.X86_64.X4 (vb st)
open VG.Impl.Sha3.X86_64.X4R (lreg)

/-! Up to eight instances of `PRF₂` at once, in the eight 64-bit elements of `zmm`
registers (`X4.permute8C`): `prf8(w = rdi, σ = rsi, n = rdx, out = r8, v = r9)`
writes `PRF₂(σ, N)`, `PRF₂(σ, N + 1)`, … (`n` of them, at most eight) to `out`,
for `v = 0x1f00 + N`. The 2368 bytes at `w` are working space: where the states are in memory, four of them and the four
others. Output `i` is of the state at `8 (i / 2)` into the first
four if `i` is even and into the others otherwise. -/

/-- Lane `j` of every state: the elements of `xmm0`. -/
def lanes (j : Nat) : List Instr := [st .rdi j .xmm0, st .rdi (25 + j) .xmm0]

/-- `rax` in every element of `xmm0`. -/
def spread : List Instr := [.vop (.vmovq .xmm0 .rax), .vop (.vpbroadcastq .l256 .xmm0 .xmm0)]

/-- The lanes that are zero in every state: all but 0 to 4 and 16. -/
def zlane (i : Nat) : Nat := if i < 11 then 5 + i else 6 + i

/-- The padded blocks of `σ ‖ N`, …, `σ ‖ N + 7`: lane 4 has `N` and SHAKE's suffix, and lane 16 the last bit. -/
def fill : List Instr :=
  vb .vpxor .xmm0 .xmm0 .xmm0 :: ((List.range 19).flatMap fun i => lanes (zlane i)) ++
    ((List.range 4).flatMap fun j => .mov .rax (.mem (at_ .rsi (8 * j))) :: (spread ++ lanes j)) ++
    .movImm64 .rax 0x8000000000000000#64 :: (spread ++ lanes 16) ++
    (List.range 4).flatMap fun k => [.store (at_ .rdi (128 + 8 * k)) .r9, .alu .add .r9 (.imm 1),
      .store (at_ .rdi (928 + 8 * k)) .r9, .alu .add .r9 (.imm 1)]

/-- The arguments of the permutation, `n` in `r10`, and 2368 bytes past the working space's start in `rcx`,
which the permutation keeps (`Lanes.back`). -/
def args : List Instr :=
  [.mov .r10 (.reg .rdx), .mov .rsi (.reg .rdi), .alu .add .rsi (.imm 800), .mov .rcx (.reg .rdi), .alu .add .rcx (.imm 2368)]

/-- The first 128 bytes of the state at `rdi` to `r8`. -/
def out : List Instr :=
  (List.range 16).flatMap fun i => [.mov .rax (.mem (at_ .rdi (32 * i))), .store (at_ .r8 (8 * i)) .rax]

/-- The next state, `rsi`, to `rdi`, and the one after the one at `rdi` to `rsi`; and the next output. -/
def next : List Instr :=
  [.mov .rax (.reg .rdi), .alu .add .rax (.imm 8), .mov .rdi (.reg .rsi), .mov .rsi (.reg .rax),
    .alu .add .r8 (.imm 128), .alu .sub .r10 (.imm 1)]

/-! `prf8` itself keeps the eight states in registers, lane `i` in `X4R.lreg i`: it makes them there,
runs the rounds, writes the first 128 bytes of each of the eight to the working space, and copies the
first `n` to `out`. (The states in memory, above, are what `prf7j` and `prf3j` have.) -/

/-- `rax` in every element of `zmm d`. -/
def bcastR (d : XReg) : List Instr := [.vop (.vmovq d .rax), .zop (.vpbroadcastq d d)]

/-- The lanes that are 0 in every state. `zmm15` is 0 from here on. -/
def zeroR : List Instr :=
  .e5op (.bin .vpxorq (.lo .xmm15) (.lo .xmm15) (.lo .xmm15)) ::
    (List.range 19).flatMap fun i => [.e5op (.vmovdqa64 (lreg (zlane i)) (.lo .xmm15))]

/-- Lane 4: `r9` in every state, and 0 to 7 added, `0, 1, …` as `zmm11`, 0 and 1 by turns, and twice `zmm12`,
0 or 1 by the pair, and four times `zmm13`, by the half. -/
def idxR : List Instr :=
  .mov32 .rax (.imm 1) :: (bcastR .xmm10 ++
    ([.zop (.zbin .vpunpcklqdq .xmm11 .xmm15 .xmm10), .zop (.vshufi32x4 .xmm13 .xmm15 .xmm10 0x88),
      .zop (.vshufi32x4 .xmm12 .xmm13 .xmm13 0x88),
      .e5op (.bin .vpaddq (.lo .xmm13) (.lo .xmm13) (.lo .xmm13)), .e5op (.bin .vpaddq (.lo .xmm12) (.lo .xmm12) (.lo .xmm13)),
      .e5op (.bin .vpaddq (.lo .xmm12) (.lo .xmm12) (.lo .xmm12)), .e5op (.bin .vpaddq (.lo .xmm11) (.lo .xmm11) (.lo .xmm12)),
      .mov .rax (.reg .r9)] : List Instr) ++ (bcastR .xmm10 ++
    ([.e5op (.bin .vpaddq (lreg 4) (.lo .xmm10) (.lo .xmm11))] : List Instr)))

/-- Lane `j` of `σ` to every state. -/
def sigR (j : Nat) : List Instr :=
  [.vmovqLoad .xmm10 (at_ .rsi (8 * j)), .zop (.vpbroadcastq .xmm10 .xmm10), .e5op (.vmovdqa64 (lreg j) (.lo .xmm10))]

/-- The padded blocks of `σ ‖ N`, …, `σ ‖ N + 7` to the registers. -/
def fillR : List Instr :=
  zeroR ++ ((List.range 4).flatMap sigR ++
    (.movImm64 .rax 0x8000000000000000#64 :: (bcastR .xmm10 ++ ([.e5op (.vmovdqa64 (lreg 16) (.lo .xmm10))] : List Instr)) ++ idxR))

/-- What the rounds do not change: `n` to `r10`, `out` to `r11`, and the working space to `r8`, where `rowsK` writes. -/
def argsR : List Instr := [.mov .r10 (.reg .rdx), .mov .r11 (.reg .r8), .mov .r8 (.reg .rdi)]

/-- The first 128 bytes of each state to the working space. -/
def rowsR : List Instr :=
  [0, 8].flatMap fun b => Impl.Sha3.X86_64.Shake34.rowsK 128 b false ++ Impl.Sha3.X86_64.Shake34.rowsK 128 b true

/-- An output copied. -/
def copyR : List Instr :=
  (List.range 2).flatMap (fun b => [.e5Load (.lo .xmm10) (at_ .rdi (64 * b)), .e5Store (at_ .r11 (64 * b)) (.lo .xmm10)]) ++
  [.alu .add .rdi (.imm 128), .alu .add .r11 (.imm 128), .alu .sub .r10 (.imm 1)]

end Prf8

open Prf8 in
/-- `vg_mlkem_prf8_avx512`, with the 24 rounds as `rnds`: see above. -/
def prf8With (rnds : Prog isa) : Prog isa :=
  .seq (.block (fillR ++ argsR)) (.seq rnds (.seq (.block rowsR) (.seq (.loop (.block copyR) .ne) (.block [.vop .vzeroupper]))))

/-- `vg_mlkem_prf8_avx512`. -/
def prf8 : Prog isa := prf8With (.call "vg_keccak_rounds8_avx512" (Impl.Sha3.X86_64.X4R.rounds true))

/-- `prf8` with the rounds inlined, which its proofs are about. -/
def prf8I : Prog isa := prf8With (Impl.Sha3.X86_64.X4R.rounds true)

/-- `PRF₂(σ, N₀ + i)` to `scratch + o + 128 i` for each `i < n`, `n ≤ 8`, with `prf8`. -/
def prf8At (N₀ n o wl : Nat) : Prog isa :=
  .seq (.block (lea .rdi (sc (32 * wl)) ++ lea .rsi sigP ++ lea .r8 (sc o) ++
    ([.mov32 .rdx (.imm (BitVec.ofNat 32 n)), .mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N₀)))] : List Instr)))
    (.call "vg_mlkem_prf8_avx512" prf8)

/-- `vg_keccak_f1600_avx512`, the permutation of the outputs that `prfsAvx512` computes one at a time. -/
def prfCallee : Impl.Sha3.X86_64.Stream.Callee where
  name := "vg_keccak_f1600_avx512"
  code := Impl.Sha3.X86_64.Zmm.permute
  suffix := "_avx512"
  vec := .avx
  blocksName := "vg_keccak_absorb_blocks_avx512"
  blocksCode := Impl.Sha3.X86_64.Zmm.absorbBlocks

/-- `PRF₂(σ, N₀ + i)` to `scratch + o + 128 i` for each `i < n`, with AVX-512: up to four
as `prfsAvx2` does, and of more the last eight at once and any others one at a time (`prfCallee`). -/
def prfsAvx512 (N₀ n o wl : Nat) : Prog isa :=
  if n ≤ 4 then prfsAvx2 true N₀ n o wl
  else .seq (prfsScalar N₀ (n - 8) o wl prfCallee) (prf8At (N₀ + (n - 8)) (n - (n - 8)) (o + 128 * (n - 8)) wl)

/-- An implementation of the products of K-PKE (`Kpke16.lean`). -/
inductive KMul
  | avx2
  | avx512
  deriving DecidableEq

/-- An implementation of `vg_mlkem_sample_ntt4` to call (its symbol and its
code), and of the computation of several outputs of `PRF₂` that goes with
it, which its callers inline: `prfs N₀ n o wl` writes `PRF₂(σ, N₀ + i)`
(with `σ` at `G + 32`) to `scratch + o + 128 i` for each `i < n`, with the
working space from lane `wl` of `scratch`. The top-level functions, which
use both, are emitted once for each (`Generic/MlKemSample4/X86_64/`). -/
structure Callee4 where
  name : String
  code : Prog isa
  prfs : Nat → Nat → Nat → Nat → Prog isa
  /-- The polynomial arithmetic that goes with it. -/
  arith : Arith
  /-- The symbol and code of the same implementation with 16-bit
  coefficients, if it has one. -/
  s16 : Option (String × Prog isa)
  /-- The function encapsulation calls to sample three entries of the
  matrix with 16-bit coefficients while absorbing three blocks of `ek`
  into `H`'s sponge (`Sample4.sampleHC fast`), if the implementation
  has one. -/
  batchH16 : Option (Prog isa)
  /-- The function key generation calls to sample three entries of the
  matrix with 16-bit coefficients while absorbing the first `m` of three
  blocks of `ek` into `H`'s sponge (`Sample4.sampleHMC fast m`), if the
  implementation has one. -/
  batchHM16 : Option (Nat → Prog isa)
  /-- The function key generation and encapsulation call (`prfName`) to sample
  three entries of the matrix with 16-bit coefficients while computing
  `PRF₂(σ, N₀)`, `PRF₂(σ, N₀ + 1)` and `PRF₂(σ, N₀ + 2)`
  (`Sample4.samplePC fast`), if the implementation has one. -/
  batchP16 : Option (Prog isa)
  /-- The function encapsulation calls (`gName`) to sample three entries of the matrix
  while computing `(K, r) = G(m)`, `PRF₂(r, N₀ + 1)` and `PRF₂(r, N₀ + 2)`
  (`Sample4.sampleGC fast`), if the implementation has one. -/
  batchG16 : Option (Prog isa)
  /-- The products of K-PKE that go with `s16`. -/
  mul : KMul
  /-- Whether matrices of 16 entries are sampled eight at a time (`Sample8.lean`), with AVX-512. -/
  s8 : Bool
  /-- Whether the matrices sampled eight at a time are sampled with AVX512_VBMI2 (`Sample4.cbody`). -/
  cmp : Bool
  /-- The permutation of the sponge functions the hashes of one input at a
  time call (`hashAtWith`): `G` and `H(ek)`. -/
  keccak : Impl.Sha3.X86_64.Stream.Callee

/-- How the functions over an implementation reach its permutation's sponge
functions (`Fn.entry`). -/
inductive Entry
  /-- By name: the functions' code is the implementation's own. -/
  | direct
  /-- Through slots that each function's entry fills: its code is shared with
  every implementation that differs only in the permutation. -/
  | slots
  deriving DecidableEq

/-- `c`, calling the sponge functions with their addresses in `r11`, as the
calls through an entry's slots reach them: the code whose proof is that of the
shared code. -/
def Callee4.lea (c : Callee4) : Callee4 :=
  { c with keccak := { c.keccak with via := .lea } }

/-- `c`, calling the sponge functions through the slots of an entry
(`Fn.entry`): they are 32 bytes above `rsp` in the bodies, which the functions
with their working space call (`CallWipe.X86_64.callWipe`, 24 bytes). -/
def Callee4.slots (c : Callee4) : Callee4 :=
  { c with keccak := { c.keccak with via := .slots 32 } }

/-- A distinct internal symbol for this implementation's matrix/hash fragment. -/
def Callee4.hashName (c : Callee4) : String :=
  match c.s16 with
  | some (name, _) => name.replace "vg_mlkem16_sample_ntt4" "vg_mlkem16_sample_hash"
  | none => c.name ++ "_hash"

/-- The symbol of `batchP16`. -/
def Callee4.prfName (c : Callee4) : String :=
  match c.s16 with
  | some (name, _) => name.replace "vg_mlkem16_sample_ntt4" "vg_mlkem16_sample_prf"
  | none => c.name ++ "_prf"

/-- The symbol of `batchG16`. -/
def Callee4.gName (c : Callee4) : String :=
  match c.s16 with
  | some (name, _) => name.replace "vg_mlkem16_sample_ntt4" "vg_mlkem16_sample_g"
  | none => c.name ++ "_g"

/-- The symbol and code of the sampler absorbing `m` blocks: `b m`, or `batchH16` for three. -/
def Callee4.hashBlocks (c : Callee4) (b : Nat → Prog isa) (m : Nat) : String × Prog isa :=
  let n := match c.s16 with
    | some (name, _) => name.replace "vg_mlkem16_sample_ntt4" ("vg_mlkem16_sample_hash" ++ toString m)
    | none => c.name ++ "_hash" ++ toString m
  if m = 3 then
    match c.batchH16 with
    | some h => (c.hashName, h)
    | none => (n, b m)
  else (n, b m)

def Callee4.scalar : Callee4 := ⟨"vg_mlkem_sample_ntt4", Sample4.sampleNTT4, prfsScalar, .sse, none,
  none, none, none, none, .avx2, false, false, .scalar⟩
/-- Four-way sampling with AVX2, with 16-bit coefficients; the functions of
`u32`s, which callers run only without `s16`, are the baseline's sampler. -/
def Callee4.avx2 : Callee4 :=
  ⟨"vg_mlkem_sample_ntt4", Sample4.sampleNTT4, prfsAvx2 false, .sse16,
    some ("vg_mlkem16_sample_ntt4_avx2", Sample4.ntt4C false),
    some (Sample4.sampleHC false), some (Sample4.sampleHMC false), some (Sample4.samplePC false),
    some (Sample4.sampleGC false), .avx2, false, false, .scalar⟩

/-- Four-way sampling with AVX-512VL quadword rotates. -/
def Callee4.avx512 : Callee4 :=
  ⟨"vg_mlkem_sample_ntt4", Sample4.sampleNTT4, prfsAvx512, .sse512,
    some ("vg_mlkem16_sample_ntt4_avx512", Sample4.ntt4C true),
    some (Sample4.sampleHC true), some (Sample4.sampleHMC true), some (Sample4.samplePC true),
    some (Sample4.sampleGC true), .avx512, true, false, .scalar⟩

/-- `avx512`, sampling with AVX512_VBMI2. -/
def Callee4.vbmi2 : Callee4 :=
  ⟨"vg_mlkem_sample_ntt4", Sample4.sampleNTT4, prfsAvx512, .sse512,
    some ("vg_mlkem16_sample_ntt4_vbmi2", Sample4.ntt4C true true),
    some (Sample4.sampleHC true true), some (fun m => Sample4.sampleHMC true m true), some (Sample4.samplePC true true),
    some (Sample4.sampleGC true true), .avx512, true, true, .scalar⟩

/-- `SampleNTT` of the four seeds at `scratch` to the four polynomials from
`a`, with the working space `scr` (8192 bytes), and `r15 ← r15 ∧ result`. -/
def sample4At (c : Callee4) (a scr : Ptr) : Prog isa :=
  .seq (.block (lea .rdi (sc 0) ++ lea .rsi a ++ lea .rdx scr))
    (.seq (.call c.name c.code) (.block [.alu32 .and .r15 (.reg .rax)]))

/-- Entries `e₀, …, e₀ + 3` of a matrix of `n` columns (entry `e = n i + j`),
from polynomial `a`, with `SampleNTT` on the four seeds at once. -/
def quad (c : Callee4) (n e₀ : Nat) (a scr : Ptr) : Prog isa :=
  .seq (seedAt .gpr 0 (e₀ / n) (e₀ % n)) (.seq (seedAt .gpr 1 ((e₀ + 1) / n) ((e₀ + 1) % n))
    (.seq (seedAt .gpr 2 ((e₀ + 2) / n) ((e₀ + 2) % n)) (.seq (seedAt .gpr 3 ((e₀ + 3) / n) ((e₀ + 3) % n))
      (sample4At c a scr))))

/-- `c` if every `SampleNTT` so far succeeded (`r15 ≠ 0`). -/
def ifOk (c : Prog isa) : Prog isa :=
  .seq (.block [.alu32 .test .r15 (.reg .r15)]) (.ite .ne c (.block []))

/-- `c` if every `SampleNTT` so far succeeded, `d` if one did not. -/
def ifOkElse (c d : Prog isa) : Prog isa :=
  .seq (.block [.alu32 .test .r15 (.reg .r15)]) (.ite .ne c d)

/-! ## Entry and exit -/

/-- The callee-saved registers the top-level functions save, at `scratch + 840 + 8k`. -/
def savedRegs : List Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Save the callee-saved registers in the working space at `scr`, keep `scr`
in `rbx` and the pointers in the other registers (`moves`), and `r15 ← 1`. -/
def topPro (scr : Reg) (moves : List (Reg × Reg)) : List Instr :=
  (List.range 6).map (fun k => .store (at_ scr (oSV + 8 * k)) (savedRegs.getD k .rbx)) ++
    [.mov .rbx (.reg scr)] ++ moves.map (fun m => .mov m.1 (.reg m.2)) ++ [.mov32 .r15 (.imm 1)]

/-- Return `r15`, and restore the callee-saved registers (`rbx` last) but
`rbp`, which the functions never write. -/
def topEpi : List Instr :=
  .mov32 .rax (.reg .r15) ::
    ((List.range 4).map fun k => .mov (savedRegs.getD (5 - k) .rbx) (.mem (at_ .rbx (oSV + 8 * (5 - k))))) ++
    [.mov .rbx (.mem (at_ .rbx oSV))]

end VG.Impl.MlKem.X86_64
