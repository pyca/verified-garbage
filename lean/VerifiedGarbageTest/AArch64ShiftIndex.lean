module

import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-!
# AArch64 shifted, bitfield, 32-bit, conditional and byte-vector forms, and register-offset, unscaled, post-index and structure accesses

Expected results of the cases that name no other source were produced by the
model's machine code for them on an Arm Neoverse-N1 (r3p1, in a virtual machine),
which ran each instruction with the registers (but `x18` and `sp`), the flags
and a buffer of memory set beforehand and read back after it. These are
instruction-semantic checks, not cryptographic known-answer vectors.
-/

namespace VG.Test.AArch64ShiftIndex
open AArch64

/-- The address of the buffer. -/
def base : BitVec 64 := 0x10000000000

/-- A state with the flags `f` (N in bit 3, V in bit 0), the registers of `g`
and the vector registers of `v`; byte `k` of the buffer is the low byte of `37 * k + 11`. -/
def input (f : Nat) (g : List (Reg × BitVec 64)) (v : List (VReg × BitVec 128)) : State where
  gpr r := (g.lookup r).getD 0xdeadbeefdeadbeef
  v r := (v.lookup r).getD 0
  sp := 0x1000
  nf := f.testBit 3
  zf := f.testBit 2
  c := f.testBit 1
  vf := f.testBit 0
  mem a := BitVec.ofNat 8 ((a - base).toNat * 37 + 11)
  rd := []
  wr := [⟨base, 65536⟩]

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def gprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
  .x16, .x17, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]
def vregs : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15,
  .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]

/-- What `i` does to `input f g v`: the flags after it, and every register (a
vector register as its high and low halves) and every byte of memory near an
address it accesses (by its offset in the buffer) that it changed. -/
def run (f : Nat) (g : List (Reg × BitVec 64)) (i : Instr) (v : List (VReg × BitVec 128) := []) : String :=
  let s := input f g v
  match exec i s with
  | none => "fault"
  | some t =>
    let fl := hex (8 * t.nf.toNat + 4 * t.zf.toNat + 2 * t.c.toNat + t.vf.toNat)
    let gs := gprs.filterMap fun r => if t.gpr r = s.gpr r then none else some s!"x{r.index}={hex (t.gpr r).toNat}"
    let vs := vregs.filterMap fun r => if t.v r = s.v r then none else
      some s!"v{r.index}={hex ((t.v r).toNat / 2 ^ 64)}:{hex ((t.v r).toNat % 2 ^ 64)}"
    let ms := ((addrs i s).take 1).flatMap fun a => (List.range 80).filterMap fun k =>
      let a := a - 16 + BitVec.ofNat 64 k
      if t.mem a = s.mem a then none else some s!"m{hex (a - base).toNat}={hex (t.mem a).toNat}"
    " ".intercalate (fl :: gs ++ vs ++ ms)

/-! ## `ccmp n, m, #nzcv, cond` -/

#guard run 0x3 [(.x8, 0xbd142ce7ba18ef7b), (.x28, 0xb4f0afd37289eb27)] (.ccmpR .x .x8 .x28 4 .hs) == "2"
#guard run 0x2 [(.x26, 0xfdd605acc08dfa24), (.x28, 0x0)] (.ccmpR .w .x28 .x26 2 .vs) == "2"
#guard run 0xb [(.x12, 0xafd2a14b81c80bad), (.x24, 0xfffffffffffffffa)] (.ccmpR .x .x12 .x24 9 .eq) == "9"
#guard run 0x2 [(.x4, 0x0), (.x16, 0xfffffffffffffffa)] (.ccmpR .w .x16 .x4 14 .hs) == "a"
#guard run 0x7 [(.x1, 0xfffffffffffffffa), (.x13, 0xc566ab5abca46831)] (.ccmpR .x .x13 .x1 0 .ne) == "0"
#guard run 0x0 [(.x13, 0x69c2cc66e1643f5f), (.x21, 0xd36ca6a59b4fc9ee)] (.ccmpR .x .x21 .x13 9 .gt) == "3"
#guard run 0x2 [(.x25, 0x6), (.x26, 0x80000000)] (.ccmpR .x .x25 .x26 7 .ge) == "8"
#guard run 0x6 [(.x14, 0xc841255daf75282f), (.x22, 0xc59bbd383561bf01)] (.ccmpR .w .x14 .x22 0 .pl) == "3"
#guard run 0x8 [(.x1, 0x5), (.x9, 0xfffffffffffffffa)] (.ccmpR .w .x9 .x1 1 .hi) == "1"
#guard run 0x3 [(.x6, 0xd8d377a6ff269e46), (.x24, 0xd3d95286b45dd436)] (.ccmpR .w .x6 .x24 7 .gt) == "7"
#guard run 0xf [(.x8, 0x6), (.x28, 0xaf88e25ba2a2a5cd)] (.ccmpR .w .x28 .x8 4 .pl) == "4"
#guard run 0xe [(.x26, 0x6cbe0651fce3887b), (.x28, 0x2)] (.ccmpR .x .x28 .x26 4 .gt) == "4"
#guard run 0xd [(.x4, 0x0), (.x28, 0x4)] (.ccmpR .w .x4 .x28 14 .gt) == "e"
#guard run 0x0 [(.x21, 0xae6cbcb6f36ff9cd), (.x23, 0x8cb713c3f17c9137)] (.ccmpR .w .x21 .x23 8 .le) == "8"

/-! ## 32-bit `cmp` and `subs`, and immediates shifted by 12 -/

#guard run 0x7 [(.x7, 0xab76707498790ea3), (.x8, 0x4)] (.cmp32 .x7 .x8) == "a"
#guard run 0x8 [(.x4, 0x635193df5a99da92), (.x14, 0x6)] (.cmp32 .x14 .x4) == "8"
#guard run 0x2 [(.x0, 0x67a094d65e8172db), (.x25, 0x9e83a16cb9214e64)] (.cmp32 .x0 .x25) == "9"
#guard run 0xf [(.x6, 0xe4dc4e26c0eaa538), (.x15, 0xfffffffffffffffa)] (.cmp32 .x15 .x6) == "2"
#guard run 0xf [(.x22, 0xfffffffffffffffa), (.x24, 0xfffffffffffffffa)] (.cmp32 .x22 .x24) == "6"
#guard run 0xb [(.x11, 0x6), (.x15, 0xfffffffffffffffa)] (.cmp32 .x11 .x15) == "0"
#guard run 0x8 [(.x3, 0xfffffffffffffd68)] (.cmpImm32 .x3 663) == "a"
#guard run 0xa [(.x30, 0x63193f325990c94e)] (.cmpImm32 .x30 1469) == "2"
#guard run 0x2 [(.x9, 0x26)] (.cmpImm32 .x9 39) == "8"
#guard run 0xf [(.x13, 0xc3d)] (.cmpImm32 .x13 3133) == "6"
#guard run 0x0 [(.x29, 0x80000000)] (.cmpImm32 .x29 2938) == "3"
#guard run 0x1 [(.x0, 0xbd08a5fad544f911)] (.subsImm32 .x0 .x0 0) == "a x0=d544f911"
#guard run 0xe [(.x2, 0x6379e3cbd6bb23db), (.x12, 0xc0d526152d21b40c)] (.subsImm32 .x2 .x12 6) == "2 x2=2d21b406"
#guard run 0x8 [(.x3, 0x8000000000000000)] (.subsImm32 .x3 .x3 3159) == "8 x3=fffff3a9"
#guard run 0x3 [(.x1, 0xc3d), (.x25, 0x72dad32c7735f37d)] (.subsImm32 .x25 .x1 3133) == "6 x25=0"
#guard run 0x6 [(.x5, 0xc994bf6fb6295644), (.x30, 0x80000000)] (.subsImm32 .x5 .x30 1547) == "3 x5=7ffff9f5"
#guard run 0x6 [(.x16, 0xbc7ec29b71863606)] (.cmpImm12 .w .x16 1066) == "2"
#guard run 0xb [(.x9, 0x9fefff)] (.cmpImm12 .w .x9 2559) == "8"
#guard run 0xe [(.x8, 0xaaaff57ec1466e2f)] (.cmpImm12 .x .x8 2288) == "a"
#guard run 0x5 [(.x28, 0xffffffffffffffff)] (.cmpImm12 .w .x28 897) == "a"
#guard run 0x7 [(.x23, 0x2)] (.cmpImm12 .x .x23 2782) == "8"
#guard run 0xc [(.x6, 0x6e8d827465962943)] (.cmpImm12 .x .x6 4056) == "2"
#guard run 0x6 [(.x9, 0xd2ac726716a81e59)] (.subsImm12 .w .x9 .x9 1287) == "2 x9=1657ae59"
#guard run 0xd [(.x9, 0x75000)] (.subsImm12 .x .x9 .x9 117) == "6 x9=0"
#guard run 0x0 [(.x23, 0xef573e343ed275f5), (.x26, 0xffffffffffbd5fff)] (.subsImm12 .x .x26 .x23 1066) == "a x26=ef573e343e8fd5f5"
#guard run 0x3 [(.x2, 0xc8a25d2ff3d36bf8), (.x12, 0x221fff)] (.subsImm12 .x .x2 .x12 546) == "8 x2=ffffffffffffffff"
#guard run 0x9 [(.x5, 0xad1c957e99b45497), (.x15, 0x72dd4eb300a2b6c5)] (.subsImm12 .x .x5 .x15 3705) == "2 x5=72dd4eb2ffbb26c5"
#guard run 0x8 [(.x22, 0x6ff92b3f7c1551eb), (.x29, 0xfffffffffffffffe)] (.subsImm12 .w .x22 .x29 2314) == "a x22=ff6f5ffe"
#guard run 0x5 [(.x7, 0x6e13b56605e929f9), (.x22, 0x8a68f998348a5aa8)] (.addImm12 .x .x22 .x7 1157) == "5 x22=6e13b566063179f9"
#guard run 0xb [(.x1, 0xffffffffff27dfff), (.x29, 0xd82001)] (.addImm12 .w .x1 .x29 3458) == "b x1=1b04001"
#guard run 0xa [(.x0, 0x1), (.x14, 0xb2e6b52282f1963b)] (.addImm12 .w .x0 .x14 754) == "a x0=8320b63b"
#guard run 0xf [(.x6, 0x80000000), (.x23, 0x7fffffff)] (.addImm12 .x .x6 .x23 32) == "f x6=8001ffff"
#guard run 0x8 [(.x16, 0x8359827aea8348ee), (.x22, 0x95566382cea31efb)] (.subImm12 .x .x16 .x22 117) == "8 x16=95566382ce9bcefb"
#guard run 0xf [(.x20, 0xffffffffff743fff), (.x29, 0x0)] (.subImm12 .w .x20 .x29 2236) == "f x20=ff744000"
#guard run 0x8 [(.x21, 0xffffffffff8e3fff)] (.subImm12 .w .x21 .x21 1820) == "8 x21=ff1c7fff"
#guard run 0x3 [(.x1, 0x9061ac3beb68859b), (.x10, 0x982df4724845cb7f)] (.subImm12 .x .x1 .x10 1690) == "3 x1=982df47247dc2b7f"

/-! ## Shifted registers, `neg` and `bic` -/

#guard run 0xd [(.x8, 0xf44a8fb95ae19af7), (.x16, 0xf87ca1b4035f1e92), (.x27, 0x6)] (.addShift .lsr .x .x27 .x8 .x16 9) == "d x27=f4c6ce0a34e34a86"
#guard run 0x3 [(.x1, 0xfffffffffffffffa), (.x6, 0xb2c5bc0818057565), (.x7, 0xd983f69f4469abcd)] (.addShift .lsr .w .x6 .x1 .x7 24) == "3 x6=3e"
#guard run 0x8 [(.x6, 0xea0f96f56de1bfc1), (.x7, 0xe7e1b73c1989b158), (.x20, 0xfffffffffffffffa)] (.addShift .lsl .x .x6 .x20 .x7 32) == "8 x6=1989b157fffffffa"
#guard run 0x8 [(.x3, 0xfffffffffffffffa), (.x4, 0xdb027b0880d749ae), (.x28, 0x7ed622a44587cc99)] (.addShift .lsl .w .x3 .x28 .x4 13) == "8 x3=2ebd8c99"
#guard run 0x0 [(.x7, 0x7cce2b27bc7cd457), (.x26, 0x4), (.x28, 0x7fffffff)] (.addShift .lsr .x .x26 .x28 .x7 48) == "0 x26=80007ccd"
#guard run 0xa [(.x1, 0x82bfb8348078da9d), (.x11, 0xaf23ba85551abc08), (.x24, 0x6b68890746b88931)] (.addShift .lsl .x .x11 .x24 .x1 44) == "a x11=f912590746b88931"
#guard run 0x2 [(.x13, 0xb770465cfe0e2ce4), (.x14, 0x100000000)] (.subShift .lsr .x .x14 .x13 .x14 2) == "2 x14=b770465cbe0e2ce4"
#guard run 0x5 [(.x13, 0xfffffffffffffffa), (.x14, 0xb7e026b93376ac9a)] (.subShift .lsr .x .x14 .x13 .x14 2) == "5 x14=d207f651b32254d4"
#guard run 0x7 [(.x0, 0x7fffffffffffffff), (.x16, 0xa136016ba4187c63), (.x22, 0x6d657ee3e97bd1be)] (.subShift .lsr .x .x0 .x22 .x16 7) == "7 x0=6c2312e11233a0c6"
#guard run 0x5 [(.x2, 0xd8c78fe791f23435), (.x20, 0xc18bfe3cb2a8db42), (.x24, 0x882df7d2ea44ebbe)] (.subShift .lsr .x .x20 .x2 .x24 28) == "5 x20=d8c78fdf0f12b707"
#guard run 0xb [(.x0, 0x80000000), (.x4, 0xe1dfcd78db52a12d), (.x9, 0x8f12dd8916c5d816)] (.subShift .lsr .x .x0 .x9 .x4 49) == "b x0=8f12dd8916c56727"
#guard run 0xc [(.x12, 0x8000000000000001), (.x16, 0xd02f50d2896c55ae), (.x24, 0xa4103c3b269471e9)] (.subShift .lsr .w .x16 .x24 .x12 3) == "c x16=269471e9"
#guard run 0x9 [(.x7, 0x80d55af6aac3b655), (.x20, 0x9dadac516e93c855), (.x27, 0x70d32cad0ae9147f)] (.subShift .lsr .w .x20 .x27 .x7 14) == "9 x20=ae66971"
#guard run 0x0 [(.x0, 0xd85fb0cf52896b9b), (.x24, 0xc3fed4953819380f)] (.subShift .lsr .w .x24 .x0 .x24 24) == "0 x24=52896b63"
#guard run 0xa [(.x8, 0x9802440e3fb6f4d0), (.x20, 0x671cffc7c9cc236a), (.x30, 0x654ee97bb8285c5f)] (.subShift .lsl .x .x20 .x8 .x30 7) == "a x20=f08d86322b88c550"
#guard run 0xf [(.x2, 0x815c40d27aaebaa7), (.x20, 0xc69619bd73c4aacc), (.x24, 0xbdef77b9590ed0fd)] (.subShift .lsl .x .x20 .x2 .x24 28) == "f x20=ebcb53c2aaaebaa7"
#guard run 0x3 [(.x22, 0x84d0589768d3e6f7), (.x23, 0xeaa1c0b1e4e78a2f)] (.subShift .lsl .x .x23 .x23 .x22 49) == "3 x23=1cb3c0b1e4e78a2f"
#guard run 0xb [(.x6, 0xaa8e4611ae19e2d9), (.x28, 0xfffffffffffffffa), (.x30, 0xe37a53c0db46d086)] (.subShift .lsl .w .x28 .x6 .x30 3) == "b x28=d3e35ea9"
#guard run 0x7 [(.x0, 0x948db6f8e0108ab2), (.x9, 0x74decd6b065785ab), (.x25, 0xbc2079f664fba63c)] (.subShift .lsl .w .x0 .x9 .x25 14) == "7 x0=1cc885ab"
#guard run 0x3 [(.x0, 0xfb4fdd79e92e7a64), (.x24, 0xb0f63f3fe4f6ac5c)] (.subShift .lsl .w .x24 .x0 .x24 24) == "3 x24=8d2e7a64"
#guard run 0xe [(.x0, 0xa64e7a246353aeb5)] (.neg .x0 .x0) == "e x0=59b185db9cac514b"
#guard run 0x1 [(.x0, 0x2), (.x5, 0x8000000000000000)] (.neg .x0 .x5) == "1 x0=8000000000000000"
#guard run 0xf [(.x3, 0x0)] (.neg .x3 .x3) == "f"
#guard run 0x7 [(.x3, 0xa5588198e579621c), (.x11, 0xb9c59196e0dbe00a)] (.neg .x3 .x11) == "7 x3=463a6e691f241ff6"
#guard run 0x7 [(.x11, 0xf2a885a9a31a67e2), (.x13, 0x63905707ff5564ef)] (.neg .x13 .x11) == "7 x13=d577a565ce5981e"
#guard run 0xa [(.x10, 0x6), (.x24, 0xdb318f6c25c63bdb)] (.neg .x24 .x10) == "a x24=fffffffffffffffa"
#guard run 0x0 [(.x8, 0x6c34c3e0182394fc), (.x13, 0xd238c0e89c61b485), (.x26, 0x858023a4f9b5e684)] (.addsShift .lsr .x .x13 .x8 .x26 4) == "0 x13=748cc61a67bef364"
#guard run 0x7 [(.x1, 0x8000000000000000), (.x6, 0xb1661f19fda2696d), (.x13, 0xb92c29063b2fa47a)] (.addsShift .lsr .x .x1 .x6 .x13 0) == "3 x1=6a92482038d20de7"
#guard run 0x7 [(.x2, 0x9d0254ef44074782), (.x12, 0xac5965953e159047), (.x13, 0x2)] (.addsShift .lsl .w .x12 .x2 .x13 26) == "0 x12=4c074782"
#guard run 0xa [(.x0, 0x64ed6d9626af8308), (.x1, 0xfffffffffffffffa), (.x13, 0x6)] (.addsShift .lsl .x .x0 .x13 .x1 20) == "8 x0=ffffffffffa00006"
#guard run 0x9 [(.x6, 0xfffffffffffffffa), (.x10, 0xfffffffffffffffa), (.x29, 0xfffffffffffffffa)] (.addsShift .lsl .w .x29 .x6 .x10 31) == "8 x29=fffffffa"
#guard run 0x9 [(.x1, 0x6), (.x4, 0xfffffffffffffffa), (.x20, 0x6)] (.addsShift .lsl .w .x20 .x4 .x1 28) == "2 x20=5ffffffa"
#guard run 0x8 [(.x5, 0xac23915ed05fdc39), (.x9, 0xfffffffffffffffa), (.x26, 0x9b3c563a75148bcc)] (.addsShift .lsl .x .x5 .x9 .x26 12) == "a x5=c563a75148bcbffa"
#guard run 0xd [(.x8, 0x8000000000000000), (.x13, 0xa4e35d16bd60587c), (.x26, 0xfc6b0fb5b41d01ff)] (.addsShift .lsl .x .x13 .x8 .x26 4) == "3 x13=46b0fb5b41d01ff0"
#guard run 0xc [(.x17, 0xf178c9b460ab0c9a), (.x26, 0x952c8d218ac71699)] (.cmpShift .lsr .x .x17 .x26 32) == "a"
#guard run 0x9 [(.x7, 0xbc62019376705616), (.x24, 0xfffffffffffffffa)] (.cmpShift .lsl .x .x24 .x7 46) == "a"
#guard run 0x8 [(.x1, 0xfffffffffffffffe), (.x10, 0x9a1843068505c636)] (.cmpShift .lsl .x .x1 .x10 59) == "2"
#guard run 0x2 [(.x16, 0xffffffff), (.x25, 0x7b7d174b3fdc8abb)] (.cmpShift .lsr .w .x25 .x16 3) == "2"
#guard run 0x1 [(.x4, 0x93389c6139fd079e), (.x5, 0x9bbbda32218f57dc)] (.cmpShift .lsl .w .x5 .x4 29) == "0"
#guard run 0xb [(.x4, 0xdecb8800004ea0bf), (.x28, 0xffffffff)] (.cmpShift .lsr .w .x28 .x4 13) == "a"
#guard run 0x0 [(.x0, 0xb3b294c9b496cad5), (.x23, 0x5)] (.cmpShift .lsl .w .x0 .x23 23) == "a"
#guard run 0x5 [(.x23, 0xb027b27c3c8da5a1), (.x30, 0xc8e9c1e8ea76f879)] (.cmpShift .lsl .w .x30 .x23 15) == "2"
#guard run 0xc [(.x10, 0x616490efd9a1f604), (.x28, 0x85a07a78b29e5a34), (.x29, 0x7ff675157e2cf70c)] (.logicShift .eor .lsl .w .x29 .x28 .x10 11) == "c x29=bd2e7a34"
#guard run 0xb [(.x9, 0x5), (.x10, 0x8b202c07fdde7516), (.x24, 0xd5f0db2a053930be)] (.logicShift .eor .lsr .w .x9 .x24 .x10 5) == "b x9=2d7c316"
#guard run 0xe [(.x7, 0x7614740893b2a2c1), (.x12, 0xf3b799bb4ba62069), (.x13, 0xcc196a4cc810eb15)] (.logicShift .orr .lsr .x .x12 .x7 .x13 4) == "e x12=7ed5f6acdfb3aef1"
#guard run 0xc [(.x6, 0xa01592cbb7810ec3), (.x7, 0x6f823bc238b0bfa2), (.x17, 0x5)] (.logicShift .orr .lsl .x .x17 .x6 .x7 6) == "c x17=e09ff2cfbfafeec3"
#guard run 0x1 [(.x10, 0xcaa716e3df888a5c), (.x16, 0xc5fe78941dce83f2), (.x23, 0xa7535593319adfff)] (.logicShift .and .lsl .x .x10 .x16 .x23 23) == "1 x10=c19848041d800000"
#guard run 0x8 [(.x3, 0xa03bf0d8eedd3f0e), (.x4, 0xb7372fce288ad81f), (.x28, 0x89ab63095cab1ef3)] (.logicShift .and .lsr .w .x3 .x28 .x4 13) == "8 x3=10452"
#guard run 0xe [(.x3, 0xad240c88bd1c0284), (.x4, 0xd7eb463ca9d10f19), (.x28, 0xe064b49f6cd23ffa)] (.logicShift .eor .lsl .x .x3 .x28 .x4 51) == "e x3=98acb49f6cd23ffa"
#guard run 0x2 [(.x12, 0x4), (.x22, 0xfffffffffffffffa), (.x23, 0xe4996653a1f21ab8)] (.logicShift .and .lsr .x .x22 .x12 .x23 17) == "2 x22=0"
#guard run 0xb [(.x2, 0xa105240bf5319f8b), (.x23, 0xfffffffffffffffa), (.x27, 0xa9fe7010d61e03b6)] (.logicShift .eor .lsr .x .x2 .x27 .x23 51) == "b x2=a9fe7010d61e1c49"
#guard run 0xb [(.x1, 0xba6370a675f5f930), (.x3, 0xfffffffffffffffa), (.x4, 0x8c9af7bf9207a717)] (.logicShift .and .lsl .w .x3 .x1 .x4 23) == "b x3=1800000"
#guard run 0x6 [(.x2, 0xfaca5a7d3f47e48d), (.x7, 0xef28eea62448af44), (.x17, 0xdb5aac95de18948e)] (.logicShift .orr .lsr .w .x17 .x2 .x7 28) == "6 x17=3f47e48f"
#guard run 0x3 [(.x1, 0xdc3d806ad36a6ab1), (.x11, 0xffffffff), (.x24, 0x63016d45289d6c51)] (.logicShift .orr .lsl .w .x11 .x24 .x1 6) == "3 x11=fa9fec51"
#guard run 0x7 [(.x5, 0xe07ab314387e05e2), (.x17, 0x782857bccf711c25), (.x30, 0xe56d2256954166d5)] (.bic .x .x17 .x30 .x5) == "7 x17=505004285016215"
#guard run 0x7 [(.x7, 0x754eb5052979fb12), (.x22, 0x5), (.x25, 0x614afba48720375e)] (.bic .w .x7 .x22 .x25) == "7 x7=1"
#guard run 0x7 [(.x17, 0x5), (.x19, 0xfffffffffffffffa), (.x20, 0xfffffffffffffffa)] (.bic .x .x20 .x19 .x17) == "7"
#guard run 0x6 [(.x7, 0x7acc465712ab9eb8), (.x17, 0x5), (.x20, 0x7fffffffffffffff)] (.bic .w .x20 .x7 .x17) == "6 x20=12ab9eb8"

/-! ## Bitmask immediates, and 32-bit `mov` -/

#guard run 0xb [(.x9, 0x2), (.x29, 0x86c03074c903152e)] (.andImm32 .x9 .x29 62 25) == "b x9=903152c"
#guard run 0xe [(.x21, 0xfe3738fc873972af), (.x22, 0xa9a9768245346d1f)] (.andImm32 .x21 .x22 50 30) == "e x21=45344d1f"
#guard run 0x3 [(.x0, 0xffffc1ffffffc200), (.x2, 0xf38501b05ae03110)] (.andImm32 .x2 .x0 18 26) == "3 x2=ffffc000"
#guard run 0x1 [(.x13, 0x1), (.x28, 0x9689976df9466cc9)] (.andImm32 .x13 .x28 3 22) == "1 x13=e0066cc9"
#guard run 0x0 [(.x0, 0x60006000600060), (.x14, 0x6000600060005f)] (.andsImm .x0 .x14 0 27 33) == "0 x0=60006000600040"
#guard run 0x5 [(.x12, 0xd0df5aedc9869c88), (.x29, 0x1ffffffffff8000)] (.andsImm .x29 .x12 1 7 21) == "8 x29=d000000000001c88"
#guard run 0x7 [(.x20, 0x2ffffffffffffff), (.x21, 0x100000000)] (.andsImm .x20 .x21 1 8 1) == "4 x20=0"
#guard run 0xa [(.x14, 0xd6dd130fabc3f0cb), (.x16, 0x1fe000001fdf)] (.andsImm .x16 .x14 0 59 7) == "0 x16=1300000010c0"
#guard run 0xc [(.x3, 0x9fc61df244d67715), (.x30, 0xad1f552c203f13e7)] (.andsImm .x30 .x3 1 44 45) == "8 x30=9fc61df244d00001"
#guard run 0x0 [(.x9, 0xfffffffffffffffe), (.x24, 0xc003c003c003c003)] (.andsImm .x9 .x24 0 46 43) == "4 x9=0"
#guard run 0x9 [(.x12, 0x80000000), (.x28, 0x1fffffdfffff)] (.orrImm .x12 .x28 1 43 23) == "9 x12=1fffffffffff"
#guard run 0x3 [(.x3, 0x759f7505546f2124), (.x10, 0xe001ffffe001fffe)] (.orrImm .x10 .x3 0 3 19) == "3 x10=f59ffffff46fffff"
#guard run 0x1 [(.x16, 0xf96a9a8d24334d0b), (.x24, 0xfffffffff800000f)] (.orrImm .x16 .x24 1 60 22) == "1 x16=ffffffffffffffff"
#guard run 0x2 [(.x13, 0xd73dd7723988e3f5), (.x16, 0xa3223946f5716363)] (.orrImm .x13 .x16 1 45 46) == "2 x13=fffffffffff96363"
#guard run 0x5 [(.x1, 0xfffffffffffffffa), (.x21, 0xaaaec5f451501849)] (.mov32 .x1 .x21) == "5 x1=51501849"
#guard run 0x4 [(.x8, 0xf2f6f1a12f5ebeae), (.x14, 0xf4b8e9f59b0730ee)] (.mov32 .x8 .x14) == "4 x8=9b0730ee"
#guard run 0x6 [(.x1, 0xa9610cbf4eb9b159), (.x13, 0x5)] (.mov32 .x1 .x13) == "6 x1=5"

/-! ## `asr`, `lsl` and `lsr` by a register, `ubfx`, `bfxil` -/

#guard run 0x8 [(.x4, 0x6b3c570f58eefc92), (.x20, 0x6)] (.asr .w .x20 .x4 28) == "8 x20=5"
#guard run 0x7 [(.x9, 0x8e484b0dfae6beba), (.x26, 0xb44e472c5c772640)] (.asr .x .x26 .x9 8) == "7 x26=ff8e484b0dfae6be"
#guard run 0xf [(.x1, 0xd7f533e8973a2905), (.x11, 0x9193a81fd9159e06)] (.asr .w .x11 .x1 26) == "f x11=ffffffe5"
#guard run 0x4 [(.x1, 0xfffffffffffffffa), (.x26, 0x4)] (.asr .x .x26 .x1 58) == "4 x26=ffffffffffffffff"
#guard run 0x6 [(.x1, 0x82d3d84fcc2cd7de), (.x2, 0xa76d288141977e14)] (.asr .w .x1 .x2 22) == "6 x1=106"
#guard run 0x9 [(.x9, 0x6), (.x24, 0x6da649eff4ab2c75)] (.asr .x .x9 .x24 43) == "9 x9=db4c9"
#guard run 0xf [(.x5, 0x8f605a3113ebd7e1), (.x11, 0xc549af87b3bc6669), (.x12, 0x7c087c7b10d52686)] (.shiftv .lsl .w .x12 .x11 .x5) == "f x12=6778ccd2"
#guard run 0x2 [(.x1, 0xbb34ab210dc8b3ec), (.x11, 0xe2d5fe023ffbb45d), (.x28, 0xffffffffffffffff)] (.shiftv .lsl .x .x28 .x1 .x11) == "2 x28=21b9167d80000000"
#guard run 0x9 [(.x14, 0xa075f46fd69fd7f0), (.x17, 0xf14ea4bab1fb2b7f), (.x25, 0x9d49a62e05ba5680)] (.shiftv .lsr .x .x14 .x25 .x17) == "9 x14=1"
#guard run 0xa [(.x3, 0x99c4f1a3b09561c3), (.x5, 0xffffffffffffffdf), (.x16, 0xc0a5eee05a43d070)] (.shiftv .lsr .w .x5 .x16 .x3) == "a x5=b487a0e"
#guard run 0x9 [(.x9, 0x1f), (.x10, 0xcc9381cef0bc0717), (.x16, 0x1f)] (.shiftv .lsl .w .x9 .x10 .x16) == "9 x9=80000000"
#guard run 0x3 [(.x11, 0xa161b1a307cd3a76), (.x17, 0x91a63e1c5bb5ea17)] (.shiftv .lsl .x .x11 .x17 .x11) == "3 x11=85c0000000000000"
#guard run 0xc [(.x11, 0xa0ef326c4c28f178), (.x14, 0xb76d47f50301bd5e), (.x17, 0x2)] (.shiftv .lsr .x .x14 .x11 .x17) == "c x14=283bcc9b130a3c5e"
#guard run 0xe [(.x0, 0x8000000000000001), (.x8, 0x943582f282563cc8), (.x28, 0x8000f7bf95c4fda1)] (.shiftv .lsr .w .x28 .x8 .x0) == "e x28=412b1e64"
#guard run 0xd [(.x0, 0xf68b78905188663e), (.x15, 0x2)] (.shiftv .lsl .w .x0 .x15 .x0) == "d x0=80000000"
#guard run 0x6 [(.x1, 0x655182d6df7c29ef), (.x29, 0xfac34368ba3ea479), (.x30, 0xffffffffffffffdf)] (.shiftv .lsl .x .x30 .x1 .x29) == "6 x30=de00000000000000"
#guard run 0x4 [(.x1, 0xd99f989182460659), (.x8, 0x64eed68fd315fadf), (.x29, 0xd082d2e91b9f2cdf)] (.shiftv .lsr .w .x1 .x29 .x8) == "4 x1=0"
#guard run 0x5 [(.x6, 0x8eff82e0f235494f), (.x13, 0xf7b7d62e9f7d6c04), (.x22, 0xd60f49f2e54b52da)] (.shiftv .lsr .x .x22 .x13 .x6) == "5 x22=1ef6fac5d3efa"
#guard run 0x7 [(.x0, 0x6), (.x8, 0x9696761d16074691)] (.ubfx .x0 .x8 0 50) == "7 x0=2761d16074691"
#guard run 0x2 [(.x26, 0x6c14a1a59a962f4a), (.x30, 0x7a600072b2f6b5de)] (.ubfx .x26 .x30 6 36) == "2 x26=1cacbdad7"
#guard run 0x0 [(.x22, 0xee68e392d71bbda7), (.x28, 0x6206e863d6ad1305)] (.ubfx .x28 .x22 54 2) == "0 x28=1"
#guard run 0x9 [(.x5, 0x4), (.x27, 0x9ff20507d2ae8d61)] (.ubfx .x5 .x27 13 51) == "9 x5=4ff90283e9574"
#guard run 0xf [(.x5, 0xfffffffffffffffa), (.x22, 0x100000000)] (.bfxil .x22 .x5 46 6) == "f x22=10000003f"
#guard run 0x7 [(.x4, 0xb9e48d7729e9d9bc), (.x17, 0xb37f63f86f8f2229)] (.bfxil .x17 .x4 20 2) == "7 x17=b37f63f86f8f222a"
#guard run 0xc [(.x21, 0xb814971347c4b807), (.x27, 0x62eaf03fd220f09c)] (.bfxil .x27 .x21 47 3) == "c x27=62eaf03fd220f099"
#guard run 0x5 [(.x14, 0xdd6da6a52f65b985), (.x21, 0xa90d69f601c724d2)] (.bfxil .x21 .x14 0 22) == "5 x21=a90d69f601e5b985"

/-! ## Loads and stores with an unscaled offset -/

#guard run 0x5 [(.x8, 0x100000038b1), (.x27, 0xe2fb8d2fa3012714)] (.ldur .x .x27 .x8 (-144)) == "5 x27=d3ae89643f1af5d0"
#guard run 0x9 [(.x8, 0x100000090f5), (.x26, 0xf3bddaa9778f4d85)] (.ldur .w .x26 .x8 (-204)) == "9 x26=67421df8"
#guard run 0x9 [(.x5, 0x100000001b7), (.x11, 0xfffffffffffffffe)] (.ldur .b .x11 .x5 65) == "9 x11=e3"
#guard run 0x4 [(.x4, 0x10000007fd0), (.x8, 0x2)] (.ldur .h .x8 .x4 (-58)) == "4 x8=deb9"
#guard run 0xb [(.x7, 0xe6f53baa1258ea4c), (.x27, 0x100000086fd)] (.ldur .w .x7 .x27 (-6)) == "b x7=2d08e3be"
#guard run 0xb [(.x19, 0xfffffffffffffffa), (.x22, 0x10000002304)] (.ldur .x .x19 .x22 231) == "b x19=5e0bb96714c2702"
#guard run 0x4 [(.x1, 0x956258bf661214d1), (.x26, 0x100000078b4)] (.ldur .b .x1 .x26 (-97)) == "4 x1=a"
#guard run 0xc [(.x16, 0x100000004c4), (.x27, 0x5)] (.ldur .h .x27 .x16 (-106)) == "c x27=320d"
#guard run 0x0 [(.x11, 0x1000000a6aa), (.x27, 0xe8eef93201c0136c)] (.stur .x .x27 .x11 (-231)) == "0 ma5c3=6c ma5c4=13 ma5c5=c0 ma5c6=1 ma5c7=32 ma5c8=f9 ma5c9=ee ma5ca=e8"
#guard run 0x3 [(.x6, 0x100000066d4), (.x30, 0x6b9ce2971bac5d84)] (.stur .w .x30 .x6 246) == "3 m67ca=84 m67cb=5d m67cc=ac m67cd=1b"
#guard run 0xd [(.x3, 0xfffffffffffffffa), (.x28, 0x1000000b179)] (.stur .b .x3 .x28 237) == "d mb266=fa"
#guard run 0x2 [(.x12, 0x64bea8d4890c09f4), (.x27, 0x1000000794b)] (.stur .h .x12 .x27 (-66)) == "2 m7909=f4 m790a=9"
#guard run 0xc [(.x2, 0x10000005d24), (.x24, 0x4)] (.stur .b .x24 .x2 (-180)) == "c m5c70=4"
#guard run 0x5 [(.x7, 0x1000000362c), (.x28, 0x6f0704689659c766)] (.stur .w .x28 .x7 (-175)) == "5 m357d=66 m357e=c7 m357f=59 m3580=96"
#guard run 0xc [(.x23, 0x5), (.x29, 0x10000005794)] (.stur .x .x23 .x29 178) == "c m5846=5 m5847=0 m5848=0 m5849=0 m584a=0 m584b=0 m584c=0 m584d=0"
#guard run 0xe [(.x9, 0x100000056d0), (.x16, 0x8c5f3daec6510825)] (.stur .h .x16 .x9 9) == "e m56d9=25 m56da=8"
#guard run 0x6 [(.x3, 0x1000000b0d0)] (.sturq .v9 .x3 213) [(.v9, 0xb47c36f8f13b0695c498c42ae9c82d25)] == "6 mb1a5=25 mb1a6=2d mb1a7=c8 mb1a8=e9 mb1a9=2a mb1aa=c4 mb1ab=98 mb1ac=c4 mb1ad=95 mb1ae=6 mb1af=3b mb1b0=f1 mb1b1=f8 mb1b2=36 mb1b3=7c mb1b4=b4"
#guard run 0x5 [(.x12, 0x1000000d001)] (.sturq .v2 .x12 (-230)) [(.v2, 0x80114abf29fb78e7720ad2d825dd59b0)] == "5 mcf1b=b0 mcf1c=59 mcf1d=dd mcf1e=25 mcf1f=d8 mcf20=d2 mcf21=a mcf22=72 mcf23=e7 mcf24=78 mcf25=fb mcf26=29 mcf27=bf mcf28=4a mcf29=11 mcf2a=80"

/-! ## Loads and stores with an offset in a register -/

#guard run 0x0 [(.x9, 0xfffffffffffffffa), (.x22, 0x10000001436), (.x25, 0x2c)] (.ldrR .h .x9 .x22 .x25 true) == "0 x9=b691"
#guard run 0x2 [(.x7, 0x7fffffffffffffff), (.x16, 0x2d), (.x28, 0x10000004c96)] (.ldrR .x .x7 .x28 .x16 false) == "2 x7=3d18f3cea9845f3a"
#guard run 0xe [(.x7, 0x10000005d51), (.x14, 0x0), (.x22, 0x49)] (.ldrR .b .x14 .x7 .x22 false) == "e x14=4d"
#guard run 0x1 [(.x7, 0x10000004c1b), (.x19, 0x6946a023eba94e8b), (.x24, 0xaa)] (.ldrR .b .x19 .x7 .x24 true) == "1 x19=84"
#guard run 0x5 [(.x3, 0x9e), (.x11, 0x1000000cbf9), (.x24, 0xf52c7a5f99f66859)] (.ldrR .h .x24 .x11 .x3 false) == "5 x24=3de"
#guard run 0x4 [(.x2, 0xc1), (.x25, 0x10000007bdd), (.x27, 0x819be0a5ba893004)] (.ldrR .x .x27 .x25 .x2 true) == "4 x27=2702ddb8936e4924"
#guard run 0xc [(.x6, 0x4d), (.x12, 0xb9ff6ceb9cd6d76a), (.x22, 0x10000008b92)] (.ldrR .w .x12 .x22 .x6 true) == "c x12=18f3cea9"
#guard run 0x4 [(.x0, 0xb2), (.x8, 0xf1b18da4fefe53ef), (.x14, 0x10000005e8f)] (.ldrR .w .x8 .x14 .x0 false) == "4 x8=dfba9570"
#guard run 0xd [(.x3, 0x1000000d7cd), (.x5, 0xb6), (.x14, 0x70d945e2c94874dd)] (.ldrR .h .x14 .x3 .x5 true) == "d x14=6d48"
#guard run 0x3 [(.x2, 0x0), (.x10, 0x100000013c2), (.x21, 0x2)] (.ldrR .b .x2 .x10 .x21 false) == "3 x2=5f"
#guard run 0x5 [(.x2, 0xdf74c477d5808587), (.x12, 0x97), (.x30, 0x1000000772a)] (.ldrR .b .x2 .x30 .x12 true) == "5 x2=f0"
#guard run 0x7 [(.x9, 0x10000008b59), (.x26, 0x87)] (.ldrR .x .x26 .x9 .x26 false) == "7 x26=6e4924ffdab5906b"
#guard run 0x8 [(.x5, 0x10000002575), (.x12, 0x9d), (.x21, 0x73f07317df394d86)] (.strR .x .x21 .x5 .x12 false) == "8 m2612=86 m2613=4d m2614=39 m2615=df m2616=17 m2617=73 m2618=f0 m2619=73"
#guard run 0x9 [(.x0, 0x10000000cb1), (.x20, 0xa2c16350c751f26c), (.x26, 0xb)] (.strR .w .x20 .x0 .x26 true) == "9 mcdd=6c mcde=f2 mcdf=51 mce0=c7"
#guard run 0xc [(.x1, 0x4), (.x6, 0xb7), (.x21, 0x10000001444)] (.strR .w .x1 .x21 .x6 false) == "c m14fb=4 m14fc=0 m14fd=0 m14fe=0"
#guard run 0x6 [(.x7, 0xfffffffffffffffa), (.x24, 0x8d), (.x26, 0x1000000251a)] (.strR .x .x7 .x26 .x24 true) == "6 m2982=fa m2983=ff m2984=ff m2985=ff m2986=ff m2987=ff m2988=ff m2989=ff"
#guard run 0xd [(.x7, 0x91), (.x8, 0x10000005d1c), (.x25, 0xdfa34a84d36b5640)] (.strR .h .x25 .x8 .x7 false) == "d m5dad=40 m5dae=56"
#guard run 0x5 [(.x17, 0xfffffffffffffffa), (.x28, 0x100000092a1), (.x29, 0xa3)] (.strR .b .x17 .x28 .x29 true) == "5 m9344=fa"
#guard run 0xf [(.x7, 0x1000000cd42), (.x10, 0x0), (.x25, 0x41)] (.strR .h .x10 .x7 .x25 true) == "f mcdc4=0 mcdc5=0"
#guard run 0xd [(.x23, 0xfffffffffffffffe), (.x24, 0x10000008d95), (.x29, 0x69371226bc8655fe)] (.strR .b .x29 .x24 .x23 false) == "d m8d93=fe"
#guard run 0x2 [(.x1, 0xbf), (.x22, 0xab7f2501ca3d9b6e), (.x29, 0x100000006ca)] (.strR .w .x22 .x29 .x1 false) == "2 m789=6e m78a=9b m78b=3d m78c=ca"
#guard run 0x2 [(.x0, 0xae765ec6c1bd79f3), (.x5, 0x10000001121), (.x22, 0x5b)] (.strR .w .x0 .x5 .x22 true) == "2 m128d=f3 m128e=79 m128f=bd m1290=c1"

/-! ## Post-index loads and stores, `ldr dt` and `tbl vd.8b` -/

#guard run 0x9 [(.x20, 0x65493371cf147c83), (.x22, 0x10000009566)] (.ldrPost .b .x20 .x22 7) == "9 x20=c9 x22=1000000956d"
#guard run 0xa [(.x15, 0x100000061e8), (.x24, 0xe370318990a2676e)] (.ldrPost .w .x24 .x15 255) == "a x15=100000062e7 x24=2ddb893"
#guard run 0xd [(.x8, 0xfffffffffffffffa), (.x28, 0x1000000d411)] (.ldrPost .h .x8 .x28 109) == "d x8=a580 x28=1000000d47e"
#guard run 0x3 [(.x25, 0x1000000d73c), (.x27, 0x6945ce45dcfbf514)] (.ldrPost .x .x27 .x25 128) == "3 x25=1000000d7bc x27=ba95704b2601dcb7"
#guard run 0xe [(.x8, 0x80000000), (.x28, 0x100000028ec)] (.ldrPost .h .x8 .x28 19) == "e x8=4c27 x28=100000028ff"
#guard run 0x6 [(.x12, 0x1000000a503), (.x21, 0xdbe17fadc52fa5a6)] (.ldrPost .x .x21 .x12 224) == "6 x12=1000000a5e3 x21=7d58330ee9c49f7a"
#guard run 0x5 [(.x13, 0x94359f166a951919), (.x25, 0x10000000f3f)] (.ldrPost .b .x13 .x25 238) == "5 x13=26 x25=1000000102d"
#guard run 0xa [(.x9, 0x64dc391f4eb86c06), (.x28, 0x100000045a0)] (.ldrPost .w .x9 .x28 19) == "a x9=9a75502b x28=100000045b3"
#guard run 0xa [(.x2, 0x10000003f35)] (.ldpqPost .v0 .v14 .x2 144) [(.v0, 0xb740550318abd83c0a3fcb8b8fe29ccb), (.v14, 0x4ec695bfa34000ce3d4664cd13de0d7f)] == "a x2=10000003fc5 v0=dfba95704b2601dc:b7926d4823fed9b4 v14=2f0ae5c09b76512c:7e2bd98734e2904"
#guard run 0x4 [(.x20, 0x1000000d9e6)] (.ldpqPost .v25 .v17 .x20 0) [(.v17, 0xfce8f324d39419c47beade9a9d8c998c), (.v25, 0x5f9019221f04dbecdfd32c17c4daa952)] == "4 v17=c49f7a55300be6c1:9c77522d08e3be99 v25=744f2a05e0bb9671:4c2702ddb8936e49"
#guard run 0x8 [(.x23, 0x1000000c654)] (.ldpqPost .v20 .v12 .x23 736) [(.v12, 0xce6332475de4b69fed862ccf6bc3a2ff), (.v20, 0x713d9aeb8ea985f5ef8ba4262e49875f)] == "8 x23=1000000c934 v12=aa85603b16f1cca7:825d3813eec9a47f v20=5a3510ebc6a17c57:320de8c39e79542f"
#guard run 0x7 [(.x28, 0x10000004075)] (.stpqPost .v16 .v11 .x28 80) [(.v11, 0xbac3c0b54e9fd38e71d8b4e6e52897cd), (.v16, 0x834a4548b96c563ada80a9e292da8ada)] == "7 x28=100000040c5 m4075=da m4076=8a m4077=da m4078=92 m4079=e2 m407a=a9 m407b=80 m407c=da m407d=3a m407e=56 m407f=6c m4080=b9 m4081=48 m4082=45 m4083=4a m4084=83 m4085=cd m4086=97 m4087=28 m4088=e5 m4089=e6 m408a=b4 m408b=d8 m408c=71 m408d=8e m408e=d3 m408f=9f m4090=4e m4091=b5 m4092=c0 m4093=c3 m4094=ba"
#guard run 0x8 [(.x5, 0x1000000b00f)] (.stpqPost .v27 .v13 .x5 896) [(.v13, 0xb7eafd9502d6490b3a6fe6880fd91c60), (.v27, 0xb527a884a3e22f110aca3ef462de6d31)] == "8 x5=1000000b38f mb00f=31 mb010=6d mb011=de mb012=62 mb013=f4 mb014=3e mb015=ca mb016=a mb017=11 mb018=2f mb019=e2 mb01a=a3 mb01b=84 mb01c=a8 mb01d=27 mb01e=b5 mb01f=60 mb020=1c mb021=d9 mb022=f mb023=88 mb024=e6 mb025=6f mb026=3a mb027=b mb028=49 mb029=d6 mb02a=2 mb02b=95 mb02c=fd mb02d=ea mb02e=b7"
#guard run 0xb [(.x24, 0x1000000d399)] (.ldrd .v8 .x24 4160) [(.v8, 0x9bb6a290d5dcca5fc81007ea1183a337)] == "b v8=0:6b4621fcd7b28d68"
#guard run 0xc [(.x14, 0x10000000833)] (.ldrd .v19 .x14 3224) [(.v19, 0x61a2cc4a6b858e71c287f527a7687e80)] == "c v19=0:65401bf6d1ac8762"
#guard run 0xf [(.x9, 0x100000082ab)] (.ldrd .v11 .x9 2392) [(.v11, 0x6656283a6437a74d01ccdc7829305ccb)] == "f v11=0:7d58330ee9c49f7a"
#guard run 0x5 [] (.vop (.tbl8 .v17 .v8 .v31)) [(.v8, 0x10871e1f472266c5aed2a75f05c54d57), (.v17, 0x4330ee62eec2d9f376d59b55e7fe43a2), (.v31, 0x72ee078f22d8cf79061005ca799707d6)] == "5 v17=0:d200a7000000ae00"
#guard run 0x0 [] (.vop (.tbl8 .v23 .v3 .v12)) [(.v3, 0xeeafacb959b11a48b81984cf83b47b0), (.v12, 0xca4066b57581a78206572d663bd8c1ec), (.v23, 0x8ae893d17a4f6fe65e3944990962fd83)] == "0 v23=0:8100000000000000"
#guard run 0x8 [] (.vop (.tbl8 .v13 .v1 .v4)) [(.v1, 0x67a729388277a7620b852b69cf66e0cf), (.v4, 0x3c5d35e245b289740a87d0153a051c26), (.v13, 0x538eec740b3343b75c5a144b46934b89)] == "8 v13=0:77000000002b0000"

/-! ## `eor` with a bitmask immediate, `cmn` with an immediate, and `cset` -/

#guard run 0xe [(.x9, 0xdd3e6891cac71448), (.x25, 0xfffffffffffffffe)] (.eorImm .x9 .x25 0 23 22) == "e x9=1ff000001fe"
#guard run 0x0 [(.x9, 0xcfcfcfcfcfcfcfcf), (.x28, 0xdcf59c0621f6876d)] (.eorImm .x9 .x28 0 10 53) == "0 x9=133a53c9ee3948a2"
#guard run 0x8 [(.x2, 0xa07ca2eb88cead47), (.x15, 0xc0000000c)] (.eorImm .x15 .x2 0 28 29) == "8 x15=5f835d18773152b4"
#guard run 0x3 [(.x8, 0xb9cedef00f30eb28), (.x30, 0x2)] (.eorImm .x30 .x8 1 42 29) == "3 x30=b9c1210ff0f0eb28"
#guard run 0x5 [(.x0, 0xe72b2ba39b6fb7f8), (.x23, 0xe000000000000080)] (.eorImm .x0 .x23 1 3 9) == "5 x0=ff"
#guard run 0xf [(.x2, 0xdabc0d1f13b53fbe), (.x26, 0xe63ece988157f69b)] (.eorImm .x2 .x26 1 4 46) == "f x2=163ec9677ea80964"
#guard run 0x3 [(.x11, 0x69ed455a7e7d354d)] (.cmnImm .x11 3431) == "0"
#guard run 0x3 [(.x22, 0xffffffffffffffff)] (.cmnImm .x22 411) == "2"
#guard run 0x1 [(.x0, 0xfffffffffffff772)] (.cmnImm .x0 2190) == "6"
#guard run 0x9 [(.x30, 0xed0d15c67019f5dc)] (.cmnImm .x30 419) == "8"
#guard run 0xd [(.x2, 0x7fffffffffffffff)] (.cmnImm .x2 2) == "9"
#guard run 0xc [(.x17, 0xfffffffffffffffa)] (.cset .x17 .eq) == "c x17=1"
#guard run 0xb [(.x7, 0xfffffffffffffffa)] (.cset .x7 .eq) == "b x7=0"
#guard run 0x8 [(.x1, 0x2)] (.cset .x1 .lo) == "8 x1=1"
#guard run 0x7 [(.x7, 0xa29ce585b2e20976)] (.cset .x7 .lo) == "7 x7=0"
#guard run 0xa [(.x22, 0x8812b65d425947a6)] (.cset .x22 .hi) == "a x22=1"
#guard run 0x4 [(.x27, 0xd59340d94815f3a6)] (.cset .x27 .hi) == "4 x27=0"
#guard run 0x9 [(.x2, 0xffffffffffffffff)] (.cset .x2 .ge) == "9 x2=1"
#guard run 0x1 [(.x19, 0xfffffffffffffffa)] (.cset .x19 .ge) == "1 x19=0"
#guard run 0x8 [(.x2, 0x8000000000000001)] (.cset .x2 .le) == "8 x2=1"
#guard run 0xb [(.x8, 0x2)] (.cset .x8 .le) == "b x8=0"

/-! ## `ld1` with a post-index, `umin` and `umax` of bytes, `uaddw`, `movi` of bytes, and `umov` of a halfword -/

#guard run 0xc [(.x5, 0x1000000cf66)] (.ld1Post .v13 .x5) [(.v13, 0x2892c2c7482d8c926a48f8f54e446cc)] == "c x5=1000000cf76 v13=f4cfaa85603b16f1:cca7825d3813eec9"
#guard run 0x7 [(.x2, 0x1000000205e)] (.ld1Post .v19 .x2) [(.v19, 0x81252edcc94be7b0727fb4f1dc75fdf9)] == "7 x2=1000000206e v19=cca7825d3813eec9:a47f5a3510ebc6a1"
#guard run 0xf [(.x16, 0x10000001ad7)] (.ld1Post .v6 .x16) [(.v6, 0x37706c6c41a136b8cffe318058ebc1cf)] == "f x16=10000001ae7 v6=4924ffdab5906b46:21fcd7b28d68431e"
#guard run 0x7 [] (.vop (.uminB .v15 .v7 .v17)) [(.v7, 0x28834c4419dd7daef418f8e5a5934f50), (.v15, 0x4d23d5acf8b225cd77843a3d0e02d0e1), (.v17, 0xb6fd83a83fa56b7fb7c7bcbef60f1f18)] == "7 v15=28834c4419a56b7f:b718bcbea50f1f18"
#guard run 0xb [] (.vop (.uminB .v31 .v19 .v23)) [(.v19, 0x238144ca9756fb64e51498e0aa60343e), (.v23, 0xb5c5b4b82cc9dc082933f92985dcc459), (.v31, 0x13324afd66b9c53cf6c21eebd4307f86)] == "b v31=238144b82c56dc08:291498298560343e"
#guard run 0x8 [] (.vop (.uminB .v20 .v20 .v14)) [(.v14, 0xc607ada9c4f5bf9cb84c5c61adc05b7), (.v20, 0x88e83417a2a9146e5095ccb4b91a788)] == "8 v20=8607a417a2a5b46:cb095cc61a910588"
#guard run 0xa [] (.vop (.umaxB .v18 .v11 .v18)) [(.v11, 0xcfb81027475ee07a98330107bf2e64bf), (.v18, 0xf3260ebc8db9f53b2c7ee360be32358e)] == "a v18=f3b810bc8db9f57a:987ee360bf3264bf"
#guard run 0x5 [] (.vop (.umaxB .v31 .v6 .v19)) [(.v6, 0xbf1f0122ee14c34fbad8445521fcc940), (.v19, 0xd82a80c8d4b9a2cf3418dd1da33a6f0a), (.v31, 0xc90c58de60e5b95e67da0d25adf57238)] == "5 v31=d82a80c8eeb9c3cf:bad8dd55a3fcc940"
#guard run 0x0 [] (.vop (.umaxB .v21 .v21 .v2)) [(.v2, 0x1376d1352c710770e489d8419297aac0), (.v21, 0xea6923652752a35ad53193bd2f4d8c2c)] == "0 v21=ea76d1652c71a370:e489d8bd9297aac0"
#guard run 0x6 [] (.vop (.uaddw false .v12 .v12 .v0)) [(.v0, 0xbf764465ca2d775352a43281740b238e), (.v12, 0x28beeb8e1d895adcef213f9c4f110cc8)] == "6 v12=2910ec321dbb5b5d:ef953fa74f340d56"
#guard run 0xe [] (.vop (.uaddw false .v23 .v23 .v26)) [(.v23, 0x192f9ad766a4439aad8a1ccc3d9dbe35), (.v26, 0xad0dd8c20c6bb82901bc29d2f759d015)] == "e v23=19309b9366cd446c:ae811d253e6dbe4a"
#guard run 0xb [] (.vop (.uaddw false .v3 .v3 .v23)) [(.v3, 0x1d7909ead7d55ac2b623cb9c7d22632c), (.v23, 0xd8d88241d8621e9c5c61192163c58baa)] == "b v3=1dd50a4bd7ee5ae3:b686cc617dad63d6"
#guard run 0xa [] (.vop (.uaddw true .v7 .v4 .v0)) [(.v0, 0x5ca018dbd7a17e20b7c2e0f37eb02820), (.v4, 0x58a3e9b10aa6fa7b3cff4bff45627bf2), (.v7, 0xb3dbea8b5d3f035988d3a27b2f9ce40d)] == "a v7=58ffea510abefb56:3dd64ca045e07c12"
#guard run 0xc [] (.vop (.uaddw true .v23 .v3 .v26)) [(.v3, 0xf92225b65396048118843a095da063de), (.v23, 0xba654abe0b498abc2f7d40becd713049), (.v26, 0xd8e547809efcc9391912eded4363f410)] == "c v23=f9fa269b53dd0501:19223b055e696417"
#guard run 0x1 [] (.vop (.uaddw true .v22 .v22 .v20)) [(.v20, 0x4bae26b436826861229ae86e16515551), (.v22, 0x6ed7d3d8fbf22abbca542f9c1723951a)] == "1 v22=6f22d486fc182b6f:ca8a301e178b957b"
#guard run 0xe [] (.vop (.moviB .v0 0)) [(.v0, 0x7f4daa368c4d76a50a9b96c39308ac71)] == "e v0=0:0"
#guard run 0x9 [] (.vop (.moviB .v1 129)) [(.v1, 0x39af4f45498d9fed264255feff4d0275)] == "9 v1=8181818181818181:8181818181818181"
#guard run 0x7 [] (.vop (.moviB .v31 255)) [(.v31, 0xf6a07d12ad7a4ff7b37c1c5c191d0109)] == "7 v31=ffffffffffffffff:ffffffffffffffff"
#guard run 0x0 [(.x6, 0xd1f8398c0ef3962f)] (.umovH .x6 .v19 0) [(.v19, 0x6fd0a88086ef65ed2be56251d520e1da)] == "0 x6=e1da"
#guard run 0xd [(.x15, 0x4)] (.umovH .x15 .v0 1) [(.v0, 0xaea78d7d8fe7b783252606bc40ebe)] == "d x15=6bc4"
#guard run 0xf [(.x22, 0xffffffff)] (.umovH .x22 .v4 2) [(.v4, 0x40dbff1b7501c43c065bb8de11e018a9)] == "f x22=b8de"
#guard run 0xf [(.x17, 0x5)] (.umovH .x17 .v13 3) [(.v13, 0x79c0f6f49e9f04aaa4e5d04afb9f5b04)] == "f x17=a4e5"
#guard run 0x7 [(.x13, 0xa0f265041f751b33)] (.umovH .x13 .v3 4) [(.v3, 0xf58963b116d0ca6cabca53c5eaefce7d)] == "7 x13=ca6c"
#guard run 0x0 [(.x25, 0xa460e3ba33cb1879)] (.umovH .x25 .v16 5) [(.v16, 0x3d45cdf881483cdd52f5ce65dca3d6ca)] == "0 x25=8148"
#guard run 0x3 [(.x10, 0x752bd494ecb07d34)] (.umovH .x10 .v25 6) [(.v25, 0x792f93e921e75c66426ad8a157d4f0e)] == "3 x10=f93e"
#guard run 0x6 [(.x14, 0x6)] (.umovH .x14 .v24 7) [(.v24, 0xb54cebcb12aafd0bc83d220997bf7fc5)] == "6 x14=b54c"

/-! ## `strb` at the stack pointer -/

/-- The bytes of the buffer that `strb wt, [sp, #off]` changes, `sp` its address. -/
def strbSp (t : Reg) (off : Nat) (x : BitVec 64) : Option (List (Nat × BitVec 8)) :=
  let s := { input 0 [(t, x)] [] with sp := base }
  (exec (.strbSp t off) s).map fun u => (List.range 4200).filterMap fun k =>
    let a := base + BitVec.ofNat 64 k
    if u.mem a = s.mem a then none else some (k, u.mem a)

#guard strbSp .x0 0 0xe220a8397b1dcdaf == some [(0, 0xaf)]
#guard strbSp .x7 7 0xc584133ac916ab3c == some [(7, 0x3c)]
#guard strbSp .x12 199 0x3dd399ad533e80ac == some [(199, 0xac)]
#guard strbSp .x15 4095 0xb66270415a6aa150 == some [(4095, 0x50)]

/-! ## `ldrsh`, `ldp` with a post-index, and `csel` with the zero register -/

#guard run 0x0 [(.x5, 0x10000008c8a), (.x19, 0x2)] (.ldrsh .x19 .x5 7642) == "0 x19=ffffffffffffa47f"
#guard run 0x9 [(.x14, 0xfffffffffffffffa), (.x24, 0x10000005e6e)] (.ldrsh .x14 .x24 88) == "9 x14=ffffffffffffcea9"
#guard run 0x6 [(.x13, 0xcaa4ac548adb2fb0), (.x22, 0x10000000b70)] (.ldrsh .x13 .x22 7864) == "6 x13=fffffffffffff8d3"
#guard run 0x2 [(.x4, 0xfffffffffffffffa), (.x8, 0x100000040d0)] (.ldrsh .x4 .x8 7674) == "2 x4=623d"
#guard run 0xe [(.x4, 0xc2ec42ed738e3dba), (.x7, 0x10000006df1)] (.ldrsh .x4 .x7 1280) == "e x4=5e0"
#guard run 0xa [(.x10, 0x100000059d5)] (.ldrsh .x10 .x10 6630) == "a x10=3712"
#guard run 0x6 [(.x6, 0x10000007783), (.x7, 0xfffffffffffffffa), (.x21, 0xfffffffffffffff4)] (.ldrshR .x7 .x6 .x21) == "6 x7=ffffffffffffa782"
#guard run 0x2 [(.x2, 0x10000007953), (.x6, 0x3c), (.x7, 0x71aa1056b96cf4b7)] (.ldrshR .x7 .x2 .x6) == "2 x7=ffffffffffff8762"
#guard run 0x2 [(.x9, 0x1000000657c), (.x20, 0xbc88f103aadc45a4), (.x24, 0xa9)] (.ldrshR .x20 .x9 .x24) == "2 x20=fffffffffffff6d1"
#guard run 0x5 [(.x5, 0xc), (.x16, 0x8eca8c849285f8da), (.x22, 0x10000004d3d)] (.ldrshR .x16 .x22 .x5) == "5 x16=7954"
#guard run 0xc [(.x4, 0x10000001ca6), (.x23, 0xba6da4dcd36e7df8), (.x29, 0x5a)] (.ldrshR .x23 .x4 .x29) == "c x23=320d"
#guard run 0xb [(.x13, 0x63), (.x20, 0x100000031b3)] (.ldrshR .x20 .x20 .x13) == "b x20=ffffffffffffad88"
#guard run 0xf [(.x1, 0x10000007232), (.x26, 0x89)] (.ldrshR .x26 .x1 .x26) == "f x26=4df"
#guard run 0x0 [(.x7, 0x957b68fe6c22622d), (.x10, 0x69306a5206044f3e), (.x24, 0x10000000bea)] (.ldpPost .x7 .x10 .x24 352) == "0 x7=e0bb96714c2702dd x10=8e3be99744f2a05 x24=10000000d4a"
#guard run 0x6 [(.x3, 0xea7cdccfcc0a3e91), (.x24, 0x9de38e1e4eb354b0), (.x29, 0x10000007c8d)] (.ldpPost .x3 .x24 .x29 440) == "6 x3=6f4a2500dbb6916c x24=97724d2803deb994 x29=10000007e45"
#guard run 0x0 [(.x19, 0xf1574911a9dd1833), (.x21, 0x10000009766), (.x28, 0xf0a50711f2e48a7b)] (.ldpPost .x19 .x28 .x21 392) == "0 x19=cca7825d3813eec9 x21=100000098ee x28=f4cfaa85603b16f1"
#guard run 0xb [(.x12, 0xc1078b8d91a78b00), (.x20, 0x5), (.x21, 0x1000000ad2e)] (.ldpPost .x12 .x20 .x21 504) == "b x12=b48f6a4520fbd6b1 x20=dcb7926d4823fed9 x21=1000000af26"
#guard run 0x9 [(.x6, 0xf3b89627565c021c), (.x11, 0x10000003212), (.x25, 0x5)] (.ldpPost .x6 .x25 .x11 0) == "9 x6=a8835e3914efcaa5 x25=d0ab86613c17f2cd"
#guard run 0x0 [(.x2, 0x10000007f54), (.x5, 0xb295ac04d04b9c61), (.x13, 0xffffffffffffffff)] (.ldpPost .x13 .x5 .x2 504) == "0 x2=1000000814c x5=5a3510ebc6a17c57 x13=320de8c39e79542f"
#guard run 0x8 [(.x16, 0x8d1be0fbabc5fdac), (.x22, 0xf63e895e35dae34d)] (.cselz .x16 .x22 .eq) == "8 x16=0"
#guard run 0x4 [(.x21, 0x8817a3e6baca9b92), (.x28, 0xaad47b79b7d56677)] (.cselz .x28 .x21 .eq) == "4 x28=8817a3e6baca9b92"
#guard run 0x7 [(.x25, 0xdf712991938f9d0d), (.x30, 0x75ffaa86c3f561fe)] (.cselz .x30 .x25 .ne) == "7 x30=0"
#guard run 0xb [(.x5, 0xd53182d0c2347012), (.x23, 0x8eb4f8c1e19578a3)] (.cselz .x23 .x5 .ne) == "b x23=d53182d0c2347012"
#guard run 0x0 [(.x15, 0xf2891d429c091767), (.x21, 0x6e717f11e193c9e7)] (.cselz .x21 .x15 .hs) == "0 x21=0"
#guard run 0xf [(.x1, 0xe4a47ac35903cb35), (.x6, 0xfffffffffffffffa)] (.cselz .x1 .x6 .hs) == "f x1=fffffffffffffffa"
#guard run 0x3 [(.x20, 0xb2d4b39b3c5744c2), (.x25, 0xf4b4c5c18752c1cc)] (.cselz .x20 .x25 .lo) == "3 x20=0"
#guard run 0x8 [(.x13, 0x9290e079b9456c07), (.x27, 0x80000000)] (.cselz .x13 .x27 .lo) == "8 x13=80000000"
#guard run 0x4 [(.x9, 0xc8dc82a8479a899b), (.x14, 0x2)] (.cselz .x14 .x9 .mi) == "4 x14=0"
#guard run 0x8 [(.x5, 0x81e2c617c6b613ac), (.x23, 0x661845a705455c0f)] (.cselz .x23 .x5 .mi) == "8 x23=81e2c617c6b613ac"
#guard run 0xf [(.x9, 0x8bb8b707eb365793), (.x25, 0x6f776737496ac4e7)] (.cselz .x25 .x9 .pl) == "f x25=0"
#guard run 0x5 [(.x15, 0xd5db1562fa15a6cd), (.x21, 0xe23326f612f4c0b6)] (.cselz .x21 .x15 .pl) == "5 x21=d5db1562fa15a6cd"
#guard run 0x0 [(.x14, 0xfffffffffffffffa), (.x22, 0xcc60839162ad8ef4)] (.cselz .x22 .x14 .vs) == "0 x22=0"
#guard run 0xd [(.x4, 0x80000000), (.x17, 0x6ec883cc05367a44)] (.cselz .x4 .x17 .vs) == "d x4=6ec883cc05367a44"
#guard run 0xd [(.x15, 0xa62564bc01efa6d7), (.x21, 0xb9718e1e2e230818)] (.cselz .x21 .x15 .vc) == "d x21=0"
#guard run 0x8 [(.x0, 0xcb6833497e41e85e), (.x24, 0xbf83cebc2a6454a0)] (.cselz .x0 .x24 .vc) == "8 x0=bf83cebc2a6454a0"
#guard run 0x6 [(.x5, 0xfffffffffffffffa), (.x23, 0x4)] (.cselz .x23 .x5 .hi) == "6 x23=0"
#guard run 0x2 [(.x1, 0xbe8aeedc4b4231d8), (.x14, 0xbff11c41abee1600)] (.cselz .x1 .x14 .hi) == "2 x1=bff11c41abee1600"
#guard run 0x2 [(.x1, 0x6), (.x14, 0xf8c6744282990683)] (.cselz .x1 .x14 .ls) == "2 x1=0"
#guard run 0x6 [(.x1, 0x7b8441b4974b2ecc), (.x14, 0x6)] (.cselz .x1 .x14 .ls) == "6 x1=6"
#guard run 0xe [(.x6, 0xfffffffffffffffa), (.x22, 0x894fb464488c3f81)] (.cselz .x6 .x22 .ge) == "e x6=0"
#guard run 0x4 [(.x21, 0x82a71b272527b1c8), (.x28, 0xfcdcfea4799f6956)] (.cselz .x28 .x21 .ge) == "4 x28=82a71b272527b1c8"
#guard run 0x0 [(.x3, 0x5), (.x8, 0xe5e947ce902e0fa8)] (.cselz .x8 .x3 .lt) == "0 x8=0"
#guard run 0x3 [(.x15, 0xb9229c4879a03d14), (.x21, 0x5)] (.cselz .x21 .x15 .lt) == "3 x21=b9229c4879a03d14"
#guard run 0x6 [(.x1, 0x914314c84af6713e), (.x6, 0xcd851cc56c8d34f5)] (.cselz .x1 .x6 .gt) == "6 x1=0"
#guard run 0x9 [(.x17, 0xab40adca368c105a), (.x25, 0xa57dee4e272783b9)] (.cselz .x25 .x17 .gt) == "9 x25=ab40adca368c105a"
#guard run 0x0 [(.x0, 0xffffffffffffffff), (.x15, 0xb3fe9bb64668ae7c)] (.cselz .x15 .x0 .le) == "0 x15=0"
#guard run 0xe [(.x9, 0xfffffffffffffffa), (.x14, 0xce894b761b070b4b)] (.cselz .x14 .x9 .le) == "e x14=fffffffffffffffa"

/-! ## `ldp` at the stack pointer -/

/-- The two registers that `ldp xt1, xt2, [sp, #off]` loads, `sp` the address of the buffer. -/
def ldpSp (t1 t2 : Reg) (off : Nat) : Option (BitVec 64 × BitVec 64) :=
  (exec (.ldpSp t1 t2 off) { input 0 [] [] with sp := base }).map fun u => (u.gpr t1, u.gpr t2)

#guard ldpSp .x2 .x3 0 == some (0xee9c49f7a55300b, 0x3611ecc7a27d5833)
#guard ldpSp .x6 .x12 8 == some (0x3611ecc7a27d5833, 0x5e3914efcaa5805b)
#guard ldpSp .x11 .x10 256 == some (0xee9c49f7a55300b, 0x3611ecc7a27d5833)
#guard ldpSp .x17 .x9 504 == some (0xe6c19c77522d08e3, 0xee9c49f7a55300b)

/-! ## `subs` with a shift, `add` and `sub` of the zero register, `csel` with it first, and `csinc` -/

#guard run 0x9 [(.x1, 0x8ebacef0d1e6d55c), (.x17, 0x2488b5121c33a6e), (.x29, 0xb87a6a40a1395876)] (.subsShift .lsl .w .x29 .x17 .x1 24) == "8 x29=c5c33a6e"
#guard run 0xb [(.x4, 0x8000000000000000), (.x10, 0x7e835e244eac91d4), (.x22, 0x32d1870bc6b1356a)] (.subsShift .lsr .x .x22 .x4 .x10 42) == "3 x22=7fffffffffe05f29"
#guard run 0x3 [(.x13, 0xa36de6d22f3c285b), (.x28, 0x7982bd37c45647b1)] (.subsShift .lsl .x .x28 .x13 .x13 45) == "2 x28=1e6286d22f3c285b"
#guard run 0x0 [(.x4, 0x1e07f33e60eae09), (.x11, 0xb2945e1c1d968b49), (.x28, 0x0)] (.subsShift .lsr .x .x28 .x4 .x11 43) == "2 x28=1e07f33e5f85b7e"
#guard run 0x3 [(.x12, 0x74f6f0a819658591), (.x23, 0x4b9b086a6325ef5e), (.x27, 0xd349eee1bfd6ff33)] (.subsShift .lsr .w .x23 .x12 .x27 25) == "2 x23=19658532"
#guard run 0x9 [(.x8, 0xc0dec6e29e33da0), (.x9, 0xec972d508515a692), (.x21, 0x8a6be972eef519a4)] (.subsShift .lsr .w .x9 .x21 .x8 2) == "a x9=e47c4a3c"
#guard run 0x0 [(.x8, 0x8fe7a35187e787ba), (.x22, 0x7fffffff)] (.subsShift .lsl .x .x8 .x8 .x22 13) == "a x8=8fe7935187e7a7ba"
#guard run 0x4 [(.x10, 0xc67a16ab7af1ce84), (.x23, 0x6296f65c3a72f709), (.x30, 0xa1af66c2203450b9)] (.subsShift .lsl .w .x10 .x23 .x30 16) == "8 x10=e9b9f709"
#guard run 0xe [(.x4, 0x9d14051f0af0fa65), (.x13, 0xf58f2226d18b9e83)] (.addZr .x13 .x4) == "e x13=9d14051f0af0fa65"
#guard run 0x8 [(.x10, 0x2), (.x22, 0x3da9e5e70ee305b4)] (.addZr .x10 .x22) == "8 x10=3da9e5e70ee305b4"
#guard run 0x4 [(.x3, 0x82bc2208043cd6fb), (.x4, 0xf9659ff017c3c40f)] (.subZr .x4 .x3) == "4 x4=82bc2208043cd6fb"
#guard run 0x2 [(.x14, 0x0), (.x26, 0x114ec5e646da383c)] (.subZr .x26 .x14) == "2 x26=0"
#guard run 0x4 [(.x14, 0x418f83a8c90ae60b)] (.cselZr .x14 .x14 .vs) == "4"
#guard run 0x0 [(.x14, 0x538ff8cdc6b3ecaa), (.x17, 0x70d638367c59965)] (.cselZr .x17 .x14 .le) == "0 x17=538ff8cdc6b3ecaa"
#guard run 0xc [(.x14, 0xf72fd277b488d8aa), (.x17, 0x1)] (.cselZr .x17 .x14 .vc) == "c x17=0"
#guard run 0x5 [(.x5, 0x560575a7ddcc10a6), (.x21, 0xfffffffffffffffe)] (.cselZr .x5 .x21 .ls) == "5 x5=0"
#guard run 0xe [(.x15, 0xa7d74a0423f4c57f), (.x16, 0x94465751121084f1), (.x29, 0x0)] (.csinc .w .x15 .x16 .x29 .ls) == "e x15=121084f1"
#guard run 0x4 [(.x5, 0x8000000000000001), (.x9, 0x6ce19ca51e3f4022), (.x30, 0x55f9a9724cb4512d)] (.csinc .x .x5 .x9 .x30 .vc) == "4 x5=6ce19ca51e3f4022"
#guard run 0x2 [(.x3, 0x56b81c0b1df6d528), (.x4, 0x911ea89c021e2841), (.x14, 0x100000000)] (.csinc .w .x14 .x3 .x4 .lt) == "2 x14=21e2842"
#guard run 0xc [(.x5, 0x8000000000000000), (.x13, 0x130e304707d47d35)] (.csinc .x .x13 .x5 .x5 .vs) == "c x13=8000000000000001"
#guard run 0x2 [(.x19, 0x5bb6439a280d33fb), (.x30, 0x3bb880cb15b4a196)] (.csinc .x .x30 .x19 .x19 .mi) == "2 x30=5bb6439a280d33fc"
#guard run 0x5 [(.x0, 0x649cf71e6c24e267), (.x24, 0x910345ba8c0087b3), (.x28, 0x77600291ea42342f)] (.csinc .x .x28 .x0 .x24 .le) == "5 x28=649cf71e6c24e267"

/-! ## `str` with a post-index, and `ldr dt` and `str dt` with a post-index or an offset in a register -/

#guard run 0x3 [(.x12, 0x10000001645), (.x26, 0x2dd3b5504a496248)] (.strPost .b .x26 .x12 81) == "3 x12=10000001696 m1645=48"
#guard run 0xe [(.x19, 0x1000000cebc), (.x21, 0x80000000)] (.strPost .b .x21 .x19 208) == "e x19=1000000cf8c mcebc=0"
#guard run 0x4 [(.x7, 0x97c4460f91285af5), (.x24, 0x1000000cf2b)] (.strPost .x .x7 .x24 233) == "4 x24=1000000d014 mcf2b=f5 mcf2c=5a mcf2d=28 mcf2e=91 mcf2f=f mcf30=46 mcf31=c4 mcf32=97"
#guard run 0xf [(.x27, 0x989f4c2891db77bb), (.x29, 0x1000000b137)] (.strPost .h .x27 .x29 36) == "f x29=1000000b15b mb137=bb mb138=77"
#guard run 0xa [(.x2, 0x89d02b5b08c2b69a), (.x24, 0x1000000b1b8)] (.strPost .w .x2 .x24 96) == "a x24=1000000b218 mb1b8=9a mb1b9=b6 mb1ba=c2 mb1bb=8"
#guard run 0xf [(.x2, 0x10000002937), (.x26, 0x25d57001fe23433e)] (.strPost .x .x26 .x2 118) == "f x2=100000029ad m2937=3e m2938=43 m2939=23 m293a=fe m293b=1 m293c=70 m293d=d5 m293e=25"
#guard run 0x5 [(.x2, 0xe2bd7da1de0d69c7), (.x26, 0x1000000bc73)] (.strPost .h .x2 .x26 145) == "5 x26=1000000bd04 mbc73=c7 mbc74=69"
#guard run 0x4 [(.x13, 0x4c2208705a65d1), (.x16, 0x1000000ddc3)] (.strPost .w .x13 .x16 70) == "4 x16=1000000de09 mddc3=d1 mddc4=65 mddc5=5a mddc6=70"
#guard run 0x2 [(.x28, 0x1000000544c)] (.ldrdPost .v14 .x28 79) [(.v14, 0xacd1f97cf4e25e1c655eaf9da5679dfb)] == "2 x28=1000000549b v14=0:ae5c09b76512c07"
#guard run 0x8 [(.x17, 0x1000000a4ef)] (.ldrdPost .v8 .x17 177) [(.v8, 0x1d42257bdb779231ad3e5774b985a306)] == "8 x17=1000000a5a0 v8=0:99744f2a05e0bb96"
#guard run 0x4 [(.x5, 0x25), (.x8, 0x1000000e560)] (.ldrdR .v1 .x8 .x5 false) [(.v1, 0xc49dff912bb8f059cfa17cba3773ead1)] == "4 v1=0:4722fdd8b38e6944"
#guard run 0xf [(.x11, 0x13), (.x16, 0x100000029e0)] (.ldrdR .v2 .x16 .x11 true) [(.v2, 0x48f9ab64255614244a4d3d43ea911c78)] == "f v2=0:66411cf7d2ad8863"
#guard run 0x7 [(.x1, 0x1a), (.x7, 0x100000061ac)] (.ldrdR .v15 .x7 .x1 false) [(.v15, 0x1a960f53585f7b1b4400c2646e37bcee)] == "7 v15=0:ac87623d18f3cea9"
#guard run 0xc [(.x12, 0x4f5e25dc29fa12d3), (.x28, 0x850ed21eb02fe04a)] (.ldrdR .v26 .x28 .x12 true) [(.v26, 0xd57d8b901dcc991ad1588ef0d85c89a3)] == "c v26=0:b8936e4924ffdab5"
#guard run 0xc [(.x8, 0x10000007fd0), (.x21, 0x10)] (.strdR .v17 .x8 .x21 false) [(.v17, 0xc220b09a52e949fb00b19556de117fef)] == "c m7fe0=ef m7fe1=7f m7fe2=11 m7fe3=de m7fe4=56 m7fe5=95 m7fe6=b1 m7fe7=0"
#guard run 0xb [(.x12, 0x1c), (.x27, 0x1000000fde2)] (.strdR .v15 .x27 .x12 true) [(.v15, 0xa899bfa72533fc629e9177291cd862d0)] == "b mfec2=d0 mfec3=62 mfec4=d8 mfec5=1c mfec6=29 mfec7=77 mfec8=91 mfec9=9e"
#guard run 0x6 [(.x7, 0x10000002fef), (.x17, 0xa)] (.strdR .v0 .x7 .x17 false) [(.v0, 0xd23acef107e65cf9c41e64d8fc909a98)] == "6 m2ff9=98 m2ffa=9a m2ffb=90 m2ffc=fc m2ffd=d8 m2ffe=64 m2fff=1e m3000=c4"
#guard run 0xb [(.x6, 0x10000003d4d), (.x7, 0xfffffffffffffffc)] (.strdR .v4 .x6 .x7 true) [(.v4, 0xd27d2d3d5bb5e692a56b952943c429c4)] == "b m3d2d=c4 m3d2e=29 m3d2f=c4 m3d30=43 m3d31=29 m3d32=95 m3d33=6b m3d34=a5"
#guard run 0xd [(.x0, 0x100000044b0)] (.strdZr .v0 .x0) [(.v0, 0xd1ec24b5b99b10e65262b0321d716f1b)] == "d m44b0=1b m44b1=6f m44b2=71 m44b3=1d m44b4=32 m44b5=b0 m44b6=62 m44b7=52"
#guard run 0x3 [(.x24, 0x1000000b75e)] (.strdZr .v5 .x24) [(.v5, 0xf713e52fff63bb6abda56d55dc30a95a)] == "3 mb75e=5a mb75f=a9 mb760=30 mb761=dc mb762=55 mb763=6d mb764=a5 mb765=bd"

/-! ## `ld1` and `st1` of one and of four registers, and `ld1r` -/

#guard run 0x8 [(.x10, 0x10000002a55)] (.ld1 .v14 .x10) [(.v14, 0xaea5f14db17b0972c6523fcb39b50276)] == "8 v14=7f5a3510ebc6a17c:57320de8c39e7954"
#guard run 0x1 [(.x29, 0x100000094c2)] (.ld1 .v3 .x29) [(.v3, 0x47912b738be2a78fa6d0eeebcbd292ca)] == "1 v3=401bf6d1ac87623d:18f3cea9845f3a15"
#guard run 0x0 [(.x17, 0x10000000d59), (.x25, 0x7fffffffffffffff)] (.ld1PostR .v7 .x17 .x25) [(.v7, 0x2185d0bb149d965a03c08fd33001c971)] == "0 x17=8000010000000d58 v7=13eec9a47f5a3510:ebc6a17c57320de8"
#guard run 0x9 [(.x20, 0x670559e695c294ee), (.x26, 0x1000000ba91)] (.ld1PostR .v24 .x26 .x20) [(.v24, 0x91a89f452ab736c6d93befc1c737be6c)] == "9 x26=67055ae695c34f7f v24=2b06e1bc97724d28:3deb9946f4a2500"
#guard run 0xf [(.x3, 0x10000002902)] (.ld1x4 .v7 .x3) [(.v7, 0xaaa1131e92f490d71a303e5bb9f9dbc), (.v8, 0xa8c597fc4e2c2f8a47ed57074bcfda36), (.v9, 0x4817b4e911a91c378a20362ab87c6aee), (.v10, 0x7cebea41ed7c3fae03536f3cb429cf42)] == "f v7=805b3611ecc7a27d:58330ee9c49f7a55 v8=d0ab86613c17f2cd:a8835e3914efcaa5 v9=20fbd6b18c67421d:f8d3ae89643f1af5 v10=704b2601dcb7926d:4823fed9b48f6a45"
#guard run 0x9 [(.x0, 0x1000000339d)] (.ld1x4 .v28 .x0) [(.v28, 0x389504cc38544c57906d470e153ca335), (.v29, 0xd1338b91c0d1fc4a963e5d901cc16d03), (.v30, 0xfbed0ce8e7c5d9636e00fd31ab44ad57), (.v31, 0xe4d33a62d38b6ed7a7bc0f675d2ef69b)] == "9 v28=e7c29d78532e09e4:bf9a75502b06e1bc v29=3712edc8a37e5934:feac5a07b56310c v30=87623d18f3cea984:5f3a15f0cba6815c v31=d7b28d68431ef9d4:af8a65401bf6d1ac"
#guard run 0xa [(.x5, 0x1000000e210)] (.ld1x4Post .v3 .x5) [(.v3, 0xfe9519595ea478ec83fa52124c40f358), (.v4, 0x79388cc76b19c9c166ad32527b3c86f0), (.v5, 0x33de0645e8ea2cf239031847f49a58e9), (.v6, 0xfd3aba676042c46cbd1fb038ae3c7ef1)] == "a x5=1000000e250 v3=86613c17f2cda883:5e3914efcaa5805b v4=d6b18c67421df8d3:ae89643f1af5d0ab v5=2601dcb7926d4823:fed9b48f6a4520fb v6=76512c07e2bd9873:4e2904dfba95704b"
#guard run 0x8 [(.x29, 0x10000002dff)] (.ld1x4Post .v22 .x29) [(.v22, 0x20332739d27865131f302c7c26a96319), (.v23, 0xa422a82d2214816158c872fa703c8f3), (.v24, 0x96cf6a68940f7584d8e86bd37e865d04), (.v25, 0x950e71845e65586b5017d1616d3a7e69)] == "8 x29=10000002e3f v22=11ecc7a27d58330e:e9c49f7a55300be6 v23=613c17f2cda8835e:3914efcaa5805b36 v24=b18c67421df8d3ae:89643f1af5d0ab86 v25=1dcb7926d4823fe:d9b48f6a4520fbd6"
#guard run 0x4 [(.x14, 0x1000000c4d3)] (.ld1rPost .v21 .x14) [(.v21, 0xcd2736792e6296f36ba18bfc4f25b11d)] == "4 x14=1000000c4d5 v21=af8aaf8aaf8aaf8a:af8aaf8aaf8aaf8a"
#guard run 0xf [(.x24, 0x1000000cb77)] (.ld1rPost .v1 .x24) [(.v1, 0xed476fca2b172c2bab3fa9ebd83b4f2)] == "f x24=1000000cb79 v1=633e633e633e633e:633e633e633e633e"
#guard run 0x3 [(.x24, 0x100000076f9)] (.st1 .v14 .x24) [(.v14, 0x468990b5f698f040c9392c42890e182f)] == "3 m76f9=2f m76fa=18 m76fb=e m76fc=89 m76fd=42 m76fe=2c m76ff=39 m7700=c9 m7701=40 m7702=f0 m7703=98 m7704=f6 m7705=b5 m7706=90 m7707=89 m7708=46"
#guard run 0x7 [(.x1, 0x10000001bc5)] (.st1 .v22 .x1) [(.v22, 0x227b52d0e62ff2f15bfdcc0a6ac7ed68)] == "7 m1bc5=68 m1bc6=ed m1bc7=c7 m1bc8=6a m1bc9=a m1bca=cc m1bcb=fd m1bcc=5b m1bcd=f1 m1bce=f2 m1bcf=2f m1bd0=e6 m1bd1=d0 m1bd2=52 m1bd3=7b m1bd4=22"
#guard run 0x5 [(.x19, 0x1000000abfc)] (.st1Post .v4 .x19) [(.v4, 0x3667467d360aa2ec98aae25ac0dd7b7f)] == "5 x19=1000000ac0c mabfc=7f mabfd=7b mabfe=dd mabff=c0 mac00=5a mac01=e2 mac02=aa mac03=98 mac04=ec mac05=a2 mac06=a mac07=36 mac08=7d mac09=46 mac0a=67 mac0b=36"
#guard run 0x4 [(.x9, 0x1000000214b)] (.st1Post .v4 .x9) [(.v4, 0x42ba8464b7c5fcc39a870a01c34afd8c)] == "4 x9=1000000215b m214b=8c m214c=fd m214d=4a m214e=c3 m214f=1 m2150=a m2151=87 m2152=9a m2153=c3 m2154=fc m2155=c5 m2156=b7 m2157=64 m2158=84 m2159=ba m215a=42"
#guard run 0xf [(.x10, 0x1000000d6aa)] (.st1PostR .v21 .x10 .x10) [(.v21, 0x70d85f0e548142e52af49727d0531251)] == "f x10=2000001ad54 md6aa=51 md6ab=12 md6ac=53 md6ad=d0 md6ae=27 md6af=97 md6b0=f4 md6b1=2a md6b2=e5 md6b3=42 md6b4=81 md6b5=54 md6b6=e md6b7=5f md6b8=d8 md6b9=70"
#guard run 0x1 [(.x7, 0x1000000d3ea), (.x11, 0xc99a9f9a90af24de)] (.st1PostR .v27 .x7 .x11) [(.v27, 0xb4ab0235b320193fae4d68ff3d6cd171)] == "1 x7=c99aa09a90aff8c8 md3ea=71 md3eb=d1 md3ec=6c md3ed=3d md3ee=ff md3ef=68 md3f0=4d md3f1=ae md3f2=3f md3f3=19 md3f4=20 md3f5=b3 md3f6=35 md3f7=2 md3f8=ab md3f9=b4"
#guard run 0x5 [(.x2, 0x1000000f5d1)] (.st1x4 .v31 .x2) [(.v0, 0xf4b4b55e39bae16aa2b64e5c495cd198), (.v1, 0x4575ff542fe9ecd98289bf4fbbe0933a), (.v2, 0xef919b10052c2454f6d0d04b447a5b5a), (.v31, 0xa6a24854537116535b2ceea7f9df3c1c)] == "5 mf5d1=1c mf5d2=3c mf5d3=df mf5d4=f9 mf5d5=a7 mf5d6=ee mf5d7=2c mf5d8=5b mf5d9=53 mf5da=16 mf5db=71 mf5dc=53 mf5dd=54 mf5de=48 mf5df=a2 mf5e0=a6 mf5e1=98 mf5e2=d1 mf5e3=5c mf5e4=49 mf5e5=5c mf5e6=4e mf5e7=b6 mf5e8=a2 mf5e9=6a mf5ea=e1 mf5eb=ba mf5ec=39 mf5ed=5e mf5ee=b5 mf5ef=b4 mf5f0=f4 mf5f1=3a mf5f2=93 mf5f3=e0 mf5f4=bb mf5f5=4f mf5f6=bf mf5f7=89 mf5f8=82 mf5f9=d9 mf5fa=ec mf5fb=e9 mf5fc=2f mf5fd=54 mf5fe=ff mf5ff=75 mf600=45 mf601=5a mf602=5b mf604=44 mf605=4b mf606=d0 mf607=d0 mf608=f6 mf609=54 mf60a=24 mf60b=2c mf60c=5 mf60d=10 mf60e=9b mf60f=91 mf610=ef"
#guard run 0xa [(.x13, 0x10000002ddf)] (.st1x4 .v27 .x13) [(.v27, 0x95997dd4a097600411e588821d8c0f9), (.v28, 0x529ca96cbb57add05f5c1bd7e31096f7), (.v29, 0xcedaf593bb1fee5f634083336239f0c1), (.v30, 0x89ddb0ba571a93f1b5046d84af545f46)] == "a m2ddf=f9 m2de0=c0 m2de1=d8 m2de2=21 m2de3=88 m2de4=58 m2de5=1e m2de6=41 m2de7=0 m2de8=76 m2de9=9 m2dea=4a m2deb=dd m2dec=97 m2ded=59 m2dee=9 m2def=f7 m2df0=96 m2df1=10 m2df2=e3 m2df3=d7 m2df4=1b m2df5=5c m2df6=5f m2df7=d0 m2df8=ad m2df9=57 m2dfa=bb m2dfb=6c m2dfc=a9 m2dfe=52 m2dff=c1 m2e00=f0 m2e01=39 m2e02=62 m2e03=33 m2e04=83 m2e05=40 m2e06=63 m2e07=5f m2e08=ee m2e09=1f m2e0a=bb m2e0b=93 m2e0c=f5 m2e0d=da m2e0e=ce m2e0f=46 m2e10=5f m2e11=54 m2e12=af m2e13=84 m2e14=6d m2e15=4 m2e16=b5 m2e17=f1 m2e18=93 m2e19=1a m2e1a=57 m2e1b=ba m2e1c=b0 m2e1d=dd m2e1e=89"
#guard run 0x0 [(.x30, 0x100000081e9)] (.st1x4Post .v4 .x30) [(.v4, 0x98d1288ded590253cf4e01641f7ab8a0), (.v5, 0xffffffffffffffffffffffffffffffff), (.v6, 0x21c40e607e756d9e6d2b25fe9a412401), (.v7, 0x56bd368e012fd8be3351ca4c8f8d22c9)] == "0 x30=10000008229 m81e9=a0 m81ea=b8 m81eb=7a m81ec=1f m81ed=64 m81ee=1 m81ef=4e m81f0=cf m81f1=53 m81f2=2 m81f3=59 m81f4=ed m81f5=8d m81f6=28 m81f7=d1 m81f8=98 m81f9=ff m81fa=ff m81fb=ff m81fc=ff m81fd=ff m81fe=ff m81ff=ff m8200=ff m8201=ff m8202=ff m8203=ff m8204=ff m8205=ff m8206=ff m8207=ff m8208=ff m8209=1 m820a=24 m820b=41 m820c=9a m820d=fe m820e=25 m820f=2b m8210=6d m8211=9e m8212=6d m8213=75 m8214=7e m8215=60 m8216=e m8217=c4 m8218=21 m8219=c9 m821a=22 m821b=8d m821c=8f m821d=4c m821e=ca m821f=51 m8220=33 m8221=be m8222=d8 m8223=2f m8224=1 m8225=8e m8226=36 m8227=bd m8228=56"
#guard run 0xa [(.x22, 0x100000089c1)] (.st1x4Post .v31 .x22) [(.v0, 0x9bd7009303eacb2624a9ed89546f9fe), (.v1, 0xe6042451bc3cab3ffd417920f44f73c6), (.v2, 0x3c5faf283a93c786c928a2d99be50809), (.v31, 0xe63a3ee0dd8da34e4a5b1fef7815fba2)] == "a x22=10000008a01 m89c1=a2 m89c2=fb m89c3=15 m89c4=78 m89c5=ef m89c6=1f m89c7=5b m89c8=4a m89c9=4e m89ca=a3 m89cb=8d m89cc=dd m89cd=e0 m89ce=3e m89cf=3a m89d0=e6 m89d1=fe m89d2=f9 m89d3=46 m89d4=95 m89d5=d8 m89d6=9e m89d7=4a m89d8=62 m89d9=b2 m89da=ac m89db=3e m89dc=30 m89dd=9 m89de=70 m89df=bd m89e0=9 m89e1=c6 m89e2=73 m89e3=4f m89e4=f4 m89e5=20 m89e6=79 m89e7=41 m89e8=fd m89e9=3f m89ea=ab m89eb=3c m89ec=bc m89ed=51 m89ee=24 m89ef=4 m89f0=e6 m89f1=9 m89f2=8 m89f3=e5 m89f4=9b m89f5=d9 m89f6=a2 m89f7=28 m89f8=c9 m89f9=86 m89fa=c7 m89fb=93 m89fc=3a m89fd=28 m89fe=af m89ff=5f m8a00=3c"

/-! ## `umov` of a byte, `fmov` of a word, and more byte and shift operations -/

#guard run 0xc [(.x28, 0x81fceb26a37b614b)] (.umovB .x28 .v10 12) [(.v10, 0xf2dcc33d665f8a3596f7ee42ff9342a7)] == "c x28=3d"
#guard run 0x2 [(.x30, 0x162400fcaf3006c0)] (.umovB .x30 .v29 15) [(.v29, 0xb4447c52f8930dfce4795b42932690e7)] == "2 x30=b4"
#guard run 0x5 [(.x3, 0x828daa5dc44870a1)] (.umovB .x3 .v18 15) [(.v18, 0xffff97864e4a2bf4bbc70a44b3ce2cac)] == "5 x3=ff"
#guard run 0x7 [(.x3, 0xe85a4384b2dcf49f)] (.umovB .x3 .v3 7) [(.v3, 0x739857c05ae6f1616d708c02ad9406f6)] == "7 x3=6d"
#guard run 0xb [(.x8, 0x7fffffff)] (.fmovSW .v6 .x8) [(.v6, 0x41bf2373c0ccf9538f73a1d24c5246d7)] == "b v6=0:7fffffff"
#guard run 0x0 [(.x9, 0x8fa7d821dd26c267)] (.fmovSW .v6 .x9) [(.v6, 0x7991634c49a854fc6e9f31734e571214)] == "0 v6=0:dd26c267"
#guard run 0x8 [(.x11, 0x36a406bdfde08de)] (.fmovWS .x11 .v1) [(.v1, 0x39f96a7ecbf161c4cb512504fb0ddc01)] == "8 x11=fb0ddc01"
#guard run 0x0 [(.x3, 0x584488170a4587a6)] (.fmovWS .x3 .v19) [(.v19, 0x34f4a71574eb5d3f0dae5da87ba6ab61)] == "0 x3=7ba6ab61"
#guard run 0x6 [] (.vop (.addv8 .v0 .v6)) [(.v0, 0x6916e48ea56b151e198225f6849c3cab), (.v6, 0xc9c3df4ae9a3210124deb9375c4be60c)] == "6 v0=0:8b"
#guard run 0xa [] (.vop (.addv8 .v28 .v15)) [(.v15, 0x2f2a52d45bee72cdfc31bf6cbec49cfd), (.v28, 0xbcc89e51b3f8e5b15696074b3c6344a8)] == "a v28=0:73"
#guard run 0x5 [] (.vop (.uaddlv8 .v22 .v22)) [(.v22, 0xcda7409df2d6f12ae04c825e8d6040bc)] == "5 v22=0:3f5"
#guard run 0x2 [] (.vop (.uaddlv8 .v24 .v24)) [(.v24, 0x575be4742dc6aa31027263d0969b00d5)] == "2 v24=0:3ad"
#guard run 0xd [] (.vop (.cnt8 .v27 .v27)) [(.v27, 0xa81ce5d283af5225f1ca5e5119f1b77a)] == "d v27=0:504050303050605"
#guard run 0x7 [] (.vop (.cnt8 .v23 .v31)) [(.v23, 0x0), (.v31, 0x8d148582f230eeb1f007463d5b290aff)] == "7 v23=0:403030505030208"
#guard run 0x4 [] (.vop (.addpB .v24 .v17 .v18)) [(.v17, 0xf56a8c3da051700c63b80d012f11ff50), (.v18, 0x97032b23735fa6a1e36240e4e92a723b), (.v24, 0x89175dc58bf6a6f4972060a684ecf610)] == "4 v24=9a4ed247452413ad:5fc9f17c1b0e404f"
#guard run 0x3 [] (.vop (.addpB .v5 .v5 .v5)) [(.v5, 0x6bb9d5a63c45ac3c069488d1bb4c0d99)] == "3 v5=247b81e89a5907a6:247b81e89a5907a6"
#guard run 0x9 [] (.vop (.cmtstB .v6 .v1 .v18)) [(.v1, 0x34bdc52b9f30387e4f059a6d2df20db), (.v6, 0x7a4493eb267d5c39182aadfa9e9491b0), (.v18, 0xc588bcb13c490799eaf6a10b8036d800)] == "9 v6=ffffffffffffffff:ffffffffffff0000"
#guard run 0xe [] (.vop (.cmtstB .v6 .v2 .v25)) [(.v2, 0x1f61c8a50063e05e0b731c69d00d049a), (.v6, 0x849f80868321e4764d8ca713b7504157), (.v25, 0x7e76262f2a985f85ccc8de7012109a21)] == "e v6=ffff00ff0000ffff:ffffffffff000000"
#guard run 0x0 [] (.vop (.ushl .h8 .v25 .v15 .v19)) [(.v15, 0xbf6755284a18ea611235725be2c4ac4a), (.v19, 0x5ef82309320af9ffa40026ee0e5d26f9), (.v25, 0x2a24c976a8e4b30100dfb8e71b9a99e8)] == "0 v25=bf500060007530:1235000000000158"
#guard run 0x9 [] (.vop (.ushl .d2 .v1 .v0 .v27)) [(.v0, 0x5fea0d6e41eb64461ae15cb428df9ee9), (.v1, 0xb291e89d26c6c0283b5e12e4b7eeb9ad), (.v27, 0xbfa19717261421c7e7e2c71c015cec36)] == "9 v1=2f:ba40000000000000"
#guard run 0xb [] (.vop (.ushl .d2 .v21 .v21 .v21)) [(.v21, 0x386ad36fd7ebb8296385868d5984adf9)] == "b v21=d770520000000000:c70b0d1ab3095b"
#guard run 0x5 [] (.vop (.ushl .b16 .v15 .v10 .v31)) [(.v10, 0x100f4996699d919fa979461519f5068d), (.v15, 0x675583c75f8300239a2f0be1b2b846fd), (.v31, 0x805feff09fbf98e0a000502fcfd5ffd)] == "5 v15=e0124b00040100:79c054011e0011"
#guard run 0x3 [] (.vop (.ushl .b16 .v4 .v20 .v7)) [(.v4, 0x909f3c48281cf6d051d30a55ee0deab0), (.v7, 0xf81602fef7fd07fafa07f60102fffc04), (.v20, 0x31a4e0acad02c1773e6ba9120486588)] == "3 v4=3802001a0000:100002280240680"
#guard run 0x2 [] (.vop (.ushl .h8 .v21 .v8 .v19)) [(.v8, 0xae2ca2f4410b1ff880c9c23a9c4d9cab), (.v19, 0xe40c08f4500b0df6de03dc4b9ffa2602), (.v21, 0xba3500bf8c8d1653fd5a73d1915edf78)] == "2 v21=c000000a58000007:6480000027172ac"
#guard run 0x7 [] (.vop (.ushl .s4 .v19 .v19 .v19)) [(.v19, 0x650558103610fffe4e41fa1e09b01d02)] == "7 v19=581000000d843fff:8000000026c07408"
#guard run 0x9 [] (.vop (.ushl .s4 .v3 .v3 .v3)) [(.v3, 0xdabc09121632cae0f2e46a17ccb009e0)] == "9 v3=2448000000000000:b80000000000000"

/-! ## `ldrb` at the stack pointer -/

/-- The register that `ldrb wt, [sp, #off]` loads, `sp` the address of the buffer. -/
def ldrbSp (t : Reg) (off : Nat) : Option (BitVec 64) :=
  (exec (.ldrbSp t off) { input 0 [] [] with sp := base }).map (·.gpr t)

#guard ldrbSp .x3 0 == some 0xb
#guard ldrbSp .x30 9 == some 0x58
#guard ldrbSp .x0 2049 == some 0x30
#guard ldrbSp .x17 4095 == some 0xe6

/-! ## 32-bit `orr` and `eor` with a bitmask immediate, `neg`, and `ldr` and `str` at the stack pointer -/

#guard run 0x5 [(.x0, 0xe99d5e2fe76fc8e3), (.x29, 0xf16e30283e10a7a0)] (.orrImm32 .x29 .x0 36 38) == "5 x29=f76ff8e7"
#guard run 0xb [(.x9, 0xccaf7700c3b42667), (.x23, 0x7e331730d6db5c14)] (.orrImm32 .x23 .x9 33 8) == "b x23=c3b426ff"
#guard run 0x3 [(.x6, 0xcf0966638865a467), (.x16, 0xe9f6538bc68f3740)] (.orrImm32 .x6 .x16 56 5) == "3 x6=c68f3f40"
#guard run 0xd [(.x6, 0x1c19163d65157647), (.x19, 0xffffffff)] (.orrImm32 .x6 .x19 20 3) == "d x6=ffffffff"
#guard run 0x9 [(.x4, 0x8c0e87388f026937), (.x5, 0xa3a3f94e6b66a8a)] (.eorImm32 .x5 .x4 46 4) == "9 x5=8f7e6937"
#guard run 0x6 [(.x12, 0x3fadb089fdd1b1aa), (.x25, 0x93fb1bf3c92cd4cf)] (.eorImm32 .x25 .x12 59 39) == "6 x25=e231ae4a"
#guard run 0x6 [(.x9, 0x6437ae1c08b69cc5), (.x11, 0xffffffff00000000)] (.eorImm32 .x11 .x9 46 58) == "6 x11=d56b4118"
#guard run 0xa [(.x29, 0x83a88549ab903b79)] (.eorImm32 .x29 .x29 12 14) == "a x29=54603b7e"
#guard run 0x8 [(.x6, 0xc43b6209746a72b3), (.x20, 0x58415bd0fde7f842)] (.neg32 .x20 .x6) == "8 x20=8b958d4d"
#guard run 0x9 [(.x10, 0xffffffff00000000), (.x23, 0xcf10424786d2f2f2)] (.neg32 .x23 .x10) == "9 x23=0"
#guard run 0x8 [(.x6, 0xc1c5b295d4673fc2), (.x13, 0x9028e682b36209c6)] (.neg32 .x6 .x13) == "8 x6=4c9df63a"
#guard run 0xf [(.x20, 0x8eff5a33f9dd33dd), (.x23, 0x100000000)] (.neg32 .x23 .x20) == "f x23=622cc23"

/-- The register that `ldr wt, [sp, #off]` loads, `sp` the address of the buffer. -/
def ldrSp32 (t : Reg) (off : Nat) : Option (BitVec 64) :=
  (exec (.ldrSp32 t off) { input 0 [] [] with sp := base }).map (·.gpr t)

#guard ldrSp32 .x6 0 == some 0x7a55300b
#guard ldrSp32 .x23 4 == some 0xee9c49f
#guard ldrSp32 .x0 7256 == some 0x320de8c3
#guard ldrSp32 .x19 16380 == some 0xe6c19c77

/-- The bytes of the buffer near `off` that `str wt, [sp, #off]` changes, `sp` its address. -/
def strSp32 (t : Reg) (off : Nat) (x : BitVec 64) : Option (List (Nat × BitVec 8)) :=
  let s := { input 0 [(t, x)] [] with sp := base }
  (exec (.strSp32 t off) s).map fun u => (List.range 32).filterMap fun k =>
    let a := base + BitVec.ofNat 64 (off - 8 + k)
    if u.mem a = s.mem a then none else some (off - 8 + k, u.mem a)

#guard strSp32 .x23 0 0xa5db94150089b2d == some [(0, 0x2d), (1, 0x9b), (2, 8), (3, 0x50)]
#guard strSp32 .x26 252 0x6c2942f027ce777d == some [(252, 0x7d), (253, 0x77), (254, 0xce), (255, 0x27)]
#guard strSp32 .x22 4096 0x1524c9b78f9e00b3 == some [(4096, 0xb3), (4097, 0), (4098, 0x9e), (4099, 0x8f)]
#guard strSp32 .x15 16380 0x64681a05dc21ff27 == some [(16380, 0x27), (16381, 0xff), (16382, 0x21), (16383, 0xdc)]

/-! ## 32-bit `ldp` and `stp` -/

#guard run 0xf [(.x2, 0x7fffffff), (.x4, 0x100000045a3), (.x8, 0x8000000000000000)] (.ldp32 .x2 .x8 .x4 0) == "f x2=9e4bf9a x8=9d78532e"
#guard run 0x0 [(.x22, 0x10000001f79), (.x26, 0xfc03db419095ce9e)] (.ldp32 .x22 .x26 .x22 4) == "0 x22=8b66411c x26=1ffad5b0"
#guard run 0x2 [(.x16, 0x8000000000000000), (.x24, 0x1000000e701)] (.ldp32 .x16 .x24 .x24 248) == "2 x16=77522d08 x24=be6c19c"
#guard run 0x4 [(.x1, 0x10000006dd9), (.x2, 0x100000000), (.x22, 0x80b12c4f2cff5cad)] (.ldp32 .x22 .x2 .x1 252) == "4 x2=d7b28d68 x22=431ef9d4"
#guard run 0x6 [(.x4, 0x80000000), (.x12, 0xc5d0a4c5c03277ee), (.x29, 0x1000000afab)] (.ldp32 .x4 .x12 .x29 132) == "6 x4=4520fbd6 x12=d9b48f6a"
#guard run 0xb [(.x7, 0x4c39d5a7a207a26e), (.x19, 0xb13d61758619c46), (.x30, 0x100000084d7)] (.stp32 .x7 .x19 .x30 0) == "b m84d7=6e m84d8=a2 m84d9=7 m84da=a2 m84db=46 m84dc=9c m84dd=61 m84de=58"
#guard run 0x3 [(.x5, 0x7fffffff), (.x9, 0x1000000a349)] (.stp32 .x5 .x5 .x9 8) == "3 ma351=ff ma352=ff ma353=ff ma354=7f ma355=ff ma356=ff ma357=ff ma358=7f"
#guard run 0xb [(.x17, 0x1000000cf34), (.x21, 0x57aacbc04d8e7d64)] (.stp32 .x17 .x21 .x17 4) == "b mcf38=34 mcf39=cf mcf3a=0 mcf3b=0 mcf3c=64 mcf3d=7d mcf3e=8e mcf3f=4d"
#guard run 0x8 [(.x1, 0x1000000054c), (.x24, 0x704f593314a18202)] (.stp32 .x24 .x1 .x1 0) == "8 m54c=2 m54d=82 m54e=a1 m54f=14 m550=4c m551=5 m552=0 m553=0"
#guard run 0x9 [(.x20, 0x1000000da73), (.x21, 0x7ff6084095fbe02b), (.x24, 0xfab9ee1361cb559b)] (.stp32 .x24 .x21 .x20 252) == "9 mdb6f=9b mdb70=55 mdb71=cb mdb72=61 mdb73=2b mdb74=e0 mdb75=fb mdb76=95"

/-! ## Machine code

The words LLVM 19's assembler gives for the printed text. -/

def code (i : Instr) (text : String) (word : Nat) : Bool := i.asm == [text] && i.encode == some [word]

#guard code (.ccmpR .x .x1 .x2 4 .ne) "ccmp x1, x2, #4, ne" 0xfa421024
#guard code (.ccmpR .w .x30 .x0 15 .le) "ccmp w30, w0, #15, le" 0x7a40d3cf
#guard code (.cmp32 .x0 .x3) "cmp w0, w3" 0x6b03001f
#guard code (.cmpImm32 .x2 4095) "cmp w2, #4095" 0x713ffc5f
#guard code (.subsImm32 .x9 .x8 1) "subs w9, w8, #1" 0x71000509
#guard code (.cmpImm12 .x .x1 16) "cmp x1, #16, lsl #12" 0xf140403f
#guard code (.subsImm12 .x .x3 .x4 16) "subs x3, x4, #16, lsl #12" 0xf1404083
#guard code (.addImm12 .x .x3 .x4 1) "add x3, x4, #1, lsl #12" 0x91400483
#guard code (.subImm12 .w .x3 .x4 4095) "sub w3, w4, #4095, lsl #12" 0x517ffc83
#guard code (.addShift .lsl .x .x0 .x1 .x2 63) "add x0, x1, x2, lsl #63" 0x8b02fc20
#guard code (.addsShift .lsr .w .x0 .x1 .x2 31) "adds w0, w1, w2, lsr #31" 0x2b427c20
#guard code (.subShift .lsr .x .x0 .x1 .x2 2) "sub x0, x1, x2, lsr #2" 0xcb420820
#guard code (.subShift .lsl .w .x3 .x4 .x5 31) "sub w3, w4, w5, lsl #31" 0x4b057c83
#guard code (.neg .x3 .x1) "neg x3, x1" 0xcb0103e3
#guard code (.neg .x30 .x0) "neg x30, x0" 0xcb0003fe
#guard code (.cmpShift .lsr .x .x9 .x10 7) "cmp x9, x10, lsr #7" 0xeb4a1d3f
#guard code (.logicShift .eor .lsr .x .x5 .x6 .x7 33) "eor x5, x6, x7, lsr #33" 0xca4784c5
#guard code (.logicShift .orr .lsl .w .x5 .x6 .x7 8) "orr w5, w6, w7, lsl #8" 0x2a0720c5
#guard code (.logicShift .and .lsl .x .x5 .x6 .x7 1) "and x5, x6, x7, lsl #1" 0x8a0704c5
#guard code (.bic .x .x5 .x6 .x7) "bic x5, x6, x7" 0x8a2700c5
#guard code (.andImm32 .x1 .x2 0 7) "and w1, w2, #0xff" 0x12001c41
#guard code (.andsImm .x1 .x2 1 60 3) "ands x1, x2, #0xf0" 0xf27c0c41
#guard code (.orrImm .x1 .x2 1 62 0) "orr x1, x2, #0x4" 0xb27e0041
#guard code (.mov32 .x1 .x2) "mov w1, w2" 0x2a0203e1
#guard code (.asr .x .x1 .x2 63) "asr x1, x2, #63" 0x937ffc41
#guard code (.asr .w .x1 .x2 5) "asr w1, w2, #5" 0x13057c41
#guard code (.shiftv .lsl .w .x1 .x2 .x3) "lsl w1, w2, w3" 0x1ac32041
#guard code (.shiftv .lsr .x .x1 .x2 .x3) "lsr x1, x2, x3" 0x9ac32441
#guard code (.ubfx .x1 .x2 0 16) "ubfx x1, x2, #0, #16" 0xd3403c41
#guard code (.bfxil .x1 .x2 8 24) "bfxil x1, x2, #8, #24" 0xb3487c41
#guard code (.ldur .b .x1 .x2 (-1)) "ldurb w1, [x2, #-1]" 0x385ff041
#guard code (.ldur .w .x1 .x2 255) "ldur w1, [x2, #255]" 0xb84ff041
#guard code (.stur .h .x1 .x2 (-256)) "sturh w1, [x2, #-256]" 0x78100041
#guard code (.stur .x .x1 .x2 (-8)) "stur x1, [x2, #-8]" 0xf81f8041
#guard code (.sturq .v31 .x2 (-16)) "stur q31, [x2, #-16]" 0x3c9f005f
#guard code (.ldrR .b .x1 .x2 .x3 false) "ldrb w1, [x2, x3]" 0x38636841
#guard code (.ldrR .b .x1 .x2 .x3 true) "ldrb w1, [x2, x3, lsl #0]" 0x38637841
#guard code (.ldrR .h .x1 .x2 .x3 true) "ldrh w1, [x2, x3, lsl #1]" 0x78637841
#guard code (.ldrR .x .x1 .x2 .x3 true) "ldr x1, [x2, x3, lsl #3]" 0xf8637841
#guard code (.strR .w .x1 .x2 .x3 true) "str w1, [x2, x3, lsl #2]" 0xb8237841
#guard code (.strR .x .x1 .x2 .x3 false) "str x1, [x2, x3]" 0xf8236841
#guard code (.ldrPost .b .x1 .x2 1) "ldrb w1, [x2], #1" 0x38401441
#guard code (.ldrPost .x .x1 .x2 255) "ldr x1, [x2], #255" 0xf84ff441
#guard code (.ldrd .v1 .x2 32760) "ldr d1, [x2, #32760]" 0xfd7ffc41
#guard code (.ldpqPost .v1 .v2 .x3 32) "ldp q1, q2, [x3], #32" 0xacc10861
#guard code (.stpqPost .v1 .v2 .x3 1008) "stp q1, q2, [x3], #1008" 0xac9f8861
#guard code (.vop (.tbl8 .v1 .v2 .v3)) "tbl v1.8b, {v2.16b}, v3.8b" 0x0e030041
#guard code (.eorImm .x1 .x2 1 0 7) "eor x1, x2, #0xff" 0xd2401c41
#guard code (.eorImm .x30 .x0 0 0 60) "eor x30, x0, #0x5555555555555555" 0xd200f01e
#guard code (.cset .x1 .eq) "cset x1, eq" 0x9a9f17e1
#guard code (.cset .x30 .le) "cset x30, le" 0x9a9fc7fe
#guard code (.cmnImm .x1 1) "cmn x1, #1" 0xb100043f
#guard code (.cmnImm .x30 4095) "cmn x30, #4095" 0xb13fffdf
#guard code (.strbSp .x1 0) "strb w1, [sp, #0]" 0x390003e1
#guard code (.strbSp .x30 4095) "strb w30, [sp, #4095]" 0x393ffffe
#guard code (.ld1Post .v31 .x2) "ld1 {v31.16b}, [x2], #16" 0x4cdf705f
#guard code (.vop (.uminB .v1 .v2 .v3)) "umin v1.16b, v2.16b, v3.16b" 0x6e236c41
#guard code (.vop (.umaxB .v1 .v2 .v3)) "umax v1.16b, v2.16b, v3.16b" 0x6e236441
#guard code (.vop (.uaddw false .v1 .v2 .v3)) "uaddw v1.8h, v2.8h, v3.8b" 0x2e231041
#guard code (.vop (.uaddw true .v1 .v2 .v3)) "uaddw2 v1.8h, v2.8h, v3.16b" 0x6e231041
#guard code (.vop (.moviB .v1 129)) "movi v1.16b, #129" 0x4f04e421
#guard code (.umovH .x1 .v2 7) "umov w1, v2.h[7]" 0x0e1e3c41
#guard code (.ldrsh .x1 .x2 0) "ldrsh x1, [x2, #0]" 0x79800041
#guard code (.ldrsh .x30 .x2 8190) "ldrsh x30, [x2, #8190]" 0x79bffc5e
#guard code (.ldrshR .x1 .x2 .x3) "ldrsh x1, [x2, x3, lsl #1]" 0x78a37841
#guard code (.ldpPost .x1 .x2 .x3 16) "ldp x1, x2, [x3], #16" 0xa8c10861
#guard code (.ldpPost .x30 .x0 .x3 504) "ldp x30, x0, [x3], #504" 0xa8df807e
#guard code (.ldpSp .x1 .x2 0) "ldp x1, x2, [sp, #0]" 0xa9400be1
#guard code (.ldpSp .x30 .x0 504) "ldp x30, x0, [sp, #504]" 0xa95f83fe
#guard code (.cselz .x1 .x2 .eq) "csel x1, x2, xzr, eq" 0x9a9f0041
#guard code (.cselz .x30 .x2 .mi) "csel x30, x2, xzr, mi" 0x9a9f405e
-- And GNU's assembler, for these, which Go 1.27's gives for its own text of them too.
#guard code (.subsShift .lsl .x .x1 .x2 .x3 4) "subs x1, x2, x3, lsl #4" 0xeb031041
#guard code (.subsShift .lsr .w .x1 .x2 .x3 4) "subs w1, w2, w3, lsr #4" 0x6b431041
#guard code (.addZr .x1 .x2) "add x1, x2, xzr" 0x8b1f0041
#guard code (.subZr .x1 .x2) "sub x1, x2, xzr" 0xcb1f0041
#guard code (.cselZr .x16 .x0 .eq) "csel x16, xzr, x0, eq" 0x9a8003f0
#guard code (.csinc .x .x16 .x5 .x0 .eq) "csinc x16, x5, x0, eq" 0x9a8004b0
#guard code (.csinc .w .x16 .x5 .x0 .eq) "csinc w16, w5, w0, eq" 0x1a8004b0
#guard code (.ldrbSp .x3 9) "ldrb w3, [sp, #9]" 0x394027e3
#guard code (.strPost .x .x1 .x2 8) "str x1, [x2], #8" 0xf8008441
#guard code (.strPost .w .x1 .x2 8) "str w1, [x2], #8" 0xb8008441
#guard code (.strPost .h .x1 .x2 8) "strh w1, [x2], #8" 0x78008441
#guard code (.strPost .b .x1 .x2 8) "strb w1, [x2], #8" 0x38008441
#guard code (.ldrdPost .v1 .x2 8) "ldr d1, [x2], #8" 0xfc408441
#guard code (.ldrdR .v1 .x2 .x3 false) "ldr d1, [x2, x3]" 0xfc636841
#guard code (.ldrdR .v1 .x2 .x3 true) "ldr d1, [x2, x3, lsl #3]" 0xfc637841
#guard code (.strdR .v1 .x2 .x3 false) "str d1, [x2, x3]" 0xfc236841
#guard code (.strdR .v1 .x2 .x3 true) "str d1, [x2, x3, lsl #3]" 0xfc237841
#guard code (.strdZr .v1 .x2) "str d1, [x2, xzr]" 0xfc3f6841
#guard code (.ld1 .v1 .x2) "ld1 {v1.16b}, [x2]" 0x4c407041
#guard code (.ld1PostR .v1 .x2 .x3) "ld1 {v1.16b}, [x2], x3" 0x4cc37041
#guard code (.ld1x4 .v1 .x2) "ld1 {v1.16b, v2.16b, v3.16b, v4.16b}, [x2]" 0x4c402041
#guard code (.ld1x4Post .v1 .x2) "ld1 {v1.16b, v2.16b, v3.16b, v4.16b}, [x2], #64" 0x4cdf2041
#guard code (.ld1rPost .v1 .x2) "ld1r {v1.8h}, [x2], #2" 0x4ddfc441
#guard code (.st1 .v1 .x2) "st1 {v1.16b}, [x2]" 0x4c007041
#guard code (.st1Post .v1 .x2) "st1 {v1.16b}, [x2], #16" 0x4c9f7041
#guard code (.st1PostR .v1 .x2 .x3) "st1 {v1.16b}, [x2], x3" 0x4c837041
#guard code (.st1x4 .v1 .x2) "st1 {v1.16b, v2.16b, v3.16b, v4.16b}, [x2]" 0x4c002041
#guard code (.st1x4Post .v1 .x2) "st1 {v1.16b, v2.16b, v3.16b, v4.16b}, [x2], #64" 0x4c9f2041
#guard code (.umovB .x3 .v4 5) "umov w3, v4.b[5]" 0x0e0b3c83
#guard code (.fmovSW .v1 .x2) "fmov s1, w2" 0x1e270041
#guard code (.fmovWS .x1 .v2) "fmov w1, s2" 0x1e260041
#guard code (.vop (.addv8 .v0 .v1)) "addv b0, v1.8b" 0x0e31b820
#guard code (.vop (.uaddlv8 .v0 .v1)) "uaddlv h0, v1.8b" 0x2e303820
#guard code (.vop (.cnt8 .v0 .v1)) "cnt v0.8b, v1.8b" 0x0e205820
#guard code (.vop (.addpB .v1 .v2 .v3)) "addp v1.16b, v2.16b, v3.16b" 0x4e23bc41
#guard code (.vop (.cmtstB .v1 .v2 .v3)) "cmtst v1.16b, v2.16b, v3.16b" 0x4e238c41
#guard code (.vop (.ushl .b16 .v1 .v2 .v3)) "ushl v1.16b, v2.16b, v3.16b" 0x6e234441
#guard code (.vop (.ushl .h8 .v1 .v2 .v3)) "ushl v1.8h, v2.8h, v3.8h" 0x6e634441
#guard code (.vop (.ushl .s4 .v1 .v2 .v3)) "ushl v1.4s, v2.4s, v3.4s" 0x6ea34441
#guard code (.vop (.ushl .d2 .v1 .v2 .v3)) "ushl v1.2d, v2.2d, v3.2d" 0x6ee34441
#guard code (.orrImm32 .x1 .x2 0 7) "orr w1, w2, #0xff" 0x32001c41
#guard code (.orrImm32 .x30 .x0 1 1) "orr w30, w0, #0x80000001" 0x3201041e
#guard code (.eorImm32 .x1 .x2 0 7) "eor w1, w2, #0xff" 0x52001c41
#guard code (.eorImm32 .x30 .x0 0 60) "eor w30, w0, #0x55555555" 0x5200f01e
#guard code (.neg32 .x3 .x1) "neg w3, w1" 0x4b0103e3
#guard code (.neg32 .x30 .x0) "neg w30, w0" 0x4b0003fe
#guard code (.ldrSp32 .x3 8) "ldr w3, [sp, #8]" 0xb9400be3
#guard code (.ldrSp32 .x30 16380) "ldr w30, [sp, #16380]" 0xb97ffffe
#guard code (.strSp32 .x3 8) "str w3, [sp, #8]" 0xb9000be3
#guard code (.strSp32 .x30 16380) "str w30, [sp, #16380]" 0xb93ffffe
#guard code (.ldp32 .x6 .x7 .x0 0) "ldp w6, w7, [x0, #0]" 0x29401c06
#guard code (.ldp32 .x8 .x9 .x0 8) "ldp w8, w9, [x0, #8]" 0x29412408
#guard code (.ldp32 .x3 .x30 .x3 252) "ldp w3, w30, [x3, #252]" 0x295ff863
#guard code (.stp32 .x2 .x3 .x6 0) "stp w2, w3, [x6, #0]" 0x29000cc2
#guard code (.stp32 .x4 .x5 .x6 8) "stp w4, w5, [x6, #8]" 0x290114c4
#guard code (.stp32 .x1 .x1 .x29 252) "stp w1, w1, [x29, #252]" 0x291f87a1
-- The four registers wrap around, as they are encoded.
#guard code (.ld1x4 .v30 .x2) "ld1 {v30.16b, v31.16b, v0.16b, v1.16b}, [x2]" 0x4c40205e

/-! ## Faults

Operands that have no encoding, or that Arm leaves UNDEFINED or CONSTRAINED
UNPREDICTABLE, and accesses outside the regions. -/

def ok (i : Instr) (s : State) : Bool := (exec i s).isSome

#guard [Instr.addShift .lsl .w .x0 .x1 .x2 32, .subShift .lsr .w .x0 .x1 .x2 32, .subShift .lsl .x .x0 .x1 .x2 64,
    .addsShift .lsr .w .x0 .x1 .x2 32, .cmpShift .lsl .x .x1 .x2 64,
    .logicShift .and .lsr .x .x0 .x1 .x2 64, .asr .w .x0 .x1 32, .asr .x .x0 .x1 64, .ubfx .x0 .x1 0 0, .ubfx .x0 .x1 1 64,
    .bfxil .x0 .x1 63 2, .bfxil .x0 .x1 0 0, .cmpImm32 .x1 4096, .subsImm32 .x0 .x1 4096, .cmpImm12 .x .x1 4096,
    .subsImm12 .x .x0 .x1 4096, .addImm12 .w .x0 .x1 4096, .subImm12 .x .x0 .x1 4096, .ccmpR .x .x1 .x2 16 .eq,
    .andImm32 .x0 .x1 0 63, .andsImm .x0 .x1 1 0 63, .orrImm .x0 .x1 0 0 63,
    .eorImm .x0 .x1 0 0 63, .cmnImm .x1 4096, .vop (.moviB .v0 256), .umovH .x0 .v1 8,
    .ldrsh .x0 .x1 1, .ldrsh .x0 .x1 8192, .ldpPost .x0 .x2 .x1 4, .ldpPost .x0 .x2 .x1 512, .ldpSp .x0 .x2 4,
    .ldpSp .x0 .x2 512, .subsShift .lsl .w .x0 .x1 .x2 32, .subsShift .lsr .x .x0 .x1 .x2 64, .umovB .x0 .v1 16,
    .orrImm32 .x0 .x1 0 63, .eorImm32 .x0 .x1 0 63, .orrImm32 .x0 .x1 64 7, .ldrSp32 .x0 2, .ldrSp32 .x0 16384, .strSp32 .x0 2,
    .strSp32 .x0 16384, .ldp32 .x0 .x2 .x1 2, .ldp32 .x0 .x2 .x1 256, .stp32 .x0 .x2 .x1 2, .stp32 .x0 .x2 .x1 256].all fun i =>
  !ok i (input 0 [] []) && i.encode.isNone

/-- A state with 32 readable bytes and 32 writable ones, `x1` the address `a` and `x2` 2. -/
def bounds (a : BitVec 64) : State :=
  { input 0 [(.x1, a), (.x2, 2)] [] with rd := [⟨0x1000, 32⟩], wr := [⟨0x2000, 32⟩] }

#guard [Instr.ldrPost .b .x1 .x1 0, .ldrPost .x .x0 .x1 256, .ldrd .v0 .x1 4, .ldpqPost .v0 .v1 .x1 8,
    .ldpqPost .v0 .v1 .x1 1024, .stpqPost .v0 .v1 .x1 1024].all fun i =>
  !ok i (bounds 0x2000) && i.encode.isNone
#guard !ok (.ldpqPost .v0 .v0 .x1 0) (bounds 0x2000)
-- The last address at which each access is within a region, and the next.
#guard [MemSize.b, .h, .w, .x].all fun z =>
  let k := BitVec.ofNat 64 z.bytes
  ok (.ldur z .x0 .x1 (-1)) (bounds (0x1021 - k)) && !ok (.ldur z .x0 .x1 (-1)) (bounds (0x1022 - k)) &&
    ok (.stur z .x0 .x1 (-1)) (bounds (0x2021 - k)) && !ok (.stur z .x0 .x1 (-1)) (bounds (0x2022 - k)) &&
    ok (.ldrR z .x0 .x1 .x2 false) (bounds (0x101e - k)) && !ok (.ldrR z .x0 .x1 .x2 false) (bounds (0x101f - k)) &&
    ok (.strR z .x0 .x1 .x2 true) (bounds (0x2020 - 3 * k)) && !ok (.strR z .x0 .x1 .x2 true) (bounds (0x2021 - 3 * k)) &&
    ok (.ldrPost z .x0 .x1 255) (bounds (0x1020 - k)) && !ok (.ldrPost z .x0 .x1 0) (bounds (0x1021 - k)) &&
    !ok (.stur z .x0 .x1 0) (bounds 0x1000) && !ok (.strR z .x0 .x1 .x2 false) (bounds 0x1000)
#guard ok (.sturq .v0 .x1 16) (bounds 0x2000) && !ok (.sturq .v0 .x1 17) (bounds 0x2000) && !ok (.sturq .v0 .x1 0) (bounds 0x1000)
#guard ok (.ldrd .v0 .x1 24) (bounds 0x1000) && !ok (.ldrd .v0 .x1 24) (bounds 0x1001)
#guard ok (.ldpqPost .v0 .v1 .x1 32) (bounds 0x1000) && !ok (.ldpqPost .v0 .v1 .x1 32) (bounds 0x1001)
#guard ok (.stpqPost .v0 .v1 .x1 32) (bounds 0x2000) && !ok (.stpqPost .v0 .v1 .x1 32) (bounds 0x2001)
#guard ok (.ld1Post .v0 .x1) (bounds 0x1010) && !ok (.ld1Post .v0 .x1) (bounds 0x1011)
-- `strb` at the last writable byte, past it, and at an offset with no encoding.
#guard (exec (.strbSp .x0 31) { bounds 0 with sp := 0x2000 }).isSome && (exec (.strbSp .x0 32) { bounds 0 with sp := 0x2000 }).isNone
#guard (Instr.strbSp .x0 4096).encode.isNone && (exec (.strbSp .x0 4096) { input 0 [] [] with sp := base }).isNone
-- Two registers that are one, or a base that is loaded too.
#guard [Instr.ldpPost .x0 .x0 .x1 0, .ldpPost .x1 .x0 .x1 0, .ldpPost .x0 .x1 .x1 0].all fun i => !ok i (bounds 0x2000)
#guard ok (.ldpPost .x0 .x3 .x1 16) (bounds 0x1010) && !ok (.ldpPost .x0 .x3 .x1 16) (bounds 0x1011) &&
  !ok (.ldpPost .x0 .x3 .x1 16) (bounds 0xfff)
#guard ok (.ldrsh .x0 .x1 2) (bounds 0x101c) && !ok (.ldrsh .x0 .x1 2) (bounds 0x101d)
#guard ok (.ldrshR .x0 .x1 .x2) (bounds 0x101a) && !ok (.ldrshR .x0 .x1 .x2) (bounds 0x101b)
#guard ok (.ldpSp .x0 .x3 16) (bounds 0) && !ok (.ldpSp .x0 .x3 24) (bounds 0) && !ok (.ldpSp .x0 .x0 0) (bounds 0)
-- Both words must be in a region, and a load of one register twice faults.
#guard ok (.ldp32 .x0 .x3 .x1 24) (bounds 0x1000) && !ok (.ldp32 .x0 .x3 .x1 28) (bounds 0x1000) && !ok (.ldp32 .x0 .x3 .x1 0) (bounds 0xffc) &&
  !ok (.ldp32 .x0 .x0 .x1 0) (bounds 0x1000)
#guard ok (.stp32 .x0 .x0 .x1 24) (bounds 0x2000) && !ok (.stp32 .x0 .x3 .x1 28) (bounds 0x2000) && !ok (.stp32 .x0 .x3 .x1 0) (bounds 0x1ffc) &&
  !ok (.stp32 .x0 .x3 .x1 0) (bounds 0x1000)
#guard [Instr.strPost .b .x1 .x1 0, .strPost .x .x0 .x1 256, .ldrdPost .v0 .x1 256].all fun i => !ok i (bounds 0x2000) && i.encode.isNone
#guard ok (.ldrbSp .x0 31) (bounds 0) && !ok (.ldrbSp .x0 32) (bounds 0) && (Instr.ldrbSp .x0 4096).encode.isNone &&
  !ok (.ldrbSp .x0 4096) { input 0 [] [] with sp := base }
#guard ok (.ldrSp32 .x0 28) (bounds 0) && !ok (.ldrSp32 .x0 32) (bounds 0) && !ok (.strSp32 .x0 28) (bounds 0) &&
  ok (.strSp32 .x0 28) { bounds 0 with sp := 0x2000 } && !ok (.strSp32 .x0 32) { bounds 0 with sp := 0x2000 }
#guard [MemSize.b, .h, .w, .x].all fun z =>
  let k := BitVec.ofNat 64 z.bytes
  ok (.strPost z .x0 .x1 255) (bounds (0x2020 - k)) && !ok (.strPost z .x0 .x1 0) (bounds (0x2021 - k)) && !ok (.strPost z .x0 .x1 0) (bounds 0x1000)

/-- As `bounds`, with 64 readable bytes and 64 writable ones. -/
def bounds64 (a : BitVec 64) : State := { bounds a with rd := [⟨0x1000, 64⟩], wr := [⟨0x2000, 64⟩] }

-- Each load of `n` bytes, at the last address of a region that has them, and the next.
#guard [(Instr.ldrdPost .v0 .x1 255, 8), (.ldrdR .v0 .x1 .x2 true, 24), (.ld1 .v0 .x1, 16), (.ld1PostR .v0 .x1 .x2, 16), (.ld1x4 .v0 .x1, 64),
    (.ld1x4Post .v0 .x1, 64), (.ld1rPost .v0 .x1, 2)].all fun (i, n) =>
  [0x1040, 0x2040].all fun e : BitVec 64 => ok i (bounds64 (e - n)) && !ok i (bounds64 (e - n + 1))
-- Each store, the same, but only of the writable region.
#guard [(Instr.strdR .v0 .x1 .x2 true, 24), (.strdZr .v0 .x1, 8), (.st1 .v0 .x1, 16), (.st1Post .v0 .x1, 16), (.st1PostR .v0 .x1 .x2, 16),
    (.st1x4 .v0 .x1, 64), (.st1x4Post .v0 .x1, 64)].all fun (i, n) =>
  ok i (bounds64 (0x2040 - n)) && !ok i (bounds64 (0x2040 - n + 1)) && !ok i (bounds64 (0x1040 - n))

/-! ## The addresses leaked, the features required, and the framework -/

#guard addrs (.ldur .x .x0 .x1 (-8)) (bounds 0x1008) == [0x1000]
#guard addrs (.ldrR .x .x0 .x1 .x2 true) (bounds 0x1000) == [0x1010] && addrs (.strR .x .x0 .x1 .x2 false) (bounds 0x2000) == [0x2002]
#guard addrs (.ldrPost .w .x0 .x1 4) (bounds 0x1000) == [0x1000] && addrs (.stpqPost .v0 .v1 .x1 32) (bounds 0x2000) == [0x2000, 0x2010]
#guard addrs (.ld1Post .v0 .x1) (bounds 0x1000) == [0x1000] && addrs (.strbSp .x0 5) (bounds 0) == [0x1005]

def all : List Instr := [.ccmpR .x .x1 .x2 0 .eq, .cmpShift .lsl .x .x1 .x2 3, .addShift .lsl .x .x0 .x1 .x2 3, .bic .x .x0 .x1 .x2,
  .shiftv .lsl .x .x0 .x1 .x2, .ubfx .x0 .x1 3 4, .bfxil .x0 .x1 3 4, .stur .x .x0 .x1 0, .ldrR .x .x0 .x1 .x2 true,
  .strR .x .x0 .x1 .x2 true, .ldrPost .x .x0 .x1 8, .ldrd .v0 .x1 8, .ldpqPost .v0 .v1 .x1 32, .stpqPost .v0 .v1 .x1 32,
  .subShift .lsr .x .x0 .x1 .x2 2, .neg .x0 .x1]

#guard all.all (·.requires.isEmpty)
-- A post-index access also writes its base, and a pair two vector registers.
#guard all.map dsts == [[], [], [.x0], [.x0], [.x0], [.x0], [.x0], [], [.x0], [], [.x0, .x1], [], [.x1], [.x1], [.x0], [.x0]]
#guard all.map (fun i => [VReg.v0, .v1].map (vclobbers i)) ==
  List.replicate 11 [false, false] ++ [[true, false], [true, true], [false, false], [false, false], [false, false]]

/-- Whether `x0` is public after each instruction, if the registers `rs` were
before it; `none` where the analysis refuses the instruction. -/
def pub (rs : List Reg) : List (Option Bool) :=
  all.map fun i => (AArch64.Taint.step (AArch64.Taint.ofRegs rs) i).map (AArch64.Taint.pub · .x0)

-- With public operands only what is loaded is secret.
#guard pub [.x0, .x1, .x2] == [some true, some true, some true, some true, some true, some true, some true, some true,
  some false, some true, some false, some true, some true, some true, some true, some true]
-- With a secret `x2`, what it makes is secret, and an access it indexes is refused.
#guard pub [.x0, .x1] == [some true, some true, some false, some false, some false, some true, some true, some true,
  none, none, some false, some true, some true, some true, some false, some true]
-- `bfxil` keeps bits of its destination.
#guard pub [.x1, .x2] == [some false, some false, some true, some true, some true, some true, some false, some false,
  some false, some false, some false, some false, some false, some false, some true, some true]

/-- The same of `eorImm`, `cset`, `umovH`, `ld1Post` and `strbSp`. -/
def pub' (rs : List Reg) : List (Option Bool) :=
  [Instr.eorImm .x0 .x1 1 0 7, .cset .x0 .eq, .umovH .x0 .v1 0, .ld1Post .v0 .x1, .strbSp .x2 0].map fun i =>
    (AArch64.Taint.step (AArch64.Taint.ofRegs rs) i).map (AArch64.Taint.pub · .x0)

-- The flags and the vector registers count as secret, the address of a load must be public, and the byte stored need not be.
#guard pub' [.x0, .x1] == [some true, some false, some false, some true, some true]
#guard pub' [.x0] == [some false, some false, some false, none, some true]
-- `ld1` writes its base and its vector register, and no other form a second one.
#guard dsts (.ld1Post .v0 .x1) == [.x1] && [VReg.v0, .v1].map (vclobbers (.ld1Post .v0 .x1)) == [true, false]

#guard addrs (.ldrsh .x0 .x1 2) (bounds 0x1000) == [0x1002] && addrs (.ldrshR .x0 .x1 .x2) (bounds 0x1000) == [0x1004]
#guard addrs (.ldpPost .x0 .x3 .x1 32) (bounds 0x1000) == [0x1000, 0x1008] && addrs (.ldpSp .x0 .x3 8) (bounds 0) == [0x1008, 0x1010]

/-- Which of `x0`, `x1` and `x3` are public after `ldrsh`, `ldrshR`, `ldpPost`, `ldpSp` and `cselz`. -/
def pubL (rs : List Reg) : List (Option (List Bool)) :=
  [Instr.ldrsh .x0 .x1 0, .ldrshR .x0 .x1 .x2, .ldpPost .x0 .x3 .x1 16, .ldpSp .x0 .x3 0, .cselz .x0 .x1 .mi].map fun i =>
    (AArch64.Taint.step (AArch64.Taint.ofRegs rs) i).map fun t => [Reg.x0, .x1, .x3].map (AArch64.Taint.pub t)

-- What is loaded or selected is secret, and an access at a secret address is refused.
#guard pubL [.x0, .x1, .x2, .x3] == [some [false, true, true], some [false, true, true], some [false, true, false],
  some [false, true, false], some [false, true, true]]
#guard pubL [.x0, .x1, .x3] == [some [false, true, true], none, some [false, true, false], some [false, true, false],
  some [false, true, true]]
#guard pubL [.x0, .x2, .x3] == [none, none, none, some [false, false, false], some [false, false, true]]
#guard dsts (.ldpPost .x0 .x3 .x1 16) == [.x0, .x3, .x1] && dsts (.ldpSp .x0 .x3 0) == [.x0, .x3]
-- Loading the frame pointer writes it, as the post-index does.
#guard [Instr.ldpPost .x29 .x0 .x1 0, .ldpPost .x0 .x29 .x1 0, .ldpPost .x0 .x1 .x29 0, .ldpSp .x29 .x0 0, .ldpSp .x0 .x29 0,
  .ldrsh .x29 .x0 0, .ldrshR .x29 .x0 .x1, .cselz .x29 .x0 .eq].all (·.usesFp)

/-! ## The same of the forms with a post-index, `ld1`, `st1`, and `fmov` of a word -/

#guard [Instr.strPost .w .x0 .x1 4, .ldrdPost .v0 .x1 8, .ld1 .v0 .x1, .ld1PostR .v0 .x1 .x2, .ld1rPost .v0 .x1, .strdZr .v0 .x1, .st1 .v0 .x1,
  .st1Post .v0 .x1, .st1PostR .v0 .x1 .x2].all fun i => addrs i (bounds 0x2000) == [0x2000]
#guard addrs (.ldrdR .v0 .x1 .x2 true) (bounds 0x1000) == [0x1010] && addrs (.strdR .v0 .x1 .x2 false) (bounds 0x2000) == [0x2002] &&
  addrs (.ldrbSp .x0 5) (bounds 0) == [0x1005]
#guard [Instr.ld1x4 .v0 .x1, .ld1x4Post .v0 .x1, .st1x4 .v0 .x1, .st1x4Post .v0 .x1].all fun i =>
  addrs i (bounds64 0x2000) == [0x2000, 0x2010, 0x2020, 0x2030]
-- `fmov` leaks its operand, the word it moves.
#guard addrs (.fmovSW .v0 .x1) (bounds 0x123456789) == [0x23456789]
#guard addrs (.fmovWS .x0 .v1) (input 0 [] [(.v1, 0x123456789abcdef0fedcba9876543210)]) == [0x76543210]

def post : List Instr := [.strPost .x .x0 .x1 8, .ldrdPost .v0 .x1 8, .ld1PostR .v0 .x1 .x2, .ld1x4Post .v0 .x1, .ld1rPost .v0 .x1,
  .st1Post .v0 .x1, .st1PostR .v0 .x1 .x2, .st1x4Post .v0 .x1]
def noPost : List Instr := [.ldrdR .v0 .x1 .x2 false, .strdR .v0 .x1 .x2 false, .strdZr .v0 .x1, .ld1 .v0 .x1, .ld1x4 .v0 .x1, .st1 .v0 .x1, .st1x4 .v0 .x1,
  .fmovSW .v0 .x1]

#guard (post ++ noPost).all (·.requires.isEmpty) && post.all (dsts · == [.x1]) && noPost.all (dsts · == [])
#guard [Instr.subsShift .lsl .x .x0 .x1 .x2 3, .addZr .x0 .x1, .subZr .x0 .x1, .cselZr .x0 .x1 .eq, .csinc .x .x0 .x1 .x2 .eq, .ldrbSp .x0 0, .umovB .x0 .v1 0,
  .fmovWS .x0 .v1].all fun i => dsts i == [.x0] && i.requires.isEmpty
-- The vector registers each writes: four, for `ld1` of four, which wrap around.
#guard (post ++ noPost).map (fun i => [VReg.v0, .v1, .v2, .v3, .v4].map (vclobbers i)) ==
  let (no, one, four) := ([false, false, false, false, false], [true, false, false, false, false], [true, true, true, true, false])
  [no, one, one, four, one, no, no, no, one, no, no, one, four, no, no, one]
#guard vregs.filter (vclobbers (.ld1x4 .v30 .x1)) == [.v0, .v1, .v30, .v31]

/-- Whether `x0` and `x1` are public after each of `is`, if the registers `rs` were. -/
def pubP (is : List Instr) (rs : List Reg) : List (Option (Bool × Bool)) :=
  is.map fun i => (AArch64.Taint.step (AArch64.Taint.ofRegs rs) i).map fun t => (AArch64.Taint.pub t .x0, AArch64.Taint.pub t .x1)

-- The base stays public, unless a secret is added to it, and an access at a secret address is refused.
#guard (pubP (post ++ noPost) [.x0, .x1, .x2]).all (· == some (true, true))
#guard pubP post [.x1] == [some (false, true), some (false, true), some (false, false), some (false, true), some (false, true),
  some (false, true), some (false, false), some (false, true)]
#guard pubP noPost [.x1] == [none, none] ++ List.replicate 6 (some (false, true))
#guard (pubP (post ++ noPost) [.x0, .x2]).all (· == none)
-- No vector register is public in this analysis, so none may be moved by `fmov`; what is loaded or selected is secret.
#guard pubP [.fmovWS .x0 .v1, .ldrbSp .x0 0, .umovB .x0 .v1 0, .cselZr .x0 .x2 .eq, .csinc .x .x0 .x1 .x2 .eq, .addZr .x0 .x1, .subZr .x0 .x3,
  .subsShift .lsl .x .x0 .x1 .x3 1, .subsShift .lsr .w .x0 .x1 .x2 1] [.x0, .x1, .x2] ==
  [none] ++ List.replicate 4 (some (false, true)) ++ [some (true, true), some (false, true), some (false, true), some (true, true)]
-- These write the frame pointer, when it is their destination or the base they update.
#guard [Instr.strPost .x .x0 .x29 0, .ldrdPost .v0 .x29 0, .ld1PostR .v0 .x29 .x1, .st1x4Post .v0 .x29, .ldrbSp .x29 0, .subsShift .lsl .x .x29 .x0 .x1 1,
  .cselZr .x29 .x0 .eq, .csinc .x .x29 .x0 .x1 .eq, .addZr .x29 .x0, .subZr .x29 .x0, .umovB .x29 .v0 0, .fmovWS .x29 .v0].all (·.usesFp)

/-! ## The same of the 32-bit `orr`, `eor`, `neg`, and `ldr` and `str` at the stack pointer -/

def w32 : List Instr := [.orrImm32 .x0 .x1 0 7, .eorImm32 .x0 .x1 0 7, .neg32 .x0 .x1, .ldrSp32 .x0 8, .strSp32 .x0 8]

#guard w32.map (addrs · (bounds 0)) == [[], [], [], [0x1008], [0x1008]] && w32.all (·.requires.isEmpty)
#guard w32.map dsts == [[.x0], [.x0], [.x0], [.x0], []]
-- What they make is public if their operand is, what is loaded is secret, and what is stored may be.
#guard pubP w32 [.x0, .x1] == [some (true, true), some (true, true), some (true, true), some (false, true), some (true, true)]
#guard pubP w32 [.x0] == [some (false, false), some (false, false), some (false, false), some (false, false), some (true, false)]
#guard [Instr.orrImm32 .x29 .x0 0 7, .eorImm32 .x29 .x0 0 7, .neg32 .x29 .x0, .ldrSp32 .x29 0].all (·.usesFp)

/-! ## The same of 32-bit `ldp` and `stp` -/

#guard addrs (.ldp32 .x0 .x3 .x1 8) (bounds 0x1000) == [0x1008, 0x100c] && addrs (.stp32 .x0 .x3 .x1 8) (bounds 0x2000) == [0x2008, 0x200c]
#guard [Instr.ldp32 .x0 .x3 .x1 8, .stp32 .x0 .x3 .x1 8].map dsts == [[.x0, .x3], []] &&
  [Instr.ldp32 .x0 .x3 .x1 8, .stp32 .x0 .x3 .x1 8].all (·.requires.isEmpty)
-- What is loaded is secret, what is stored may be, and an access at a secret address is refused.
#guard pubP [.ldp32 .x0 .x3 .x1 8, .ldp32 .x3 .x0 .x1 8, .stp32 .x0 .x3 .x1 8] [.x0, .x1] ==
  [some (false, true), some (false, true), some (true, true)]
#guard pubP [.stp32 .x0 .x3 .x1 8] [.x1] == [some (false, true)]
#guard pubP [.ldp32 .x0 .x3 .x1 8, .stp32 .x0 .x3 .x1 8] [.x0, .x3] == [none, none]
#guard [Instr.ldp32 .x29 .x0 .x1 0, .ldp32 .x0 .x29 .x1 0].all (·.usesFp) && !(Instr.stp32 .x29 .x0 .x1 0).usesFp

end VG.Test.AArch64ShiftIndex
