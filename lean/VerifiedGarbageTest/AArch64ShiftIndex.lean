module

import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-!
# AArch64 shifted, bitfield, 32-bit, conditional and byte-vector forms, and register-offset, unscaled and post-index accesses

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
    .ldpSp .x0 .x2 512].all fun i =>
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

end VG.Test.AArch64ShiftIndex
