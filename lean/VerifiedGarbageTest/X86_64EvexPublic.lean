module

public import VerifiedGarbage.TCB.X86_64.Print
public meta import VerifiedGarbage.TCB.X86_64.Print
public import VerifiedGarbageTest.X86_64Avx512
public meta import VerifiedGarbageTest.X86_64Avx512

/-!
# Semantics tests for the x86-64 instructions that take only public data

`EPubOp`, `EPubLoadOp` (`TCB/X86_64/Evex.lean`) and `pdep`: Intel does not list
these among the instructions whose time does not depend on their data. Each
expected value was computed on an Intel Xeon 6975P-C (Granite Rapids) by the
encoding itself, from the inputs of `sM`, with every other register the state
has compared too, and the bytes of each encoding are LLVM's for the printed
text (`clang -target x86_64-unknown-linux-gnu`, LLVM 23).
-/

@[expose] public section

namespace VG.Test.EvexPublic

open X86_64 Avx512

def h22 : VReg := .hi .xmm22

/-- `A`, with every seventh byte from the second, fourth and sixth changed. -/
def Q : BitVec 512 :=
  0x0bad0f0dffed7acede52beee0040ffee7799abbb4cddee00001022b3445599770e1ead3c4ba56979c352e1f07896a4b409abcd10012245e7fedc45987754b210#512

/-- `sE`, with `Q` in `zmm22`, inputs in the general-purpose registers, the
flags defined, masks in `k1` and `k6`, and 64 KiB of memory at `0x10000000`,
writable, whose byte `i` is `37 * i + 11`; `rdi` is 256 bytes into it. -/
def sM : State :=
  { sE with
    gpr := fun r => match r with
      | .rax => 0x123456789abcdef0 | .rcx => 0x1122334480000000 | .rdx => 0xffffffff00000001
      | .rdi => 0x10000100 | .r9 => 0xfedcba9876543281 | _ => 0
    cf := some true, zf := some false, sf := some true, of := some true
    ymmH := fun r => if r = .xmm22 then Q.extractLsb' 0 256 else sE.ymmH r
    zmmHiH := fun r => if r = .xmm22 then Q.extractLsb' 256 256 else sE.zmmHiH r
    kreg := fun k => match k with
      | .k1 => 0xa5c30ff08001f35a | .k6 => 0x8400 | _ => 0
    mem := fun a => BitVec.ofNat 8 ((a - 0x10000000).toNat * 37 + 11)
    rd := [], wr := [⟨0x10000000, 65536⟩] }

def allRegs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def allVRegs : List VReg :=
  [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13,
    .xmm14, .xmm15].map .lo ++
  [HReg.xmm16, .xmm17, .xmm18, .xmm19, .xmm20, .xmm21, .xmm22, .xmm23, .xmm24, .xmm25, .xmm26, .xmm27, .xmm28,
    .xmm29, .xmm30, .xmm31].map .hi
def allKRegs : List KReg := [.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7]

/-- What an instruction changes: at most one register of each kind. -/
structure Changes where
  z : Option (VReg × BitVec 512) := none
  g : Option (Reg × BitVec 64) := none

/-- Whether `i` prints as `asm`, encodes as `code`, and from `sM` changes `c`
and nothing else of the registers, the flags and the 256 bytes around `rdi`. -/
def givesK (i : Instr) (asm : String) (code : List Nat) (c : Changes) : Bool :=
  i.asm == [asm] && i.encode == some [code] && (exec i sM).any fun t =>
    allVRegs.all (fun r => z5 t r == (c.z.toList.lookup r).getD (z5 sM r)) &&
    allRegs.all (fun r => t.gpr r == (c.g.toList.lookup r).getD (sM.gpr r)) &&
    allKRegs.all (fun k => t.kreg k == sM.kreg k) &&
    t.mem.readW 0x10000080 2048 == sM.mem.readW 0x10000080 2048 &&
    (t.cf, t.zf, t.sf, t.of, t.mxcsr) == (sM.cf, sM.zf, sM.sf, sM.of, sM.mxcsr)

#guard z5 sM h16 == A && z5 sM h17 == B && z5 sM h20 == -1 && z5 sM h22 == Q

#guard givesK (.epub (.vpermb h17 h16) h20) "vpermb zmm20, zmm17, zmm16" [0x62, 0xa2, 0x75, 0x40, 0x8d, 0xe0]
  { z := some (h20, 0x89898989eeeeeeeee1e1dddd0000efefee669676ef22d2fe87c34b0f33ffbb773244ba0045cccd881eaaad8823adedad0b0b0b0b101010100b0b0b0b96efd2ce) }
#guard givesK (.epub (.ypermb h17 h16) h20) "vpermb ymm20, ymm17, ymm16" [0x62, 0xa2, 0x75, 0x20, 0x8d, 0xe0]
  { z := some (h20, 0x3276bafe4501cd891ecd1e89231e5a1e0f0f0f0f101010100f0f0f0f96f0d278) }
#guard givesK (.epub (.xpermb h17 h16) h20) "vpermb xmm20, xmm17, xmm16" [0x62, 0xa2, 0x75, 0x00, 0x8d, 0xe0]
  { z := some (h20, 0x8989898910101010898989895498dc67) }
#guard givesK (.epub (.vpermi2b h16 h17) h22) "vpermi2b zmm22, zmm16, zmm17" [0x62, 0xa2, 0x7d, 0x40, 0x75, 0xf1]
  { z := some (h22, 0x1aa89cd0fd2f0ff23feade110780fe15569ccfeff45e11010b45500ffbe6955ab1eaa0d802296f012feacccf0d233ef45ccffb43255ff130f67ff7855efc0b4) }
#guard givesK (.epub (.vpmaxsd h16 h17) h20) "vpmaxsd zmm20, zmm16, zmm17" [0x62, 0xa2, 0x7d, 0x40, 0x3d, 0xe1]
  { z := some (h20, 0xf0f0f0ffeedface5555aaaa3333ccccf0e1d2c3ccddeeff13579bdf445566770f1e2d3c4b5a6978deadbeefcafebabeffffffff012345677fffffff76543210) }
#guard givesK (.epub (.vpmaxsd h17 (.lo .xmm0)) h20) "vpmaxsd zmm20, zmm17, zmm0" [0x62, 0xe2, 0x75, 0x40, 0x3d, 0xe0]
  { z := some (h20, 0xf0f0f0ffeedface5555aaaa3333ccccf0e1d2c3ccddeeff13579bdf445566770f1e2d3c4b5a6978deadbeefcafebabeffffffff012345677fffffff76543210) }
#guard givesK (.epub (.vpmultishiftqb h17 h16) h20) "vpmultishiftqb zmm20, zmm17, zmm16"
  [0x62, 0xa2, 0xf5, 0x40, 0x83, 0xe0]
  { z := some (h20, 0xdbdbdbdbadadadad06066f6fd5d50f0f995d37df895533dd8a88686623221233bca74b5a34c5d33cc297d3a5a9d330d3cfcfcfcf676767672121212195edd9fe) }
#guard givesK (.epub (.vpopcntb h16) h20) "vpopcntb zmm20, zmm16" [0x62, 0xa2, 0x7d, 0x48, 0x54, 0xe0]
  { z := some (h20, 0x3050403070606050605060700020806020404060406060800020204020404060404040404040404040404040404040403050507010303050705050305030301) }
#guard givesK (.epub (.vpexpandb .k1 h16) h17) "vpexpandb zmm17 {k1}, zmm16" [0x62, 0xa2, 0x7d, 0x49, 0x62, 0xc8]
  { z := some (h17, 0x4b0f5a0ff069f078c3d2aaaa3333e1f0f0e1d2c38796a5b489abcdef2468ace00123456789abcdefdeadbeefcafeba234567fedc8000ba987f76ff5432341078) }
#guard givesK (.epub (.vpexpandb .k6 h16) h17) "vpexpandb zmm17 {k6}, zmm16" [0x62, 0xa2, 0x7d, 0x4e, 0x62, 0xc8]
  { z := some (h17, 0xf0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace00123456789abcdefdeadbeefcafebabe32ffffff801000007fffffff12345678) }
#guard givesK (.epub (.vpcompressb .k1 h16) h17) "vpcompressb zmm17 {k1}, zmm16" [0x62, 0xa2, 0x7d, 0x49, 0x63, 0xc1]
  { z := some (h17, 0xf0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace0012345670bf0edcedeadffeeccddeeff001122330fb489abcdef4567dc987632) }
#guard givesK (.epub (.vpcompressb .k6 h16) h17) "vpcompressb zmm17 {k6}, zmm16" [0x62, 0xa2, 0x7d, 0x4e, 0x63, 0xc1]
  { z := some (h17, 0xf0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace00123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12348923) }
#guard givesK (.epubLoad (.ypermb h17) h20 { base := .rdi }) "vpermb ymm20, ymm17, YMMWORD PTR [rdi]"
  [0x62, 0xe2, 0x75, 0x20, 0x8d, 0x27]
  { z := some (h20, 0x307ac40e58a2ec3661ec61367d61cd61868686860b0b0b0b86868686a5ef3983) }
#guard givesK (.epubLoad (.vpexpandb .k1) h20 { base := .rdi }) "vpexpandb zmm20 {k1}{z}, ZMMWORD PTR [rdi]"
  [0x62, 0xe2, 0x7d, 0xc9, 0x62, 0x27]
  { z := some (h20, 0xf200cd0000a800835e390000000014ef00000000caa5805b3611ecc700000000a200000000000000000000000000007d58330ee90000c49f007a005530000b00) }
#guard givesK (.epubLoad (.vpexpandb .k6) h20 { base := .rdi, disp := 13 })
  "vpexpandb zmm20 {k6}{z}, ZMMWORD PTR [rdi+13]" [0x62, 0xe2, 0x7d, 0xce, 0x62, 0x67, 0x0d]
  { z := some (h20, 0x1100000000ec00000000000000000000) }
#guard givesK (.pdep .r11 .r9 .rax) "pdep r11, r9, rax" [0xc4, 0x62, 0xb3, 0xf5, 0xd8]
  { g := some (.r11, 0x230505080309010) }
#guard givesK (.pdep .r11 .rax .r9) "pdep r11, rax, r9" [0xc4, 0x42, 0xfb, 0xf5, 0xd9]
  { g := some (.r11, 0x4c94b09074542000) }
#guard givesK (.pdep .rax .rax .r9) "pdep rax, rax, r9" [0xc4, 0xc2, 0xfb, 0xf5, 0xc1]
  { g := some (.rax, 0x4c94b09074542000) }

-- VPEXPANDB reads as many bytes as its mask has ones, 28 in `k1`, 2 in `k6`
-- and none in `k4`, and VPERMB 32: they fault unless those are readable.
#guard [(28, KReg.k1), (2, .k6)].all fun (n, k) =>
  (exec (.epubLoad (.vpexpandb k) h20 { base := .rdi, disp := 0xFF00 - n }) sM).isSome &&
    (exec (.epubLoad (.vpexpandb k) h20 { base := .rdi, disp := 0xFF01 - n }) sM).isNone
#guard (exec (.epubLoad (.vpexpandb .k4) h20 { base := .rdi, disp := 0x100000 }) sM).any fun t => z5 t h20 == 0
#guard (exec (.epubLoad (.ypermb h17) h20 { base := .rdi, disp := 0xFF00 - 32 }) sM).isSome
#guard (exec (.epubLoad (.ypermb h17) h20 { base := .rdi, disp := 0xFF00 - 31 }) sM).isNone
-- VPEXPANDB's bytes may lie in more than one region, but VPERMB's may not.
def sSplit : State := { sM with rd := [⟨0x10000000, 0x110⟩], wr := [⟨0x10000110, 0xFEF0⟩] }
#guard let i := Instr.epubLoad (.vpexpandb .k1) h20 { base := .rdi }
  (exec i sSplit).any fun t => (exec i sM).any fun t' => z5 t h20 == z5 t' h20
#guard (exec (.epubLoad (.ypermb h17) h20 { base := .rdi }) sSplit).isNone
-- The model does not run the masked forms with `k0`.
#guard [Instr.epub (.vpexpandb .k0 h16) h20, .epub (.vpcompressb .k0 h16) h20,
    .epubLoad (.vpexpandb .k0) h20 { base := .rdi }].all fun i => (exec i sM).isNone

-- They leak all they read: registers, masks, the address and what is loaded,
-- with zeros above it.
#guard addrs (.pdep .r11 .rcx .rdx) sM == [0x1122334480000000, 0xffffffff00000001]
#guard let q (v : BitVec 512) := (List.range 8).map fun i => v.extractLsb' (64 * i) 64
  [EPubOp.vpermb h16 h17, .ypermb h16 h17, .xpermb h16 h17, .vpmaxsd h16 h17, .vpmultishiftqb h16 h17].all
      (fun op => addrs (.epub op h20) sM == q A ++ q B) &&
    addrs (.epub (.vpermi2b h16 h17) h22) sM == q Q ++ (q A ++ q B) &&
    addrs (.epub (.vpopcntb h16) h20) sM == q A &&
    [EPubOp.vpexpandb .k1 h16, .vpcompressb .k1 h16].all
      (fun op => addrs (.epub op h22) sM == 0xa5c30ff08001f35a :: (q Q ++ q A)) &&
    addrs (.epubLoad (.ypermb h16) h20 { base := .rdi }) sM ==
      0x10000100 :: (q A ++ [0xee9c49f7a55300b, 0x3611ecc7a27d5833, 0x5e3914efcaa5805b,
        0x86613c17f2cda883, 0, 0, 0, 0])
#guard addrs (.epubLoad (.vpexpandb .k6) h20 { base := .rdi }) sM ==
  [0x10000100, 0x8400, 0x300b, 0, 0, 0, 0, 0, 0, 0]

/-! So none may take secret data: code that does is not constant time. -/

example : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True) (.block [.pdep .r11 .rcx .rdx]) := fun h =>
  absurd (h sM (sM.setReg .rdx 0) _ _ _ _ trivial trivial trivial (.block rfl) (.block rfl)) (by decide +kernel)

example : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True) (.block [.epub (.vpopcntb h16) h20]) := fun h =>
  absurd (h sM (sM.setVz h16 0 0 0 0) _ _ _ _ trivial trivial trivial (.block rfl) (.block rfl)) (by decide +kernel)

#guard [EPubOp.vpermb h16 h17, .vpermi2b h16 h17, .vpmultishiftqb h16 h17].all fun op =>
  isa.requires (.epub op h20) == ["avx512vbmi", "avx512f"]
#guard [Instr.epub (.ypermb h16 h17) h20, .epub (.xpermb h16 h17) h20, .epubLoad (.ypermb h16) h20 { base := .rdi }].all
  fun i => isa.requires i == ["avx512vbmi", "avx512vl"]
#guard [Instr.epub (.vpexpandb .k1 h16) h20, .epub (.vpcompressb .k1 h16) h20,
    .epubLoad (.vpexpandb .k1) h20 { base := .rdi }].all fun i => isa.requires i == ["avx512vbmi2", "avx512f"]
#guard isa.requires (.epub (.vpmaxsd h16 h17) h20) == ["avx512f"]
#guard isa.requires (.epub (.vpopcntb h16) h20) == ["avx512bitalg", "avx512f"]
#guard isa.requires (.pdep .r11 .rcx .rdx) == ["bmi2"]

end VG.Test.EvexPublic
