module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Half

/-!
# P-521's four-lane product that loads its factors first, written out

`P521Half.mulKCode` as the list it evaluates to, printed once: the code that runs, checked against its contract in
`Proof/Fe48/X86_64/P521HalfW.lean`; `P521Half.lean`'s generator is how it was made.
-/

set_option compiler.extract_closed false

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Half

/-- `mulKCode`. -/
def mulKLit : List VG.X86_64.Instr := [VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 0 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 32 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 64 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 96 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 128 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 128 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 192 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 224 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 256 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 288 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 320 },
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 320 },
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 320 },
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 352 },
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 352 },
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 352 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4736 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4768 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4800 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4832 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4864 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4896 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4928 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4960 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4992 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5024 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5056 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5088 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5120 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5152 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5184 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5216 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5248 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9)) (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5280 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5312 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4928 },
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5344 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5376 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5408 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4896 },
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4832 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4896 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4800 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4800 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5440 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4768 },
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5472 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5024 },
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5504 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5536 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5408 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5344 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4736 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4992 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 384 },
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 384 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 416 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5312 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5248 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5152 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5152 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4832 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4864 },
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4992 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22)),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4960 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5088 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5248 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5056 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5312 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5120 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4864 }
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5216 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4736 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 416 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29)) (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vmovdqa64 (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16)) (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5536 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5504 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5472 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))),
 VG.X86_64.Instr.evStore
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5472 }
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12)),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 320 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5376 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5440 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5280 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5184 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpxorq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4800 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4896 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpsubq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4864 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4992 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     false
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.vpmadd52
     true
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     0x05#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4832 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     0x05#8),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5312 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm13))
     0x05#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     0x05#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm12))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm11))
     0x05#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm15))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm17))
     0x05#8),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5152 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     0x05#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm14))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm16))
     0x04#8),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5472 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 5248 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
     0x04#8),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
   { base := VG.X86_64.Reg.rdi, index := none, scale := 1, disp := 4736 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm18))
     0x04#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsllq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     0x04#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 448 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     0x2f#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm0))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 448 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     0x2f#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm8))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 448 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     0x2f#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm5))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 448 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     0x2f#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm2))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm19))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
     0x2f#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm10))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm20))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     0x2f#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm7))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm25))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     0x2f#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm4))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm26))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm24))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     0x30#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm1))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm27))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm23))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))
     0x30#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm9))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm29))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm22))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     0x30#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm6))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.evLoad
   (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
   { base := VG.X86_64.Reg.r10, index := none, scale := 1, disp := 160 },
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpandq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm21))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.shift
     (VG.X86_64.ZShiftOp.vpsrlq)
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm28))
     0x30#8),
 VG.X86_64.Instr.eop
   (VG.X86_64.EOp.bin
     (VG.X86_64.EBinOp.vpaddq)
     (VG.X86_64.VReg.lo (VG.X86_64.XReg.xmm3))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm31))
     (VG.X86_64.VReg.hi (VG.X86_64.HReg.xmm30)))]

end VG.Impl.Fe48.X86_64.P521Half
