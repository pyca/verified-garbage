module

public import VerifiedGarbage.Impl.Rc2.X86_64.Stream

/-!
# RC2's initialization on x86-64, sharing its PITABLE look-up

`vg_rc2_cbc_init` as emitted: key expansion calls one function for its
PITABLE look-ups (`Sse2.piLookup`), in the fill, the reduction and the
descending loop, where `Impl.Rc2.X86_64.expandKey`, which the proofs run,
holds that code inline three times. `w` is how the look-up is run: called
(`piCall`), or, for the proofs, inline (`id`), which is the code of
`ExpandKey.lean` but for how it is cut into blocks.
-/

@[expose] public section

namespace VG.Impl.Rc2.X86_64.Shared

open VG.X86_64 VG.Impl.Rc2.X86_64

/-- `c`, called as the PITABLE look-up. -/
def piCall (c : Prog isa) : Prog isa := .call "vg_rc2_pi_lookup" c

/-- The PITABLE look-up of `rax`, run by `w`. -/
def pi (w : Prog isa → Prog isa) : Prog isa := w (.block Sse2.piLookup)

/-- `Impl.Rc2.X86_64.fillKey`, running its look-up by `w`. -/
def fillKey (w : Prog isa → Prog isa) : Prog isa :=
  .seq (.block [.movzx8 .rax (indexed .r14 .rbx (-1)), rr .r9 .rbx, .alu .sub .r9 (.reg .r13),
      .movzx8 .rcx (indexed .r14 .r9), .alu .add .rax (.reg .rcx)])
    (.seq (pi w) (.block [.store8 (indexed .r14 .rbx) .rax, .alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 128)]))

/-- `Impl.Rc2.X86_64.reduceKey`, running its look-up by `w`. -/
def reduceKey (w : Prog isa → Prog isa) : Prog isa :=
  .seq (.block [.movzx8 .rax (indexed .r14 .rbx), .alu .and .rax (.reg .rdx)])
    (.seq (pi w) (.block [.store8 (indexed .r14 .rbx) .rax]))

/-- `Impl.Rc2.X86_64.descendKey`, running its look-up by `w`. -/
def descendKey (w : Prog isa → Prog isa) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1), .movzx8 .rax (indexed .r14 .rbx 1), rr .r9 .rbx,
      .alu .add .r9 (.reg .rdi), .movzx8 .rcx (indexed .r14 .r9), .alu .xor .rax (.reg .rcx)])
    (.seq (pi w) (.block [.store8 (indexed .r14 .rbx) .rax, .alu .cmp .rbx (.imm 0)]))

def expandCopyFill (w : Prog isa → Prog isa) : Prog isa :=
  .seq (.loop (.block copyKey) .ne)
    (.seq (.block [.alu .cmp .rbx (.imm 128)])
      (.ite .ne (.loop (fillKey w) .ne) (.block [])))

def expandReduce (w : Prog isa → Prog isa) : Prog isa :=
  .seq (.block [rr .rdi .r15, .alu .add .rdi (.imm 7), .shift .shr .rdi 3,
      imm .rbx 128, .alu .sub .rbx (.reg .rdi)])
    (.seq maskCode
      (.seq (reduceKey w)
        (.seq (.block [.alu .cmp .rbx (.imm 0)])
          (.ite .ne (.loop (descendKey w) .ne) (.block [])))))

/-- `vg_rc2_expand_key`, running its look-ups by `w`. -/
def expandKey (w : Prog isa → Prog isa) : Prog isa :=
  .seq (.block (save .r8 0 ++
      [rr .r12 .rdi, rr .r13 .rsi, rr .r14 .rcx, rr .r15 .rdx, imm .rbx 0]))
    (.seq (expandCopyFill w) (.seq (expandReduce w) (.block (restore .r8 0))))

def initBody (w : Prog isa → Prog isa) : Prog isa :=
  .seq (.block Stream.initArgs)
    (.seq (.call "vg_rc2_expand_key" (expandKey w)) (.block [.alu32 .xor .rax (.reg .rax)]))

/-- `vg_rc2_cbc_init`, its key expansion running its look-ups by `w`. -/
def init (w : Prog isa → Prog isa) : Prog isa := .seq Stream.checks (.ite .ne (.block []) (initBody w))

end VG.Impl.Rc2.X86_64.Shared
