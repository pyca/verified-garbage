module

public import VerifiedGarbage.Impl.Words.RISCV64
public import VerifiedGarbage.Impl.Words.RISCV64.Loops
public import VerifiedGarbage.Impl.Words.RISCV64.CopyFast
public import VerifiedGarbage.Impl.Blowfish.Table

/-!
# Blowfish on RISC-V

One block at a time in general-purpose registers, and an S-box lookup reads
every entry of the S-box's four byte planes, a row of eight entries of each
plane (a doubleword, `ld`) at a time, with sixteen rows per iteration. A row's
mask is all ones if the row holds the index's entry, else zero, made
without a comparison from one bit at the index's row `q` (the index
shifted right by three), `2 ^ q` (1 shifted left by `q`, `sll`): row `k`'s
mask is its bit `k` shifted to the top and arithmetically back down. Each
plane has its own accumulator, into which its masked doublewords are ORed,
so that after the last row it is the plane's doubleword of the index's row.
Plane `b`'s byte of the entry is its byte in the index's lane `L` (the index
mod 8): the accumulator shifted right by `8L` (`srl`) has it at the bottom,
which `andi` keeps, and a shift left by `8b` puts in place. Every address
and branch is a public counter or pointer; the index is only ever an
operand of the masks' and the shifts' arithmetic (shifts by a register
take a time that depends on neither operand, see `TCB/RISCV64/Isa.lean`).

The offsets of the loads (below 2048) reach only one S-box from a base, so
F moves the schedule's pointer `sch` from each S-box to the next, by 1024,
and back after the last.

The model faults on misaligned accesses, and the contracts state no
alignment for the schedule, so the code keeps it in a frame of 4176 bytes
on the stack, which is 16-byte aligned (three frames of 2032, 2032 and 112
bytes, as one `addi` allocates at most 2047): ECB copies the schedule there
a byte at a time, and key expansion builds it there and copies it out. Both
zero the frame before returning. The blocks and the key are accessed a
byte at a time.

The halves and F are 32-bit values in the low words of their registers;
their high words are whatever the arithmetic leaves, which nothing reads:
word shifts read the low word, word stores store it, and the index is taken
from it. The accumulator is a doubleword until the lookup's end, when its
low word is the entry.

Registers: the frame (the schedule) at `a7` (`sch`, at S-box `j` during
its lookup), the halves in `a3` (xL) and `a4` (xR), F in `a5`, the P-array
pointer in `a6`; during a lookup, the index's row in `t1` (`q`), the row's
mask in `t3`, a temporary in `t4` and the accumulators of planes 0 to 3 in
`t2` (`acc`, which ends with the entry), `t5`, `t6` and `t0`; at the end,
the lane's shift `8L` in `t3`. ECB keeps the data pointer in `a1` and the blocks left
in `a2`; key expansion, the schedule's pointer in `a2`, the pointer to the
next entries in `a1` and the encryptions left in `a0`. Key expansion uses
only temporaries and argument registers; ECB enciphers two blocks at a time,
the second in callee-saved registers (see "Two blocks at a time").
-/

@[expose] public section

namespace VG.Impl.Blowfish.RISCV64

open VG.RISCV64
open VG.Impl.Words.RISCV64 (loadBE32 storeBE copyLoop copyLoopW fillLoop)

def sch : Reg := .a7
def xL : Reg := .a3
def xR : Reg := .a4
def fReg : Reg := .a5
def pPtr : Reg := .a6
def qReg : Reg := .t1
def acc : Reg := .t2
def mReg : Reg := .t3
def tmp : Reg := .t4
def rowPtr : Reg := .t0
def ptr : Reg := .a1
def cnt : Reg := .a2

/-- The P-array's offset in the schedule. -/
def pOff : Nat := 4096

/-! ## Lookups -/

/-- The accumulator of plane `b`. -/
def accOf : Nat → Reg
  | 0 => .t2
  | 1 => .t5
  | 2 => .t6
  | _ => .t0

/-- `q` := one bit, at the row of the byte of xL that indexes S-box `j`
(`t3` is 1 after it):
byte `3 - j`, shifted to the top of the doubleword and back but for its
lane's bits, then 1 shifted left by it. -/
def index (j : Nat) : List Instr :=
  [.shift .sll .d qReg xL (32 + 8 * j), .shift .srl .d qReg qReg 59, .li mReg 1,
   .shiftReg .sll .d qReg mReg qReg]

/-- Row `k`'s mask: all ones if `q`'s bit `k` is set, else zero (the bit
shifted to the top, and arithmetically down). -/
def rowMask (k : Nat) : List Instr :=
  [.shift .sll .d mReg qReg (63 - k), .shift .sra .d mReg mReg 63]

/-- Plane `b`'s doubleword of row `k`, masked, ORed into its accumulator. -/
def plane (k b : Nat) : List Instr :=
  [.load .d tmp sch (256 * b + 8 * k), .logic .and tmp tmp mReg, .logic .or (accOf b) (accOf b) tmp]

/-- Row `k`: the mask and the four planes. -/
def row (k : Nat) : List Instr := rowMask k ++ plane k 0 ++ plane k 1 ++ plane k 2 ++ plane k 3

/-- Plane `b`'s byte of the entry from its accumulator: shifted right by
`8L` (in `t3`), the low byte, shifted up to byte `b`. -/
def pick (b : Nat) : List Instr :=
  [.shiftReg .srl .d (accOf b) (accOf b) mReg, .logicImm .and (accOf b) (accOf b) 255] ++
    if b = 0 then [] else [.shift .sll .d (accOf b) (accOf b) (8 * b)]

/-- The entry from the accumulators, into the low word of `acc`: `t3 := 8L`
for the index's lane `L`, then each plane's byte and their OR. -/
def extract (j : Nat) : List Instr :=
  [.shift .srl .d mReg xL (24 - 8 * j), .logicImm .and mReg mReg 7, .shift .sll .d mReg mReg 3] ++
    pick 0 ++ pick 1 ++ pick 2 ++ pick 3 ++
    [.logic .or acc acc (accOf 1), .logic .or (accOf 2) (accOf 2) (accOf 3), .logic .or acc acc (accOf 2)]

/-- A scan uses two groups of sixteen rows. The round-key pointer is at
`base + 4096 + 4r`, with `r ≤ 16`. Bit 7 of its difference from the box
pointer, after advancing by 128 bytes, is set after the first group and
clear after the second. Both pointers are public. The masks' one-bit
indices shift by sixteen between groups; the box pointer is restored. -/
def scanRows (rs : List Instr) (qs acs : List Reg) : Prog isa :=
  .seq (.block (acs.map fun r => .li r 0))
    (.seq (.loop (.block (rs ++ ([.addi sch sch 128] ++
        qs.map (fun q => .shift .srl .d q q 16) ++ [.sub tmp pPtr sch, .logicImm .and tmp tmp 128])))
      (.nonzero tmp)) (.block [.addi sch sch (-256)]))

/-- S-box `j`, at `sch` (which F moves there), of xL's byte `3 - j`, into
the accumulator's low word. -/
def lookup (j : Nat) : Prog isa :=
  .seq (.block (index j)) (.seq (scanRows ((List.range 16).flatMap row) [qReg]
    [accOf 0, accOf 1, accOf 2, accOf 3]) (.block (extract j)))

/-- F's accumulation of S-box `j`: S₁, then + S₂, XOR S₃, + S₄. -/
def combine (j : Nat) : Instr :=
  if j = 0 then .logic .or fReg acc acc
  else if j = 2 then .logic .xor fReg fReg acc
  else .add fReg fReg acc

/-- `sch` to the next S-box. -/
def nextBox : Instr := .addi sch sch 1024

/-- F of xL into `fReg`'s low word: `sch` moves to each S-box in turn, and
back. -/
def f : Prog isa :=
  .seq (lookup 0) (.seq (.block [combine 0]) (.seq (.block [nextBox])
    (.seq (lookup 1) (.seq (.block [combine 1]) (.seq (.block [nextBox])
      (.seq (lookup 2) (.seq (.block [combine 2]) (.seq (.block [nextBox])
        (.seq (lookup 3) (.seq (.block [combine 3])
          (.block [.addi sch sch (-2048), .addi sch sch (-1024)])))))))))))

/-! ## Rounds

`pPtr` is at the P-array entry of the round (`up`, encrypting), or four
bytes below it (decrypting): at `sch + 4096 + 4i`, or at
`sch + 4096 + 64 - 4i`, for round `i`. -/

/-- The offset from `pPtr` of the round's entry. -/
def pAt (up : Bool) : Nat := if up then 0 else 4

/-- `pPtr`'s offset in the schedule after the last round. -/
def pEnd (up : Bool) : Nat := if up then pOff + 64 else pOff

/-- `xL ^= P`, `xR ^= F(xL)`, the halves swapped, and `pPtr` to the next
entry; `tmp` is zero at the end. -/
def round (up : Bool) : Prog isa :=
  .seq (.block [.load .w tmp pPtr (pAt up), .logic .xor xL xL tmp])
    (.seq f
      (.block [.logic .xor xR xR fReg, .logic .or tmp xL xL, .logic .or xL xR xR,
        .logic .or xR tmp tmp, .addi pPtr pPtr (if up then 4 else -4),
        .sub tmp pPtr sch, .addi tmp tmp (-2047), .addi tmp tmp (-2047),
        .addi tmp tmp (-(pEnd up - 4094 : Nat))]))

/-- The block function: the sixteen rounds, then the last swap undone, xL
(in `xR`) ^= P₁₈ and xR (in `xL`) ^= P₁₇ when encrypting, P₁ and P₂ when
decrypting, into `xL` and `xR`. -/
def cipher (up : Bool) : Prog isa :=
  .seq (.block [.addi pPtr sch 2047, .addi pPtr pPtr 2047,
      .addi pPtr pPtr ((if up then pOff else pOff + 64) - 4094 : Nat)])
    (.seq (.loop (round up) (.nonzero tmp))
      (.block [.load .w tmp pPtr (pAt up), .logic .xor tmp xL tmp,
        .load .w xL pPtr (4 - pAt up), .logic .xor xL xL xR, .logic .or xR tmp tmp]))

/-! ## The frame -/

/-- The frame holding the schedule (4168 bytes, rounded up to 16), around `body`. -/
def inFrame (body : Prog isa) : Prog isa :=
  .frame (.alloc 2032) (.frame (.alloc 2032) (.frame (.alloc 112) body (.free 112)) (.free 2032))
    (.free 2032)

/-- `t4 := 4168`. -/
def li4168 : List Instr := [.li tmp 1042, .shift .sll .d tmp tmp 2]

/-- Zero the frame at `sch`, a doubleword at a time. -/
def wipe : Prog isa :=
  .seq (.block [.li .t1 0, .addi rowPtr sch 0, .li tmp 522])
    (fillLoop .t1 rowPtr tmp)

/-! ## Two blocks at a time

ECB enciphers two blocks at a time, the second (block B) in the
callee-saved registers `s1`–`s10`, which it saves in a frame of its own:
its halves in `s1` (xL) and `s2` (xR), F in `s3`, and, during a lookup,
the index's row in `s4`, the row's mask in `s5`, the accumulators of planes
0 to 3 in `s6`–`s9`; `s10` is a temporary. A row's lookups share each
plane's load: the doubleword is loaded once into `tmp` and masked by each
block's mask. -/

def xL2 : Reg := .s1
def xR2 : Reg := .s2
def fReg2 : Reg := .s3
def qReg2 : Reg := .s4
def mReg2 : Reg := .s5
def tmp2 : Reg := .s10

/-- Block B's accumulator of plane `b`. -/
def accOf2 : Nat → Reg
  | 0 => .s6
  | 1 => .s7
  | 2 => .s8
  | _ => .s9

/-- `index j` for block B. -/
def index2 (j : Nat) : List Instr :=
  [.shift .sll .d qReg2 xL2 (32 + 8 * j), .shift .srl .d qReg2 qReg2 59, .li mReg2 1,
   .shiftReg .sll .d qReg2 mReg2 qReg2]

/-- Both blocks' masks of row `k`. -/
def rowMask2 (k : Nat) : List Instr :=
  rowMask k ++ [.shift .sll .d mReg2 qReg2 (63 - k), .shift .sra .d mReg2 mReg2 63]

/-- Plane `b`'s doubleword of row `k`, masked by each block's mask, ORed
into its accumulators. -/
def plane2 (k b : Nat) : List Instr :=
  [.load .d tmp sch (256 * b + 8 * k), .logic .and tmp2 tmp mReg, .logic .or (accOf b) (accOf b) tmp2,
   .logic .and tmp tmp mReg2, .logic .or (accOf2 b) (accOf2 b) tmp]

/-- Row `k` for both blocks. -/
def row2 (k : Nat) : List Instr := rowMask2 k ++ plane2 k 0 ++ plane2 k 1 ++ plane2 k 2 ++ plane2 k 3

/-- `pick b` for block B. -/
def pick2 (b : Nat) : List Instr :=
  [.shiftReg .srl .d (accOf2 b) (accOf2 b) mReg2, .logicImm .and (accOf2 b) (accOf2 b) 255] ++
    if b = 0 then [] else [.shift .sll .d (accOf2 b) (accOf2 b) (8 * b)]

/-- `extract j` for block B, into the low word of `s6`. -/
def extractB (j : Nat) : List Instr :=
  [.shift .srl .d mReg2 xL2 (24 - 8 * j), .logicImm .and mReg2 mReg2 7, .shift .sll .d mReg2 mReg2 3] ++
    pick2 0 ++ pick2 1 ++ pick2 2 ++ pick2 3 ++
    [.logic .or (accOf2 0) (accOf2 0) (accOf2 1), .logic .or (accOf2 2) (accOf2 2) (accOf2 3),
     .logic .or (accOf2 0) (accOf2 0) (accOf2 2)]

/-- S-box `j`'s lookups for both blocks. -/
def lookup2 (j : Nat) : Prog isa :=
  .seq (.block (index j ++ index2 j)) (.seq (scanRows ((List.range 16).flatMap row2) [qReg, qReg2]
    [accOf 0, accOf 1, accOf 2, accOf 3, accOf2 0, accOf2 1, accOf2 2, accOf2 3])
      (.block (extract j ++ extractB j)))

/-- `combine j` for both blocks. -/
def combine2 (j : Nat) : List Instr :=
  [combine j, if j = 0 then .logic .or fReg2 (accOf2 0) (accOf2 0)
    else if j = 2 then .logic .xor fReg2 fReg2 (accOf2 0) else .add fReg2 fReg2 (accOf2 0)]

/-- F of both blocks' xL. -/
def f2 : Prog isa :=
  .seq (lookup2 0) (.seq (.block (combine2 0)) (.seq (.block [nextBox])
    (.seq (lookup2 1) (.seq (.block (combine2 1)) (.seq (.block [nextBox])
      (.seq (lookup2 2) (.seq (.block (combine2 2)) (.seq (.block [nextBox])
        (.seq (lookup2 3) (.seq (.block (combine2 3))
          (.block [.addi sch sch (-2048), .addi sch sch (-1024)])))))))))))

/-- `round up` for both blocks. -/
def round2 (up : Bool) : Prog isa :=
  .seq (.block [.load .w tmp pPtr (pAt up), .logic .xor xL xL tmp, .logic .xor xL2 xL2 tmp])
    (.seq f2
      (.block [.logic .xor xR xR fReg, .logic .or tmp xL xL, .logic .or xL xR xR, .logic .or xR tmp tmp,
        .logic .xor xR2 xR2 fReg2, .logic .or tmp xL2 xL2, .logic .or xL2 xR2 xR2, .logic .or xR2 tmp tmp,
        .addi pPtr pPtr (if up then 4 else -4),
        .sub tmp pPtr sch, .addi tmp tmp (-2047), .addi tmp tmp (-2047),
        .addi tmp tmp (-(pEnd up - 4094 : Nat))]))

/-- `cipher up` for both blocks. -/
def cipher2 (up : Bool) : Prog isa :=
  .seq (.block [.addi pPtr sch 2047, .addi pPtr pPtr 2047,
      .addi pPtr pPtr ((if up then pOff else pOff + 64) - 4094 : Nat)])
    (.seq (.loop (round2 up) (.nonzero tmp))
      (.block [.load .w tmp pPtr (pAt up), .logic .xor fReg xL tmp, .logic .xor fReg2 xL2 tmp,
        .load .w tmp pPtr (4 - pAt up), .logic .xor xL tmp xR, .logic .xor xL2 tmp xR2,
        .logic .or xR fReg fReg, .logic .or xR2 fReg2 fReg2]))

/-! ## The block functions as internal functions

ECB, key expansion and the modes call one function for each count of
blocks, encrypting: `cipher true` (`vg_blowfish_cipher`) and `cipher2 true`
(`vg_blowfish_cipher2`). Decryption is encryption with the P-array in
reverse order (`Spec.Blowfish.decryptWords`), so a function that decrypts
reverses the P-array of its copy of the schedule once (`revP`) and calls
the same functions. Neither writes `ra`, `a0`–`a2`, `a7`, `s0` or `s11`,
nor calls anything, so `ra` keeps its return address; a caller keeps its
own return address elsewhere. -/

/-- A call of `cipher true`. -/
def cipherCall : Prog isa := .call "vg_blowfish_cipher" (cipher true)

/-- A call of `cipher2 true`. -/
def cipher2Call : Prog isa := .call "vg_blowfish_cipher2" (cipher2 true)

/-- Words `k` and `17 - k` of the P-array at `t1` exchanged, through `t2` and `t3`. -/
def swapP (k : Nat) : List Instr :=
  [.load .w .t2 .t1 (4 * k), .load .w .t3 .t1 (4 * (17 - k)), .store .w .t3 .t1 (4 * k),
   .store .w .t2 .t1 (4 * (17 - k))]

/-- The P-array of the schedule at `b + o` reversed in place, if decrypting
(not `up`): `t1` at it, then its first nine words exchanged with the last
nine. -/
def revP (up : Bool) (b : Reg) (o : Nat) : List Instr :=
  if up then [] else
    [.addi .t1 b 2047, .addi .t1 .t1 2047, .addi .t1 .t1 ((o + pOff - 4094 : Nat) : Int)] ++
      (List.range 9).flatMap swapP

/-! ## ECB

`vg_blowfish_ecb_{en,de}crypt(schedule = a0, data = a1, n = a2)`: two
blocks at a time, and the last one alone if `n` is odd. -/

/-- The block at the data pointer into the halves, as big-endian words. -/
def loadBlock : List Instr := loadBE32 xL tmp ptr 0 ++ loadBE32 xR tmp ptr 4

/-- The halves to the block, and the next block. -/
def storeBlock : List Instr :=
  storeBE 4 xL tmp ptr 0 ++ storeBE 4 xR tmp ptr 4 ++ [.addi ptr ptr 8, .addi cnt cnt (-1)]

/-- The two blocks at the data pointer into the halves. -/
def loadBlock2 : List Instr := loadBlock ++ loadBE32 xL2 tmp ptr 8 ++ loadBE32 xR2 tmp ptr 12

/-- The halves to the two blocks, and the next two. -/
def storeBlock2 : List Instr :=
  storeBE 4 xL tmp ptr 0 ++ storeBE 4 xR tmp ptr 4 ++ storeBE 4 xL2 tmp ptr 8 ++ storeBE 4 xR2 tmp ptr 12 ++
    [.addi ptr ptr 16, .addi cnt cnt (-2)]

/-- The pairs of blocks left, into `t1`. -/
def pairsLeft : Instr := .shift .srl .d .t1 cnt 1

/-- In the frame: the schedule copied there (its P-array reversed if
decrypting), the pairs of blocks, the last block if one is left, and the
frame zeroed; `ra` waits in `a0` (the
schedule's argument, copied) while the block functions are called. -/
def ecbMain (up : Bool) : Prog isa :=
  .seq (.block ([.addSp sch 0, .addi rowPtr sch 0] ++ li4168)) (.seq (copyLoop .t1 .a0 rowPtr tmp)
    (.seq (.block (revP up sch 0 ++ [.addi .a0 .ra 0, pairsLeft]))
      (.seq (.ite (.zero .t1) (.block [])
          (.loop (.seq (.block loadBlock2) (.seq cipher2Call (.block (storeBlock2 ++ [pairsLeft]))))
            (.nonzero .t1)))
        (.seq (.ite (.zero cnt) (.block []) (.seq (.block loadBlock) (.seq cipherCall (.block storeBlock))))
          (.seq (.block [.addi .ra .a0 0]) wipe)))))

/-- The callee-saved registers block B uses, and their offsets in their frame. -/
def saved : List (Reg × Nat) :=
  [(.s1, 0), (.s2, 8), (.s3, 16), (.s4, 24), (.s5, 32), (.s6, 40), (.s7, 48), (.s8, 56), (.s9, 64),
   (.s10, 72)]

/-- Their frame's bytes. -/
def savedBytes : Nat := 80

def ecb (up : Bool) : Prog isa :=
  .ite (.zero cnt) (.block [])
    (.frame (.alloc savedBytes)
      (.seq (.block (.addSp rowPtr 0 :: saved.map fun (r, d) => .store .d r rowPtr d))
        (.seq (inFrame (ecbMain up))
          (.block (.addSp rowPtr 0 :: saved.map fun (r, d) => .load .d r rowPtr d))))
      (.free savedBytes))

def encrypt : Prog isa := ecb true
def decrypt : Prog isa := ecb false

/-! ## Key expansion

`vg_blowfish_expand_key(key = a0, key_len = a1, schedule = a2)`. -/

/-- The name of the static holding the initial schedule (`Impl.Blowfish.initWords`). -/
def initSym : String := "VG_BLOWFISH_INIT"

/-- The tables key expansion reads: the initial schedule. -/
def initConsts : List (String × List (BitVec 64)) := [(initSym, Impl.Blowfish.initWords)]

/-- The initial schedule, its 521 doublewords copied from the table into the
frame at `sch`. -/
def initSchedule : Prog isa :=
  .seq (.block [.addSp sch 0, .lla .t1 initSym, .addi rowPtr sch 0, .li tmp 521])
    (copyLoopW .t2 .t1 rowPtr tmp)

/-- The next key byte into the low byte of `t2` (shifted up), cycling: the
byte at `a0 + t1`, then `t1 := t1 + 1`, or 0 at `key_len` (`a1`). -/
def keyByte : Prog isa :=
  .seq (.block [.add tmp .a0 .t1, .load .b .t3 tmp 0, .shift .sll .d .t2 .t2 8, .logic .or .t2 .t2 .t3,
      .addi .t1 .t1 1, .sub tmp .t1 .a1])
    (.ite (.zero tmp) (.block [.li .t1 0]) (.block []))

/-- The P-array entry at `a6` XORed with the next 32 bits of the key; the
next entry, and the entries left in `t5`. -/
def keyWord : Prog isa :=
  .seq (.block [.li .t2 0])
    (.seq keyByte (.seq keyByte (.seq keyByte (.seq keyByte
      (.block [.load .w .t3 .a6 0, .logic .xor .t3 .t3 .t2, .store .w .t3 .a6 0,
        .addi .a6 .a6 4, .addi .t5 .t5 (-1)])))))

/-- Pᵢ ^= the next 32 bits of the key, for the 18 entries. -/
def keyP : Prog isa :=
  .seq (.block [.li .t1 0, .addi .a6 sch 2047, .addi .a6 .a6 2047, .addi .a6 .a6 2, .li .t5 18])
    (.loop keyWord (.nonzero .t5))

/-- The output's two words into the P-array entries at `ptr`, and the next
pair. -/
def storeP : List Instr :=
  [.store .w xL .a1 0, .store .w xR .a1 4, .addi .a1 .a1 8, .addi .a0 .a0 (-1)]

/-- The first nine encryptions replace the P-array, a pair of entries each. -/
def encryptP : Prog isa :=
  .seq (.block [.addi .a1 sch 2047, .addi .a1 .a1 2047, .addi .a1 .a1 2, .li .a0 9])
    (.loop (.seq cipherCall (.block storeP)) (.nonzero .a0))

/-- The bytes of the word in `x` into the planes of the S-box entry at
`a1 + e`. -/
def storeEntry (x : Reg) (e : Nat) : List Instr :=
  [.store .b x .a1 e, .shift .srl .w tmp x 8, .store .b tmp .a1 (256 + e), .shift .srl .w tmp x 16,
   .store .b tmp .a1 (512 + e), .shift .srl .w tmp x 24, .store .b tmp .a1 (768 + e)]

/-- The output's two words into the S-box entries at `a1`, and the next
pair: past the other planes after an S-box's last entry. -/
def storeS : Prog isa :=
  .seq (.block (storeEntry xL 0 ++ storeEntry xR 1 ++
      [.addi .a1 .a1 2, .sub tmp .a1 sch, .shift .sll .d tmp tmp 56]))
    (.seq (.ite (.zero tmp) (.block [.addi .a1 .a1 768]) (.block []))
      (.block [.addi .a0 .a0 (-1)]))

/-- The other 512 replace the S-boxes. -/
def encryptS : Prog isa :=
  .seq (.block [.addi .a1 sch 0, .li .a0 512]) (.loop (.seq cipherCall storeS) (.nonzero .a0))

/-- The frame's last doubleword (at 4168), where key expansion keeps `ra`
while it calls the block function, into `t0`. -/
def raAddr : List Instr := [.addi rowPtr sch 2047, .addi rowPtr rowPtr 2047, .addi rowPtr rowPtr 74]

/-- In the frame: the schedule built there, copied to `a2`, and the frame
zeroed. -/
def expandMain : Prog isa :=
  .seq initSchedule (.seq keyP
    (.seq (.block ([.li xL 0, .li xR 0] ++ raAddr ++ [.store .d .ra rowPtr 0])) (.seq encryptP (.seq encryptS
      (.seq (.block (raAddr ++ [.load .d .ra rowPtr 0, .addi rowPtr sch 0] ++ li4168))
        (.seq (copyLoop .t1 rowPtr .a2 tmp) wipe))))))

def expandKey : Prog isa := inFrame expandMain

end VG.Impl.Blowfish.RISCV64
