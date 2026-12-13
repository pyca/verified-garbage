module

public import VerifiedGarbage.Impl.Bignum.Arm.CombScan
public import VerifiedGarbage.Impl.Bignum.Arm.Select
public import VerifiedGarbage.Proof.Bignum.Arm.ArithmeticReady
public import VerifiedGarbage.Proof.Bignum.Arm.CombTableState
public import VerifiedGarbage.Proof.Bignum.Arm.SelectState
public import VerifiedGarbage.Proof.Bignum.Arm.WindowBuild
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.X25519.Arm.Instr
public import VerifiedGarbage.TCB.Arm.Isa
public import VerifiedGarbage.TCB.Mem
import VerifiedGarbage.Proof.Bignum.Arm.HeaderBridge
import VerifiedGarbage.Proof.Bignum.Arm.LayoutBridge
import VerifiedGarbage.Proof.Bignum.Arm.RestoreBase
import VerifiedGarbage.Proof.Bignum.Arm.SelectStep
import VerifiedGarbage.Proof.Bignum.Arm.SelectWord
import VerifiedGarbage.Proof.Bignum.Arm.SetSmallFn
import VerifiedGarbage.Proof.Bignum.Arm.SubAdvance
import VerifiedGarbage.Proof.Bignum.Arm.WindowCtl
import VerifiedGarbage.Proof.Bignum.Layout
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Bytes
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp


/-! The dense comb scan changes only its two public cursor words. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.CombScan
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt)
open VG.Proof.X25519.Arm (Rest wp_ldr wp_dp wp_mov wp_str wp_cmp op2_reg op2_imm op2_lsl op2_lsr dpVal)

private theorem mask32 : ∀ d<32, ∀ j<32,
    ((BitVec.ofNat 32 d ^^^ BitVec.ofNat 32 j)-1)>>>31 = if d=j then (1:BitVec 32) else 0 := by
  decide +kernel

private theorem index32 : ∀ j<32,
    (BitVec.ofNat 32 (j+1)-32 == 0)=decide (j+1=32) := by
  decide +kernel

private theorem stride_value (w : Nat) :
    BitVec.ofNat 32 w <<< 3=BitVec.ofNat 32 (8*w) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 32 w * BitVec.ofNat 32 8=_
  rw [←BitVec.ofNat_mul,Nat.mul_comm]

theorem bit_ok (s : State) {base : BitVec 32} {len w d j : Nat}
    (h : ArithmeticReady base len w s) (hd : d < 32) (hj : j < 32)
    (digit : s.mem.readW (off (State.addr base) 196) 32 = BitVec.ofNat 32 d)
    (index : s.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j) :
    WP isa (.block scanBit) s fun t =>
      t.gpr .r11 = (if d = j then 1 else 0) ∧ t.mem = s.mem ∧ Rest [.r1, .r2, .r11] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_using [hd, this])
  unfold scanBit
  refine wp_ldr (a := off (State.addr base) 196) (by decide) (addr 196 (by omega_using [size]))
    (h.workspace.read (by omega_using [size])) fun u a => ?_
  refine wp_ldr (a := off (State.addr base) 228) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 228 (by omega_using [size]))
    (by rw [a.rd, a.wr]; exact h.workspace.read (by omega_using [size])) fun v b => ?_
  refine wp_dp (op2_reg _ _) fun z c => ?_
  refine wp_dp (op2_imm (by decide)) fun q e => ?_
  refine wp_mov (op2_lsr (by decide)) fun t f => WP.block_nil ?_
  refine ⟨?_, f.mem.trans (e.mem.trans (c.mem.trans (b.mem.trans a.mem))),
    (a.rest (by simp)).trans ((b.rest (by simp)).trans ((c.rest (by simp)).trans
      ((e.rest (by simp)).trans (f.rest (by simp)))))⟩
  rw [f.gpr, e.gpr, dpVal, c.gpr, dpVal, b.other .r1 (by decide), a.gpr, digit, b.gpr, a.mem, index]
  exact mask32 d hd j hj

theorem next_ok (s : State) {base table : BitVec 32} {len w j : Nat}
    (h : ArithmeticReady base len w s) (hj : j < 32)
    (entry : s.mem.readW (off (State.addr base) 220) 32 = table + BitVec.ofNat 32 (8*w*j))
    (index : s.mem.readW (off (State.addr base) 228) 32 = BitVec.ofNat 32 j) :
    WP isa (.block VG.Impl.Bignum.Arm.CombScan.next) s fun t =>
      t.mem = (s.mem.writeW (off (State.addr base) 220)
        (table + BitVec.ofNat 32 (8*w*(j+1)))).writeW
          (off (State.addr base) 228) (BitVec.ofNat 32 (j + 1)) ∧
      t.z = decide (j + 1 = 32) ∧ Rest [.r1, .r2] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have header := nativeHeader_of_layout s.mem base h.workspace.nowrap (Nat.le_refl _) h.layout
  rw [h.width] at header
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_using [hd, this])
  unfold VG.Impl.Bignum.Arm.CombScan.next
  refine wp_ldr (a := off (State.addr base) 220) (by decide) (addr 220 (by omega_using [size]))
    (h.workspace.read (by omega_using [size])) fun u a => ?_
  refine wp_ldr (a := off (State.addr base) 48) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 48 (by omega_using [size]))
    (by rw [a.rd, a.wr]; exact h.workspace.read (by omega_using [size])) fun v b => ?_
  refine wp_dp (op2_lsl (by decide)) fun q d => ?_
  have r0q : q.gpr .r0 = s.gpr .r0 := by
    rw [d.other .r0 (by decide), b.other .r0 (by decide), a.other .r0 (by decide)]
  have next : q.gpr .r1 = table + BitVec.ofNat 32 (8*w*(j+1)) := by
    rw [d.gpr, dpVal, b.other .r1 (by decide), a.gpr, entry,
      b.gpr, a.mem, header.count]
    rw [stride_value,Offset.add_add]
    congr 1

  refine wp_str (a := off (State.addr base) 220) (by decide) (by rw [r0q]; exact addr 220 (by omega_using [size]))
    (by rw [d.wr, b.wr, a.wr]; exact h.workspace.write (by omega_using [size])) fun y e => ?_
  have memY : y.mem = s.mem.writeW (off (State.addr base) 220)
      (table + BitVec.ofNat 32 (8*w*(j+1))) := by
    rw [e.mem, d.mem, b.mem, a.mem, next]
  have outsideY := writeW32_outside s.mem (State.addr base) (d := 220)
    (table + BitVec.ofNat 32 (8*w*(j+1))) (by decide)
  rw [← memY] at outsideY
  refine wp_ldr (a := off (State.addr base) 228) (by decide)
    (by rw [congrFun e.gpr .r0, r0q]; exact addr 228 (by omega_using [size]))
    (by rw [e.rd, e.wr, d.rd, d.wr, b.rd, b.wr, a.rd, a.wr]; exact h.workspace.read (by omega_using [size]))
    fun g f => ?_
  refine wp_dp (op2_imm (by decide)) fun g2 f2 => ?_
  have value : g2.gpr .r1 = BitVec.ofNat 32 (j + 1) := by
    rw [f2.gpr, dpVal, f.gpr, outside_read32 outsideY (d := 228) (by decide) (by decide), index]
    exact (BitVec.ofNat_add _ _).symm
  refine wp_str (a := off (State.addr base) 228) (by decide)
    (by rw [f2.other .r0 (by decide), f.other .r0 (by decide), congrFun e.gpr .r0, r0q]; exact addr 228 (by omega_using [size]))
    (by rw [f2.wr, f.wr, e.wr, d.wr, b.wr, a.wr]; exact h.workspace.write (by omega_using [size])) fun g3 f3 => ?_
  refine wp_cmp (op2_imm (by decide)) fun t f4 zz => WP.block_nil ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [f4.mem, f3.mem, f2.mem, f.mem, memY, value]
  · rw [zz, congrFun f3.gpr .r1, value]
    exact index32 j hj
  · exact (a.rest (by simp)).trans ((b.rest (by simp)).trans
      ((d.rest (by simp)).trans ((e.rest _).trans ((f.rest (by simp)).trans ((f2.rest (by simp)).trans
        ((f3.rest _).trans (f4.rest _)))))))

theorem init_ok (s : State) {base table : BitVec 32} {len w : Nat}
    (h : ArithmeticReady base len w s)
    (saved : s.mem.readW (off (State.addr base) 232) 32=table) :
    WP isa (.block VG.Impl.Bignum.Arm.CombScan.init) s fun t =>
      t.mem=(s.mem.writeW (off (State.addr base) 220) table).writeW
        (off (State.addr base) 228) (BitVec.ofNat 32 0) ∧ Rest [.r1,.r12] s t := by
  have fits : arrAt w 8≤8*len := h.width ▸ h.layout.2.2.1
  have size : 256≤8*len := by simp only [arrAt,Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have addr (d : Nat) (hd : d+4≤8*len) :
      State.addr (s.gpr .r0+BitVec.ofNat 32 d)=off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_using [hd, this])
  unfold VG.Impl.Bignum.Arm.CombScan.init
  refine wp_ldr (a := off (State.addr base) 232) (by decide) (addr 232 (by omega_using [size])) (h.workspace.read (by omega_using [size])) fun u a => ?_
  refine wp_str (a := off (State.addr base) 220) (by decide) (by rw [a.other .r0 (by decide)]; exact addr 220 (by omega_using [size]))
    (by rw [a.wr]; exact h.workspace.write (by omega_using [size])) fun v b => ?_
  refine wp_mov (op2_imm (by decide)) fun z c => ?_
  refine wp_str (a := off (State.addr base) 228) (by decide)
    (by rw [c.other .r0 (by decide),congrFun b.gpr .r0,a.other .r0 (by decide)]; exact addr 228 (by omega_using [size]))
    (by rw [c.wr,b.wr,a.wr]; exact h.workspace.write (by omega_using [size])) fun t d => WP.block_nil ?_
  refine ⟨?_,(a.rest (by simp)).trans ((b.rest _).trans ((c.rest (by simp)).trans (d.rest _)))⟩
  rw [d.mem,c.mem,b.mem,a.mem,c.gpr,a.gpr,saved]
  rfl

theorem args_ok (s : State) {base entryPtr : BitVec 32} {len w : Nat}
    (h : ArithmeticReady base len w s)
    (entry : s.mem.readW (off (State.addr base) 220) 32 = entryPtr) :
    WP isa (.block scanArgs) s fun t =>
      t.gpr .r0 = base + BitVec.ofNat 32 (arrAt w 1) ∧ t.gpr .r10 = base + BitVec.ofNat 32 (arrAt w 1) ∧
      t.gpr .r12 = entryPtr ∧ t.gpr .lr = BitVec.ofNat 32 (2 * w) ∧
      t.mem = s.mem ∧ Rest [.r0, .r10, .r12, .lr] s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have header := nativeHeader_of_layout s.mem base h.workspace.nowrap (Nat.le_refl _) h.layout
  rw [h.width] at header
  have addr (d : Nat) (hd : d + 4 ≤ 8 * len) :
      State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off (State.addr base) d := by
    rw [h.ptr]; exact addr_add (by have := h.workspace.nowrap; omega_using [hd, this])
  unfold scanArgs
  refine wp_ldr (a := off (State.addr base) 72) (by decide) (addr 72 (by omega_using [size]))
    (h.workspace.read (by omega_using [size])) fun u a => ?_
  refine wp_ldr (a := off (State.addr base) 220) (by decide)
    (by rw [a.other .r0 (by decide)]; exact addr 220 (by omega_using [size]))
    (by rw [a.rd, a.wr]; exact h.workspace.read (by omega_using [size])) fun v b => ?_
  refine wp_ldr (a := off (State.addr base) 48) (by decide)
    (by rw [b.other .r0 (by decide), a.other .r0 (by decide)]; exact addr 48 (by omega_using [size]))
    (by rw [b.rd, b.wr, a.rd, a.wr]; exact h.workspace.read (by omega_using [size])) fun z c => ?_
  refine wp_dp (op2_reg _ _) fun q d => ?_
  refine wp_ldr (a := off (State.addr base) 72) (by decide)
    (by rw [d.other .r0 (by decide), c.other .r0 (by decide), b.other .r0 (by decide),
      a.other .r0 (by decide)]; exact addr 72 (by omega_using [size]))
    (by rw [d.rd, d.wr, c.rd, c.wr, b.rd, b.wr, a.rd, a.wr]; exact h.workspace.read (by omega_using [size]))
    fun t e => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, e.mem.trans (d.mem.trans (c.mem.trans (b.mem.trans a.mem))),
    (a.rest (by simp)).trans ((b.rest (by simp)).trans ((c.rest (by simp)).trans
      ((d.rest (by simp)).trans (e.rest (by simp)))))⟩
  · rw [e.gpr, d.mem, c.mem, b.mem, a.mem]
    exact header.array 1 (by decide)
  · rw [e.other .r10 (by decide), d.other .r10 (by decide), c.other .r10 (by decide),
      b.other .r10 (by decide), a.gpr]
    exact header.array 1 (by decide)
  · rw [e.other .r12 (by decide), d.other .r12 (by decide), c.other .r12 (by decide), b.gpr, a.mem, entry]
  · rw [e.other .lr (by decide), d.gpr, dpVal, c.gpr, b.mem, a.mem, header.count,
      ← BitVec.ofNat_add, show w + w = 2 * w by omega_using []]

end VG.Proof.Bignum.Arm.CombScan

end

/-! ### `Bignum.Arm.SelectReadState`, which this module and modules that import it used -/

section

/-! In-place masked selection from a separate read-only packed word buffer. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest)

structure SelectReadCtx (s : State) (dst src : BitVec 32) (n : Nat) : Prop where
  dstFit : dst.toNat + 4 * n ≤ 2 ^ 32
  srcFit : src.toNat + 4 * n ≤ 2 ^ 32
  countFit : n < 2 ^ 32
  write : InRegions s.wr (State.addr dst) (4 * n)
  read : InRegions (s.rd ++ s.wr) (State.addr src) (4 * n)
  sep : Region.Disjoint ⟨State.addr src, 4 * n⟩ ⟨State.addr dst, 4 * n⟩

structure SelectReadInv (s0 : State) (dst src : BitVec 32) (n i : Nat) (s : State) : Prop where
  index : i ≤ n
  outPtr : s.gpr .r0 = dst + BitVec.ofNat 32 (4 * i)
  aPtr : s.gpr .r10 = dst + BitVec.ofNat 32 (4 * i)
  bPtr : s.gpr .r12 = src + BitVec.ofNat 32 (4 * i)
  count : s.gpr .lr = BitVec.ofNat 32 (n - i)
  outside : Outside (State.addr dst) 0 (4 * i) s0.mem s.mem
  frame : Frame [⟨State.addr dst, 4 * n⟩] s0.mem s.mem
  value : val32 s.mem (State.addr dst) 0 i = if (s0.gpr .r11).toNat = 0 then
    val32 s0.mem (State.addr dst) 0 i else val32 s0.mem (State.addr src) 0 i
  mask : s.gpr .r4 = 0 - s.gpr .r11
  rest : Rest selectLoopClobbers s0 s

theorem selectRead_value_step {s0 s t : State} {dst src : BitVec 32} {n i : Nat}
    (ctx : SelectReadCtx s0 dst src n) (inv : SelectReadInv s0 dst src n i s) (hi : i < n)
    (hm : t.mem = s.mem.writeW (off (State.addr dst) (4 * i))
      (if (s.gpr .r11).toNat = 0 then s.mem.readW (off (State.addr dst) (4 * i)) 32
        else s.mem.readW (off (State.addr src) (4 * i)) 32)) :
    Outside (State.addr dst) 0 (4 * (i + 1)) s0.mem t.mem ∧
      Frame [⟨State.addr dst, 4 * n⟩] s0.mem t.mem ∧
      val32 t.mem (State.addr dst) 0 (i + 1) = if (s0.gpr .r11).toNat = 0 then
        val32 s0.mem (State.addr dst) 0 (i + 1) else val32 s0.mem (State.addr src) 0 (i + 1) := by
  have aold := inv.outside.w32 (d := 4 * i) (by omega_using []) (by have := ctx.dstFit; omega_using [hi, this])
  have bold : s.mem.readW (off (State.addr src) (4 * i)) 32 =
      s0.mem.readW (off (State.addr src) (4 * i)) 32 := by
    apply inv.frame.readW (r := ⟨State.addr src, 4 * n⟩)
    · exact Offset.contains_base _ (by omega_using [hi]) (by have := ctx.srcFit; omega_using [hi, this])
    · intro r hr; simp only [List.mem_singleton] at hr; subst r; exact ctx.sep
    · decide
  have bit := inv.rest.gpr .r11 (by simp [selectLoopClobbers])
  have wr := writeW32_outside s.mem (State.addr dst) (d := 4 * i)
    (if (s.gpr .r11).toNat = 0 then s.mem.readW (off (State.addr dst) (4 * i)) 32
      else s.mem.readW (off (State.addr src) (4 * i)) 32) (by have := ctx.dstFit; omega_using [hi, this])
  rw [← hm] at wr
  have low := wr.val32 (d := 0) (k := i) (by omega_using []) (by have := ctx.dstFit; omega_using [hi, this])
  have top : w32 t.mem (State.addr dst) (4 * i) = if (s0.gpr .r11).toNat = 0 then
      w32 s0.mem (State.addr dst) (4 * i) else w32 s0.mem (State.addr src) (4 * i) := by
    rw [hm, w32_write_self, bit]
    split
    · exact aold
    · exact congrArg BitVec.toNat bold
  refine ⟨(inv.outside.mono (by omega_using []) (by omega_using [])).trans (wr.mono (by omega_using []) (by omega_using [])), ?_, ?_⟩
  · rw [hm]
    exact inv.frame.writeW (r := ⟨State.addr dst, 4 * n⟩) (by simp) _
      (Offset.contains_base _ (by omega_using [hi]) (by have := ctx.dstFit; omega_using [hi, this]))
  · rw [val32_succ, low, show 0 + 4 * i = 4 * i by omega_using [], top, inv.value]
    split <;> simp only [val32_succ, Nat.zero_add]

end VG.Proof.Bignum.Arm

end

end

/-! One masked word selection accepts its separate source as read-only. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest ofNat_beq_zero)

theorem selectRead_slice {rs : List Region} {p : Addr} {n d : Nat}
    (h : InRegions rs p n) (hd : d + 4 ≤ n) (bound : d < 2 ^ 64) :
    InRegions rs (off p d) 4 := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨r, hr, ?_⟩
  have le : (VG.Proof.Mont.off p d - r.base).toNat ≤ (p - r.base).toNat + d := by
    rw [VG.Proof.Mont.off, Offset.add_sub_comm, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact Nat.mod_le _ _
  simp only [Region.Contains] at hc ⊢
  omega_using [hd, hc, le]

theorem selectReadBody_ok {s0 s : State} {dst src : BitVec 32} {n i : Nat}
    (ctx : SelectReadCtx s0 dst src n) (inv : SelectReadInv s0 dst src n i s) (hi : i < n)
    (hc : (s0.gpr .r11).toNat ≤ 1) :
    WP isa selectBody s fun t => SelectReadInv s0 dst src n (i + 1) t ∧ t.z = decide (i + 1 = n) := by
  have hn := ctx.countFit
  have hd := ctx.dstFit
  have hs := ctx.srcFit
  have addr {r : Reg} {p : BitVec 32} (hp : s.gpr r = p + BitVec.ofNat 32 (4 * i))
      (fit : p.toNat + 4 * n ≤ 2 ^ 32) :
      State.addr (s.gpr r + BitVec.ofNat 32 0) = off (State.addr p) (4 * i) := by
    rw [hp, BitVec.add_zero]
    exact VG.Arm.addr_add (by omega_using [hi, fit])
  have writable : InRegions s.wr (off (State.addr dst) (4 * i)) 4 := by
    rw [inv.rest.wr]
    exact selectRead_slice ctx.write (by omega_using [hi]) (by omega_using [hi, hn])
  have readableA : InRegions (s.rd ++ s.wr) (off (State.addr dst) (4 * i)) 4 := by
    obtain ⟨r, hr, h⟩ := writable
    exact ⟨r, List.mem_append_right _ hr, h⟩
  have readableB : InRegions (s.rd ++ s.wr) (off (State.addr src) (4 * i)) 4 := by
    rw [inv.rest.rd, inv.rest.wr]
    exact selectRead_slice ctx.read (by omega_using [hi]) (by omega_using [hi, hn])
  rw [selectBody, WP.seq_iff]
  refine WP.mono (selectStep_ok s _ _ _ (addr inv.outPtr hd) (addr inv.aPtr hd)
    (addr inv.bPtr hs) writable readableA readableB
    (by rw [inv.rest.gpr .r11 (by simp [selectLoopClobbers])]; exact hc) inv.mask) ?_
  rintro u ⟨mem, keep⟩
  obtain ⟨outside, frame, value⟩ := selectRead_value_step ctx inv hi mem
  refine WP.mono (subAdvance_ok u) ?_
  rintro t ⟨p0, p10, p12, count, zero, mem2, keep2⟩
  have uc : u.gpr .lr = BitVec.ofNat 32 (n - i) :=
    (keep.gpr .lr (by simp [selectClobbers])).trans inv.count
  refine ⟨⟨by omega_using [hi], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [p0, keep.gpr .r0 (by simp [selectClobbers]), inv.outPtr]
    change dst + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4 = _
    rw [Offset.add_add]
    congr 1
  · rw [p10, keep.gpr .r10 (by simp [selectClobbers]), inv.aPtr]
    change dst + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4 = _
    rw [Offset.add_add]
    congr 1
  · rw [p12, keep.gpr .r12 (by simp [selectClobbers]), inv.bPtr]
    change src + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4 = _
    rw [Offset.add_add]
    congr 1
  · rw [count, uc]
    change BitVec.ofNat 32 (n - i) - BitVec.ofNat 32 1 = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [hi])]
    congr 1
  · rw [mem2]; exact outside
  · rw [mem2]; exact frame
  · rw [mem2]; exact value
  · rw [keep2.gpr .r4 (by simp), keep.gpr .r4 (by simp [selectClobbers]),
      keep2.gpr .r11 (by simp), keep.gpr .r11 (by simp [selectClobbers])]
    exact inv.mask
  · refine inv.rest.trans ((keep.mono ?_).trans (keep2.mono ?_))
    all_goals decide
  · rw [zero, uc]
    change (BitVec.ofNat 32 (n - i) - BitVec.ofNat 32 1 == 0) = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [hi]), ofNat_beq_zero (by omega_using [hn])]
    simp only [show n - i - 1 = 0 ↔ i + 1 = n by omega_using [hi]]

end VG.Proof.Bignum.Arm

end

/-! ### `Bignum.Arm.CombScanSelect`, which this module and modules that import it used -/

section

/-! The ordinary RSA selector reads one dense, external comb row. -/

-- Formerly `VerifiedGarbage/Proof/Bignum/Arm/SelectReadRow.lean`, which only this module imported.
section

/-! A masked row reuses the RSA selector with an external read-only source. -/

section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest)

theorem selectReadRow_ok (s : State) {dst src : BitVec 32} {n : Nat}
    (ctx : SelectReadCtx s dst src n) (hn : 0 < n)
    (hp0 : s.gpr .r0 = dst) (hp10 : s.gpr .r10 = dst) (hp12 : s.gpr .r12 = src)
    (hcount : s.gpr .lr = BitVec.ofNat 32 n) (hc : (s.gpr .r11).toNat ≤ 1) :
    WP isa selectRow s (SelectReadInv s dst src n n) := by
  let inv := fun k t => ∃ i, i + k = n ∧ 0 < k ∧ SelectReadInv s dst src n i t
  rw [selectRow, WP.seq_iff]
  refine WP.mono (selectMask_ok s) ?_
  rintro u ⟨mask, keep⟩
  refine WP.loop (M := isa) inv ?_ n u ?_
  · intro k t h
    obtain ⟨i, hik, hk, hi⟩ := h
    refine WP.mono (selectReadBody_ok ctx hi (by omega) hc) ?_
    rintro u ⟨hu, hz⟩
    by_cases he : i + 1 = n
    · left
      refine ⟨?_, he ▸ hu⟩
      change some (!u.z) = some false
      simp only [hz, he, decide_true, Bool.not_true]
    · right
      refine ⟨?_, k - 1, by omega, i + 1, by omega, by omega, hu⟩
      change some (!u.z) = some true
      simp only [hz, he, decide_false, Bool.not_false]
  · refine ⟨0, by omega, hn, ?_⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      (show Rest [.r4] s u from ⟨keep.regs, keep.rd, keep.wr, keep.sp⟩).mono (by simp [selectLoopClobbers])⟩
    · simpa using
        (keep.regs .r0 (by simp)).trans hp0
    · simpa using
        (keep.regs .r10 (by simp)).trans hp10
    · simpa using
        (keep.regs .r12 (by simp)).trans hp12
    · simpa only [Nat.sub_zero] using (keep.regs .lr (by simp)).trans hcount
    · rw [keep.mem]; exact Outside.refl _ _ _ _
    · rw [keep.mem]; exact Frame.refl _ _
    · simp only [val32, ite_self]
    · rw [keep.regs .r11 (by simp)]; exact mask

end VG.Proof.Bignum.Arm
end

end

@[expose] public section
namespace VG.Proof.Bignum.Arm.CombScan
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt Keeps)
open VG.Proof.X25519.Arm (Rest)

theorem val32_rebase (m : Mem) (base : Addr) (a b k : Nat) :
    val32 m (off base a) b k=val32 m base (a+b) k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [val32,w32,Offset.add_add,ih,Nat.add_assoc]

theorem frame_outside {base : Addr} {o n : Nat} {m m' : Mem}
    (h : Frame [⟨off base o,n⟩] m m') (hn : o+n<2^64) : Outside base o n m m' := by
  intro x hx
  refine h x fun r hr hc => ?_
  rw [List.mem_singleton.mp hr] at hc
  change (x-off base o).toNat+1≤n at hc
  simp only [off] at hc
  have hi := (Offset.lt_iff x base (d:=o) (n:=n) (by omega_using [hn])).mp (by omega_using [hc])
  change (x-base).toNat<o ∨ o+n≤(x-base).toNat at hx
  omega_using [hi, hx]

theorem select_ok (s : State) {s0 : State} {base table : BitVec 32} {len w M g N j : Nat}
    (h : ArithmeticReady base len w s0) (tableReady : CombTable table w M g N s0)
    (separate : Region.Disjoint ⟨State.addr table,32*(8*w)⟩ ⟨State.addr base,8*len⟩)
    (mem : s.mem=s0.mem) (rest : Rest roundClobbers s0 s) (hj : j<32)
    (p0 : s.gpr .r0=base+BitVec.ofNat 32 (arrAt w 1))
    (p10 : s.gpr .r10=base+BitVec.ofNat 32 (arrAt w 1))
    (p12 : s.gpr .r12=table+BitVec.ofNat 32 (8*w*j))
    (count : s.gpr .lr=BitVec.ofNat 32 (2*w)) (bit : (s.gpr .r11).toNat≤1) :
    WP isa (.seq selectRow (.block [.ldrSp .r0 0])) s fun t =>
      ArithmeticReady base len w t ∧
      numAt t.mem (State.addr base) w 1=(if (s.gpr .r11).toNat=0 then
        numAt s0.mem (State.addr base) w 1 else
        Spec.Rsa.powMod g (Spec.Rsa.FixedBaseComb.exponent N j) M*2^(64*w)%M) ∧
      Outside (State.addr base) (arrAt w 1) (8*w) s0.mem t.mem ∧
      Keeps (State.addr base) len w 1 s0.mem t.mem ∧
      Frame [⟨State.addr base,8*len⟩] s0.mem t.mem ∧ Rest roundClobbers s0 t := by
  have fits : arrAt w 8≤8*len := h.width ▸ h.layout.2.2.1
  have arrayFits : arrAt w 1+8*w≤8*len := by have := array_end_le (w:=w) (show 1<8 by decide); omega_using [fits, this]
  have entryFits : 8*w*j+8*w≤32*(8*w) := by
    have bound := Nat.mul_le_mul_left (8*w) (show j+1≤32 by omega_using [hj])
    simpa only [Nat.mul_add,Nat.mul_one,Nat.mul_comm (8*w) 32] using bound
  let dst := base+BitVec.ofNat 32 (arrAt w 1)
  let src := table+BitVec.ofNat 32 (8*w*j)
  have dstAddr : State.addr dst=off (State.addr base) (arrAt w 1) := addr_add (by have := h.workspace.nowrap; have := tableReady.positive; omega_arith)
  have srcAddr : State.addr src=off (State.addr table) (8*w*j) := addr_add (by have := tableReady.fits; have := tableReady.positive; omega_arith)
  have dstVal : dst.toNat=base.toNat+arrAt w 1 := by
    simp only [dst,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := h.workspace.nowrap; have := tableReady.positive; omega_arith),
      Nat.mod_eq_of_lt (by have := h.workspace.nowrap; have := tableReady.positive; omega_arith)]
  have srcVal : src.toNat=table.toNat+8*w*j := by
    simp only [src,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := tableReady.fits; have := tableReady.positive; omega_arith),
      Nat.mod_eq_of_lt (by have := tableReady.fits; have := tableReady.positive; omega_arith)]
  have ctx : SelectReadCtx s dst src (2*w) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [dstVal]; have := h.workspace.nowrap; omega_using [arrayFits, this]
    · rw [srcVal]; have := tableReady.fits; omega_using [entryFits, this]
    · have := h.workspace.nowrap; have := tableReady.fits; omega_using [this]
    · rw [dstAddr,rest.wr]
      exact ⟨_,h.workspace.writable,Offset.contains_base _ (by omega_using [arrayFits]) (by have := h.workspace.nowrap; omega_using [dstVal])⟩
    · rw [srcAddr,rest.rd,rest.wr]
      exact VG.CallLay.inRegions_sub tableReady.readable (by omega_using [entryFits]) (by have := tableReady.fits; omega_using [this])
    · rw [srcAddr,dstAddr]
      exact (separate.sub_left (Offset.sub_base _ (by omega_using [entryFits]))).sub_right (Offset.sub_base _ (by omega_using [arrayFits] : arrAt w 1+4*(2*w)≤8*len))
  rw [WP.seq_iff]
  refine WP.mono (selectReadRow_ok s ctx (by have := tableReady.positive; omega_using [this]) p0 p10 p12 count bit) ?_
  intro v inv
  have value := inv.value
  simp only [dstAddr,srcAddr,val32_rebase,Nat.add_zero,mem] at value
  rw [←numAt_native,←numAt_native,tableReady.values j hj] at value
  have narrow : Frame [⟨off (State.addr base) (arrAt w 1),8*w⟩] s0.mem v.mem := by
    simpa only [dstAddr,show 4*(2*w)=8*w by omega_using [],mem] using inv.frame
  have outside := frame_outside narrow (by have := h.workspace.nowrap; omega_using [arrayFits, this])
  have frame := outside_workspace outside arrayFits
  have keeps := outside_array_keeps outside (by have := h.workspace.nowrap; omega_using [this] : 8*len<2^64)
  have restV : Rest roundClobbers s0 v := rest.trans (inv.rest.mono (by decide))
  refine WP.mono (restoreBase_ok v (by rw [restV.rd,restV.wr,restV.sp]; exact h.stackRead)
    (saved_base_kept frame h.stackSep h.saved restV.sp)) ?_
  rintro t ⟨ptrT,memT,restT⟩
  rw [←memT] at value outside frame keeps
  have allRest := restV.trans (restT.mono (by decide))
  exact ⟨(h.after_array (by decide) keeps frame allRest ptrT).1,value,outside,keeps,frame,allRest⟩

end VG.Proof.Bignum.Arm.CombScan

end

end

/-! Scan invariants retain the table and every arithmetic array but array one. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.CombScan
open VG VG.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt)
open VG.Proof.X25519.Arm (Rest)

def HeaderKeeps (base : BitVec 32) (m m' : Mem) : Prop := ∀ d, d+4≤256 →
  (d+4≤220 ∨ 224≤d) → (d+4≤228 ∨ 232≤d) →
  m'.readW (off (State.addr base) d) 32=m.readW (off (State.addr base) d) 32

def ArrayKeeps (base : BitVec 32) (w : Nat) (m m' : Mem) : Prop := ∀ q<8, q≠1 →
  numAt m' (State.addr base) w q=numAt m (State.addr base) w q

theorem HeaderKeeps.refl (base : BitVec 32) (m : Mem) : HeaderKeeps base m m := fun _ _ _ _ => rfl

theorem HeaderKeeps.trans {base : BitVec 32} {m m' m'' : Mem}
    (h : HeaderKeeps base m m') (h' : HeaderKeeps base m' m'') : HeaderKeeps base m m'' :=
  fun d hd ha hb => (h' d hd ha hb).trans (h d hd ha hb)

theorem ArrayKeeps.refl (base : BitVec 32) (w : Nat) (m : Mem) : ArrayKeeps base w m m := fun _ _ _ => rfl

theorem ArrayKeeps.trans {base : BitVec 32} {w : Nat} {m m' m'' : Mem}
    (h : ArrayKeeps base w m m') (h' : ArrayKeeps base w m' m'') : ArrayKeeps base w m m'' :=
  fun q hq ne => (h' q hq ne).trans (h q hq ne)

theorem header_of_writes (m : Mem) (base : BitVec 32) (a b : BitVec 32) :
    HeaderKeeps base m ((m.writeW (off (State.addr base) 220) a).writeW (off (State.addr base) 228) b) := by
  intro d hd ha hb
  exact read_after_writes m base a b ha hb (by decide) (by decide) hd

theorem header_of_outside {base : BitVec 32} {w : Nat} {m m' : Mem}
    (outside : Outside (State.addr base) (arrAt w 1) (8*w) m m') : HeaderKeeps base m m' := by
  intro d hd _ _
  exact outside_read32 outside (Or.inl (by simp only [arrAt,Proof.Rsa.Mont.hdrBytes]; omega_using [hd])) (by omega_using [hd])

theorem arrays_of_outside {base : BitVec 32} {len w : Nat} {m m' : Mem}
    (fits : arrAt w 8≤8*len) (nowrap : base.toNat+8*len≤2^32)
    (outside : Outside (State.addr base) (arrAt w 1) (8*w) m m') : ArrayKeeps base w m m' := by
  intro q hq ne
  have endQ := array_end_le (w:=w) hq
  have separate := array_sep (w:=w) ne
  rw [numAt_native,numAt_native]
  exact outside.val32 (by omega_using [separate]) (by omega_using [fits, nowrap, endQ])

theorem arrays_of_ctl {base : BitVec 32} {len w : Nat} {m m' : Mem}
    (fits : arrAt w 8≤8*len) (nowrap : base.toNat+8*len≤2^32)
    (ctl : CtlOnly base m m') : ArrayKeeps base w m m' := by
  intro q hq _
  exact ctl_num (len:=len) ctl (Nat.le_trans (arrAt_le (by omega_using [hq])) fits) nowrap

theorem table_after_frame {base table : BitVec 32} {len w M g N : Nat} {s t : State} {rs : List Reg}
    (h : CombTable table w M g N s)
    (separate : Region.Disjoint ⟨State.addr table,32*(8*w)⟩ ⟨State.addr base,8*len⟩)
    (frame : Frame [⟨State.addr base,8*len⟩] s.mem t.mem) (rest : Rest rs s t) :
    CombTable table w M g N t := by
  refine ⟨h.positive,h.fits,?_,?_⟩
  · rw [rest.rd,rest.wr]; exact h.readable
  · intro digit hd
    rw [←h.values digit hd]
    apply val32_congr
    intro j hj
    have efit : 8*w*digit+8*w≤32*(8*w) := by
      have bound := Nat.mul_le_mul_left (8*w) (show digit+1≤32 by omega_using [hd])
      simpa only [Nat.mul_add,Nat.mul_one,Nat.mul_comm (8*w) 32] using bound
    apply congrArg BitVec.toNat
    exact frame.readW (r:=⟨State.addr table,32*(8*w)⟩)
      (Offset.contains_base _ (by omega_using [hj, efit]) (by have := h.fits; omega_using [hj, efit, this]))
      (by intro r hr; rw [List.mem_singleton] at hr; subst r; exact separate) (by decide)

structure Inv (base tablePtr : BitVec 32) (len w M g N d j : Nat) (s : State) : Prop where
  ready : ArithmeticReady base len w s
  table : CombTable tablePtr w M g N s
  separate : Region.Disjoint ⟨State.addr tablePtr,32*(8*w)⟩ ⟨State.addr base,8*len⟩
  digitLt : d<32
  digit : s.mem.readW (off (State.addr base) 196) 32=BitVec.ofNat 32 d
  selected : d<j → numAt s.mem (State.addr base) w 1=
    Spec.Rsa.powMod g (Spec.Rsa.FixedBaseComb.exponent N d) M*2^(64*w)%M
  entry : s.mem.readW (off (State.addr base) 220) 32=tablePtr+BitVec.ofNat 32 (8*w*j)
  index : s.mem.readW (off (State.addr base) 228) 32=BitVec.ofNat 32 j

end VG.Proof.Bignum.Arm.CombScan
