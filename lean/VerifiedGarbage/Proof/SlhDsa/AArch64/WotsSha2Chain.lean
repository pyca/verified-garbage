module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsChain
public import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsSha2Step
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Build
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA (SHA2) on AArch64: the steps of the chains `i` of four lanes

The blocks around the steps of two lanes' chains (`enter`, `leave`), and the
two pairs of lanes. `PairInv k` holds before the pair of lanes that starts
with `k`: the lanes before it hold the ends of their chains, and the signature
element is captured if its key pair is one of theirs.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.WotsSha2

open VG VG.AArch64 VG.AArch64.Steps VG.Proof.SlhDsa.AArch64.Blocks
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Impl.SlhDsa.AArch64.WotsSha2
open VG.Impl.Sha256.AArch64.Sha2 (kName kTable)
open VG.Proof.Sha256.AArch64.Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.SlhDsa.AArch64.Sha2Pair (block Chunk selectMask shuffle)
open VG.Proof.SlhDsa.AArch64.Wots4
open VG.Spec.Sha256 (HashValue Block)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa

/-! ## Values in memory and in registers -/

/-- Loading 16 bytes as words, most significant byte first. -/
theorem rv_read (m : Mem) (a : Addr) : VRevOp.rev32b.eval (m.read a 16) = rv (bytesAt m a 16) := by
  refine congrArg _ (Tbl.vbyte_ext fun j hj => ?_)
  rw [vbyte_ofVBytes _ hj, vbyte, Mem.extractLsb'_read _ _ hj]
  simp [bytesAt, List.getD_eq_getElem?_getD, hj]

/-- And storing them. -/
theorem bytes_rv (m : Mem) (a : Addr) {L : List Byte} (h : L.length = 16) :
    bytesAt (m.write a 16 (VRevOp.rev32b.eval (rv L))) a 16 = L := by
  rw [rv, rev_rev]
  refine List.ext_getElem (by simp [bytesAt, h]) fun j hj hj' => ?_
  have hj : j < 16 := by rwa [h] at hj'
  simp only [bytesAt, List.getElem_map, List.getElem_range, Mem.write, Mem.sub_ofNat_toNat _ (show j < 2 ^ 64 by omega), hj,
    ite_true]
  refine (vbyte_ofVBytes _ hj).trans ?_
  simp [List.getD_eq_getElem?_getD, hj']

theorem chunk_read {m : Mem} {a : Addr} {X : List Byte} {n : Nat} (hx : bytesAt m a X.length = X) (hn : n + 16 ≤ X.length) :
    Chunk (m.read (a + BitVec.ofNat 64 n) 16) X n := by
  intro j hj
  rw [vbyte, Mem.extractLsb'_read _ _ hj, ofNat_add']
  conv => rhs; rw [← hx]
  simp [bytesAt, List.getD_eq_getElem?_getD, show n + j < X.length by omega]

/-! ## The scalar registers -/

/-- The scalar registers that `enter` writes. -/
def temps : List Reg := [.x0, .x3, .x4, .x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15]

/-- Only scalar registers in `temps` change. -/
structure Scal (s t : State) : Prop where
  gpr : ∀ r, r ∉ temps → t.gpr r = s.gpr r
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  syms : t.syms = s.syms

theorem Scal.refl (s : State) : Scal s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Scal.upd {s t u : State} (h : Scal s t) {d : Reg} {v : BitVec 64} (g : Upd t u d v) (hd : d ∈ temps) : Scal s u :=
  ⟨fun r hr => (g.other r fun e => hr (e ▸ hd)).trans (h.gpr r hr), g.sp.trans h.sp, g.mem.trans h.mem, g.rd.trans h.rd,
    g.wr.trans h.wr, g.syms.trans h.syms⟩

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_adrSym {d : Reg} {name : String} (k : ∀ s', Upd s s' d (s.syms name) → WP isa (.block is) s' Q) :
    WP isa (.block (.adrSym d name :: is)) s Q :=
  WP.cons rfl (k _ (Upd.write s d (s.syms name)))

theorem wp_ones {d : Reg} (k : ∀ s', Upd s s' d (BitVec.allOnes 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.movn .x d 0 0 :: is)) s Q :=
  WP.cons rfl (k _ (Upd.write s d (BitVec.allOnes 64)))

/-- The digit if the lane's key pair is `idx`. -/
theorem wp_target {r : Reg} {k : Nat} (hk : k < 4096)
    (n : ∀ u s', (∀ g, g ≠ .x14 → u.gpr g = s.gpr g) → (u.mem = s.mem ∧ u.sp = s.sp ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.syms = s.syms) →
      Upd u s' r (if s.gpr .x20 + BitVec.ofNat 64 k = s.gpr .x23 then s.gpr .x11 else s.gpr .x15) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.AArch64.WotsSha2.target r k ++ is)) s Q := by
  simp only [Impl.SlhDsa.AArch64.WotsSha2.target, List.cons_append, List.nil_append]
  refine wp_addImm hk fun u hu => ?_
  let v := u.addWithCarry .x .x14 (u.read .x .x14) (~~~u.read .x .x23) true
  have hv : ∀ g, g ≠ .x14 → v.gpr g = s.gpr g := fun g hg => (ite_eq_right hg).trans (hu.other g hg)
  have hz : v.zf = decide (s.gpr .x20 + BitVec.ofNat 64 k = s.gpr .x23) := by
    change decide (u.read .x .x14 + ~~~u.read .x .x23 + 1#64 = 0) = _
    rw [decide_eq_decide, zero_sub]
    simp only [State.read, Size.bits, BitVec.setWidth_eq, hu.gpr, hu.other .x23 (by decide)]
  refine WP.cons (s' := v) rfl (WP.cons rfl (n v _ hv ⟨hu.mem, hu.sp, hu.rd, hu.wr, hu.syms⟩ ?_))
  have w := Upd.write v r (if CondCode.eq.holds v then v.read .x .x11 else v.read .x .x15)
  refine Eq.mp ?_ w
  simp only [CondCode.holds, hz, decide_eq_true_eq, State.read, Size.bits, BitVec.setWidth_eq, hv .x11 (by decide), hv .x15 (by decide)]

end

/-- What `pointers k` leaves. -/
structure Ptrs (S sig : Addr) (kp idx i k : Nat) (d : BitVec 64) (s t : State) : Prop where
  scal : Scal s t
  x9 : t.gpr .x9 = t.syms kName
  x13 : t.gpr .x13 = t.syms tabName
  x0 : t.gpr .x0 = at' S (Layout.laneA k)
  x12 : t.gpr .x12 = at' S (Layout.laneA (k + 1))
  x3 : t.gpr .x3 = sig + BitVec.ofNat 64 (i * 16)
  x4 : t.gpr .x4 = if kp + k = idx then d else BitVec.allOnes 64
  x5 : t.gpr .x5 = if kp + (k + 1) = idx then d else BitVec.allOnes 64
  x14 : t.gpr .x14 = BitVec.ofNat 64 (i * 65536)

theorem pointers_ok {S sig : Addr} {kp idx i k : Nat} {s : State} (hk : k + 1 < 4) (hkp : kp < 2 ^ 32) (hidx : idx < 2 ^ 32)
    (h19 : s.gpr .x19 = S) (h20 : s.gpr .x20 = BitVec.ofNat 64 kp) (h21 : s.gpr .x21 = BitVec.ofNat 64 i)
    (h23 : s.gpr .x23 = BitVec.ofNat 64 idx) (h24 : s.gpr .x24 = sig)
    (hd : InRegions (s.rd ++ s.wr) (at' S (Layout.oDigits + i)) 1) {is : List Instr} {Q : State → Prop}
    (n : ∀ t, Ptrs S sig kp idx i k ((s.mem (at' S (Layout.oDigits + i))).setWidth 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (pointers k ++ is)) s Q := by
  simp only [pointers, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_adrSym fun a ha => wp_adrSym fun b hb => wp_addImm (by rw [laneA_eq]; omega) fun c hc =>
    wp_addImm (by rw [laneA_eq]; omega) fun d hd' => wp_add fun e he => ?_
  have sa := (Scal.refl s).upd ha (by decide)
  have sb := sa.upd hb (by decide)
  have sc := sb.upd hc (by decide)
  have sd := sc.upd hd' (by decide)
  have se := sd.upd he (by decide)
  have h11 : e.gpr .x11 + BitVec.ofNat 64 Layout.oDigits = at' S (Layout.oDigits + i) := by
    rw [he.gpr, sd.gpr _ (by decide), sd.gpr _ (by decide), h19, h21, ofNat_add', Nat.add_comm]
  refine wp_ldrb (by rw [oDigits_eq]; decide) h11 (by rw [se.rd, se.wr]; exact hd) fun f hf => wp_lsl (by decide) fun g hg =>
    wp_add fun h hh => wp_ones fun j hj => ?_
  have sf := se.upd hf (by decide)
  have sg := sf.upd hg (by decide)
  have sh := sg.upd hh (by decide)
  have sj := sh.upd hj (by decide)
  refine wp_target (by omega) fun l m g₁ ⟨r₁, r₂, r₃, r₄, r₅⟩ hm => ?_
  refine wp_target (by omega) fun l' m' g₂ ⟨q₁, q₂, q₃, q₄, q₅⟩ hm' => ?_
  refine wp_lsl (by decide) fun t ht => n t ?_
  have sm : Scal s m :=
    (show Scal s l from ⟨fun r hr => (g₁ r fun e => hr (e ▸ by decide)).trans (sj.gpr r hr), r₂.trans sj.sp, r₁.trans sj.mem,
      r₃.trans sj.rd, r₄.trans sj.wr, r₅.trans sj.syms⟩).upd hm (by decide)
  have sm' : Scal s m' :=
    (show Scal s l' from ⟨fun r hr => (g₂ r fun e => hr (e ▸ by decide)).trans (sm.gpr r hr), q₂.trans sm.sp, q₁.trans sm.mem,
      q₃.trans sm.rd, q₄.trans sm.wr, q₅.trans sm.syms⟩).upd hm' (by decide)
  have st := sm'.upd ht (by decide)
  have G : ∀ r, r ≠ .x14 → r ≠ .x4 → r ≠ .x5 → t.gpr r = j.gpr r := fun r h₁ h₂ h₃ => by
    rw [ht.other r h₁, hm'.other r h₃, g₂ r h₁, hm.other r h₂, g₁ r h₁]
  have x11 : j.gpr .x11 = (s.mem (at' S (Layout.oDigits + i))).setWidth 64 := by
    rw [hj.other _ (by decide), hh.other _ (by decide), hg.other _ (by decide), hf.gpr, se.mem]
  have c₁ : ∀ x, x < 4 → (BitVec.ofNat 64 kp + BitVec.ofNat 64 x = BitVec.ofNat 64 idx ↔ kp + x = idx) := fun x hx => by
    rw [← BitVec.ofNat_add, ofNat_eq_iff (by omega) (by omega)]
  refine ⟨st, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G _ (by decide) (by decide) (by decide), hj.other _ (by decide), hh.other _ (by decide), hg.other _ (by decide),
      hf.other _ (by decide), he.other _ (by decide), hd'.other _ (by decide), hc.other _ (by decide), hb.other _ (by decide),
      ha.gpr, st.syms]
  · rw [G _ (by decide) (by decide) (by decide), hj.other _ (by decide), hh.other _ (by decide), hg.other _ (by decide),
      hf.other _ (by decide), he.other _ (by decide), hd'.other _ (by decide), hc.other _ (by decide), hb.gpr, st.syms, sa.syms]
  · rw [G _ (by decide) (by decide) (by decide), hj.other _ (by decide), hh.other _ (by decide), hg.other _ (by decide),
      hf.other _ (by decide), he.other _ (by decide), hd'.other _ (by decide), hc.gpr, sb.gpr _ (by decide), h19]
  · rw [G _ (by decide) (by decide) (by decide), hj.other _ (by decide), hh.other _ (by decide), hg.other _ (by decide),
      hf.other _ (by decide), he.other _ (by decide), hd'.gpr, sc.gpr _ (by decide), h19]
  · rw [G _ (by decide) (by decide) (by decide), hj.other _ (by decide), hh.gpr, hg.gpr, sf.gpr _ (by decide),
      sg.gpr _ (by decide), h21, h24, shl_ofNat, BitVec.add_comm]
  · rw [ht.other _ (by decide), hm'.other _ (by decide), g₂ _ (by decide), hm.gpr, sj.gpr _ (by decide), sj.gpr _ (by decide),
      h20, h23, x11, hj.gpr]
    simp only [c₁ k (by omega)]
  · rw [ht.other _ (by decide), hm'.gpr, sm.gpr _ (by decide), sm.gpr _ (by decide), h20, h23, hm.other _ (by decide),
      g₁ _ (by decide), x11, hm.other _ (by decide), g₁ _ (by decide), hj.gpr]
    simp only [c₁ (k + 1) hk]
  · rw [ht.gpr, sm'.gpr _ (by decide), h21, shl_ofNat]

/-! ## The vector registers -/

theorem tv_zero : ∀ i < 64, (((BitVec.ofNat 64 (i * 65536)).setWidth 32).setWidth 128 : BitVec 128) = tv i 0 := by decide +kernel

theorem exec_ldrq {t : VReg} {n : Reg} {off : Nat} (ho : off % 16 = 0 ∧ off < 65536) {s : State}
    (h : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 16) :
    exec (.ldrq t n off) s = some (s.setV t (s.mem.read (s.gpr n + BitVec.ofNat 64 off) 16)) := by
  simp only [reduceExec, addr, ho, and_self, ite_true, Option.bind_some, State.load, h, Option.map_some]

theorem exec_strq {t : VReg} {n : Reg} {off : Nat} (ho : off % 16 = 0 ∧ off < 65536) {s : State}
    (h : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off) 16) :
    exec (.strq t n off) s = some { s with mem := s.mem.write (s.gpr n + BitVec.ofNat 64 off) 16 (s.v t) } := by
  simp only [reduceExec, addr, ho, and_self, ite_true, Option.bind_some, State.store, h]

theorem constants_ok {s : State} {S : Addr} {i : Nat} {H : HashValue} (hi : i < 64) (h19 : s.gpr .x19 = S)
    (h13 : s.gpr .x13 = s.syms tabName) (h14 : s.gpr .x14 = BitVec.ofNat 64 (i * 65536))
    (i₁ : InRegions (s.rd ++ s.wr) (at' S 3072) 16) (i₂ : InRegions (s.rd ++ s.wr) (at' S 3088) 16)
    (i₃ : InRegions (s.rd ++ s.wr) (s.gpr .x3 + BitVec.ofNat 64 0) 16)
    (hH : Spec.Sha256.stateAt s.mem (at' S 3072) = H) :
    WP isa (.block constants) s fun t => Side [.v29, .v30, .v31, .v27, .v28, .v1, .v26, .v24] s t ∧
      t.v .v29 = dup ((s.gpr .x4).setWidth 32) ∧ t.v .v30 = dup ((s.gpr .x5).setWidth 32) ∧
      t.v .v31 = dup (BitVec.ofNat 32 0) ∧ t.v .v27 = tv i 0 ∧ t.v .v28 = abcd H ∧ t.v .v1 = efgh H ∧
      t.v .v26 = rv (bytesAt s.mem (s.gpr .x3) 16) ∧ t.v .v24 = selectMask := by
  have a := read_abcd s.mem (at' S 3072); have b := read_efgh s.mem (at' S 3072)
  rw [hH] at a b
  rw [show at' S 3072 + BitVec.ofNat 64 0 = at' S 3072 from BitVec.add_zero _] at a
  rw [ofNat_add'] at b
  have c : s.gpr .x3 + BitVec.ofNat 64 0 = s.gpr .x3 := BitVec.add_zero _
  rw [c] at i₃
  have d₀ : (0 : BitVec 128) = dup (BitVec.ofNat 32 0) := by decide
  have d₁ : conV 0 = selectMask := by decide
  have tz := tv_zero i hi
  subst h19
  apply WP.of_runBlock
  simp -implicitDefEqProofs only [constants, runBlock_cons, runStep_some, runBlock_nil, exec_vop, VOp.eval, RegUpd.v_setV,
    Option.map_some, exec_con _ (show 0 < 7 by decide), exec_ldrq (show 3072 % 16 = 0 ∧ 3072 < 65536 by decide),
    exec_ldrq (show 3088 % 16 = 0 ∧ 3088 < 65536 by decide), exec_ldrq (show 0 % 16 = 0 ∧ 0 < 65536 by decide),
    show ∀ s : State, exec (.fmovSW .v27 .x14) s = some (s.setV .v27 (((s.gpr .x14).setWidth 32).setWidth 128)) from fun _ => rfl,
    h13, h14, eq_self, reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', Side.iff, RegUpd.gpr_setV, RegUpd.mem_setV,
    RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, sym_v, true_and, i₁, i₂, c, i₃, a, b, d₀, d₁, tz, rv_read, dup, and_true]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr, ite_false]

theorem head_ok {s : State} {p : Reg} {a b : VReg} (n : a.succ = b) (h : a ≠ b) (ha : a ≠ .v24) (hb : b ≠ .v24)
    (h24 : s.v .v24 = selectMask) {X : List Byte} (hx : X.length = 64)
    (i₁ : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 16) 16)
    (i₂ : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 32) 16)
    (c₁ : Chunk (s.mem.read (s.gpr p + BitVec.ofNat 64 16) 16) X 16)
    (c₂ : Chunk (s.mem.read (s.gpr p + BitVec.ofNat 64 32) 16) X 32) :
    WP isa (.block (head p a b)) s fun t => Side [a, b] s t ∧ t.v a = quad (block X) 0 := by
  unfold head
  refine WP.cons (exec_ldrq (by decide) i₁) (WP.cons (exec_ldrq (by decide) i₂) ?_)
  refine WP.cons (Sha2Pair.exec_shuffle ?_) (WP.cons rfl (WP.block_nil ⟨⟨by simp only [RegUpd.gpr_setV],
    by simp only [RegUpd.sp_setV], by simp only [RegUpd.mem_setV], by simp only [RegUpd.rd_setV], by simp only [RegUpd.wr_setV], rfl,
    fun r hr => ?_⟩, ?_⟩))
  · simp only [RegUpd.v_setV, Ne.symm ha, Ne.symm hb, ite_false, h24]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.v_setV, hr, ite_false]
  · rw [RegUpd.v_setV_self, RegUpd.v_setV_self]
    refine Sha2Pair.shuffle_ok (.inl hx) ?_ ?_
    · simp only [RegUpd.v_setV, h, ite_false, ite_true]; exact c₁
    · simp only [RegUpd.v_setV, n, ite_true]; exact c₂

/-! ## The states after four rounds, to memory -/

/-- `n` vectors `x` from `a`. -/
def put (x : Nat → BitVec 128) (a : Addr) (m : Mem) : Nat → Mem
  | 0 => m
  | n + 1 => (put x a m n).write (a + BitVec.ofNat 64 (16 * n)) 16 (x n)

theorem put_read (x : Nat → BitVec 128) (a : Addr) (m : Mem) : ∀ n ≤ 6, ∀ q < n,
    (put x a m n).read (a + BitVec.ofNat 64 (16 * q)) 16 = x q
  | 0, _, q, hq => absurd hq (Nat.not_lt_zero _)
  | n + 1, hn, q, hq => by
    rw [put]
    by_cases e : q = n
    · subst e; exact Mem.read_eq_of_bytes fun i hi => by simp only [Mem.write, Mem.sub_ofNat_toNat _ (show i < 2 ^ 64 by omega), hi, ite_true]
    · rw [Mem.read_write_sep (Offset.sep a (by omega) (by omega) (by omega)) (by decide)]
      exact put_read x a m n (by omega) q (by omega)

theorem put_frame (x : Nat → BitVec 128) (a : Addr) (m : Mem) : ∀ n ≤ 6, Frame [⟨a, 96⟩] m (put x a m n)
  | 0, _ => Frame.refl _ _
  | n + 1, hn => (put_frame x a m n (by omega)).trans ((frame_write _ _ _ (by decide)).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩)

theorem exec_stpq {t1 t2 : VReg} {n : Reg} {q : Nat} (hq : q ≤ 62) {s : State}
    (h : InRegions s.wr (s.gpr n + BitVec.ofNat 64 (16 * q)) 16)
    (h' : InRegions s.wr (s.gpr n + BitVec.ofNat 64 (16 * (q + 1))) 16) :
    exec (.stpq t1 t2 n (16 * q)) s = some { s with mem :=
      (s.mem.write (s.gpr n + BitVec.ofNat 64 (16 * q)) 16 (s.v t1)).write (s.gpr n + BitVec.ofNat 64 (16 * (q + 1))) 16 (s.v t2) } := by
  have e : s.gpr n + BitVec.ofNat 64 (16 * (q + 1)) = s.gpr n + BitVec.ofNat 64 (16 * q) + 16 := by
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e] at h' ⊢
  simp only [exec, show 16 * q % 16 = 0 ∧ 16 * q ≤ 1008 by omega, State.store, h, h',
    Option.bind_some, and_self, ite_true]

theorem shared_ok {s : State} {H : HashValue} {M N : Block} {i : Nat} {b b' : BitVec 128} (h9 : s.gpr .x9 = s.syms kName)
    (acc : ∀ q < 6, InRegions s.wr (s.gpr .x19 + BitVec.ofNat 64 (16 * q)) 16)
    (h28 : s.v .v28 = abcd H) (h1 : s.v .v1 = efgh H) (h4 : s.v .v4 = quad M 0) (h20 : s.v .v20 = quad N 0)
    (h27 : s.v .v27 = tv i 0) (hM : quad M 1 = b ||| tv i 0) (hN : quad N 1 = b' ||| tv i 0)
    (zb : vword b 0 = 0) (zb' : vword b' 0 = 0) :
    WP isa (.block shared) s fun t => (t.gpr = s.gpr ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms) ∧
      Frame [⟨s.gpr .x19, 96⟩] s.mem t.mem ∧ Work H M N t ∧
      ∀ r ∈ [VReg.v26, .v27, .v28, .v29, .v30, .v31], t.v r = s.v r := by
  have f := rounds_first H M; have g := rounds_first H N
  have a0 := acc 0 (by decide); have a1 := acc 1 (by decide); have a2 := acc 2 (by decide)
  have a3 := acc 3 (by decide); have a4 := acc 4 (by decide); have a5 := acc 5 (by decide)
  have l₀ := fun t1 t2 t => exec_stpq (t1 := t1) (t2 := t2) (n := .x19) (q := 0) (s := t) (by decide)
  have l₁ := fun t1 t2 t => exec_stpq (t1 := t1) (t2 := t2) (n := .x19) (q := 2) (s := t) (by decide)
  have l₂ := fun t1 t2 t => exec_stpq (t1 := t1) (t2 := t2) (n := .x19) (q := 4) (s := t) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at a0 a1 a2 a3 a4 a5 l₀ l₁ l₂
  have w : ∀ b x : BitVec 128, vword b 0 = 0 → vword (b ||| x) 0 = vword x 0 := fun b x h => by
    have : vword (b ||| x) 0 = vword b 0 ||| vword x 0 := by simp only [vword, BitVec.extractLsb'_or]
    rw [this, h]; exact BitVec.zero_or
  have u₁ : sha256Su0 (quad M 0) (tv i 0) = sha256Su0 (quad M 0) (quad M 1) := su0_first (by rw [hM, w _ _ zb])
  have u₂ : sha256Su0 (quad N 0) (tv i 0) = sha256Su0 (quad N 0) (quad N 1) := su0_first (by rw [hN, w _ _ zb'])
  let x : Nat → BitVec 128 := fun q => [abcd (Spec.Sha256.rounds H M 4), efgh (Spec.Sha256.rounds H M 4),
    abcd (Spec.Sha256.rounds H N 4), efgh (Spec.Sha256.rounds H N 4), sha256Su0 (quad M 0) (quad M 1),
    sha256Su0 (quad N 0) (quad N 1)].getD q 0
  have pr := put_read x (s.gpr .x19) s.mem 6 (by decide)
  have key : WP isa (.block shared) s fun t : State => (t.gpr = s.gpr ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms) ∧
      t.mem = put x (s.gpr .x19) s.mem 6 ∧ ∀ r ∈ [VReg.v26, .v27, .v28, .v29, .v30, .v31], t.v r = s.v r := by
    apply WP.of_runBlock
    simp -implicitDefEqProofs only [shared, Impl.SlhDsa.AArch64.WotsSha2.four, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec_K _ (show 0 < 16 by decide), h9, eq_self, exec_vop, VOp.eval,
      RegUpd.v_setV, Option.map_some, reduceCtorEq, ↓reduceIte, RegUpd.gpr_setV, RegUpd.mem_setV,
      RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, sym_v, h28, h1, h4, h20, h27, f.1, f.2, g.1, g.2, u₁, u₂, l₀, l₁, l₂,
      a0, a1, a2, a3, a4, a5, Option.some.injEq, exists_eq_left', true_and, put, x, Nat.reduceMul,
      List.getD_cons_zero, List.getD_cons_succ]
    intro r hr
    have e : r ∉ [VReg.v0, .v1, .v2, .v3, .v4, .v16, .v17, .v18, .v19, .v20] := by revert r; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at e
    simp only [e, ite_false]
  refine WP.mono key fun t ⟨k, m, v⟩ => ?_
  · have ⟨g', _, rd, wr, _⟩ := k
    refine ⟨k, by rw [m]; exact put_frame _ _ _ 6 (by decide), ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, v⟩
    · rw [g', wr]; obtain ⟨r, hr, c⟩ := acc q hq; exact ⟨r, List.mem_append_right _ hr, c⟩
    · rw [m, g']; exact pr 0 (by decide)
    · rw [m, g']; exact pr 1 (by decide)
    · rw [m, g']; exact pr 2 (by decide)
    · rw [m, g']; exact pr 3 (by decide)
    · rw [m, g']; exact pr 4 (by decide)
    · rw [m, g']; exact pr 5 (by decide)

theorem values_ok {s : State} (h13 : s.gpr .x13 = s.syms tabName)
    (i₁ : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 48) 16)
    (i₂ : InRegions (s.rd ++ s.wr) (s.gpr .x12 + BitVec.ofNat 64 48) 16) :
    WP isa (.block values) s fun t => (∀ r, r ≠ .x10 → t.gpr r = s.gpr r) ∧ t.gpr .x10 = BitVec.ofNat 64 15 ∧
      (t.sp = s.sp ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms) ∧
      (∀ r, r ∉ [VReg.v0, .v16, .v24, .v25] → t.v r = s.v r) ∧
      t.v .v0 = rv (bytesAt s.mem (s.gpr .x0 + BitVec.ofNat 64 48) 16) ∧
      t.v .v16 = rv (bytesAt s.mem (s.gpr .x12 + BitVec.ofNat 64 48) 16) ∧ t.v .v24 = idx₁ ∧ t.v .v25 = idx₂ := by
  have c₁ : conV 1 = idx₁ := by decide
  have c₂ : conV 2 = idx₂ := by decide
  unfold values
  refine WP.cons (exec_ldrq (by decide) i₁) (WP.cons rfl (WP.cons (exec_ldrq (by decide) i₂) (WP.cons rfl
    (WP.cons (exec_con _ (by decide) h13) (WP.cons (exec_con _ (by decide) h13) ?_)))))
  refine WP.cons rfl (WP.block_nil ?_)
  simp only [RegUpd.gpr_write, RegUpd.v_write, RegUpd.mem_write, RegUpd.sp_write, RegUpd.rd_write, RegUpd.wr_write,
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, RegUpd.v_setV, reduceCtorEq, ↓reduceIte,
    c₁, c₂, rv_read, and_true, true_and, sym_v, show ∀ (s : State) r (x : BitVec 64), (s.write .x r x).syms = s.syms from fun _ _ _ => rfl]
  refine ⟨fun r h => by simp only [h, ite_false], by decide, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr, ite_false]

/-! ## The four lanes -/

variable {p : Params} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- The 40 bytes that the messages of lane `k`'s chains share. -/
abbrev pre (pkSeed a16 : List Byte) (kp k : Nat) : List Byte :=
  pkSeed ++ (a16 ++ (toByte WOTS_HASH 4 ++ toByte (kp + k) 4))

/-- Before the pair of lanes `k` and `k + 1`, from the memory `m₀` at the chains' start. -/
structure PairInv (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (m₀ : Mem) (i k : Nat) (t : State) : Prop where
  base : Base hE t
  vk : VK t σ
  x21 : t.gpr .x21 = BitVec.ofNat 64 i
  lanes : ∀ k' < 4, ∃ h, LaneA p t.mem S k' WOTS_HASH (kp + k') i h
    (cv p skSeed pkSeed a16 kp k' i (if k' < k then 15 else 0))
  fr : Frame (AZ p S sig i σ.sp) m₀ t.mem
  sigc : sigC p t.mem sig i = if kp ≤ idx ∧ idx < kp + k then
    wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p m₀ sig i

theorem msg_eq (P₀ a : List Byte) (κ i j : Nat) (V : List Byte) :
    P₀ ++ VG.Proof.SlhDsa.fld a WOTS_HASH κ i j ++ V = msg (P₀ ++ (a ++ (toByte WOTS_HASH 4 ++ toByte κ 4))) i j V := by
  simp only [msg, VG.Proof.SlhDsa.fld, List.append_assoc]

theorem thV_length (H : HashValue) (X : List Byte) : (Thash4Sha2.thV H X).length = 16 := by
  rw [Thash4Sha2.thV, List.length_take, Proof.Sha256.md.digest_length]; rfl

/-- The hash value after the key's block. -/
abbrev keyHV (pkSeed : List Byte) : HashValue :=
  Proof.Sha256.md.compressList Spec.Sha256.H0 (pkSeed ++ toByte 0 (64 - pkSeed.length)) 1

theorem chains_of (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (hf : p.family = .sha2) (hn : p.n = 16)
    {i : Nat} (hi : i < p.len) (k k' : Nat) :
    Chains (keyHV pkSeed) (pre pkSeed a16 kp k) (pre pkSeed a16 kp k') i (cv p skSeed pkSeed a16 kp k i)
      (cv p skSeed pkSeed a16 kp k' i) := by
  have h16 := a16_length hE.env
  have hpk : pkSeed.length = 16 := hE.env.pk_len.trans hn
  have hP : ∀ k, (pre pkSeed a16 kp k).length = 40 := fun k => by
    simp only [pre, List.length_append, hpk, h16, VG.Proof.SlhDsa.toByte_length]
  have s : ∀ k j, (cv p skSeed pkSeed a16 kp k i j).length = 16 → cv p skSeed pkSeed a16 kp k i (j + 1) =
      Thash4Sha2.thV (keyHV pkSeed) (msg (pre pkSeed a16 kp k) i j (cv p skSeed pkSeed a16 kp k i j)) := fun k j l => by
    have e := chainAt_succ (skSeed := skSeed) hz h16 (hE.env.pk_len) (kp + k) i j
    rw [famOf_sha2 hf, hn, msg_eq] at e
    refine e.trans ((sha2Th_blocks _ _ (by rw [msg_len (hP k) l]; decide)).trans ?_)
    rw [Thash4Sha2.thV]
  have l : ∀ k j, (cv p skSeed pkSeed a16 kp k i j).length = 16 := fun k j => by
    rw [← hn]; exact chain_length hz.n32 (prf_length hz.n32 _ _ _) _ _ _ _
  exact ⟨hP k, hP k', by have := hz.len; omega, l k, l k', fun j _ => s k j (l k j), fun j _ => s k' j (l k' j)⟩

/-- The step whose value is captured in lane `k`: none if its key pair is not `idx`. -/
abbrev tgt (kp idx k : Nat) (d : BitVec 64) : BitVec 32 := (if kp + k = idx then d else BitVec.allOnes 64).setWidth 32

/-- What `enter` leaves, from `s`. -/
structure Entered (S sig : Addr) (i k : Nat) (P P' : List Byte) (f f' : Nat → List Byte) (w w' : BitVec 32)
    (s t : State) : Prop where
  run : Run (keyHV pkSeed) P P' i f f' w w' (rv (bytesAt s.mem (sig + BitVec.ofNat 64 (i * 16)) 16)) 0 t
  x10 : t.gpr .x10 = BitVec.ofNat 64 15
  x0 : t.gpr .x0 = at' S (Layout.laneA k)
  x12 : t.gpr .x12 = at' S (Layout.laneA (k + 1))
  x3 : t.gpr .x3 = sig + BitVec.ofNat 64 (i * 16)
  gpr : ∀ r, r ∉ temps → t.gpr r = s.gpr r
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [⟨S, 96⟩] s.mem t.mem

/-- A lane's message, for the first shuffle and the first schedule words. -/
theorem lane_head {m : Mem} (henv : Env p m S pkSeed a16) (hn : p.n = 16) {κ c h : Nat} {M : List Byte}
    {k : Nat} (hk : k < 4) (hl : LaneA p m S k WOTS_HASH κ c h M) :
    let X := msg (pkSeed ++ (a16 ++ (toByte WOTS_HASH 4 ++ toByte κ 4))) c h M
    X.length = 64 ∧ Chunk (m.read (at' S (Layout.laneA k) + BitVec.ofNat 64 16) 16) X 16 ∧
      Chunk (m.read (at' S (Layout.laneA k) + BitVec.ofNat 64 32) 16) X 32 := by
  have e := laneA_msg henv hk hl
  rw [msg_eq, hn] at e
  have l : (msg (pkSeed ++ (a16 ++ (toByte WOTS_HASH 4 ++ toByte κ 4))) c h M).length = 64 := by rw [← e]; simp [bytesAt]
  exact ⟨l, chunk_read (by rw [l]; exact e) (by rw [l]; decide), chunk_read (by rw [l]; exact e) (by rw [l]; decide)⟩

theorem look_zero (x : BitVec 128) : vword (look x idx₁) 0 = 0 :=
  (vword_zero (y := 0) fun b hb => by
    rw [look_byte _ _ (by omega), idx₁_byte b (by omega), ite_eq_left (show b < 4 ∨ 6 ≤ b ∧ b < 8 from .inl hb),
      ite_eq_right (show ¬ 255 < 16 by decide)]
    simp [vbyte]).trans (by decide)

theorem enter_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (hf : p.family = .sha2) (hn : p.n = 16)
    {m₀ : Mem} {i k : Nat} (hi : i < p.len) (hk : k + 1 < 4) {s : State} (h : PairInv hE m₀ i k s) :
    WP isa (.block (enter k)) s (Entered (pkSeed := pkSeed) S sig i k (pre pkSeed a16 kp k) (pre pkSeed a16 kp (k + 1))
      (cv p skSeed pkSeed a16 kp k i) (cv p skSeed pkSeed a16 kp (k + 1) i)
      (tgt kp idx k ((σ.mem (at' S (Layout.oDigits + i))).setWidth 64))
      (tgt kp idx (k + 1) ((σ.mem (at' S (Layout.oDigits + i))).setWidth 64)) s) := by
  have c := chains_of (skSeed := skSeed) (kp := kp) hE hz hf hn hi k (k + 1)
  have hkp := hE.kp_lt hz
  have h35 : p.len = 35 := by rw [hz.len, hn]
  have hb := h.base
  have hlen := lenN hi
  rw [hn] at hlen
  have R : ∀ {o n : Nat}, o + n ≤ 65536 → InRegions (s.rd ++ s.wr) (at' S o) n := fun h => hE.inScr' hb.wr h
  have hS : InRegions (s.rd ++ s.wr) (sig + BitVec.ofNat 64 (i * 16)) 16 := by
    obtain ⟨r, hr, c⟩ := hE.inSig (o := i * 16) (n := 16) hb.wr (by rw [hn]; omega) (by decide)
    exact ⟨r, List.mem_append_right _ hr, c⟩
  obtain ⟨h₁, l₁⟩ := h.lanes k (by omega)
  obtain ⟨h₂, l₂⟩ := h.lanes (k + 1) hk
  rw [ite_eq_right (Nat.lt_irrefl _)] at l₁
  rw [ite_eq_right (show ¬ k + 1 < k by omega)] at l₂
  have m₁ := l₁.msg; have m₂ := l₂.msg
  simp only [la, hn] at m₁ m₂
  obtain ⟨z₁, a₁, b₁⟩ := lane_head (hb.env hz) hn (by omega) l₁
  obtain ⟨z₂, a₂, b₂⟩ := lane_head (hb.env hz) hn hk l₂
  have htab := (hb.env hz).tab
  rw [famOf_sha2 hf] at htab
  unfold enter
  refine pointers_ok hk (by omega) hE.idx32 hb.x19 hb.x20 h.x21 hb.x23 hb.x24
    (R (by rw [oDigits_eq]; omega)) fun a pa => ?_
  rw [hb.digit hz hi] at pa
  have sa := pa.scal
  have Ra : ∀ {x : Addr} {n : Nat}, InRegions (s.rd ++ s.wr) x n → InRegions (a.rd ++ a.wr) x n := fun h => by
    rw [sa.rd, sa.wr]; exact h
  have x19 : a.gpr .x19 = S := by rw [sa.gpr _ (by decide), hb.x19]
  refine WP.block_append (WP.mono (constants_ok (H := keyHV pkSeed) (by omega) x19 pa.x13 pa.x14 (Ra (R (by decide)))
    (Ra (R (by decide))) (by rw [pa.x3, show ∀ x : Addr, x + BitVec.ofNat 64 0 = x from fun _ => BitVec.add_zero _]; exact Ra hS)
    (by rw [sa.mem]; exact htab)) fun b ⟨kb, b29, b30, b31, b27, b28, b1, b26, b24⟩ => ?_)
  have Rb : ∀ {x : Addr} {n : Nat}, InRegions (s.rd ++ s.wr) x n → InRegions (b.rd ++ b.wr) x n := fun h => by
    rw [kb.rd, kb.wr]; exact Ra h
  have x0 : b.gpr .x0 = at' S (Layout.laneA k) := by rw [kb.gpr, pa.x0]
  have x12 : b.gpr .x12 = at' S (Layout.laneA (k + 1)) := by rw [kb.gpr, pa.x12]
  have mb : b.mem = s.mem := by rw [kb.mem, sa.mem]
  refine WP.block_append (WP.mono (head_ok rfl (by decide) (by decide) (by decide) b24 z₁
    (by rw [x0, ofNat_add']; exact Rb (R (by rw [laneA_eq]; omega))) (by rw [x0, ofNat_add']; exact Rb (R (by rw [laneA_eq]; omega)))
    (by rw [x0, mb]; exact a₁) (by rw [x0, mb]; exact b₁)) fun d ⟨kd, d4⟩ => ?_)
  refine WP.block_append (WP.mono (head_ok (s := d) rfl (by decide) (by decide) (by decide) (by rw [kd.v _ (by decide), b24]) z₂
    (by rw [kd.gpr, kd.rd, kd.wr, x12, ofNat_add']; exact Rb (R (by rw [laneA_eq]; omega)))
    (by rw [kd.gpr, kd.rd, kd.wr, x12, ofNat_add']; exact Rb (R (by rw [laneA_eq]; omega)))
    (by rw [kd.gpr, x12, kd.mem, mb]; exact a₂) (by rw [kd.gpr, x12, kd.mem, mb]; exact b₂)) fun e ⟨ke, e20⟩ => ?_)
  have ev : ∀ r, r ∉ [VReg.v4, .v5] → r ∉ [VReg.v20, .v21] → e.v r = b.v r := fun r h₁ h₂ => by rw [ke.v r h₂, kd.v r h₁]
  have eg : e.gpr = a.gpr := by rw [ke.gpr, kd.gpr, kb.gpr]
  have em : e.mem = s.mem := by rw [ke.mem, kd.mem, mb]
  have es : e.syms = a.syms := by rw [ke.syms, kd.syms, kb.syms]
  have er : e.rd = s.rd := by rw [ke.rd, kd.rd, kb.rd, sa.rd]
  have ew : e.wr = s.wr := by rw [ke.wr, kd.wr, kb.wr, sa.wr]
  have ep : e.sp = s.sp := by rw [ke.sp, kd.sp, kb.sp, sa.sp]
  have q₁ := quad₁ (j := 0) c.hP (c.len 0) c.hi (by decide)
  have q₂ := quad₁ (j := 0) c.hP' (c.len' 0) c.hi (by decide)
  refine WP.block_append (WP.mono (shared_ok (s := e) (H := keyHV pkSeed)
    (M := block (msg (pre pkSeed a16 kp k) i 0 (cv p skSeed pkSeed a16 kp k i 0)))
    (N := block (msg (pre pkSeed a16 kp (k + 1)) i 0 (cv p skSeed pkSeed a16 kp (k + 1) i 0)))
    (by rw [eg, es, pa.x9]) (fun q hq => by rw [eg, x19, ew]; exact hE.inScr hb.wr (by omega))
    (by rw [ev _ (by decide) (by decide), b28]) (by rw [ev _ (by decide) (by decide), b1])
    (by rw [ke.v _ (by decide), d4]; exact quad₀ c.hP (c.len 0) (c.len 0) 0)
    (by rw [e20]; exact quad₀ c.hP' (c.len' 0) (c.len' 0) 0)
    (by rw [ev _ (by decide) (by decide), b27]) q₁.symm q₂.symm (look_zero _) (look_zero _))
    fun g ⟨⟨gg, gp, gr, gw, gs⟩, gf, work, gv⟩ => ?_)
  rw [eg, x19, em] at gf
  have gx0 : g.gpr .x0 = at' S (Layout.laneA k) := by rw [gg, eg, pa.x0]
  have gx12 : g.gpr .x12 = at' S (Layout.laneA (k + 1)) := by rw [gg, eg, pa.x12]
  have keep : ∀ a, 96 ≤ a → a + 16 ≤ 65536 → bytesAt g.mem (at' S a) 16 = bytesAt s.mem (at' S a) 16 := fun a h₁ h₂ =>
    bytesAt_frame gf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint_base S h₁ (by omega)) (by decide)
  refine WP.mono (values_ok (by rw [gg, eg, gs, es, pa.x13])
    (by rw [gx0, gr, gw, er, ew, ofNat_add']; exact R (by rw [laneA_eq]; omega))
    (by rw [gx12, gr, gw, er, ew, ofNat_add']; exact R (by rw [laneA_eq]; omega)))
    fun t ⟨tg, t10, ⟨tp, tm, tr, tw, ts⟩, tv', t0, t16, t24, t25⟩ => ?_
  have tv'' : ∀ r ∈ [VReg.v26, .v27, .v28, .v29, .v30, .v31], t.v r = b.v r := fun r hr => by
    rw [tv' r (by revert r; decide), gv r hr, ev r (by revert r; decide) (by revert r; decide)]
  have tg' : ∀ r, r ≠ .x10 → t.gpr r = a.gpr r := fun r hr => by rw [tg r hr, gg, eg]
  have tsy : t.syms = a.syms := by rw [ts, gs, es]
  refine ⟨⟨⟨by rw [tg' _ (by decide), tsy, pa.x9], by rw [tg' _ (by decide), tsy, pa.x13], t24, t25⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    t10, by rw [tg' _ (by decide), pa.x0], by rw [tg' _ (by decide), pa.x12], by rw [tg' _ (by decide), pa.x3],
    fun r hr => by rw [tg' r (fun e => hr (e ▸ by decide)), sa.gpr r hr], by rw [tp, gp, ep], by rw [tr, gr, er],
    by rw [tw, gw, ew], by rw [tm]; exact gf⟩
  · have x : t.gpr .x19 = g.gpr .x19 := tg _ (by decide)
    exact ⟨by rw [tr, tw, x]; exact work.acc, by rw [tm, x]; exact work.a, by rw [tm, x]; exact work.b,
      by rw [tm, x]; exact work.c, by rw [tm, x]; exact work.d, by rw [tm, x]; exact work.e, by rw [tm, x]; exact work.f⟩
  · rw [t0, gx0, ofNat_add', keep _ (by rw [laneA_eq]; omega) (by rw [laneA_eq]; omega), ← m₁]
  · rw [t16, gx12, ofNat_add', keep _ (by rw [laneA_eq]; omega) (by rw [laneA_eq]; omega), ← m₂]
  · rw [tv'' _ (by decide), b26, pa.x3, sa.mem]; rfl
  · rw [tv'' _ (by decide), b27]
  · rw [tv'' _ (by decide), b28]
  · rw [tv'' _ (by decide), b29, pa.x4]
  · rw [tv'' _ (by decide), b30, pa.x5]
  · rw [tv'' _ (by decide), b31]

/-! ## The captured value -/

theorem tgt_eq {κ idx k d : Nat} {b : Byte} (h : b.toNat = d) :
    tgt κ idx k (b.setWidth 64) = if κ + k = idx then BitVec.ofNat 32 d else BitVec.allOnes 32 := by
  unfold tgt
  split
  · subst h; apply BitVec.eq_of_toNat_eq; simp
  · decide

theorem tgt_iff {P : Prop} [Decidable P] {d j : Nat} (hd : d < 16) (hj : j < 16) :
    (if P then BitVec.ofNat 32 d else BitVec.allOnes 32) = BitVec.ofNat 32 j ↔ P ∧ d = j := by
  have a : ∀ d < 16, ∀ j < 16, (BitVec.ofNat 32 d = BitVec.ofNat 32 j ↔ d = j) := by decide
  have b : ∀ j < 16, BitVec.allOnes 32 ≠ BitVec.ofNat 32 j := by decide
  by_cases h : P
  · simp only [h, ite_true, true_and, a d hd j hj]
  · simp only [h, ite_false, false_and, iff_false]; exact b j hj

theorem sel_eq {P P' : Prop} [Decidable P] [Decidable P'] {d : Nat} (hd : d < 16) {f f' : Nat → List Byte} {E : BitVec 128} :
    ∀ n ≤ 16, sel (if P then BitVec.ofNat 32 d else BitVec.allOnes 32) (if P' then BitVec.ofNat 32 d else BitVec.allOnes 32)
      f f' E n = if P' ∧ d < n then rv (f' d) else if P ∧ d < n then rv (f d) else E
  | 0, _ => by simp [sel]
  | n + 1, hn => by
    simp only [sel, tgt_iff hd (show n < 16 by omega), sel_eq hd n (by omega)]
    by_cases e : d = n
    · subst e; by_cases h' : P' <;> by_cases h : P <;> simp [h, h']
    · have x : d < n + 1 ↔ d < n := by omega
      simp only [e, and_false, ite_false, x]

theorem leave_ok {s : State} {H : HashValue} {P P' : List Byte} {i : Nat} {f f' : Nat → List Byte} {w w' : BitVec 32}
    {E : BitVec 128} (r : Run H P P' i f f' w w' E 15 s) {a b d : Addr} (h3 : s.gpr .x3 = a)
    (h0 : s.gpr .x0 + BitVec.ofNat 64 48 = b) (h12 : s.gpr .x12 + BitVec.ofNat 64 48 = d)
    (i₁ : InRegions s.wr a 16) (i₂ : InRegions s.wr b 16) (i₃ : InRegions s.wr d 16) :
    WP isa (.block leave) s fun t => (t.gpr = s.gpr ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      t.mem = ((s.mem.write a 16 (VRevOp.rev32b.eval (sel w w' f f' E 16))).write b 16
        (VRevOp.rev32b.eval (rv (f 15)))).write d 16 (VRevOp.rev32b.eval (rv (f' 15))) := by
  refine WP.block_append (WP.mono (capture_ok r.v29 r.v30 r.v31) fun t ⟨k, c⟩ => ?_)
  have c : t.v .v26 = sel w w' f f' E 16 := c.trans (by rw [r.v16, r.v0, r.v26]; rfl)
  have v0 := (k.v .v0 (by decide)).trans r.v0
  have v16 := (k.v .v16 (by decide)).trans r.v16
  have z : ∀ x : Addr, x + BitVec.ofNat 64 0 = x := fun _ => BitVec.add_zero _
  have g := k.gpr
  have w := k.wr
  apply WP.of_runBlock
  simp -implicitDefEqProofs only [runBlock_cons, runStep_some, runBlock_nil, exec_vop, VOp.eval, RegUpd.v_setV, Option.map_some,
    exec_strq (show 0 % 16 = 0 ∧ 0 < 65536 by decide), exec_strq (show 48 % 16 = 0 ∧ 48 < 65536 by decide),
    reduceCtorEq, ↓reduceIte, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV,
    g, w, k.mem, k.sp, k.rd, h3, h0, h12, z, i₁, i₂, i₃, c, v0, v16, eq_self, Option.some.injEq, exists_eq_left', and_self]

theorem kv_body : (body ++ [Instr.subImm .x .x10 .x10 1]).all keepsV = true := by decide +kernel
theorem kv_enter : ∀ k < 4, (enter k).all keepsV = true := by decide +kernel
theorem kv_leave : leave.all keepsV = true := by decide +kernel

/-- The 15 steps. -/
theorem loop_ok {H : HashValue} {P P' : List Byte} {i : Nat} {f f' : Nat → List Byte} {w w' : BitVec 32} {E : BitVec 128}
    (c : Chains H P P' i f f') {s : State} (r : Run H P P' i f f' w w' E 0 s) (h : s.gpr .x10 = BitVec.ofNat 64 15) :
    WP isa (.loop (.block (body ++ ([.subImm .x .x10 .x10 1] : List Instr))) (.nonzero .x .x10)) s fun t => Run H P P' i f f' w w' E 15 t ∧
      (∀ r, r ≠ .x10 → t.gpr r = s.gpr r) ∧ (t.sp = s.sp ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      ∀ r ∈ preservedV, t.v r = s.v r := by
  refine Thash4Sha2.count_loop .x10 (by decide) (by decide) (P := fun j t => Run H P P' i f f' w w' E j t ∧
      (∀ r, r ≠ .x10 → t.gpr r = s.gpr r) ∧ (t.sp = s.sp ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      ∀ r ∈ preservedV, t.v r = s.v r) (fun j hj t ⟨rt, g, ⟨p₁, p₂, p₃, p₄⟩, v⟩ hc => ?_)
    ⟨r, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ h
  refine body_ok c hj rt fun u ru su =>
    WP.cons (s' := u.write .x .x10 (u.gpr .x10 - BitVec.ofNat 64 1)) (exec_subImm_x (by decide)) (WP.block_nil ?_)
  have gu : ∀ r, r ≠ .x10 → (u.write .x .x10 (u.gpr .x10 - BitVec.ofNat 64 1)).gpr r = u.gpr r := fun r h =>
    RegUpd.gpr_write_of_ne _ _ _ h
  refine ⟨⟨⟨⟨by rw [gu _ (by decide)]; exact ru.tabs.x9, by rw [gu _ (by decide)]; exact ru.tabs.x13, ru.tabs.v24, ru.tabs.v25⟩,
      ⟨by rw [gu _ (by decide)]; exact ru.work.acc, by rw [gu _ (by decide)]; exact ru.work.a, by rw [gu _ (by decide)]; exact ru.work.b,
        by rw [gu _ (by decide)]; exact ru.work.c, by rw [gu _ (by decide)]; exact ru.work.d, by rw [gu _ (by decide)]; exact ru.work.e,
        by rw [gu _ (by decide)]; exact ru.work.f⟩,
      ru.v0, ru.v16, ru.v26, ru.v27, ru.v28, ru.v29, ru.v30, ru.v31⟩,
    fun r h => by rw [gu r h, su.gpr, g r h], ⟨su.sp.trans p₁, su.mem.trans p₂, su.rd.trans p₃, su.wr.trans p₄⟩,
    fun r hr => (su.v r (by revert r; decide)).trans (v r hr)⟩, ?_⟩
  rw [RegUpd.gpr_write_self, su.gpr, hc]
  exact (by decide : ∀ j < 15, BitVec.setWidth 64 (BitVec.ofNat 64 (15 - j) - 1#64) = BitVec.ofNat 64 (15 - (j + 1))) j hj

theorem pair_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (hf : p.family = .sha2) (hn : p.n = 16)
    {m₀ : Mem} {i k : Nat} (hi : i < p.len) (hk : k + 1 < 4) {s : State} (h : PairInv hE m₀ i k s) :
    WP isa (pair k) s (PairInv hE m₀ i (k + 2)) := by
  have c := chains_of (skSeed := skSeed) (kp := kp) hE hz hf hn hi k (k + 1)
  have hb := h.base
  have hd := hE.dig i hi
  have hlen := lenN hi
  rw [hn] at hlen
  refine WP.seq (wp_vk (kv_enter k (by omega)) (WP.mono (enter_ok hE hz hf hn hi hk h) fun e E ve => ?_))
  refine WP.seq (WP.mono (loop_ok c E.run E.x10) fun l ⟨rl, gl, ⟨pl, ml, dl, wl⟩, vl⟩ => ?_)
  have ab : (σ.mem (at' S (Layout.oDigits + i))).toNat = digitAt σ.mem S i := rfl
  rw [tgt_eq ab, tgt_eq ab] at rl
  have o₁ : at' S (Layout.laneA k) + BitVec.ofNat 64 48 = at' S (Layout.laneA k + 48) := ofNat_add' _ _ _
  have o₂ : at' S (Layout.laneA (k + 1)) + BitVec.ofNat 64 48 = at' S (Layout.laneA (k + 1) + 48) := ofNat_add' _ _ _
  have wr : l.wr = s.wr := by rw [wl, E.wr]
  refine wp_vk kv_leave (WP.mono (leave_ok (a := sig + BitVec.ofNat 64 (i * 16)) (b := at' S (Layout.laneA k + 48))
      (d := at' S (Layout.laneA (k + 1) + 48)) rl (by rw [gl _ (by decide), E.x3]) (by rw [gl _ (by decide), E.x0, o₁])
    (by rw [gl _ (by decide), E.x12, o₂]) (by rw [wr]; exact hE.inSig hb.wr (by rw [hn]; exact hlen) (by decide))
    (by rw [wr]; exact hE.inScr hb.wr (by rw [laneA_eq]; omega)) (by rw [wr]; exact hE.inScr hb.wr (by rw [laneA_eq]; omega)))
    fun t ⟨⟨gt, pt, dt, wt⟩, mt⟩ vt => ?_)
  -- The captured value.
  obtain ⟨X, hX, lX, eX⟩ : ∃ X : List Byte, sel (if kp + k = idx then BitVec.ofNat 32 (digitAt σ.mem S i) else BitVec.allOnes 32)
      (if kp + (k + 1) = idx then BitVec.ofNat 32 (digitAt σ.mem S i) else BitVec.allOnes 32)
      (cv p skSeed pkSeed a16 kp k i) (cv p skSeed pkSeed a16 kp (k + 1) i)
      (rv (bytesAt s.mem (sig + BitVec.ofNat 64 (i * 16)) 16)) 16 = rv X ∧ X.length = 16 ∧
      X = if kp ≤ idx ∧ idx < kp + (k + 2) then wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p m₀ sig i := by
    rw [sel_eq hd 16 (Nat.le_refl _)]
    have g := h.sigc
    simp only [sigC, hn] at g
    by_cases h₁ : kp + (k + 1) = idx
    · subst h₁
      exact ⟨_, ite_eq_left ⟨rfl, hd⟩, c.len' _, (ite_eq_left (by omega)).symm⟩
    · rw [ite_eq_right (fun x => h₁ x.1)]
      by_cases h₂ : kp + k = idx
      · subst h₂
        exact ⟨_, ite_eq_left ⟨rfl, hd⟩, c.len _, (ite_eq_left (by omega)).symm⟩
      · rw [ite_eq_right (fun x => h₂ x.1)]
        refine ⟨_, rfl, by simp [bytesAt], ?_⟩
        rw [g]
        simp only [sigC, hn, show (kp ≤ idx ∧ idx < kp + k) ↔ (kp ≤ idx ∧ idx < kp + (k + 2)) by omega]
  rw [hX, ml] at mt
  -- What changes.
  have dL : Region.Disjoint ⟨at' S (Layout.laneA k + 48), 16⟩ ⟨at' S (Layout.laneA (k + 1) + 48), 16⟩ :=
    Entry.dscr (by rw [laneA_eq, laneA_eq]; omega) (by rw [laneA_eq]; omega) (by rw [laneA_eq]; omega)
  have dG : ∀ j < 4, Region.Disjoint ⟨sig + BitVec.ofNat 64 (i * 16), 16⟩ ⟨at' S (Layout.laneA j + 48), 16⟩ := fun j hj =>
    hE.dsig (by rw [hn]; exact hlen) (by rw [laneA_eq, oSigTmp_eq]; omega)
  have one : ∀ {m : Mem} {a b : Addr} (v : BitVec (8 * 16)), Region.Disjoint ⟨a, 16⟩ ⟨b, 16⟩ →
      bytesAt (m.write b 16 v) a 16 = bytesAt m a 16 := fun v h =>
    bytesAt_frame (frame_write _ _ v (by decide)) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact h) (by decide)
  have F : Frame [⟨S, 96⟩, ⟨sig + BitVec.ofNat 64 (i * 16), 16⟩, ⟨at' S (Layout.laneA k + 48), 16⟩,
      ⟨at' S (Layout.laneA (k + 1) + 48), 16⟩] s.mem t.mem := by
    rw [mt]
    exact (((E.frame.mono (by simp)).trans ((frame_write _ _ _ (by decide)).mono (by simp))).trans
      ((frame_write _ _ _ (by decide)).mono (by simp))).trans ((frame_write _ _ _ (by decide)).mono (by simp))
  have g₀ : ∀ r, r ∉ temps → t.gpr r = s.gpr r := fun r hr => by
    rw [gt, gl r (fun e => hr (e ▸ by decide)), E.gpr r hr]
  have F4 : ∀ {Pr : Region → Prop}, Pr ⟨S, 96⟩ → Pr ⟨sig + BitVec.ofNat 64 (i * 16), 16⟩ →
      (∀ j < 4, Pr ⟨at' S (Layout.laneA j + 48), 16⟩) → ∀ r ∈ [(⟨S, 96⟩ : Region), ⟨sig + BitVec.ofNat 64 (i * 16), 16⟩,
      ⟨at' S (Layout.laneA k + 48), 16⟩, ⟨at' S (Layout.laneA (k + 1) + 48), 16⟩], Pr r := fun a b d r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact a
    · exact b
    · exact d k (by omega)
    · exact d (k + 1) hk
  have sub : ∀ j, Region.Sub ⟨at' S (Layout.laneA j + 48), 16⟩ (laneR p S j) := fun j => by
    have := la_sub (p := p) (S := S) (k := j) (o := 32) (l := 16) (by decide) (by omega)
    rwa [hn] at this
  have keepL : ∀ j < 4, ∀ o l, 16 ≤ o → (o + l ≤ 32 ∨ o + l ≤ 48 ∧ j ≠ k ∧ j ≠ k + 1) → la p t.mem S j o l = la p s.mem S j o l :=
    fun j hj o l h₁ h₂ => bytesAt_frame F (fun r hr => by
      have a : Region.Disjoint ⟨at' S (Layout.laneA j + p.n + o), l⟩ ⟨S, 96⟩ :=
        Offset.disjoint_base S (by rw [laneA_eq]; omega) (by rw [laneA_eq]; omega)
      have b : Region.Disjoint ⟨at' S (Layout.laneA j + p.n + o), l⟩ ⟨sig + BitVec.ofNat 64 (i * 16), 16⟩ :=
        (hE.dsig (by rw [hn]; exact hlen) (by rw [laneA_eq, oSigTmp_eq]; omega)).symm
      have d : ∀ x < 4, (x = k ∨ x = k + 1) → Region.Disjoint ⟨at' S (Layout.laneA j + p.n + o), l⟩ ⟨at' S (Layout.laneA x + 48), 16⟩ :=
        fun x hx hx' => Entry.dscr (by rw [laneA_eq, laneA_eq, hn]; omega) (by rw [laneA_eq]; omega) (by rw [laneA_eq]; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact a
      · exact b
      · exact d k (by omega) (.inl rfl)
      · exact d (k + 1) hk (.inr rfl)) (by omega)
  have M₁ : la p t.mem S k 32 p.n = cv p skSeed pkSeed a16 kp k i 15 := by
    simp only [la, hn]
    rw [mt, Nat.add_assoc, one _ dL, bytes_rv _ _ (c.len 15)]
  have M₂ : la p t.mem S (k + 1) 32 p.n = cv p skSeed pkSeed a16 kp (k + 1) i 15 := by
    simp only [la, hn]
    rw [mt, Nat.add_assoc, bytes_rv _ _ (c.len' 15)]
  refine ⟨hb.ofFrame (by rw [dt, dl, E.rd]) (by rw [wt, wr]) (by rw [pt, pl, E.sp])
      (fun g hg => g₀ g (by revert g; decide)) F (F4 ?_ ?_ ?_) (F4 ?_ ?_ ?_),
    VK.trans vt (VK.trans (fun r hr => by rw [vl r hr]) (VK.trans ve h.vk)), by rw [g₀ _ (by decide), h.x21], fun j hj => ?_,
    h.fr.trans (F.sub (F4 ?_ ?_ ?_)), ?_⟩
  · exact ⟨_, work_mem S sig kp _, Region.sub_prefix (by decide)⟩
  · exact ⟨_, sig_mem S sig kp _, Offset.sub_base _ (by rw [hn]; exact hlen)⟩
  · intro j hj
    obtain ⟨R, hR, hs⟩ := laneR_tail hz hj S sig kp σ.sp
    exact ⟨R, hR, fun x hx => hs x (sub j x hx)⟩
  · exact (Offset.base_disjoint S (by decide) (by decide)).symm
  · exact (hE.dsig (by rw [hn]; exact hlen) (by decide)).symm
  · exact fun j hj => (laneR_save hz hj S).sub_right (sub j)
  · obtain ⟨h', l'⟩ := h.lanes j hj
    refine ⟨h', (keepL j hj 16 4 (by decide) (.inl (by decide))).trans l'.f16, (keepL j hj 20 4 (by decide) (.inl (by decide))).trans l'.f20,
      (keepL j hj 24 4 (by decide) (.inl (by decide))).trans l'.f24, (keepL j hj 28 4 (by decide) (.inl (by decide))).trans l'.f28, ?_⟩
    by_cases h₁ : j = k
    · subst h₁; rw [ite_eq_left (by omega)]; exact M₁
    · by_cases h₂ : j = k + 1
      · subst h₂; rw [ite_eq_left (by omega)]; exact M₂
      · rw [keepL j hj 32 p.n (by decide) (.inr ⟨by omega, h₁, h₂⟩), l'.msg]
        simp only [show j < k ↔ j < k + 2 by omega]
  · exact ⟨⟨S, workUsed⟩, by simp [AZ], Region.sub_prefix (by decide)⟩
  · exact ⟨⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩, by simp [AZ], by rw [hn]; exact fun _ h => h⟩
  · exact fun j hj => ⟨_, laneR_AZ hj S sig i _, sub j⟩
  · simp only [sigC, hn]
    rw [mt, one _ (dG (k + 1) hk), one _ (dG k (by omega)), bytes_rv _ _ lX, eX]
    simp only [sigC, hn]

/-- The steps of the chains `i` of the four lanes do what `Wots.genSteps` does. -/
theorem steps_ok {p : Params} (hz : Sz p) (hf : p.family = .sha2) (hn : p.n = 16) : StepsOk p steps := by
  intro σ S sig kp idx pkSeed a16 skSeed hE m₀ i hi t h
  refine WP.seq (WP.mono (pair_ok hE hz hf hn hi (k := 0) (by decide) ⟨h.base, h.vk, h.x21, fun k hk => h.lanes k hk, h.fr, ?_⟩)
    fun u hu => WP.mono (pair_ok hE hz hf hn hi (k := 2) (by decide) hu) fun v hv => ?_)
  · rw [h.sigc, ite_eq_right (fun x => Nat.not_lt_zero _ x.2), ite_eq_right (by omega)]
  · refine ⟨hv.base, hv.vk, hv.x21, fun k hk => ?_, hv.fr, hv.sigc⟩
    obtain ⟨_, l⟩ := hv.lanes k hk
    exact ⟨l.f20, by rw [l.msg, ite_eq_left (by omega)]⟩

end VG.Proof.SlhDsa.AArch64.WotsSha2
