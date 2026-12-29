module

-- separate module: the two-block SHA-2 fast path has its own compression loop and memory invariants

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2Pair
public import VerifiedGarbage.Proof.Sha256.AArch64.Sha2.Compress
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Build
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Correct
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MdStream.AArch64.Common
import VerifiedGarbage.Proof.MdStream.Spec
import VerifiedGarbage.Proof.MlKem.AArch64.Vec

/-!
# Short SLH-DSA hashes in pairs on AArch64

The four message registers per lane turn once every sixteen rounds.
`Inputs` relates them to the next four schedule vectors for each block.
`Progress` tracks the completed outputs and the original bytes of unread
lanes. The two seed vectors are loaded once before either pair writes, so
the proof needs no separation between the seed table and those outputs.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sha2Pair

/-! ## Two SHA-256 states through one turn of their message registers -/

section

open VG VG.AArch64 VG.Impl.SlhDsa.AArch64.Sha2Pair
open VG.Proof.Sha256.AArch64.Sha2
open VG.Spec.Sha256 (HashValue Block K W)

def keepV : List VReg := [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v24, .v25, .v26, .v27, .v28, .v29]

structure Keep (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  syms : t.syms = s.syms
  v : ∀ r ∈ keepV, t.v r = s.v r

theorem Keep.iff {s t : State} :
    Keep s t ↔
      t.gpr = s.gpr ∧
      t.sp = s.sp ∧
      t.mem = s.mem ∧
      t.rd = s.rd ∧
      t.wr = s.wr ∧
      t.syms = s.syms ∧
      ∀ r ∈ keepV, t.v r = s.v r := by
  constructor <;> rintro ⟨p0, p1, p2, p3, p4, p5, p6⟩ <;> exact ⟨p0, p1, p2, p3, p4, p5, p6⟩

theorem Keep.trans {s t u : State} (h : Keep s t) (g : Keep t u) : Keep s u :=
  ⟨g.gpr.trans h.gpr, g.sp.trans h.sp, g.mem.trans h.mem, g.rd.trans h.rd, g.wr.trans h.wr,
    g.syms.trans h.syms, fun r hr => (g.v r hr).trans (h.v r hr)⟩

structure Inputs (H : HashValue) (M N : Block) (i : Nat) (a b c d e f g h : VReg) (s : State) : Prop where
  u : s.v .v0 = abcd (Spec.Sha256.rounds H M (4 * i))
  v : s.v .v1 = efgh (Spec.Sha256.rounds H M (4 * i))
  x : s.v .v16 = abcd (Spec.Sha256.rounds H N (4 * i))
  y : s.v .v17 = efgh (Spec.Sha256.rounds H N (4 * i))
  m0 : s.v a = quad M i
  m1 : s.v b = quad M (i + 1)
  m2 : s.v c = quad M (i + 2)
  m3 : s.v d = quad M (i + 3)
  n0 : s.v e = quad N i
  n1 : s.v f = quad N (i + 1)
  n2 : s.v g = quad N (i + 2)
  n3 : s.v h = quad N (i + 3)

theorem Inputs.iff {H : HashValue} {M N : Block} {i : Nat} {a b c d e f g h : VReg} {s : State} :
    Inputs H M N i a b c d e f g h s ↔
      s.v .v0 = abcd (Spec.Sha256.rounds H M (4 * i)) ∧
      s.v .v1 = efgh (Spec.Sha256.rounds H M (4 * i)) ∧
      s.v .v16 = abcd (Spec.Sha256.rounds H N (4 * i)) ∧
      s.v .v17 = efgh (Spec.Sha256.rounds H N (4 * i)) ∧
      s.v a = quad M i ∧
      s.v b = quad M (i + 1) ∧
      s.v c = quad M (i + 2) ∧
      s.v d = quad M (i + 3) ∧
      s.v e = quad N i ∧
      s.v f = quad N (i + 1) ∧
      s.v g = quad N (i + 2) ∧
      s.v h = quad N (i + 3) := by
  constructor <;> rintro ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ <;> exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩

theorem four (H : HashValue) (M : Block) (i : Nat) (part : Bool) :
    sha256Hash (abcd (Spec.Sha256.rounds H M (4 * i))) (efgh (Spec.Sha256.rounds H M (4 * i)))
      (VArr.s4.map2 (fun _ x y => x + y) (kQuad i) (quad M i)) part =
      if part then abcd (Spec.Sha256.rounds H M (4 * (i + 1))) else efgh (Spec.Sha256.rounds H M (4 * (i + 1))) := by
  rw [rounds_four]
  exact hash_eq _ _ (K (4 * i)) (W M (4 * i)) (K (4 * i + 1)) (W M (4 * i + 1))
    (K (4 * i + 2)) (W M (4 * i + 2)) (K (4 * i + 3)) (W M (4 * i + 3))
    (kq_quad i M (by decide)) (kq_quad i M (by decide)) (kq_quad i M (by decide)) (kq_quad i M (by decide)) part

def scratch : List VReg := [.v0, .v1, .v2, .v3, .v16, .v17, .v18, .v19]

theorem sym_v (s : State) (r : VReg) (v : BitVec 128) : (s.setV r v).syms = s.syms := rfl

theorem step_ok {H : HashValue} {M N : Block} {i : Nat} {s : State}
    {k a b c d e f g h : VReg} (q : Inputs H M N i a b c d e f g h s) (hk : s.v k = kQuad i)
    (safe : ∀ r ∈ [k, a, b, c, d, e, f, g, h], r ∉ scratch)
    (distinct : ∀ r ∈ [b, c, d, f, g, h], r ≠ a ∧ r ≠ e)
    (sep : a ≠ e) (ha : a ∉ keepV) (he : e ∉ keepV) :
    WP isa (step k a b c d e f g h) s fun t => Inputs H M N (i + 1) b c d a f g h e t ∧ Keep s t := by
  have free : ∀ r ∈ keepV, r ∉ scratch := by decide
  have safeA := safe a (by simp)
  have safeE := safe e (by simp)
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or, forall_eq_or_imp, forall_eq] at safe distinct
  obtain ⟨sa, sb, sc, sd, se, sf, sg, sh, si⟩ := safe
  obtain ⟨db, dc, dd, df, dg, dh⟩ := distinct
  have ea : e ≠ a := Ne.symm sep
  have rev : ∀ r ∈ scratch, r ≠ a ∧ r ≠ e := by
    intro r hr
    exact ⟨fun h => safeA (h ▸ hr), fun h => safeE (h ▸ hr)⟩
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at rev
  apply WP.of_runBlock
  simp only [Impl.SlhDsa.AArch64.Sha2Pair.hash, List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte, and_self, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    sa, sb, sc, sd, se, sf, sg, sh, si, db, dc, dd, df, dg, dh, sep, ea, rev,
    q.u, q.v, q.x, q.y, q.m0, q.m1, q.m2, q.m3, q.n0, q.n1, q.n2, q.n3, hk, four, schedule_eq,
    Inputs.iff, Keep.iff, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV,
    sym_v, true_and]
  intro r hr
  have hr' := free r hr
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
  simp only [hr', show r ≠ a from fun eq => ha (eq ▸ hr), show r ≠ e from fun eq => he (eq ▸ hr), ite_false]

abbrev Aligned (H : HashValue) (M N : Block) (i : Nat) (s : State) :=
  Inputs H M N i .v4 .v5 .v6 .v7 .v20 .v21 .v22 .v23 s

structure Constants (i : Nat) (s : State) : Prop where
  k0 : s.v .v24 = kQuad i
  k1 : s.v .v25 = kQuad (i + 1)
  k2 : s.v .v26 = kQuad (i + 2)
  k3 : s.v .v27 = kQuad (i + 3)

theorem groups_ok {H : HashValue} {M N : Block} {i : Nat} {s : State}
    (q : Aligned H M N i s) (k : Constants i s) :
    WP isa groups s fun t => Aligned H M N (i + 4) t ∧ Keep s t := by
  unfold groups
  refine WP.seq (WP.mono (step_ok q k.k0 (by decide) (by decide) (by decide) (by decide) (by decide))
    fun t₁ ⟨q₁, f₁⟩ => ?_)
  refine WP.seq (WP.mono (step_ok q₁ ((f₁.v .v25 (by decide)).trans k.k1)
    (by decide) (by decide) (by decide) (by decide) (by decide)) fun t₂ ⟨q₂, f₂⟩ => ?_)
  have f₁₂ := f₁.trans f₂
  refine WP.seq (WP.mono (step_ok q₂ ((f₁₂.v .v26 (by decide)).trans k.k2)
    (by decide) (by decide) (by decide) (by decide) (by decide)) fun t₃ ⟨q₃, f₃⟩ => ?_)
  have f₁₃ := f₁₂.trans f₃
  exact WP.mono (step_ok q₃ ((f₁₃.v .v27 (by decide)).trans k.k3)
    (by decide) (by decide) (by decide) (by decide) (by decide)) fun t₄ ⟨q₄, f₄⟩ => ⟨q₄, f₁₃.trans f₄⟩

/-- Only the two low halves are consumed by the feed-forward. -/
def Truncated (H : HashValue) (M N : Block) (s : State) : Prop :=
  s.v .v0 = abcd (Spec.Sha256.rounds H M 64) ∧ s.v .v16 = abcd (Spec.Sha256.rounds H N 64)

theorem lastGroups_ok {H : HashValue} {M N : Block} {s : State}
    (q : Aligned H M N 12 s) (k : Constants 12 s) :
    WP isa lastGroups s fun t => Truncated H M N t ∧ Keep s t := by
  have free : ∀ r ∈ keepV, r ∉ scratch := by decide
  apply WP.of_runBlock
  simp only [Impl.SlhDsa.AArch64.Sha2Pair.hash, List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte, and_self, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    q.u, q.v, q.x, q.y, q.m0, q.m1, q.m2, q.m3, q.n0, q.n1, q.n2, q.n3, k.k0, k.k1, k.k2, k.k3, four,
    Truncated, Keep.iff, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV,
    sym_v, true_and]
  intro r hr
  have hr' := free r hr
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
  simp only [hr', ite_false]

end

/-! ## Four passes over the message registers of two SHA-256 hashes -/

section

open VG VG.AArch64 VG.Impl.SlhDsa.AArch64.Sha2Pair
open VG.Impl.Sha256.AArch64.Sha2 (kName kTable)
open VG.Proof.Sha256.AArch64.Sha2
open VG.Spec.Sha256 (HashValue Block)
open VG.Proof.Sha3.AArch64 (Upd WP.cons wp_subImm eval_nonzero)

def held : List VReg := [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v28, .v29]

structure Pass (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x10 → r ≠ .x14 → t.gpr r = s.gpr r
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  v : ∀ r ∈ held, t.v r = s.v r

theorem Pass.refl (s : State) : Pass s s := ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Pass.upd {s t u : State} (h : Pass s t) {r : Reg} {v : BitVec 64} (e : Upd t u r v)
    (hr : r = .x10 ∨ r = .x14) : Pass s u := by
  refine ⟨fun a b c => (e.other a ?_).trans (h.gpr a b c), e.sp.trans h.sp, e.mem.trans h.mem,
    e.rd.trans h.rd, e.wr.trans h.wr, fun a b => by rw [e.vec, h.v a b]⟩
  rcases hr with rfl | rfl <;> with_reducible assumption

theorem Pass.keep {s t u : State} (h : Pass s t) (f : Keep t u) : Pass s u :=
  ⟨fun r a b => by rw [f.gpr, h.gpr _ a b], f.sp.trans h.sp, f.mem.trans h.mem, f.rd.trans h.rd,
    f.wr.trans h.wr, fun r hr => (f.v r (by revert r; decide)).trans (h.v r hr)⟩

theorem Aligned.vec {H : HashValue} {M N : Block} {i : Nat} {s t : State}
    (h : Aligned H M N i s) (e : t.v = s.v) : Aligned H M N i t := by
  simpa only [Aligned, Inputs.iff, e] using h

theorem ldK (r : VReg) {j : Nat} (hj : j < 16) {s : State} (h9 : s.gpr .x9 = s.syms kName) :
    exec (.ldrqTbl r .x9 (16 * j) kName kTable) s = some (s.setV r (kQuad j)) := by
  have hc : s.gpr .x9 = s.syms kName ∧ 16 * j % 16 = 0 ∧ 16 * j < 65536 ∧ 16 * j / 8 + 2 ≤ kTable.length :=
    ⟨h9, by omega, by omega, by rw [kTable_length]; omega⟩
  simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true hc), kTable_quad j hj]

variable {H : HashValue} {M N : Block} {s₀ s : State} {i : Nat}

structure Ready (H : HashValue) (M N : Block) (s₀ : State) (i : Nat) (s : State) : Prop where
  pass : Pass s₀ s
  input : Aligned H M N (4 * i) s
  cnt : s.gpr .x10 = BitVec.ofNat 64 (3 - i)
  table : s.gpr .x9 = s.syms kName

def Loaded (H : HashValue) (M N : Block) (s₀ : State) (i : Nat) (t : State) : Prop :=
  Ready H M N s₀ i t ∧ Constants (4 * i) t

theorem load_ok (q : Ready H M N s₀ i s) (hi : i < 4) :
    WP isa (loadK i) s (Loaded H M N s₀ i) := by
  unfold loadK
  rw [show 64 * i + 48 = 16 * (4 * i + 3) by omega, show 64 * i + 32 = 16 * (4 * i + 2) by omega,
    show 64 * i + 16 = 16 * (4 * i + 1) by omega, show 64 * i = 16 * (4 * i) by omega]
  refine WP.cons (ldK _ (by omega) q.table) (WP.cons (ldK _ (by omega) q.table)
    (WP.cons (ldK _ (by omega) q.table) (WP.cons (ldK _ (by omega) q.table) (WP.block_nil ?_))))
  refine ⟨⟨⟨q.pass.gpr, q.pass.sp, q.pass.mem, q.pass.rd, q.pass.wr, fun r hr => ?_⟩,
    ?_, q.cnt, q.table⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  · have e : r ≠ .v24 ∧ r ≠ .v25 ∧ r ≠ .v26 ∧ r ≠ .v27 := by revert r; decide
    simp only [RegUpd.v_setV, e, ite_false, q.pass.v r hr]
  · simpa only [Aligned, Inputs.iff, RegUpd.v_setV, reduceCtorEq, ↓reduceIte] using q.input

theorem choose_ok (q : Ready H M N s₀ i s) (hi : i < 4) {j : Nat} (hj : j ≤ i) {next : Prog isa}
    (k : ∀ t, Ready H M N s₀ i t → j + 1 ≤ i → WP isa next t (Loaded H M N s₀ i)) :
    WP isa (chooseK j next) s (Loaded H M N s₀ i) := by
  unfold chooseK
  refine WP.seq (WP.mono_syms (Q := fun t => Upd s t .x14 (s.gpr .x10 - BitVec.ofNat 64 (3 - j)))
    (wp_subImm (by omega) fun _ h => WP.block_nil h) fun t u sy => ?_)
  have h : Ready H M N s₀ i t :=
    ⟨q.pass.upd u (.inr rfl), Aligned.vec q.input u.vec, (u.other _ (by decide)).trans q.cnt,
      by rw [u.other _ (by decide), q.table, sy]⟩
  have ev : isa.eval (.nonzero .x .x14) t = some (decide (j ≠ i)) := by
    rw [show isa.eval (.nonzero .x .x14) t = _ from eval_nonzero t .x14, u.gpr, q.cnt]
    have e : ∀ a < 4, ∀ b ≤ a, (BitVec.ofNat 64 (3 - a) - BitVec.ofNat 64 (3 - b) != 0) = decide (b ≠ a) := by decide
    rw [e i hi j hj]
  refine WP.ite _ ev (fun ne => k t h ?_) (fun eq => ?_)
  · have := of_decide_eq_true ne; omega
  · have : j = i := by simpa using eq
    subst j; exact load_ok h hi

theorem constants_ok (q : Ready H M N s₀ i s) (hi : i < 3) :
    WP isa constants s (Loaded H M N s₀ i) := by
  unfold constants
  refine choose_ok q (by omega) (Nat.zero_le _) fun _ q₁ j₁ => choose_ok q₁ (by omega) j₁ fun _ q₂ j₂ => ?_
  rw [show 2 = i by omega]
  exact load_ok q₂ (by omega)

theorem rounds_ok (q : Aligned H M N 0 s) (h9 : s.gpr .x9 = s.syms kName) (hx : s.gpr .x10 = 3) :
    WP isa rounds s fun t => Pass s t ∧ Truncated H M N t := by
  unfold rounds
  refine WP.seq (WP.mono (Thash4Sha2.count_loop .x10 (N := 3) (by decide) (by decide)
    (P := fun i t => Ready H M N s i t)
    ?_ ⟨Pass.refl s, q, hx, h9⟩ hx) fun t r => ?_)
  case refine_2 =>
    exact WP.seq (WP.mono (load_ok r (by decide)) fun u ⟨ru, ku⟩ =>
        WP.mono (lastGroups_ok ru.input ku) fun v ⟨f, g⟩ => ⟨ru.pass.keep g, f⟩)
  intro i hi t r _
  refine WP.of_syms (WP.seq (WP.mono (constants_ok r hi) fun u ⟨ru, ku⟩ =>
    WP.seq (WP.mono (groups_ok ru.input ku) fun v ⟨qv, fv⟩ =>
      wp_subImm (by decide) fun w uw => WP.block_nil fun sy => ?_)))
  have cnt : w.gpr .x10 = BitVec.ofNat 64 (3 - (i + 1)) := by
    rw [uw.gpr, fv.gpr, ru.cnt, Proof.MdStream.AArch64.sub_ofNat (by omega)]
    congr 1
  refine ⟨⟨(ru.pass.keep fv).upd uw (.inl rfl), ?_, cnt, ?_⟩, cnt⟩
  · rw [Nat.mul_add, Nat.mul_one]; exact Aligned.vec qv uw.vec
  · rw [uw.other _ (by decide), fv.gpr, ru.pass.gpr _ (by decide) (by decide), sy, ← r.table, r.pass.gpr _ (by decide) (by decide)]

end

/-! ## From a 64- or 80-byte SLH-DSA lane to the four message registers -/

section

open VG VG.AArch64 VG.Proof.Sha256.AArch64.Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Spec.Sha256 (Block parseBlock)
open VG.Proof.Sha256 (W_lt)

def block (X : List Byte) : Block := parseBlock fun j => (tail X).getD j 0

def asMem (X : List Byte) : Mem := fun p => (tail X).getD p.toNat 0

theorem asMem_at (X : List Byte) {j : Nat} (hj : j < 64) :
    asMem X (0 + BitVec.ofNat 64 j) = (tail X).getD j 0 := by
  have e : ((0 : Addr) + BitVec.ofNat 64 j).toNat = j := by
    change (0#64 + BitVec.ofNat 64 j).toNat = j
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  unfold asMem; rw [e]

theorem quad_bytes {X : List Byte} (hx : X.length = 64 ∨ X.length = 80) {n : Nat} (hn : n < 4) {x : BitVec 128}
    (h : ∀ j < 16, vbyte x j = tb X (16 * n + j)) : VRevOp.rev32b.eval x = quad (block X) n := by
  have e : (asMem X).read (0 + BitVec.ofNat 64 (16 * n)) 16 = x := by
    refine Mem.read_eq_of_bytes fun j hj => ?_
    rw [Offset.add_add, asMem_at X (by omega), tail_getD (by omega) (by unfold nbOf; omega)]
    exact (h j hj).symm
  rw [← e]
  refine load_quad _ _ _ hn fun t ht => ?_
  rw [W_lt _ ht, rev32_readW, Offset.add_ofNat_add_one, Offset.add_ofNat_add_one, Offset.add_ofNat_add_one,
    asMem_at X (by omega), asMem_at X (by omega), asMem_at X (by omega), asMem_at X (by omega)]
  rfl

def selectMask : BitVec 128 := 0x191817161514130f0e0d0c0b0a090803

def shuffle (v : VReg → BitVec 128) (a : VReg) : BitVec 128 :=
  ofVBytes fun i => if (vbyte selectMask i).toNat < 16 * 2 then tableByte v a (vbyte selectMask i).toNat else 0

def slide (x y : BitVec 128) : BitVec 128 := ((y ++ x) >>> (10 * 8)).extractLsb' 0 128

theorem slide_byte (x y : BitVec 128) {j : Nat} (hj : j < 16) :
    vbyte (slide x y) j = if j < 6 then vbyte x (10 + j) else vbyte y (j - 6) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : j < 6
  · simp only [e, ite_true, vbyte, slide, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp only [show 8 * j + i < 128 by omega, show 10 * 8 + (0 + (8 * j + i)) < 128 by omega,
      decide_true, Bool.true_and, ite_true]
    congr 1; omega
  · simp only [e, ite_false, vbyte, slide, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp only [show 8 * j + i < 128 by omega, show ¬ 10 * 8 + (0 + (8 * j + i)) < 128 by omega,
      decide_true, Bool.true_and, ite_false]
    rw [show 10 * 8 + (0 + (8 * j + i)) - 128 = 8 * (j - 6) + i by omega]

def Chunk (x : BitVec 128) (X : List Byte) (n : Nat) : Prop :=
  ∀ j < 16, vbyte x j = X.getD (n + j) 0

variable {X : List Byte}

theorem shuffle_ok (hx : X.length = 64 ∨ X.length = 80) {v : VReg → BitVec 128} {a : VReg}
    (h0 : Chunk (v a) X 16) (h1 : Chunk (v a.succ) X 32) :
    VRevOp.rev32b.eval (shuffle v a) = quad (block X) 0 := by
  refine quad_bytes hx (by decide) fun j hj => ?_
  have sel : ∀ j < 16, (vbyte selectMask j).toNat = adrsIdx j - 16 := by decide
  have bounds : ∀ j < 16, 16 ≤ adrsIdx j ∧ adrsIdx j < 48 := by decide
  obtain ⟨lo, hi⟩ := bounds j hj
  simp only [shuffle, vbyte_ofVBytes _ hj, sel j hj, show adrsIdx j - 16 < 16 * 2 by omega,
    ite_true, tableByte, tb, Nat.mul_zero, Nat.zero_add, show j < 22 by omega]
  by_cases e : adrsIdx j < 32
  · rw [show (adrsIdx j - 16) / 16 = 0 by omega, show Nat.repeat VReg.succ 0 a = a from rfl,
      h0 _ (Nat.mod_lt _ (by decide)), show 16 + (adrsIdx j - 16) % 16 = adrsIdx j by omega]
  · rw [show (adrsIdx j - 16) / 16 = 1 by omega, show Nat.repeat VReg.succ 1 a = a.succ from rfl,
      h1 _ (Nat.mod_lt _ (by decide)), show 32 + (adrsIdx j - 16) % 16 = adrsIdx j by omega]

theorem slide₁_ok (hx : X.length = 64 ∨ X.length = 80) {x y : BitVec 128} (h1 : Chunk x X 32) (h2 : Chunk y X 48) :
    VRevOp.rev32b.eval (slide x y) = quad (block X) 1 := by
  refine quad_bytes hx (by decide) fun j hj => ?_
  rw [slide_byte _ _ hj, tb]
  split
  · rw [h1 _ (by omega), ite_eq_left (by omega), adrsIdx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 32 + (10 + j) = 26 + (16 * 1 + j) by omega]
  · rw [h2 _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 48 + (j - 6) = 26 + (16 * 1 + j) by omega]

/-- The fourth input vector and the following ten padding bytes. -/
def Ending (X : List Byte) (x y : BitVec 128) : Prop :=
  (X.length = 64 ∧ x = 128 ∧ y = 0x30030000000000000000) ∨
  (X.length = 80 ∧ Chunk x X 64 ∧ y = 0xb0030000000000000080)

theorem slide₂_ok {x y z : BitVec 128} (h2 : Chunk x X 48) (he : Ending X y z) :
    VRevOp.rev32b.eval (slide x y) = quad (block X) 2 := by
  refine quad_bytes (by rcases he with h | h <;> simp [h.1]) (by decide) fun j hj => ?_
  rw [slide_byte _ _ hj, tb, ite_eq_right (show ¬ 16 * 2 + j < 22 by omega)]
  rcases he with ⟨hx, rfl, _⟩ | ⟨hx, h3, _⟩ <;> rw [hx] <;> split
  · rw [h2 _ (by omega), ite_eq_left (by omega), show 48 + (10 + j) = 26 + (16 * 2 + j) by omega]
  · rw [ite_eq_right (by omega), ite_eq_left (show 16 * 2 + j < 64 * nbOf 64 - 8 by unfold nbOf; omega)]
    exact (show ∀ j < 16, 6 ≤ j → vbyte 128 (j - 6) = if 16 * 2 + j = 64 - 26 then 0x80 else 0 by decide) j hj (by omega)
  · rw [h2 _ (by omega), ite_eq_left (by omega), show 48 + (10 + j) = 26 + (16 * 2 + j) by omega]
  · rw [h3 _ (by omega), ite_eq_left (by omega), show 64 + (j - 6) = 26 + (16 * 2 + j) by omega]

theorem last_ok {y z : BitVec 128} (he : Ending X y z) :
    VRevOp.rev32b.eval (slide y z) = quad (block X) 3 := by
  refine quad_bytes (by rcases he with h | h <;> simp [h.1]) (by decide) fun j hj => ?_
  rw [slide_byte _ _ hj, tb, ite_eq_right (show ¬ 16 * 3 + j < 22 by omega)]
  rcases he with ⟨hx, rfl, rfl⟩ | ⟨hx, h3, rfl⟩
  · rw [hx, ite_eq_right (show ¬ 16 * 3 + j < 64 - 26 by omega)]
    revert j; decide
  · rw [hx]
    split
    · rw [h3 _ (by omega), ite_eq_left (by omega), show 64 + (10 + j) = 26 + (16 * 3 + j) by omega]
    · rw [ite_eq_right (by omega)]
      revert j; decide

end

/-! ## Packing one lane of a pair -/

section

open VG VG.AArch64 VG.Impl.SlhDsa.AArch64.Sha2Pair
open VG.Proof.Sha256.AArch64.Sha2
open VG.Proof.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.MlKem.AArch64 (wp_ldrq)
open VG.Proof.Sha3.AArch64 (WP.cons)

structure VecOnly (rs : List VReg) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  other : ∀ r, r ∉ rs → t.v r = s.v r

theorem VecOnly.iff {rs : List VReg} {s t : State} :
    VecOnly rs s t ↔
      t.gpr = s.gpr ∧
      t.mem = s.mem ∧
      t.sp = s.sp ∧
      t.rd = s.rd ∧
      t.wr = s.wr ∧
      ∀ r, r ∉ rs → t.v r = s.v r := by
  constructor <;> rintro ⟨p0, p1, p2, p3, p4, p5⟩ <;> exact ⟨p0, p1, p2, p3, p4, p5⟩

structure Packed (H : Spec.Sha256.HashValue) (X : List Byte) (a b c d u v : VReg) (s : State) : Prop where
  m0 : s.v a = quad (block X) 0
  m1 : s.v b = quad (block X) 1
  m2 : s.v c = quad (block X) 2
  m3 : s.v d = quad (block X) 3
  ab : s.v u = abcd H
  ef : s.v v = efgh H

theorem Packed.iff {H : Spec.Sha256.HashValue} {X : List Byte} {a b c d u v : VReg} {s : State} :
    Packed H X a b c d u v s ↔
      s.v a = quad (block X) 0 ∧
      s.v b = quad (block X) 1 ∧
      s.v c = quad (block X) 2 ∧
      s.v d = quad (block X) 3 ∧
      s.v u = abcd H ∧
      s.v v = efgh H := by
  constructor <;> rintro ⟨p0, p1, p2, p3, p4, p5⟩ <;> exact ⟨p0, p1, p2, p3, p4, p5⟩

structure Start (H : Spec.Sha256.HashValue) (s : State) : Prop where
  sel : s.v .v24 = selectMask
  ab : s.v .v28 = abcd H
  ef : s.v .v29 = efgh H

theorem exec_shuffle {a : VReg} {s : State} (e : s.v .v24 = selectMask) :
    exec (.vop (.tblN false 2 a a .v24)) s = some (s.setV a (shuffle s.v a)) := by
  rw [exec_vop]
  simp only [VOp.eval, e, show 1 ≤ 2 ∧ 2 ≤ 4 by decide, shuffle]
  rfl

theorem ops_ok {H : Spec.Sha256.HashValue} {X : List Byte} (hx : X.length = 64 ∨ X.length = 80) {s : State}
    {a b c d u v : VReg} (regs : [a, b, c, d, u, v].Nodup)
    (dis : ∀ r ∈ [a, b, c, d, u, v], r ∉ [VReg.v24, .v25, .v26, .v28, .v29])
    (next : a.succ = b) (st : Start H s)
    (he : Ending X (s.v d) (s.v .v26))
    (ha : Chunk (s.v a) X 16) (hb : Chunk (s.v b) X 32) (hc : Chunk (s.v c) X 48) :
    WP isa (.block [.vop (.tblN false 2 a a .v24), .vop (.ext b b c 10), .vop (.ext c c d 10),
      .vop (.ext d d .v26 10), .vop (.rev .rev32b d d), .vop (.mov u .v28), .vop (.mov v .v29), .vop (.rev .rev32b a a),
      .vop (.rev .rev32b b b), .vop (.rev .rev32b c c)]) s fun t =>
        Packed H X a b c d u v t ∧ VecOnly [a, b, c, d, u, v] s t := by
  have sh := shuffle_ok hx ha (by rw [next]; exact hb)
  have b₁ := slide₁_ok hx hb hc
  have b₂ := slide₂_ok hc he
  have b₃ := last_ok he
  unfold slide at b₁ b₂ b₃
  have fixed : ∀ r ∈ [VReg.v24, .v25, .v26, .v28, .v29], r ∉ [a, b, c, d, u, v] :=
    fun r h e => dis r e h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at regs
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, forall_eq_or_imp, forall_eq] at fixed
  obtain ⟨ra, rb, rc, rd, ru⟩ := regs
  refine WP.cons (exec_shuffle st.sel) ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec_vop, VOp.eval, isa, RegUpd.v_setV,
    show 10 < 16 by decide, ite_true, Option.map_some, Option.some.injEq, exists_eq_left',
    fixed, ra, rb, rc, rd, ru, Ne.symm ra.1, Ne.symm ra.2.1, Ne.symm rb.1,
    Ne.symm ra.2.2.1, Ne.symm rb.2.1, Ne.symm rc.1,
    Ne.symm ra.2.2.2.1, Ne.symm rb.2.2.1, Ne.symm rc.2.1,
    Ne.symm ra.2.2.2.2, Ne.symm rb.2.2.2, Ne.symm rc.2.2, ite_false, st.ab, st.ef,
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, Packed.iff, VecOnly.iff,
    sh, b₁, b₂, b₃, true_and, and_true]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr, ite_false]

variable {σ s : State} {k : Nat}

def Unread (σ s : State) (k : Nat) : Prop :=
  ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j)

theorem chunk (l : len σ = 64 ∨ len σ = 80) (h : Unread σ s k) {n : Nat} (hn : n ≤ 48) :
    Chunk (s.mem.read (laneP σ k + BitVec.ofNat 64 n) 16) (msg σ k) n := by
  intro j hj
  rw [vbyte, Mem.extractLsb'_read _ _ hj, Offset.add_add, h _ (by omega), msg_getD _ (by omega)]

theorem pack_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) (hk : k < 4)
    (h : Unread σ s k) (hw : s.wr = σ.wr) {p : Reg} (ptr : s.gpr p = laneP σ k)
    {a b c d u v : VReg} (regs : [a, b, c, d, u, v].Nodup)
    (dis : ∀ r ∈ [a, b, c, d, u, v], r ∉ [VReg.v24, .v25, .v26, .v28, .v29])
    (next : a.succ = b) (st : Start (tabHV σ) s)
    (he : Ending (msg σ k) (s.v d) (s.v .v26)) :
    WP isa (.block (pack p a b c d u v)) s fun t =>
      Packed (tabHV σ) (msg σ k) a b c d u v t ∧ VecOnly [a, b, c, d, u, v] s t := by
  have hs := (dims hp).str_lo
  have fixed : ∀ r ∈ [VReg.v24, .v25, .v26, .v28, .v29], r ≠ a ∧ r ≠ b ∧ r ≠ c := by
    intro r hr
    exact ⟨fun e => dis r (by simp [e]) hr, fun e => dis r (by simp [e]) hr, fun e => dis r (by simp [e]) hr⟩
  have ab : a ≠ b := fun e => by simp [e] at regs
  have ac : a ≠ c := fun e => by simp [e] at regs
  have bc : b ≠ c := fun e => by simp [e] at regs
  have da : d ≠ a := fun e => by simp [e] at regs
  have db : d ≠ b := fun e => by simp [e] at regs
  have dc : d ≠ c := fun e => by simp [e] at regs
  unfold pack
  refine wp_ldrq (a := laneP σ k + BitVec.ofNat 64 16) (by decide) (by rw [ptr])
    (rd_lane hp hw hk (by omega) (by decide)) fun t₁ q₁ => ?_
  refine wp_ldrq (a := laneP σ k + BitVec.ofNat 64 32) (by decide) (by rw [q₁.gpr, ptr])
    (rd_lane hp (q₁.wr.trans hw) hk (by omega) (by decide)) fun t₂ q₂ => ?_
  refine wp_ldrq (a := laneP σ k + BitVec.ofNat 64 48) (by decide) (by rw [q₂.gpr, q₁.gpr, ptr])
    (rd_lane hp (q₂.wr.trans (q₁.wr.trans hw)) hk (by omega) (by decide)) fun t₃ q₃ => ?_
  have eq : ∀ r ∈ [VReg.v24, .v25, .v26, .v28, .v29], t₃.v r = s.v r := fun r hr => by
    obtain ⟨e, f, g⟩ := fixed r hr
    rw [q₃.other _ g, q₂.other _ f, q₁.other _ e]
  have st₃ : Start (tabHV σ) t₃ :=
    ⟨(eq _ (by decide)).trans st.sel,
      (eq _ (by decide)).trans st.ab, (eq _ (by decide)).trans st.ef⟩
  refine WP.mono (ops_ok (X := msg σ k) (by rw [length_msg]; exact l) regs dis next st₃
    (by rw [eq .v26 (by decide), q₃.other _ dc, q₂.other _ db, q₁.other _ da]; exact he)
    (by rw [q₃.other _ ac, q₂.other _ ab, q₁.v]; exact chunk l h (by decide))
    (by rw [q₃.other _ bc, q₂.v, q₁.mem]; exact chunk l h (by decide))
    (by rw [q₃.v, q₂.mem, q₁.mem]; exact chunk l h (by decide))) fun t ⟨pk, f⟩ => ?_
  refine ⟨pk, by rw [f.gpr, q₃.gpr, q₂.gpr, q₁.gpr], by rw [f.mem, q₃.mem, q₂.mem, q₁.mem],
    by rw [f.sp, q₃.sp, q₂.sp, q₁.sp], by rw [f.rd, q₃.rd, q₂.rd, q₁.rd],
    by rw [f.wr, q₃.wr, q₂.wr, q₁.wr], fun r hr => ?_⟩
  rw [f.other r hr]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [q₃.other _ hr.2.2.1, q₂.other _ hr.2.1, q₁.other _ hr.1]

end

/-! ## Loading two short blocks and computing their working variables -/

section

open VG VG.AArch64 VG.Impl.SlhDsa.AArch64.Sha2Pair
open VG.Impl.Sha256.AArch64.Sha2 (kName)
open VG.Proof.Sha256.AArch64.Sha2
open VG.Proof.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.Sha3.AArch64 (WP.cons wp_add wp_movz)

variable {σ s : State} {k : Nat}

structure Base (σ : State) (k : Nat) (s : State) : Prop where
  abi : abiPreserved σ s
  wr : s.wr = σ.wr
  x0 : s.gpr .x0 = laneP σ k
  x1 : s.gpr .x1 = σ.gpr .x1
  x2 : s.gpr .x2 = σ.gpr .x2
  x9 : s.gpr .x9 = s.syms kName
  x13 : s.gpr .x13 = s.syms maskName
  ab : s.v .v28 = abcd (tabHV σ)
  ef : s.v .v29 = efgh (tabHV σ)

abbrev laneBlock (σ : State) (k : Nat) := block (msg σ k)

/-- Read one vector from the four-entry packing table. -/
theorem loadMask (t : State) (r : VReg) (j : Nat) (hj : j < 4) (hx : t.gpr .x13 = t.syms maskName) :
      exec (.ldrqTbl r .x13 (16 * j) maskName masks) t =
        some (t.setV r (masks.getD (16 * j / 8 + 1) 0 ++ masks.getD (16 * j / 8) 0)) := by
    have hc : t.gpr .x13 = t.syms maskName ∧ 16 * j % 16 = 0 ∧ 16 * j < 65536 ∧ 16 * j / 8 + 2 ≤ masks.length :=
      ⟨hx, by omega, by omega, by rw [show masks.length = 8 from rfl]; omega⟩
    simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true hc)]

open VG.Proof.Sha3.AArch64 (eval_nonzero wp_subImm)
open VG.Proof.MlKem.AArch64 (wp_ldrq)

theorem endings_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) (hk : k + 1 < 4)
    (b : Base σ k s) (x : s.gpr .x12 = laneP σ (k + 1)) (flag : s.gpr .x14 = σ.gpr .x2 - BitVec.ofNat 64 64)
    (r₀ : Unread σ s k) (r₁ : Unread σ s (k + 1)) :
    WP isa endings s fun t => VecOnly [.v7, .v23, .v26] s t ∧
      Ending (msg σ k) (t.v .v7) (t.v .v26) ∧ Ending (msg σ (k + 1)) (t.v .v23) (t.v .v26) := by
  unfold endings
  refine WP.ite _ (eval_nonzero s .x14) (fun h => ?_) fun h => ?_
  · have hl : len σ = 80 := by
      rcases l with l | l
      · have e : σ.gpr .x2 = BitVec.ofNat 64 64 := BitVec.eq_of_toNat_eq l
        simp [flag, e] at h
      · exact l
    have hs : len σ ≤ str σ := hp.len_le
    have get {i : Nat} (r : Unread σ s i) :
        Chunk (s.mem.read (laneP σ i + BitVec.ofNat 64 64) 16) (msg σ i) 64 := by
      intro j hj
      rw [vbyte, Mem.extractLsb'_read _ _ hj, Offset.add_add, r _ (by omega), msg_getD _ (by omega)]
    have loads : WP isa (.block [.ldrq .v7 .x0 64, .ldrq .v23 .x12 64]) s fun t =>
        VecOnly [.v7, .v23] s t ∧ Chunk (t.v .v7) (msg σ k) 64 ∧ Chunk (t.v .v23) (msg σ (k+1)) 64 := by
      refine wp_ldrq (a := laneP σ k + BitVec.ofNat 64 64) (by decide) (by rw [b.x0])
        (rd_lane hp b.wr (by omega) (by omega) (by decide)) fun u q =>
        wp_ldrq (a := laneP σ (k+1) + BitVec.ofNat 64 64) (by decide) (by rw [q.gpr, x])
        (rd_lane hp (q.wr.trans b.wr) hk (by omega) (by decide)) fun v z => WP.block_nil ?_
      refine ⟨⟨z.gpr.trans q.gpr, z.mem.trans q.mem, z.sp.trans q.sp, z.rd.trans q.rd, z.wr.trans q.wr,
        fun r hr => ?_⟩, by rw [z.other _ (by decide), q.v]; exact get r₀, by rw [z.v, q.mem]; exact get r₁⟩
      simp at hr
      rw [z.other _ hr.2, q.other _ hr.1]
    refine WP.block_append (M := isa) (l₁ := [.ldrq .v7 .x0 64, .ldrq .v23 .x12 64])
      (l₂ := [.ldrqTbl .v26 .x13 48 maskName masks]) (WP.mono_syms loads fun t ⟨f, m, n⟩ sy => ?_)
    refine WP.cons (loadMask t _ 3 (by decide) (by rw [f.gpr, b.x13, sy])) (WP.block_nil ?_)
    refine ⟨⟨f.gpr, f.mem, f.sp, f.rd, f.wr, fun r hr => ?_⟩,
      .inr ⟨by rw [length_msg, hl], m, rfl⟩, .inr ⟨by rw [length_msg, hl], n, rfl⟩⟩
    simp at hr
    rw [RegUpd.v_setV_of_ne _ _ hr.2.2, f.other _ (by simp [hr])]
  · have hl : len σ = 64 := by
      have e : s.gpr .x14 = 0 := by simpa using h
      rw [flag] at e
      have m := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at m
      change (σ.gpr .x2).toNat = 64
      omega
    let a := s.setV .v7 128
    let t := a.setV .v23 128
    refine WP.cons (loadMask s _ 1 (by decide) b.x13) (WP.cons (s' := t) rfl
      (WP.cons (loadMask t _ 2 (by decide) b.x13) (WP.block_nil ?_)))
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩,
      .inl ⟨by rw [length_msg, hl], rfl, rfl⟩, .inl ⟨by rw [length_msg, hl], rfl, rfl⟩⟩
    simp at hr
    simp only [t, a, RegUpd.v_setV, hr, ite_false]

theorem masks_ok (h : Base σ k s) :
    WP isa (.block [.add .x .x12 .x0 .x1, .ldrqTbl .v24 .x13 0 maskName masks, .subImm .x .x14 .x2 64]) s fun t =>
      Base σ k t ∧ t.mem = s.mem ∧ t.gpr .x11 = s.gpr .x11 ∧ t.gpr .x12 = laneP σ (k + 1) ∧
      Start (tabHV σ) t ∧ t.gpr .x14 = σ.gpr .x2 - BitVec.ofNat 64 64 := by
  refine WP.cons (s' := s.write .x .x12 (s.gpr .x0 + s.gpr .x1)) rfl ?_
  let a := s.write .x .x12 (s.gpr .x0 + s.gpr .x1)
  let b := a.setV .v24 selectMask
  let c := b.write .x .x14 (b.gpr .x2 - BitVec.ofNat 64 64)
  refine WP.cons (loadMask a _ 0 (by decide) h.x13) (WP.cons (s' := c) (by simp [c, exec, State.read]; rfl) (WP.block_nil ?_))
  have u := Proof.Sha3.AArch64.Upd.write64 s .x12 (s.gpr .x0 + s.gpr .x1)
  have v := Proof.Sha3.AArch64.Upd.write64 b .x14 (b.gpr .x2 - BitVec.ofNat 64 64)
  refine ⟨⟨⟨fun r hr => (v.other r (by revert r; decide)).trans ((u.other r (by revert r; decide)).trans (h.abi.1 r hr)),
    h.abi.2.1, fun r hr => ?_⟩, h.wr, h.x0, h.x1, h.x2, h.x9, h.x13, h.ab, h.ef⟩,
    rfl, rfl, ?_, ⟨rfl, h.ab, h.ef⟩, congrArg (· - BitVec.ofNat 64 64) h.x2⟩
  · change ((a.setV .v24 selectMask).v r).extractLsb' 0 64 = _
    rw [RegUpd.v_setV_of_ne _ _ (show r ≠ .v24 by revert r; decide)]
    exact h.abi.2.2 r hr
  · exact u.gpr.trans (by rw [h.x0, h.x1, laneP_succ])

theorem prepare_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) (hk : k + 1 < 4)
    (h : Base σ k s) (r₀ : Unread σ s k) (r₁ : Unread σ s (k + 1)) :
    WP isa prepare s fun t => Base σ k t ∧ t.mem = s.mem ∧ t.gpr .x11 = s.gpr .x11 ∧
      t.gpr .x12 = laneP σ (k + 1) ∧ t.gpr .x10 = 3 ∧
      Aligned (tabHV σ) (laneBlock σ k) (laneBlock σ (k + 1)) 0 t := by
  unfold prepare
  simp only [List.append_assoc]
  refine WP.seq (WP.mono (masks_ok h) fun z ⟨bz, mz, xz, yz, sz, flag⟩ => ?_)
  refine WP.seq (WP.mono_syms (endings_ok hp l hk bz yz flag (by unfold Unread; rw [mz]; exact r₀)
    (by unfold Unread; rw [mz]; exact r₁)) fun a ⟨f, e₀, e₁⟩ sa => ?_)
  have ba : Base σ k a :=
    ⟨⟨by rw [f.gpr]; exact bz.abi.1, f.sp.trans bz.abi.2.1, fun r hr => by
        rw [f.other _ (by revert r; decide), bz.abi.2.2 r hr]⟩, f.wr.trans bz.wr, by rw [f.gpr, bz.x0],
      by rw [f.gpr, bz.x1], by rw [f.gpr, bz.x2], by rw [f.gpr, bz.x9, sa], by rw [f.gpr, bz.x13, sa],
      by rw [f.other _ (by decide), bz.ab], by rw [f.other _ (by decide), bz.ef]⟩
  have ma := f.mem.trans mz
  have xa : a.gpr .x11 = s.gpr .x11 := by rw [f.gpr, xz]
  have ya : a.gpr .x12 = laneP σ (k + 1) := by rw [f.gpr, yz]
  have st : Start (tabHV σ) a := ⟨(f.other _ (by decide)).trans sz.sel, ba.ab, ba.ef⟩
  apply WP.of_syms
  refine WP.block_append (WP.mono (pack_ok hp l (k := k) (by omega) (by unfold Unread; rw [ma]; exact r₀)
    ba.wr ba.x0 (a := .v4) (b := .v5) (c := .v6) (d := .v7) (u := .v0) (v := .v1)
    (by decide) (by decide) rfl st e₀) fun b ⟨pb, fb⟩ => ?_)
  have stb : Start (tabHV σ) b :=
    ⟨(fb.other _ (by decide)).trans st.sel, (fb.other _ (by decide)).trans st.ab, (fb.other _ (by decide)).trans st.ef⟩
  refine WP.block_append (WP.mono (pack_ok hp l hk (by unfold Unread; rw [fb.mem, ma]; exact r₁)
    (fb.wr.trans ba.wr) (p := .x12) (by rw [fb.gpr, ya])
    (a := .v20) (b := .v21) (c := .v22) (d := .v23) (u := .v16) (v := .v17)
    (by decide) (by decide) rfl stb (by rw [fb.other .v23 (by decide), fb.other .v26 (by decide)]; exact e₁))
    fun c ⟨pc, fc⟩ => wp_movz fun t u => WP.block_nil fun sy => ?_)
  have g : ∀ r, r ≠ .x10 → t.gpr r = a.gpr r := fun r e => by rw [u.other _ e, fc.gpr, fb.gpr]
  have kv : ∀ r ∈ held, t.v r = a.v r := fun r hr => by
    rw [u.vec, fc.other _ (by revert r; decide), fb.other _ (by revert r; decide)]
  refine ⟨⟨⟨fun r hr => (g r (by revert r; decide)).trans (ba.abi.1 r hr),
    by rw [u.sp, fc.sp, fb.sp, ba.abi.2.1], fun r hr => by rw [kv _ (by revert r; decide), ba.abi.2.2 r hr]⟩,
    by rw [u.wr, fc.wr, fb.wr, ba.wr], (g _ (by decide)).trans ba.x0, (g _ (by decide)).trans ba.x1, (g _ (by decide)).trans ba.x2,
    by rw [g _ (by decide), ba.x9, sy], by rw [g _ (by decide), ba.x13, sy],
    (kv _ (by decide)).trans ba.ab, (kv _ (by decide)).trans ba.ef⟩, by rw [u.mem, fc.mem, fb.mem, ma],
    (g _ (by decide)).trans xa, (g _ (by decide)).trans ya, by rw [u.gpr]; rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [u.vec]
  all_goals try rw [fc.other _ (by decide)]
  all_goals first
    | exact pb.ab | exact pb.ef | exact pc.ab | exact pc.ef
    | exact pb.m0 | exact pb.m1 | exact pb.m2 | exact pb.m3
    | exact pc.m0 | exact pc.m1 | exact pc.m2 | exact pc.m3

end

/-! ## Storing the first four SHA-256 words of each lane -/

section

open VG VG.AArch64 VG.Proof.Sha256.AArch64.Sha2
open VG.Proof.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2 (digest_take16)
open VG.Spec.Sha256 (HashValue)
open VG.Proof.Sha256 (md)
open VG.Spec.Sha3 (bytesAt)

theorem digest (H : HashValue) :
    (List.range 16).map (vbyte (VRevOp.rev32b.eval (abcd H))) = (md.digest H).take 16 := by
  let m : Mem := fun a => hvB H a.toNat
  have hm : Cont m 0 (hvB H) 32 := by
    intro j hj
    change hvB H (0#64 + BitVec.ofNat 64 j).toNat = _
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  have e : md.stateAt m 0 = H := stateAt_of_cont hm
  rw [← e, digest_take16]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  change vbyte (VRevOp.rev32b.eval (abcd (Spec.Sha256.stateAt m 0))) j = _
  rw [VRevOp.eval, vbyte_ofVBytes _ hj, ← read_abcd, vbyte,
    Mem.extractLsb'_read _ _ (show 4 * (j / 4) + (3 - j % 4) < 16 by omega), Offset.add_add, Nat.zero_add,
    ← Offset.add_add (0 : Addr) (4 * (j / 4)) (3 - j % 4), Mem.readW_byte m _ (show 3 - j % 4 < 4 by omega)]

def result (H : HashValue) (X : List Byte) : BitVec 128 :=
  VRevOp.rev32b.eval (abcd (Spec.Sha256.compress H (block X)))

theorem result_ok (H : HashValue) {X : List Byte} (hx : X.length = 64 ∨ X.length = 80) (m : Mem) (p : Addr) :
    bytesAt (m.write p 16 (result H X)) p 16 = thV H X := by
  have e : bytesAt (m.write p 16 (result H X)) p 16 = (List.range 16).map (vbyte (result H X)) := by
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.mp hj
    simp only [Mem.write, Mem.sub_ofNat_toNat _ (show j < 2 ^ 64 by omega), hj, ite_true, vbyte]
  rw [e, result, digest, thV, show VG.Proof.SlhDsa.Thash4Sha2.nbOf X.length = 1 by unfold VG.Proof.SlhDsa.Thash4Sha2.nbOf; omega]
  exact congrArg (fun x => (md.digest x).take 16) (md.compressList_one H (VG.Proof.SlhDsa.Thash4Sha2.tail X)).symm

variable {σ : State} {k : Nat} {m : Mem}

structure Progress (σ : State) (k : Nat) (m : Mem) : Prop where
  frame : Frame (thash4Changes 16 σ) σ.mem m
  lanes : ∀ i, k ≤ i → i < 4 → ∀ j < len σ, m (laneP σ i + BitVec.ofNat 64 j) = σ.mem (laneP σ i + BitVec.ofNat 64 j)
  done : ∀ i < k, bytesAt m (outAt σ i) 16 = thV (tabHV σ) (msg σ i)

theorem Progress.store (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) (hk : k < 4) (h : Progress σ k m) :
    Progress σ (k + 1) (m.write (laneP σ k + BitVec.ofNat 64 48) 16 (result (tabHV σ) (msg σ k))) := by
  have hs := (dims hp).str_lo
  have hl : len σ ≤ str σ := hp.len_le
  let a := laneP σ k + BitVec.ofNat 64 48
  let v := result (tabHV σ) (msg σ k)
  have ca : (⟨a, 16⟩ : Region).Contains a 16 := by
    have fit := (dims hp).lanes_fit
    have bound := kstr_le (σ := σ) hk
    unfold a; rw [laneP_off]
    exact Offset.contains _ (Nat.le_refl _) (by omega) (by omega)
  have f : Frame [⟨a, 16⟩] m (m.write a 16 v) :=
    (Frame.refl _ _).write (List.mem_singleton_self _) _ ca
  have other : ∀ i < 4, k ≠ i → ∀ j < len σ,
      (m.write a 16 v) (laneP σ i + BitVec.ofNat 64 j) = m (laneP σ i + BitVec.ofNat 64 j) :=
    fun i hi ne j hj => f _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact nc_lane_out hp hi hk ne (by omega)
  refine ⟨h.frame.write (r := ⟨a, 16⟩) ?_ v ca, fun i lo hi j hj => (other i hi (by omega) j hj).trans
    (h.lanes i (by omega) hi j hj), fun i hi => ?_⟩
  · simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]
    exact .inl ⟨k, hk, by rw [outAt_eq hp]⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [← h.done i hi, outAt_eq hp]
      refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.mp hj
      change (m.write a 16 v) (_ + _ + _) = m (_ + _ + _)
      rw [Offset.add_add]
      exact other _ (by omega) (by omega) _ (by omega)
    · rw [outAt_eq hp]; exact result_ok _ (by rw [length_msg]; exact l) _ _

end

/-! ## Finishing two truncated SHA-256 digests -/

section

open VG VG.AArch64 VG.Impl.SlhDsa.AArch64.Sha2Pair
open VG.Proof.Sha256.AArch64.Sha2
open VG.Proof.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.Sha3.AArch64 (WP.cons wp_add wp_subImm)
open VG.Proof.MlKem.AArch64 (wp_strq)

variable {σ s : State} {k : Nat}

abbrev working (σ : State) (i : Nat) := abcd (Spec.Sha256.rounds (tabHV σ) (laneBlock σ i) 64)

theorem put (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) (b : Base σ k s)
    {i : Nat} (hi : i < 4) (p : Progress σ i s.mem) {r : Reg} (ptr : s.gpr r = laneP σ i)
    {a : VReg} (free : a ∉ held) (v : s.v a = working σ i) :
    WP isa (.block [.vop (.add .s4 a a .v28), .vop (.rev .rev32b a a), .strq a r 48]) s fun t =>
      Base σ k t ∧ Progress σ (i + 1) t.mem ∧ t.gpr = s.gpr ∧ ∀ w, w ≠ a → t.v w = s.v w := by
  let z := abcd (Spec.Sha256.compress (tabHV σ) (laneBlock σ i))
  have e : exec (.vop (.add .s4 a a .v28)) s = some (s.setV a z) := by
    rw [exec_vop]
    simp only [VOp.eval, v, b.ab, working, add_abcd, Option.map_some]
    rfl
  have f : exec (.vop (.rev .rev32b a a)) (s.setV a z) =
      some ((s.setV a z).setV a (result (tabHV σ) (msg σ i))) := by
    rw [exec_vop]
    simp only [VOp.eval, RegUpd.v_setV_self, Option.map_some]
    rfl
  have hs := (dims hp).str_lo
  refine WP.of_syms (WP.cons e (WP.cons f (wp_strq (a := laneP σ i + BitVec.ofNat 64 48)
    (by decide) (by rw [RegUpd.gpr_setV, RegUpd.gpr_setV, ptr])
    (wr_lane hp b.wr hi (by omega) (by decide)) fun t u => WP.block_nil fun sy => ?_)))
  have g : t.gpr = s.gpr := u.gpr
  have other : ∀ w, w ≠ a → t.v w = s.v w := fun w ne => by rw [u.v, RegUpd.v_setV_of_ne _ _ ne, RegUpd.v_setV_of_ne _ _ ne]
  have keep : ∀ w ∈ held, t.v w = s.v w := fun w hw => other w fun eq => free (eq ▸ hw)
  refine ⟨⟨⟨by rw [g]; exact b.abi.1, u.sp.trans b.abi.2.1,
    fun w hw => by rw [keep _ (by revert w; decide), b.abi.2.2 w hw]⟩, u.wr.trans b.wr,
    by rw [g, b.x0], by rw [g, b.x1], by rw [g, b.x2], by rw [g, b.x9, sy], by rw [g, b.x13, sy],
    (keep _ (by decide)).trans b.ab, (keep _ (by decide)).trans b.ef⟩, ?_, g, other⟩
  rw [u.mem, RegUpd.v_setV_self]
  exact p.store hp l hi

theorem finish_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) (hk : k + 1 < 4)
    (b : Base σ k s) (p : Progress σ k s.mem) (x : s.gpr .x12 = laneP σ (k + 1))
    (a : s.v .v0 = working σ k) (d : s.v .v16 = working σ (k + 1)) :
    WP isa (.block finish) s fun t =>
      Base σ (k + 2) t ∧ Progress σ (k + 2) t.mem ∧ t.gpr .x11 = s.gpr .x11 - 1 := by
  rw [show finish = [.vop (.add .s4 .v0 .v0 .v28), .vop (.rev .rev32b .v0 .v0), .strq .v0 .x0 48] ++
    ([.vop (.add .s4 .v16 .v16 .v28), .vop (.rev .rev32b .v16 .v16), .strq .v16 .x12 48] ++
    [.add .x .x0 .x12 .x1, .subImm .x .x11 .x11 1]) from rfl]
  refine WP.block_append (WP.mono (put hp l b (by omega) p b.x0 (by decide) a) fun u ⟨bu, pu, gu, vu⟩ => ?_)
  refine WP.block_append (WP.mono (put hp l bu hk pu (r := .x12) (by rw [gu, x]) (a := .v16) (by decide)
    ((vu _ (by decide)).trans d)) fun v ⟨bv, pv, gv, _⟩ => ?_)
  refine WP.of_syms (wp_add fun t₁ y => wp_subImm (by decide) fun t₂ z => WP.block_nil fun sy => ?_)
  have g : ∀ r, r ≠ .x11 → r ≠ .x0 → t₂.gpr r = v.gpr r := fun r e f => by rw [z.other _ e, y.other _ f]
  refine ⟨⟨⟨fun r hr => (g _ (by revert r; decide) (by revert r; decide)).trans (bv.abi.1 r hr),
    by rw [z.sp, y.sp, bv.abi.2.1], by rw [z.vec, y.vec]; exact bv.abi.2.2⟩, by rw [z.wr, y.wr, bv.wr],
    by rw [z.other _ (by decide), y.gpr, bv.x1, gv, gu, x, laneP_succ (k + 1)],
    (g _ (by decide) (by decide)).trans bv.x1, (g _ (by decide) (by decide)).trans bv.x2,
    by rw [g _ (by decide) (by decide), bv.x9, sy],
    by rw [g _ (by decide) (by decide), bv.x13, sy], by rw [z.vec, y.vec, bv.ab], by rw [z.vec, y.vec, bv.ef]⟩,
    by rw [z.mem, y.mem]; exact pv, by rw [z.gpr, y.other _ (by decide), gv, gu]; rfl⟩

theorem pair_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) (hk : k + 1 < 4)
    (b : Base σ k s) (p : Progress σ k s.mem) :
    WP isa (.seq prepare (.seq rounds (.block finish))) s fun t =>
      Base σ (k + 2) t ∧ Progress σ (k + 2) t.mem ∧ t.gpr .x11 = s.gpr .x11 - 1 := by
  refine WP.seq (WP.mono (prepare_ok hp l hk b (p.lanes k (by omega) (by omega))
    (p.lanes _ (by omega) hk)) fun u ⟨bu, mu, xu, yu, cnt, q⟩ => ?_)
  refine WP.seq (WP.mono_syms (rounds_ok q bu.x9 cnt) fun v ⟨f, a⟩ sy => ?_)
  have bv : Base σ k v :=
    ⟨⟨fun r hr => (f.gpr _ (by revert r; decide) (by revert r; decide)).trans (bu.abi.1 _ hr),
      f.sp.trans bu.abi.2.1, fun r hr => by rw [f.v r (by revert r; decide), bu.abi.2.2 _ hr]⟩, f.wr.trans bu.wr,
      (f.gpr _ (by decide) (by decide)).trans bu.x0, (f.gpr _ (by decide) (by decide)).trans bu.x1,
      (f.gpr _ (by decide) (by decide)).trans bu.x2,
      by rw [f.gpr _ (by decide) (by decide), bu.x9, sy], by rw [f.gpr _ (by decide) (by decide), bu.x13, sy],
      (f.v _ (by decide)).trans bu.ab, (f.v _ (by decide)).trans bu.ef⟩
  refine WP.mono (finish_ok hp l hk bv (by rw [f.mem, mu]; exact p)
    ((f.gpr _ (by decide) (by decide)).trans yu) a.1 a.2) fun t ⟨bt, pt, xt⟩ => ⟨bt, pt, ?_⟩
  rw [xt, f.gpr _ (by decide) (by decide), xu]

end

/-! ## Correctness of the fast path and the public-length branch -/

section

open VG VG.AArch64 VG.Impl.SlhDsa.AArch64.Sha2Pair
open VG.Impl.Sha256.AArch64.Sha2 (kName)
open VG.Proof.Sha256.AArch64.Sha2 (read_abcd read_efgh)
open VG.Proof.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2 (sha2Th_blocks)
open VG.Proof.Sha3.AArch64 (WP.cons Upd wp_movz eval_nonzero)
open VG.Proof.MlKem.AArch64 (wp_ldrq)
open VG.Proof.Sha256 (md)

variable {σ : State}

theorem init_ok (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa (.block init) σ fun s => Base σ 0 s ∧ Progress σ 0 s.mem ∧ s.gpr .x11 = σ.gpr .x11 := by
  have fit := hp.tab_fit
  have o : tabOff = 3072 := rfl
  have w : tabLen = 32 := rfl
  have rd : ∀ d, 3072 ≤ d → d ≤ 3088 → InRegions (σ.rd ++ σ.wr) (W σ + BitVec.ofNat 64 d) 16 := by
    intro d lo hi
    refine ⟨tabR (W σ), List.mem_append_left _ (by rw [hp.rd]; simp [sha2Fam]), ?_⟩
    exact Offset.contains (W σ) (e := tabOff) (d := d) (n := 16) (k := tabLen) (by omega) (by omega) (by omega)
  let a := σ.write .x .x9 (σ.syms kName)
  have u := Upd.write64 σ .x9 (σ.syms kName)
  have v := Upd.write64 a .x13 (a.syms maskName)
  unfold init
  refine WP.of_syms (WP.cons exec_adrSym (WP.cons exec_adrSym ?_))
  refine wp_ldrq (a := W σ + BitVec.ofNat 64 3072) (by decide) rfl (rd _ (by decide) (by decide)) fun t₁ q₁ => ?_
  refine wp_ldrq (a := W σ + BitVec.ofNat 64 3088) (by decide) (by rw [q₁.gpr]; rfl)
    (by rw [q₁.rd, q₁.wr]; exact rd _ (by decide) (by decide)) fun t₂ q₂ =>
    WP.block_nil fun sy => ?_
  have g : ∀ r, r ≠ .x9 → r ≠ .x13 → t₂.gpr r = σ.gpr r := fun r h₉ h₁₃ => by
    rw [q₂.gpr, q₁.gpr]; exact (v.other _ h₁₃).trans (u.other _ h₉)
  have m : t₂.mem = σ.mem := by rw [q₂.mem, q₁.mem]; rfl
  refine ⟨⟨⟨fun r hr => g _ (by revert r; decide) (by revert r; decide),
    by rw [q₂.sp, q₁.sp]; rfl, fun r hr => ?_⟩, by rw [q₂.wr, q₁.wr]; rfl,
    by rw [g _ (by decide) (by decide)]; simp [laneP], g _ (by decide) (by decide),
    g _ (by decide) (by decide),
    by rw [q₂.gpr, q₁.gpr, sy]; exact (v.other _ (by decide)).trans u.gpr,
    by rw [q₂.gpr, q₁.gpr, sy]; exact v.gpr, ?_, ?_⟩,
    by rw [m]; exact ⟨Frame.refl _ _, fun _ _ _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    g _ (by decide) (by decide)⟩
  · rw [q₂.other _ (by revert r; decide), q₁.other _ (by revert r; decide)]; rfl
  · rw [q₂.other _ (by decide), q₁.v]
    have e := read_abcd σ.mem (W σ + BitVec.ofNat 64 3072)
    rw [Offset.add_add] at e
    exact e
  · rw [q₂.v, q₁.mem]
    have e := read_efgh σ.mem (W σ + BitVec.ofNat 64 3072)
    rw [Offset.add_add] at e
    exact e

theorem pairs_ok {n : Nat} (hn : n = 1 ∨ n = 2) (cnt₀ : σ.gpr .x11 = BitVec.ofNat 64 n) (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64 ∨ len σ = 80) :
    WP isa pairs σ fun t => abiPreserved σ t ∧ (thash4Contract sha2Fam 16 (2 * n)).post σ t := by
  unfold pairs
  refine WP.seq (WP.mono (init_ok hp) fun s ⟨b, p, cnt⟩ => ?_)
  refine WP.mono (count_loop .x11 (N := n) (by omega) (by omega)
    (P := fun i t => Base σ (2 * i) t ∧ Progress σ (2 * i) t.mem)
    ?_ ⟨b, p⟩ (cnt.trans cnt₀)) fun t ⟨bt, pt⟩ => ⟨bt.abi, fun ht k hk => ?_, pt.frame⟩
  · intro i hi u hu hx
    refine WP.mono (pair_ok hp l (by omega) hu.1 hu.2) fun v ⟨bv, pv, cv⟩ => ?_
    rw [Nat.mul_add, Nat.mul_one]
    refine ⟨⟨bv, pv⟩, ?_⟩
    rw [cv, hx, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Proof.MdStream.AArch64.sub_ofNat (by omega)]
    congr 1
  · have e : tabHV σ = md.compressList Spec.Sha256.H0 (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)) 1 := ht
    rw [pt.done k hk, e]
    show _ = sha2Th (key σ 16) (msg σ k) 16
    rw [sha2Th_blocks (key σ 16) (msg σ k) (by rw [length_msg]; omega)]
    rfl

def pairContract (n : Nat) : Contract isa :=
  { thash4Contract sha2Fam 16 (2 * n) with
    pre := fun s => Thash4Pre sha2Fam 16 s ∧ (len s = 64 ∨ len s = 80) ∧ s.gpr .x11 = BitVec.ofNat 64 n }

open VG.Proof.Sha3.AArch64 (wp_addImm)

theorem runPairs_ok {n : Nat} (hn : n = 1 ∨ n = 2) (hp : Thash4Pre sha2Fam 16 σ)
    (l : len σ = 64 ∨ len σ = 80) :
    WP isa (runPairs n) σ fun t => abiPreserved σ t ∧ (thash4Contract sha2Fam 16 (2 * n)).post σ t := by
  unfold runPairs
  let a := σ.write .x .x15 (σ.gpr .x30 + BitVec.ofNat 64 0)
  let b := a.write .x .x11 (BitVec.ofNat 64 n)
  have h : (pairContract n).pre (b.callEntry.withRegions σ.rd σ.wr) := by
    exact ⟨⟨hp.rd, hp.wr, hp.lanes_work, hp.lanes_fit, hp.work_fit, hp.len_pos, hp.len_mod, hp.len_le,
      hp.out_eq, hp.out_fit, hp.sp_le, hp.stk_lanes, hp.stk_work, hp.len_ok, hp.tab_fit⟩, l, rfl⟩
  refine WP.seq (WP.cons (s' := a) (by simp [a, exec, State.read]) (WP.cons (s' := b) ?_ (WP.block_nil ?_)))
  · rcases hn with rfl | rfl <;> rfl
  refine WP.seq (WP.callV (k := pairContract n) (fun s ⟨pre, hl, hc⟩ => pairs_ok hn hc pre hl) h
    (Covers.of_sub fun r e => ⟨r, e, 0, by simp, by simp⟩) (Covers.of_sub fun r e => ⟨r, e, 0, by simp, by simp⟩) (fun t _ _ sp _ cs keep vs post => ?_))
  have ret := keep .x15 (by decide) (by decide +kernel)
  refine wp_addImm (by decide) fun u hu => WP.block_nil ⟨⟨fun r hr => ?_, hu.sp.trans sp, fun r hr => ?_⟩, ?_⟩
  · by_cases he : r = .x30
    · subst r; rw [hu.gpr, ret]; simp [a, b, State.write]
    rw [hu.other _ he, cs _ hr he]
    have h15 : r ≠ .x15 := by revert r; decide
    have h11 : r ≠ .x11 := by revert r; decide
    simp [a, b, State.write, h11, h15]
  · rw [hu.vec]; exact vs r hr
  · simp only [thash4Contract, hu.mem]; exact post

theorem narrow_ok (C : Proof.Sha256.AArch64.Compress) (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa (Impl.SlhDsa.AArch64.Sha2Pair.narrow (Impl.SlhDsa.AArch64.Thash4Sha2.thash1 C.name C.code)) σ fun t =>
      abiPreserved σ t ∧ narrowPost σ t := by
  let s := σ.write .x .x14 (σ.gpr .x2 - BitVec.ofNat 64 64)
  have e := Upd.write64 σ .x14 (σ.gpr .x2 - BitVec.ofNat 64 64)
  have pre : Thash4Pre sha2Fam 16 s := by
    exact ⟨hp.rd, hp.wr, hp.lanes_work, hp.lanes_fit, hp.work_fit, hp.len_pos, hp.len_mod, hp.len_le,
      hp.out_eq, hp.out_fit, hp.sp_le, hp.stk_lanes, hp.stk_work, hp.len_ok, hp.tab_fit⟩
  unfold Impl.SlhDsa.AArch64.Sha2Pair.narrow
  refine WP.seq (WP.cons (s' := s) (by simp [s, exec, State.read]) (WP.block_nil ?_))
  refine WP.ite _ (eval_nonzero s .x14) (fun h => ?_) fun h => ?_
  · refine WP.mono (Thash4Sha2.correct1 C pre) fun t ⟨a, p⟩ =>
      ⟨⟨fun r hr => (a.1 r hr).trans (e.other _ (by revert r; decide)), a.2⟩, p, fun he => ?_⟩
    rw [e.gpr, he] at h
    contradiction
  · have z : s.gpr .x14 = 0 := by simpa using h
    rw [e.gpr] at z
    have eq : σ.gpr .x2 = BitVec.ofNat 64 64 := by
      apply BitVec.eq_of_toNat_eq; have h := congrArg BitVec.toNat z
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at h; rw [BitVec.toNat_ofNat]; omega
    have hl : len s = 64 := by change (σ.gpr .x2).toNat = 64; rw [eq]; rfl
    refine WP.mono (runPairs_ok (.inl rfl) pre (.inl hl)) fun t ⟨a, ho, hf⟩ =>
      ⟨⟨fun r hr => (a.1 r hr).trans (e.other _ (by revert r; decide)), a.2⟩,
        ⟨fun ht => ho ht 0 (by decide), hf⟩, fun _ => ⟨ho, hf⟩⟩

theorem dispatch_ok (C : Proof.Sha256.AArch64.Compress) (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa (dispatch (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 C.name C.code)) σ fun t =>
      abiPreserved σ t ∧ (thash4Contract sha2Fam 16).post σ t := by
  let s := σ.write .x .x14 (σ.gpr .x2 - BitVec.ofNat 64 64)
  have e := Upd.write64 σ .x14 (σ.gpr .x2 - BitVec.ofNat 64 64)
  have pre : Thash4Pre sha2Fam 16 s := by
    exact ⟨hp.rd, hp.wr, hp.lanes_work, hp.lanes_fit, hp.work_fit, hp.len_pos, hp.len_mod, hp.len_le,
      hp.out_eq, hp.out_fit, hp.sp_le, hp.stk_lanes, hp.stk_work, hp.len_ok, hp.tab_fit⟩
  unfold dispatch
  refine WP.seq (WP.cons (s' := s) (by simp [s, exec, State.read]) (WP.block_nil ?_))
  have choose (t : State) (ht : Thash4Pre sha2Fam 16 t) (off : Nat)
      (ho : off = 64 ∨ off = 80) (flag : t.gpr .x14 = t.gpr .x2 - BitVec.ofNat 64 off) :
      WP isa (.ite (.nonzero .x .x14) (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 C.name C.code) (runPairs 2)) t fun u =>
        abiPreserved t u ∧ (thash4Contract sha2Fam 16).post t u := by
    refine WP.ite _ (eval_nonzero t .x14) (fun _ => Thash4Sha2.correct C ht) fun h => runPairs_ok (.inr rfl) ht ?_
    have hx : t.gpr .x14 = 0 := by simpa using h
    rw [flag] at hx
    have m := congrArg BitVec.toNat hx
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at m
    unfold len
    omega
  refine WP.seq (WP.ite _ (eval_nonzero s .x14) (fun _ => ?_) fun _ => ?_)
  · let t := s.write .x .x14 (s.gpr .x2 - BitVec.ofNat 64 80)
    have u := Upd.write64 s .x14 (s.gpr .x2 - BitVec.ofNat 64 80)
    have ht : Thash4Pre sha2Fam 16 t :=
      ⟨hp.rd, hp.wr, hp.lanes_work, hp.lanes_fit, hp.work_fit, hp.len_pos, hp.len_mod, hp.len_le,
        hp.out_eq, hp.out_fit, hp.sp_le, hp.stk_lanes, hp.stk_work, hp.len_ok, hp.tab_fit⟩
    refine WP.cons (s' := t) (by simp [t, exec, State.read]) (WP.block_nil ?_)
    exact WP.mono (choose t ht 80 (.inr rfl) u.gpr) fun v ⟨a, p⟩ =>
      ⟨⟨fun r hr => (a.1 r hr).trans ((u.other _ (by revert r; decide)).trans (e.other _ (by revert r; decide))), a.2⟩, p⟩
  · exact WP.block_nil (WP.mono (choose s pre 64 (.inl rfl) e.gpr) fun t ⟨a, p⟩ =>
      ⟨⟨fun r hr => (a.1 r hr).trans (e.other _ (by revert r; decide)), a.2⟩, p⟩)

end

end VG.Proof.SlhDsa.AArch64.Sha2Pair
