module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedAvx2
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Zmm
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
import VerifiedGarbage.Proof.MlKem.X86_64.S4Cmp
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Parse
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

-- separate module: only a CPU with AVX512_VBMI2 runs this, and it costs more to check than its imports.

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_bounded_poly_vbmi2`

The first loop of the sampler with AVX-512 (`rbLoopZ`). The 32 half-bytes of 16
bytes are in the words of `zmm0` (`cand_ok`), and a mask of those accepted in
`eax`. `vpcompressw`, which leaks what it moves, moves the numbers of those
accepted, which are public, and `vpermw` the half-bytes with them (`comp_ok`),
which the store then adds to the list (`put_ok`). The last loop
(`rbExpandZ`) makes the same coefficients as the baseline one, sixteen at a
time, reading them in a table in registers. The rest of the function is the scalar one's.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.RejBoundedZ

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Proof.MlKem.X86_64.S4
open VG.Proof.MlKem.X86_64.D12Y (wp_vzu)
open VG.Impl.MlDsa.X86_64.Sample
open VG.Impl.MlKem.X86_64 (at_)
open VG.Proof.MlDsa.X86_64.Sample.RejBounded VG.Proof.MlDsa.X86_64.Sample.RejBoundedShort
open VG.Proof.MlDsa.X86_64.Sample.RejBoundedY (nb nb_lt foldl_hbA ok_iff le_same)
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (H)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.Sha3.X86_64 (WP.cons)

/-! ## The half-bytes of sixteen bytes -/

/-- Half-byte `k` of the output from byte `t`. -/
abbrev Nb (σ : State) (t k : Nat) : Nat := nb (fun i => (Zb σ (t + i)).toNat) k

/-- Whether it is accepted. -/
abbrev Ok (σ : State) (t k : Nat) : Bool := decide (Nb σ t k < rbB (etaOf σ))

/-- The numbers of those accepted of the 32 half-bytes from byte `t`. -/
abbrev Sel (σ : State) (t : Nat) : List Nat := (List.range 32).filter (Ok σ t)

theorem ac_foldl (σ : State) (t : Nat) : ∀ n, Ac σ (t + n) = ((List.range (2 * n)).map (Nb σ t)).foldl (hbA (etaOf σ)) (Ac σ t)
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, ac_succ, ac_foldl σ t n, stA, show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.foldl_append, List.foldl_append]
    have e0 : Nb σ t (2 * n) = (Zb σ (t + n)).toNat % 16 := by
      rw [Nb, nb, ifp (Nat.mul_mod_right 2 n), Nat.mul_div_cancel_left _ (by decide)]
    have e1 : Nb σ t (2 * n + 1) = (Zb σ (t + n)).toNat / 16 := by
      rw [Nb, nb, ifn (by omega_using []), show (2 * n + 1) / 2 = n by omega_using []]
    rw [← e0, ← e1]; rfl

/-- Sixteen bytes add their accepted half-bytes to the list. -/
theorem ac_sel (σ : State) (t : Nat) : Ac σ (t + 16) = Ac σ t ++ (Sel σ t).map (Nb σ t) := by
  rw [ac_foldl σ t 16, foldl_hbA, List.filter_map]; rfl

theorem sel_len (σ : State) (t : Nat) : (Sel σ t).length ≤ 32 :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

/-- The half-byte `4 i + r` of the bytes of `X`, in its word `i`. -/
theorem wordZ_nb (X : BitVec 512) (i : Nat) {r : Nat} (hr : r < 4) :
    (wordZ X i >>> (4 * r) &&& 15#16).toNat = nb (fun k => (byteZ X k).toNat) (4 * i + r) := by
  have e : wordZ X i = byteZ X (2 * i + 1) ++ byteZ X (2 * i) := by
    apply BitVec.eq_of_getLsbD_eq; intro m hm
    rw [BitVec.getLsbD_append]
    by_cases a : m < 8
    · simp only [BitVec.getLsbD_extractLsb', hm, a, decide_true, Bool.true_and]
      exact congrArg _ (by omega_using [])
    · simp only [BitVec.getLsbD_extractLsb', hm, a, decide_true, decide_false, Bool.true_and,
        show m - 8 < 8 by omega_using [hm, a]]
      exact congrArg _ (by omega_using [a])
  have h0 := (byteZ X (2 * i)).isLt
  have h1 := (byteZ X (2 * i + 1)).isLt
  have ev : (wordZ X i).toNat = 256 * (byteZ X (2 * i + 1)).toNat + (byteZ X (2 * i)).toNat := by
    rw [e, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, show (2 : Nat) ^ 8 = 256 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (i := 8) h0]
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, ev, show (15#16).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, nb]
  rcases (by omega_using [hr] : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [ifp (show (4 * i + 0) % 2 = 0 by omega_using []), show (4 * i + 0) / 2 = 2 * i by omega_using []]; omega_using [h0, h1]
  · rw [ifn (show ¬ (4 * i + 1) % 2 = 0 by omega_using []), show (4 * i + 1) / 2 = 2 * i by omega_using []]; omega_using [h0, h1]
  · rw [ifp (show (4 * i + 2) % 2 = 0 by omega_using []), show (4 * i + 2) / 2 = 2 * i + 1 by omega_using []]; omega_using [h0, h1]
  · rw [ifn (show ¬ (4 * i + 3) % 2 = 0 by omega_using []), show (4 * i + 3) / 2 = 2 * i + 1 by omega_using []]; omega_using [h0, h1]

/-! ## The constants -/

/-- The constants of the loop. -/
structure ZK (η : Nat) (s : State) : Prop where
  c8 : ∀ j < 32, s.zword .xmm8 j = BitVec.ofNat 16 j
  c9 : ∀ j < 32, (s.zword .xmm9 j).toNat % 32 = j / 4
  c10 : ∀ j < 32, s.zword .xmm10 j = BitVec.ofNat 16 (4 * (j % 4))
  c11 : ∀ j < 32, s.zword .xmm11 j = 15#16
  c12 : ∀ j < 32, s.zword .xmm12 j = BitVec.ofNat 16 (rbB η)

theorem zword_congr {s s' : State} {r : XReg} (h : ∀ l < 4, s'.zlane r l = s.zlane r l) {j : Nat} (hj : j < 32) :
    s'.zword r j = s.zword r j := by
  rw [State.zword, State.zword, h _ (by omega_using [hj])]

theorem ZK.of {η : Nat} {s s' : State} (h : ZK η s)
    (hl : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12], ∀ l < 4, s'.zlane r l = s.zlane r l) : ZK η s' :=
  ⟨fun j hj => by rw [zword_congr (hl _ (by decide)) hj, h.c8 j hj], fun j hj => by rw [zword_congr (hl _ (by decide)) hj, h.c9 j hj],
    fun j hj => by rw [zword_congr (hl _ (by decide)) hj, h.c10 j hj], fun j hj => by rw [zword_congr (hl _ (by decide)) hj, h.c11 j hj],
    fun j hj => by rw [zword_congr (hl _ (by decide)) hj, h.c12 j hj]⟩

/-- `s'` is `s` but for the registers `rs` and the vector registers `xs`. -/
structure CU (rs : List Reg) (xs : List XReg) (s s' : State) : Prop where
  keep : Keep rs s s'
  other : ∀ r, r ∉ xs → ∀ l < 4, s'.zlane r l = s.zlane r l
  mem : s'.mem = s.mem
  syms : s'.syms = s.syms

theorem CU.trans {rs rs' : List Reg} {xs xs' : List XReg} {s s' s'' : State} (h : CU rs xs s s') (h' : CU rs' xs' s' s'') :
    CU (rs ++ rs') (xs ++ xs') s s'' :=
  ⟨h.keep.trans h'.keep, fun r hr l hl => by
      have hr := not_or.mp (fun e => hr (List.mem_append.mpr e))
      rw [h'.other r hr.2 l hl, h.other r hr.1 l hl], h'.mem.trans h.mem, h'.syms.trans h.syms⟩

theorem _root_.VG.Proof.MlKem.X86_64.S4.ZUpd.cu {s s' : State} {d : XReg} {v : Nat → BitVec 128} (h : ZUpd s s' d v) : CU [] [d] s s' :=
  ⟨⟨fun _ _ => by rw [h.gpr], h.rd, h.wr⟩, fun r hr => h.other r (fun e => hr (List.mem_singleton.mpr e)), h.mem, h.syms⟩

/-- `s'` is `s` with `v` in `d`, but for the flags. -/
structure GZ (s s' : State) (d : Reg) (v : BitVec 64) : Prop extends GUpd s s' d v where
  zl : ∀ x l, s'.zlane x l = s.zlane x l

theorem GZ.setReg (s : State) (d : Reg) (v : BitVec 64) : GZ s (s.setReg d v) d v := ⟨GUpd.setReg s d v, fun _ _ => rfl⟩

theorem GZ.withFlags (s : State) (cf o zf sf : Option Bool) (d : Reg) (v : BitVec 64) : GZ s ((s.setFlags cf o zf sf).setReg d v) d v :=
  ⟨GUpd.withFlags s cf o zf sf d v, fun _ _ => rfl⟩

theorem GZ.cu {s s' : State} {d : Reg} {v : BitVec 64} (h : GZ s s' d v) : CU [d] [] s s' :=
  ⟨⟨fun _ hr => h.other _ (fun e => hr (List.mem_singleton.mpr e)), h.rd, h.wr⟩, fun r _ l _ => h.zl r l, h.mem, h.syms⟩

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_gaddi {d : Reg} {v : BitVec 32} (k : ∀ s', GZ s s' d (s.gpr d + v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q := WP.cons rfl (k _ (GZ.withFlags _ _ _ _ _ _ _))

theorem wp_gadd {d r : Reg} (k : ∀ s', GZ s s' d (s.gpr d + s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.reg r) :: is)) s Q := WP.cons rfl (k _ (GZ.withFlags _ _ _ _ _ _ _))

theorem wp_gsubi {d : Reg} {v : BitVec 32} (k : ∀ s', GZ s s' d (s.gpr d - v.signExtend 64) →
      s'.zf = some (s.gpr d - v.signExtend 64 == 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q := WP.cons rfl (k _ (GZ.withFlags _ _ _ _ _ _ _) rfl)

theorem wp_zst {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 64)
    (k : ∀ s', s'.gpr = s.gpr → (∀ x l, s'.zlane x l = s.zlane x l) → s'.mem = s.mem.writeW a (s.zmm r) →
      s'.rd = s.rd → s'.wr = s.wr → s'.syms = s.syms → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdqu32Store m r :: is)) s Q := by
  refine WP.cons (s' := s.setMem (s.mem.writeW a (s.zmm r))) ?_ (k _ rfl (fun _ _ => rfl) rfl rfl rfl rfl)
  simp only [exec, ha, State.store512_eq]
  exact ite_eq_left hout

end

theorem constZ_ok (r : XReg) (v : BitVec 64) (s : State) : WP isa (.block (rbConstZ r v)) s fun s' =>
    CU [.rax] [r] s s' ∧ ∀ l < 4, s'.zlane r l = v ++ v := by
  refine WP.cons (s' := s.setReg .rax v) rfl ?_
  have u0 := GZ.setReg s .rax v
  generalize s.setReg .rax v = s0 at u0 ⊢
  refine WP.cons (s' := s0.setV .l128 r ((0 : BitVec 64) ++ s0.gpr .rax) 0) rfl ?_
  have u1 := ZUpd.setV128 s0 r ((0 : BitVec 64) ++ s0.gpr .rax) 0
  generalize s0.setV .l128 r ((0 : BitVec 64) ++ s0.gpr .rax) 0 = s1 at u1 ⊢
  refine WP.cons (s' := (ZOp.vpbroadcastq r r).exec s1) rfl (WP.block_nil ?_)
  have u2 : ZUpd s1 ((ZOp.vpbroadcastq r r).exec s1) r fun _ => qword (s1.xmm r) 0 ++ qword (s1.xmm r) 0 :=
    ⟨fun l hl => by rw [zlane_vpbroadcastq _ _ _ _ hl, ifp rfl], fun x hx l hl => by rw [zlane_vpbroadcastq _ _ _ _ hl, ifn hx],
      rfl, rfl, rfl, rfl, rfl⟩
  generalize (ZOp.vpbroadcastq r r).exec s1 = s2 at u2 ⊢
  have e : s1.xmm r = (0 : BitVec 64) ++ v := by
    have := u1.val 0 (by decide)
    rw [ifp rfl, u0.gpr] at this
    exact this
  refine ⟨⟨(u0.cu.trans (u1.cu.trans u2.cu)).keep, fun x hx => (u0.cu.trans (u1.cu.trans u2.cu)).other x (by simpa using hx),
    (u0.cu.trans (u1.cu.trans u2.cu)).mem, (u0.cu.trans (u1.cu.trans u2.cu)).syms⟩, fun l hl => ?_⟩
  rw [u2.val l hl, e, Arith.qword_app0]

/-- Byte `d` of the table. -/
theorem tbl_ea (st : State) (d : Nat) (hd : d < 2 ^ 31) (hst : st.gpr .r11 = st.syms rbTblZName) :
    (st.ea (at_ .r11 d) - st.syms rbTblZName).toNat = d := by
  rw [ea_at, hst, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hd])]

theorem zword_lane {s : State} {r : XReg} {f : Nat → BitVec 128} (h : ∀ l < 4, s.zlane r l = f l) {j : Nat} (hj : j < 32) :
    s.zword r j = word (f (j / 8)) (j % 8) := by
  rw [State.zword, h _ (by omega_using [hj])]

theorem consts_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) :
    WP isa (.block (rbConstsZ η)) s fun s' => ZK η s' ∧ Keep [.r11, .rax] s s' ∧ s'.mem = s.mem := by
  refine WP.cons (s' := s.setReg .r11 (s.syms rbTblZName)) rfl ?_
  have u0 := GZ.setReg s .r11 (s.syms rbTblZName)
  generalize s.setReg .r11 (s.syms rbTblZName) = s0 at u0 ⊢
  have t0 : s0.gpr .r11 = s0.syms rbTblZName := by rw [u0.gpr, u0.syms]
  refine Parse.wp_ztbl (o := 0) t0 (tbl_ea _ _ (by decide) t0) (by decide) fun s1 u1 => ?_
  refine WP.cons rfl ?_
  have u2 := ZUpd.setZ s1 .xmm9 fun i => ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 i) 2
  change WP isa _ (s1.setZ .xmm9 (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 0) 2) (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 1) 2)
    (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 2) 2) (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 3) 2)) _
  generalize s1.setZ .xmm9 (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 0) 2) (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 1) 2)
    (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 2) 2) (ZShiftOp.vpsrlq.sse.eval (s1.zlane .xmm8 3) 2) = s2 at u2 ⊢
  rw [List.append_eq, List.nil_append, WP.block_append_iff]
  refine WP.mono (constZ_ok .xmm10 _ s2) fun s3 ⟨u3, v3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (constZ_ok .xmm11 _ s3) fun s4 ⟨u4, v4⟩ => WP.mono (constZ_ok .xmm12 _ s4) fun s5 ⟨u5, v5⟩ => ?_
  have a : CU _ _ s s5 := u0.cu.trans (u1.cu.trans (u2.cu.trans (u3.trans (u4.trans u5))))
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, a.keep.mono (by decide), a.mem⟩
  · rw [zword_lane (fun l hl => (u5.other _ (by decide) l hl).trans ((u4.other _ (by decide) l hl).trans ((u3.other _ (by decide) l hl).trans
      ((u2.other _ (by decide) l hl).trans (u1.val l hl))))) hj]
    revert j; decide
  · rw [zword_lane (fun l hl => (u5.other _ (by decide) l hl).trans ((u4.other _ (by decide) l hl).trans ((u3.other _ (by decide) l hl).trans
      ((u2.val l hl).trans (by rw [u1.val l hl]))))) hj]
    revert j; decide
  · rw [zword_lane (fun l hl => (u5.other _ (by decide) l hl).trans ((u4.other _ (by decide) l hl).trans (v3 l hl))) hj]
    revert j; decide
  · rw [zword_lane (fun l hl => (u5.other _ (by decide) l hl).trans (v4 l hl)) hj]
    revert j; decide
  · rw [zword_lane v5 hj]
    rcases hη with rfl | rfl <;> (revert j; decide)

/-! ## The candidates -/

/-- A state with the 32 half-bytes from byte `t` in `zmm0`, and the mask of those accepted in `rax`. -/
structure CZ (σ : State) (pos : BitVec 64) (t : Nat) (s : State) : Prop where
  ls : LS σ pos 272 16 t s
  zk : ZK (etaOf σ) s
  z0 : ∀ j < 32, (s.zword .xmm0 j).toNat = Nb σ t j
  rax : ∀ j < 64, (s.gpr .rax).getLsbD j = (decide (j < 32) && Ok σ t j)

theorem ls_keep {σ : State} {pos : BitVec 64} {t : Nat} {s s' : State} (h : LS σ pos 272 16 t s) (hm : s'.mem = s.mem)
    (hk : Keep [.rax, .rdx] s s') : LS σ pos 272 16 t s' := ⟨h.toPB.keep hm hk, h.dvd, h.lt, h.len⟩

theorem byteZ_readW (m : Mem) (a : Addr) {k : Nat} (hk : k < 64) : byteZ (m.readW a 512) k = m (a + BitVec.ofNat 64 k) := by
  rw [byteZ, byte_readW _ _ (by omega_using [hk])]

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

theorem cand_ok {t : Nat} {s : State} (h : LS σ pos 272 16 t s) (hc : ZK (etaOf σ) s) :
    WP isa (.block rbCandZ) s (CZ σ pos t) := by
  have hle := h.add_le
  generalize hX : s.mem.readW (s.gpr .rsi) 512 = X
  have hb : ∀ k < 16, (byteZ X k).toNat = (Zb σ (t + k)).toNat := fun k hk => by
    have e : s.gpr .rsi + BitVec.ofNat 64 k = (spOf σ pos).at' 840 + BitVec.ofNat 64 (t + k) := by
      rw [h.rsi, at_add, at_add, Nat.add_assoc]
    have := congrArg (fun L => L.getD (t + k) 0) h.out
    rw [Proof.MlKem.bytesAt_getD _ _ (by omega_using [hk, hle])] at this
    rw [← hX, byteZ_readW _ _ (by omega_using [hk]), e, this, Zb, ← H_take (B σ) (show t + k + 1 ≤ 272 by omega_using [hk, hle]),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self _)]
  refine wp_zld (a := s.gpr .rsi) (by rw [ea_at, add_ofNat_zero])
      (by rw [h.rsi]; exact inScrRd (spOk hp) h.env (by omega_using [hle])) fun s1 u1 =>
    wp_zpermw fun s2 u2 => wp_zsrlvw fun s3 u3 => wp_zbin fun s4 u4 =>
    wp_zcmplt fun s5 r5 g5 z5 m5 rd5 wr5 _ => WP.block_nil ?_
  have c1 : ZK (etaOf σ) s1 := hc.of fun r hr l hl => u1.other r (by rintro rfl; revert hr; decide) l hl
  have c2 : ZK (etaOf σ) s2 := c1.of fun r hr l hl => u2.other r (by rintro rfl; revert hr; decide) l hl
  have c3 : ZK (etaOf σ) s3 := c2.of fun r hr l hl => u3.other r (by rintro rfl; revert hr; decide) l hl
  have c4 : ZK (etaOf σ) s4 := c3.of fun r hr l hl => u4.other r (by rintro rfl; revert hr; decide) l hl
  have w1 : ∀ j < 32, s1.zword .xmm0 j = wordZ X j := fun j hj => by
    rw [State.zword, u1.val _ (by omega_using [hj]), hX, zlane_load X j]
  have w2 : ∀ j < 32, s2.zword .xmm0 j = wordZ X (j / 4) := fun j hj => by
    rw [zword_zupd u2 hj, word_ofWords _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, State.permWord, c1.c9 j hj,
      w1 _ (by omega_using [hj])]
  have w3 : ∀ j < 32, s3.zword .xmm0 j = wordZ X (j / 4) >>> (4 * (j % 4)) := fun j hj => by
    have e : (BitVec.ofNat 16 (4 * (j % 4))).toNat = 4 * (j % 4) := by rw [BitVec.toNat_ofNat]; omega_using []
    rw [zword_zupd u3 hj, word_ofWords _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, State.srlvWord, c2.c10 j hj, w2 j hj]
    dsimp only
    rw [e, ifp (by omega_using [])]
  have w4 : ∀ j < 32, (s4.zword .xmm0 j).toNat = Nb σ t j := fun j hj => by
    rw [zword_zupd u4 hj, ZBinOp.sse, word_pand]
    change (s3.zword .xmm0 j &&& s3.zword .xmm11 j).toNat = _
    rw [w3 j hj, c3.c11 j hj, wordZ_nb X _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, Nb, nb, nb]
    rw [hb _ (by omega_using [hj])]
  have hm : (cmpltuMask s4 .xmm0 .xmm12).toNat = bsum (Ok σ t) 32 := by
    rw [cmpltuMask, BitVec.toNat_ofNat, foldl_bsum (Ok σ t) 32 fun j hj => ?_]
    · exact Nat.mod_eq_of_lt (bsum_lt _ 32)
    · have := rbB_le (etaOf σ)
      rw [w4 j hj, c4.c12 j hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [this])]
      exact decide_eq_true_iff.symm
  have g4 : s4.gpr = s.gpr := by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr]
  refine ⟨ls_keep h (by rw [m5, u4.mem, u3.mem, u2.mem, u1.mem]) ⟨fun r hr => ?_, by rw [rd5, u4.rd, u3.rd, u2.rd, u1.rd],
    by rw [wr5, u4.wr, u3.wr, u2.wr, u1.wr]⟩, c4.of fun r _ l _ => z5 r l, fun j hj => ?_, fun j hj => ?_⟩
  · rw [g5 r (fun e => hr (by rw [e]; decide)), g4]
  · rw [State.zword, z5]; exact w4 j hj
  · show (s5.gpr .rax).toNat.testBit j = _
    rw [r5, BitVec.toNat_setWidth, hm, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bsum_lt _ 32) (by decide)), testBit_bsum]

/-! ## The compression and the store -/

/-- The accepted half-bytes at the bottom of `zmm0`, and their number in `rax`. -/
structure AZ (σ : State) (pos : BitVec 64) (t : Nat) (s : State) : Prop where
  ls : LS σ pos 272 16 t s
  zk : ZK (etaOf σ) s
  z0 : ∀ i < (Sel σ t).length, s.zword .xmm0 i = BitVec.ofNat 16 (((Sel σ t).map (Nb σ t)).getD i 0)
  rax : s.gpr .rax = BitVec.ofNat 64 (Sel σ t).length

omit hp in
theorem comp_ok {t : Nat} {s : State} (h : CZ σ pos t s) : WP isa (.block rbCompZ) s (AZ σ pos t) := by
  have u := ZUpd.setZ s .xmm1 fun i => ofWords fun n => compressWord s (s.gpr .rax) .xmm8 (8 * i + n)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩⟩
  generalize s.setZ .xmm1 _ _ _ _ = v at u ⊢
  refine wp_zpermw fun s' u' => WP.block_nil ?_
  have hlen := sel_len σ t
  have hs1 : ∀ i < (Sel σ t).length, (v.zword .xmm1 i).toNat = (Sel σ t).getD i 0 := fun i hi => by
    have hi' : i < 32 := by omega_using [hi, hlen]
    rw [zword_zupd u hi', word_ofWords _ (Nat.mod_lt _ (by decide)), compressWord, Nat.div_add_mod,
      List.filter_congr (q := Ok σ t) fun j hj => by
        have := List.mem_range.mp hj
        rw [h.rax j (by omega_using [this]), decide_eq_true this, Bool.true_and]]
    have h3 := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    rw [h.zk.c8 _ h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h3])]
  have k : Keep [.rax] s s' := ⟨fun r hr => by
      rw [u'.gpr, ← u.gpr]
      exact RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr), u'.rd.trans u.rd, u'.wr.trans u.wr⟩
  refine ⟨ls_keep h.ls (u'.mem.trans u.mem) (k.mono (by decide)), h.zk.of fun r hr l hl => (u'.other r (by rintro rfl; revert hr; decide) l hl).trans
    (u.other r (by rintro rfl; revert hr; decide) l hl), fun i hi => ?_, ?_⟩
  · have hi' : i < 32 := by omega_using [hi, hlen]
    have h3 := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
    rw [zword_zupd u' hi', word_ofWords _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, State.permWord]
    change v.zword .xmm0 ((v.zword .xmm1 i).toNat % 32) = _
    rw [hs1 i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Nat.mod_eq_of_lt h3, zword_congr (u.other _ (by decide)) h3]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    rw [← h.z0 _ h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [u'.gpr]
    show BitVec.ofNat 64 ((List.range 64).countP fun i => (v.gpr .rax).getLsbD i) = _
    rw [u.gpr, countP_low (p := Ok σ t) (f := fun i => (s.gpr .rax).getLsbD i) h.rax]

omit hp in
/-- The first words of `V` to the end of the list. -/
theorem wds_put {m : Mem} {p : Addr} {A L : List Nat} (h : Wds m p A) (hA : A.length < 1024) (hL : L.length ≤ 32) {V : BitVec 512}
    (hV : ∀ i < L.length, V.extractLsb' (8 * (2 * i)) (8 * 2) = BitVec.ofNat 16 (L.getD i 0)) :
    Wds (m.writeW (p + BitVec.ofNat 64 (2 * A.length)) V) p (A ++ L) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hi' : i < A.length
  · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hi']) (by omega_using [hi', hA]) (by omega_using [hA])) (by decide),
      List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD]
    exact h i hi'
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi')
    have hc : c < L.length := by omega_using [hi]
    rw [show p + BitVec.ofNat 64 (2 * (A.length + c)) = p + BitVec.ofNat 64 (2 * A.length) + BitVec.ofNat 64 (2 * c) by
        rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc],
      show (16 : Nat) = 8 * 2 from rfl, readW_writeW_inside _ _ _ (by omega_using [hc, hL]) (by decide), hV c hc,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

omit hp in
/-- `rbStepEnd` leaves the vector registers alone. -/
theorem stepEnd_zl (s : State) : WP isa (.block (rbStepEnd 16)) s fun s' => ∀ x l, s'.zlane x l = s.zlane x l := by
  unfold rbStepEnd rbEnd
  xrun
  exact fun _ _ => rfl

theorem put_ok {t : Nat} {s : State} (h : AZ σ pos t s) :
    WP isa (.block (([.vmovdqu32Store { base := .r9, index := some .rdi, scale := 2 } .xmm0, .alu .add .rdi (.reg .rax)] : List Instr) ++
      rbStepEnd 16)) s fun s' => (PB σ pos 272 (t + 16) (Ac σ (t + 16)) s' ∧ s'.zf = some (decide (Lst σ 272 (t + 16)))) ∧ ZK (etaOf σ) s' := by
  have hp' := spOk (pos := pos) hp
  have hA := h.ls.len
  have hL := sel_len σ t
  have eA := ac_sel σ t
  have nA : (Ac σ (t + 16)).length = (Ac σ t).length + (Sel σ t).length := by rw [eA, List.length_append, List.length_map]
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => PB σ pos 272 t (Ac σ (t + 16)) s' ∧ ZK (etaOf σ) s') ?_ fun s1 ⟨h1, k1⟩ =>
    WP.mono (WP.and (RejBounded.step_ok (u := 16) h1 (by decide) h.ls.add_le (by omega_using [nA, hA, hL])) (stepEnd_zl s1))
      fun s2 ⟨h2, z2⟩ => ⟨h2, k1.of fun r _ l _ => z2 r l⟩
  refine wp_zst (ea_nib s h.ls.r9 h.ls.rdi) (by rw [at_add]; exact inScr hp' h.ls.env (by omega_using [hA]))
    fun s1 g1 z1 m1 rd1 wr1 _ => wp_gadd fun s2 u2 => WP.block_nil ⟨?_, h.zk.of fun r _ l _ => (u2.zl r l).trans (z1 r l)⟩
  have hm : s2.mem = s.mem.writeW ((spOf σ pos).at' 1384 + BitVec.ofNat 64 (2 * (Ac σ t).length)) (s.zmm .xmm0) := u2.mem.trans m1
  have hk : Keep [.rdi] s s2 := ⟨fun r hr => by rw [u2.other r (by simpa using hr), g1], u2.rd.trans rd1, u2.wr.trans wr1⟩
  have hf : Frame [⟨(spOf σ pos).at' 1384, 576⟩] s.mem s2.mem := by
    rw [hm]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hA]) (by omega_using [hA]))
  refine ⟨Env.call hp' h.ls.env (rs := [⟨(spOf σ pos).at' 1384, 576⟩])
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by decide))
      hk.2.1 hk.2.2 (fun r hr => hk.gpr (by revert r; decide)) (hf.mono (by simp)), ?_, (hk.gpr (by decide)).trans h.ls.rsi,
    (hk.gpr (by decide)).trans h.ls.r9, ?_, (hk.gpr (by decide)).trans h.ls.rcx, ?_, fun e => (h.ls.stream e).frame hf
      (by simpa using disj_scr0 (P := spOf σ pos) (n := 200) (b := 1384) (m := 576) (by decide) (by decide))⟩
  · have hds := disj_scr (P := spOf σ pos) (a := 840) (n := 272) (b := 1384) (m := 576) (by decide) (by decide)
    rw [Proof.MlKem.bytesAt_frame hf (by simpa using hds) (by decide)]
    exact h.ls.out
  · rw [u2.gpr, g1, h.ls.rdi, h.rax, ← BitVec.ofNat_add, nA]
  · rw [hm, eA]
    refine wds_put h.ls.wds (by omega_using [hA]) (by rw [List.length_map]; exact hL) fun i hi => ?_
    rw [List.length_map] at hi
    rw [zmm_wordC s .xmm0 (by omega_using [hi, hL]), h.z0 i hi]

theorem start_ok {s : State} (h : LS σ pos 272 8 0 s) : WP isa (.block (rbConstsZ (etaOf σ))) s fun s' =>
    LS σ pos 272 16 0 s' ∧ ZK (etaOf σ) s' := by
  refine WP.mono (consts_ok (RejBounded.eta hp) s) fun s1 ⟨c1, k1, m1⟩ => ⟨?_, c1⟩
  exact ⟨⟨h.env.keep m1 (k1.mono (by decide)), by rw [m1]; exact h.out, (k1.gpr (by decide)).trans h.rsi,
    (k1.gpr (by decide)).trans h.r9, (k1.gpr (by decide)).trans h.rdi, (k1.gpr (by decide)).trans h.rcx, by rw [m1]; exact h.wds,
    fun e => (h.stream e).mem_eq m1⟩, by decide, h.lt, h.len⟩

theorem first_ok {s : State} (h : LS σ pos 272 8 0 s) :
    WP isa (rbLoopZ (etaOf σ)) s fun s' => ∃ t, LE σ pos 272 t s' := by
  refine WP.seq (WP.mono (start_ok hp h) fun s1 ⟨p1, c1⟩ => ?_)
  refine WP.seq (WP.mono (loop_gen (I := ZK (etaOf σ)) (by decide) (by decide) (fun t s h hc => WP.seq (WP.mono (cand_ok hp h hc) fun _ h1 =>
    WP.seq (WP.mono (comp_ok h1) fun _ h2 => put_ok hp h2))) p1 c1) fun s2 ⟨t, h2⟩ => ?_)
  exact wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil ⟨t, le_same h2 g3 m3 r3 w3⟩

end

/-! ## The coefficients -/

/-- The constants of `rbExpandBodyZ`. -/
structure EZ (η : Nat) (s : State) : Prop where
  c9 : ∀ j < 32, (s.zword .xmm9 j).toNat % 32 = j / 2
  c10 : ∀ j < 32, s.zword .xmm10 j = BitVec.ofNat 16 (16 * (j % 2))
  c11 : ∀ x < 16, s.zword .xmm11 (x + 16) ++ s.zword .xmm11 x = outW η (BitVec.ofNat 16 x)

theorem EZ.of {η : Nat} {s s' : State} (h : EZ η s) (hl : ∀ r ∈ [XReg.xmm9, .xmm10, .xmm11], ∀ l < 4, s'.zlane r l = s.zlane r l) :
    EZ η s' :=
  ⟨fun j hj => by rw [zword_congr (hl _ (by decide)) hj, h.c9 j hj], fun j hj => by rw [zword_congr (hl _ (by decide)) hj, h.c10 j hj],
    fun x hx => by rw [zword_congr (hl _ (by decide)) (by omega_using [hx]), zword_congr (hl _ (by decide)) (by omega_using [hx]), h.c11 x hx]⟩

theorem expandArgs_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) :
    WP isa (.block (rbExpandConstsZ η ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)), .mov .rdx (.reg .r15),
      .mov32 .rcx (.imm 16)] : List Instr))) s fun s' => (EZ η s' ∧ s'.gpr .rsi = s.gpr .rbx + BitVec.ofNat 64 1384 ∧
        s'.gpr .rdx = s.gpr .r15 ∧ s'.gpr .rcx = BitVec.ofNat 64 16 ∧ s'.mem = s.mem) ∧ Keep [.rsi, .rdx, .rcx, .r11, .rax] s s' := by
  have hrow : rbCoefRow η < 2 ^ 31 ∧ ∃ o, rbCoefRow η = 8 * o ∧ o + 8 ≤ rbTblZ.length ∧ (∀ x < 16,
      word (rbTblZ.getD (o + (2 * ((x + 16) / 8) + 1)) 0 ++ rbTblZ.getD (o + 2 * ((x + 16) / 8)) 0) ((x + 16) % 8) ++
        word (rbTblZ.getD (o + (2 * (x / 8) + 1)) 0 ++ rbTblZ.getD (o + 2 * (x / 8)) 0) (x % 8) = outW η (BitVec.ofNat 16 x)) := by
    rcases hη with rfl | rfl
    · exact ⟨by decide, 8, rfl, by decide, by decide⟩
    · exact ⟨by decide, 16, rfl, by decide, by decide⟩
  obtain ⟨hr1, o, hr2, ho, hrv⟩ := hrow
  refine WP.cons (s' := s.setReg .r11 (s.syms rbTblZName)) rfl ?_
  have u0 := GZ.setReg s .r11 (s.syms rbTblZName)
  generalize s.setReg .r11 (s.syms rbTblZName) = s0 at u0 ⊢
  have t0 : s0.gpr .r11 = s0.syms rbTblZName := by rw [u0.gpr, u0.syms]
  refine Parse.wp_ztbl (o := 0) t0 (tbl_ea _ _ (by decide) t0) (by decide) fun s1 u1 => ?_
  have t1 : s1.gpr .r11 = s1.syms rbTblZName := by rw [u1.gpr, u1.syms, t0]
  refine Parse.wp_ztbl (o := o) t1 (by rw [tbl_ea _ _ hr1 t1, hr2]) ho fun s2 u2 => ?_
  refine WP.cons rfl ?_
  have u3 := ZUpd.setZ s2 .xmm9 fun i => ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 i) 1
  change WP isa _ (s2.setZ .xmm9 (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 0) 1) (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 1) 1)
    (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 2) 1) (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 3) 1)) _
  generalize s2.setZ .xmm9 (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 0) 1) (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 1) 1)
    (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 2) 1) (ZShiftOp.vpsrlq.sse.eval (s2.zlane .xmm8 3) 1) = s3 at u3 ⊢
  rw [List.append_eq, List.append_eq, List.nil_append, WP.block_append_iff]
  refine WP.mono (constZ_ok .xmm10 _ s3) fun s4 ⟨u4, v4⟩ => ?_
  refine WP.cons (s' := s4.setReg .rsi (s4.gpr .rbx)) rfl ?_
  have u5 := GZ.setReg s4 .rsi (s4.gpr .rbx)
  generalize s4.setReg .rsi (s4.gpr .rbx) = s5 at u5 ⊢
  refine wp_gaddi fun s6 u6 => WP.cons (s' := s6.setReg .rdx (s6.gpr .r15)) rfl ?_
  have u7 := GZ.setReg s6 .rdx (s6.gpr .r15)
  generalize s6.setReg .rdx (s6.gpr .r15) = s7 at u7 ⊢
  refine WP.cons (s' := s7.setReg .rcx ((16 : BitVec 32).setWidth 64)) rfl ?_
  have u8 := GZ.setReg s7 .rcx ((16 : BitVec 32).setWidth 64)
  generalize s7.setReg .rcx ((16 : BitVec 32).setWidth 64) = s8 at u8 ⊢
  have a4 : CU _ _ s s4 := u0.cu.trans (u1.cu.trans (u2.cu.trans (u3.cu.trans u4)))
  have a : CU _ _ s s8 := a4.trans (u5.cu.trans (u6.cu.trans (u7.cu.trans u8.cu)))
  have z8 : ∀ r l, s8.zlane r l = s4.zlane r l := fun r l => by rw [u8.zl, u7.zl, u6.zl, u5.zl]
  have b11 : ∀ l < 4, s8.zlane .xmm11 l = rbTblZ.getD (o + (2 * l + 1)) 0 ++ rbTblZ.getD (o + 2 * l) 0 := fun l hl => by
    rw [z8, u4.other _ (by decide) l hl, u3.other _ (by decide) l hl, u2.val l hl]
  refine WP.block_nil ⟨⟨⟨fun j hj => ?_, fun j hj => ?_, fun x hx => ?_⟩, ?_, ?_, ?_, a.mem⟩, a.keep.mono (by decide)⟩
  · rw [zword_lane (fun l hl => (z8 _ l).trans ((u4.other _ (by decide) l hl).trans ((u3.val l hl).trans
      (by rw [u2.other _ (by decide) l hl, u1.val l hl])))) hj]
    revert j; decide
  · rw [zword_lane (fun l hl => (z8 _ l).trans (v4 l hl)) hj]
    revert j; decide
  · rw [zword_lane b11 (by omega_using [hx]), zword_lane b11 (by omega_using [hx])]; exact hrv x hx
  · rw [u8.other _ (by decide), u7.other _ (by decide), u6.gpr, u5.gpr, a4.keep.gpr (by decide)]; rfl
  · rw [u8.other _ (by decide), u7.gpr, u6.other _ (by decide), u5.other _ (by decide), a4.keep.gpr (by decide)]
  · rw [u8.gpr]; rfl

theorem word_por (a b : BitVec 128) (i : Nat) : word (XBinOp.eval .por a b) i = word a i ||| word b i := by
  simp only [XBinOp.eval, word, BitVec.extractLsb'_or]

/-- The two indices of a coefficient's halves. -/
theorem idx_ok : ∀ x < 16, (BitVec.ofNat 16 x ||| BitVec.ofNat 16 (16 * 0)).toNat % 32 = x ∧
    (BitVec.ofNat 16 x ||| BitVec.ofNat 16 (16 * 1)).toNat % 32 = x + 16 := by decide

/-- A coefficient is its two halves. -/
theorem dword_halves (X : BitVec 512) (e : Nat) :
    X.extractLsb' (32 * e) 32 = X.extractLsb' (8 * (2 * (2 * e + 1))) (8 * 2) ++ X.extractLsb' (8 * (2 * (2 * e))) (8 * 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  rw [BitVec.getLsbD_append]
  by_cases a : m < 8 * 2
  · simp only [BitVec.getLsbD_extractLsb', hm, a, decide_true, Bool.true_and]
    exact congrArg _ (by omega_using [])
  · simp only [BitVec.getLsbD_extractLsb', hm, a, decide_true, decide_false, Bool.true_and,
      show m - 8 * 2 < 8 * 2 by omega_using [hm, a]]
    exact congrArg _ (by omega_using [a])

/-- After `i` iterations of `rbExpandZ`. -/
structure ExZ (σ : State) (pos : BitVec 64) (A : List Nat) (i : Nat) (s : State) : Prop where
  dn : Dn σ pos A s
  cs : EZ (etaOf σ) s
  rsi : s.gpr .rsi = (spOf σ pos).at' (1384 + 32 * i)
  rdx : s.gpr .rdx = σ.gpr .rdx + BitVec.ofNat 64 (64 * i)
  val : ∀ k < 16 * i, k < A.length → coeffAt s.mem (σ.gpr .rdx) k = outW (etaOf σ) (BitVec.ofNat 16 (A.getD k 0))

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

theorem expand_step {A : List Nat} {i : Nat} (hi : i < 16) {s : State} (h : ExZ σ pos A i s) :
    WP isa (.block rbExpandBodyZ) s fun s' => ExZ σ pos A (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
      s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have hp' := spOk (pos := pos) hp
  have e1 : s.gpr .rdx = Arith.coeffAddr (σ.gpr .rdx) (16 * i) := by
    rw [h.rdx]; exact congrArg (σ.gpr .rdx + BitVec.ofNat 64 ·) (by omega_using [])
  generalize hX : s.mem.readW (s.gpr .rsi) 512 = X
  refine wp_zld (a := s.gpr .rsi) (by rw [ea_at, add_ofNat_zero]) (by rw [h.rsi]; exact inScrRd hp' h.dn.env (by omega_using [hi]))
    fun s1 u1 => wp_zpermw fun s2 u2 => wp_zbin fun s3 u3 => wp_zpermw fun s4 u4 => ?_
  have c1 : EZ (etaOf σ) s1 := h.cs.of fun r hr l hl => u1.other r (by rintro rfl; revert hr; decide) l hl
  have c2 : EZ (etaOf σ) s2 := c1.of fun r hr l hl => u2.other r (by rintro rfl; revert hr; decide) l hl
  have c3 : EZ (etaOf σ) s3 := c2.of fun r hr l hl => u3.other r (by rintro rfl; revert hr; decide) l hl
  have c4 : EZ (etaOf σ) s4 := c3.of fun r hr l hl => u4.other r (by rintro rfl; revert hr; decide) l hl
  have g4 : s4.gpr = s.gpr := by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr]
  have m4 : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  have w4 : s4.wr = s.wr := by rw [u4.wr, u3.wr, u2.wr, u1.wr]
  have r4 : s4.rd = s.rd := by rw [u4.rd, u3.rd, u2.rd, u1.rd]
  have v3 : ∀ j < 32, s3.zword .xmm0 j = wordZ X (j / 2) ||| BitVec.ofNat 16 (16 * (j % 2)) := fun j hj => by
    rw [zword_zupd u3 hj, ZBinOp.sse, word_por]
    change s2.zword .xmm0 j ||| s2.zword .xmm10 j = _
    rw [c2.c10 j hj, zword_zupd u2 hj, word_ofWords _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, State.permWord, c1.c9 j hj,
      State.zword, u1.val _ (by omega_using [hj]), hX, zlane_load X]
  have v4 : ∀ j < 32, s4.zword .xmm0 j = s3.zword .xmm11 ((s3.zword .xmm0 j).toNat % 32) := fun j hj => by
    rw [zword_zupd u4 hj, word_ofWords _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, State.permWord]
  have out : ∀ e < 16, ∀ x < 16, wordZ X e = BitVec.ofNat 16 x → (s4.zmm .xmm0).extractLsb' (32 * e) 32 = outW (etaOf σ) (BitVec.ofNat 16 x) :=
    fun e he x hx hw => by
      rw [dword_halves, zmm_wordC s4 _ (by omega_using [he]), zmm_wordC s4 _ (by omega_using [he]), v4 _ (by omega_using [he]),
        v4 _ (by omega_using [he]), v3 _ (by omega_using [he]), v3 _ (by omega_using [he]), show (2 * e + 1) / 2 = e by omega_using [],
        show (2 * e) / 2 = e by omega_using [], show (2 * e + 1) % 2 = 1 by omega_using [], show (2 * e) % 2 = 0 by omega_using [], hw,
        (idx_ok x hx).1, (idx_ok x hx).2, c3.c11 x hx]
  refine wp_zst (a := s.gpr .rdx) (by rw [ea_at, g4, add_ofNat_zero])
    (by rw [w4, e1, h.dn.env.wr, hp.2.1]; exact ⟨pR (σ.gpr .rdx), by simp, Arith.Avx512.pR_contains64 _ hi⟩)
    fun s5 g5 z5 m5 r5 w5 _ => wp_gaddi fun s6 u6 => wp_gaddi fun s7 u7 => wp_gsubi fun s8 u8 hz => WP.block_nil ?_
  have g : s5.gpr = s.gpr := g5.trans g4
  have cx : s7.gpr .rcx = s.gpr .rcx := by rw [u7.other _ (by decide), u6.other _ (by decide), g]
  have hm : s8.mem = s.mem.writeW (Arith.coeffAddr (σ.gpr .rdx) (16 * i)) (s4.zmm .xmm0) := by
    rw [u8.mem, u7.mem, u6.mem, m5, m4, e1]
  have hk : Keep [.rsi, .rdx, .rcx] s s8 := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u8.other r hr.2.2, u7.other r hr.2.1, u6.other r hr.1, g], by rw [u8.rd, u7.rd, u6.rd, r5, r4],
    by rw [u8.wr, u7.wr, u6.wr, w5, w4]⟩
  have hf : Frame [pR (σ.gpr .rdx)] s.mem s8.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Arith.Avx512.pR_contains64 _ hi)
  refine ⟨⟨dn_poly hp h.dn hf (hk.mono (by decide)), c4.of fun r _ l _ => by rw [u8.zl, u7.zl, u6.zl, z5], ?_, ?_, fun k hk hl => ?_⟩,
    by rw [u8.gpr, cx]; rfl, by rw [hz, cx]; rfl⟩
  · rw [u8.other _ (by decide), u7.other _ (by decide), u6.gpr, g, h.rsi, show BitVec.signExtend 64 (32 : BitVec 32) = BitVec.ofNat 64 32 from rfl,
      at_add, Nat.mul_succ, Nat.add_assoc]
  · rw [u8.other _ (by decide), u7.gpr, u6.other _ (by decide), g, h.rdx, show BitVec.signExtend 64 (64 : BitVec 32) = BitVec.ofNat 64 64 from rfl,
      offAdd, Nat.mul_succ]
  · rw [hm, Arith.Avx512.coeffAt_write512 _ _ hi _ (by omega_using [hi, hk])]
    by_cases h1 : 16 * i ≤ k
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
      have he : e < 16 := by omega_using [hk]
      rw [ifp (by omega_using [he]), show (16 * i + e) % 16 = e by omega_using [he]]
      refine out e he _ ?_ ?_
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
        exact Nat.lt_of_lt_of_le (h.dn.lt _ (List.getElem_mem hl)) (Nat.le_succ_of_le (rbB_le _))
      · rw [← h.dn.wds _ hl, ← hX, wordZ, show 16 * e = 8 * (2 * e) by omega_using [], show (16 : Nat) = 8 * 2 from rfl,
          readW_extract _ _ (by omega_using [he]), h.rsi, at_add, at_add]
        rw [show 1384 + 32 * i + 2 * e = 1384 + 2 * (16 * i + e) by omega_using []]
    · rw [ifn (by omega_using [h1])]
      exact h.val k (by omega_using [h1]) hl

theorem expandZ_ok {A : List Nat} {s : State} (h : Dn σ pos A s) : WP isa (rbExpandZ (etaOf σ)) s (Sx σ pos A) := by
  refine WP.seq (WP.mono (Q := fun s' : State => ExZ σ pos A 0 s' ∧ s'.gpr .rcx = BitVec.ofNat 64 16) ?_ fun _ ⟨h1, hcx⟩ =>
    WP.seq (WP.mono (wp_countdown (by decide) (by decide) (ExZ σ pos A) (fun _ hi _ hI _ => expand_step hp hi hI) (fun _ h => h) h1 hcx)
      fun s2 h2 => wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil ⟨dn_poly hp h2.dn (by rw [m3]; exact Frame.refl _ _)
        ⟨fun _ _ => by rw [g3], r3, w3⟩, by rw [m3]; exact h2.val⟩))
  refine WP.mono (expandArgs_ok (RejBounded.eta hp) s) fun s' ⟨⟨hc, hsi, hdx, hcx, hm⟩, hk⟩ => ⟨⟨dn_poly hp h
    (by rw [hm]; exact Frame.refl _ _) (hk.mono (by decide)), hc, by rw [hsi, h.env.rbx], ?_, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, hcx⟩
  rw [hdx, h.env.r15]; exact (BitVec.add_zero _).symm

end

/-! ## Constant time -/

/-- The same half-bytes are accepted in both runs. -/
theorem ok_pub {σ₁ σ₂ : State} (hq : rbK.pub σ₁ σ₂) (p : rbK.pre σ₁) {t : Nat} (ht : t + 16 ≤ 272) {j : Nat} (hj : j < 32) :
    Ok σ₁ t j = Ok σ₂ t j := by
  have h := pub_ok hq (t := t + j / 2) (by omega_using [ht, hj])
  simp only [hbOks, Prod.mk.injEq] at h
  rw [Ok, Ok, ← pub_eta hq, Nb, Nb, nb, nb]
  split
  · exact ok_iff (RejBounded.eta p) h.1
  · exact ok_iff (RejBounded.eta p) h.2

theorem sel_pub {σ₁ σ₂ : State} (hq : rbK.pub σ₁ σ₂) (p : rbK.pre σ₁) {t : Nat} (ht : t + 16 ≤ 272) : Sel σ₁ t = Sel σ₂ t :=
  List.filter_congr fun _ hj => ok_pub hq p ht (List.mem_range.mp hj)

theorem rbCompZ_ct {P : State → State → Prop} (h : ∀ x y, P x y → x.gpr .rax = y.gpr .rax ∧ x.zmm .xmm8 = y.zmm .xmm8) :
    RelCT isa P (.block rbCompZ) fun _ _ => True := by
  intro x y t₁ t₂ x' y' hP e₁ e₂
  obtain ⟨h1, h2⟩ := h x y hP
  cases e₁ with | block e₁ => cases e₂ with | block e₂ =>
  have a : ∀ {s s' : State} {t : List Leak}, execBlock isa rbCompZ s = some (s', t) →
      t = (s.gpr .rax :: ((List.range 8).map fun i => (s.zmm .xmm8).extractLsb' (64 * i) 64) ++ [s.gpr .rax]).map Leak.addr := by
    intro s s' t e
    have e' := congrArg (fun p => p.map Prod.snd) e
    exact (Option.some.inj e').symm
  exact ⟨by rw [a e₁, a e₂, h1, h2], trivial⟩

theorem zmm_eq {x y : State} {r : XReg} (h : ∀ j < 32, x.zword r j = y.zword r j) : x.zmm r = y.zmm r :=
  BitVec.eq_of_getLsbD_eq fun j hj => by
    have hw := h (j / 16) (by omega_using [hj])
    rw [← zmm_wordC x _ (by omega_using [hj]), ← zmm_wordC y _ (by omega_using [hj])] at hw
    have := congrArg (·.getLsbD (j % 16)) hw
    simp only [BitVec.getLsbD_extractLsb', show j % 16 < 8 * 2 by omega_using [], decide_true, Bool.true_and] at this
    rwa [show 8 * (2 * (j / 16)) + j % 16 = j by omega_using []] at this

section
variable {pos : BitVec 64} {η : Nat} (hη : η = 2 ∨ η = 4)

theorem body_ct (t : Nat) : RelCT isa (RR η fun σ s => LS σ pos 272 16 t s ∧ ZK (etaOf σ) s)
    (.seq (.block rbCandZ) (.seq (.block rbCompZ) (.block (
      ([.vmovdqu32Store { base := .r9, index := some .rdi, scale := 2 } .xmm0, .alu .add .rdi (.reg .rax)] : List Instr) ++ rbStepEnd 16))))
    (RR η fun σ s => ((∃ s₀, LS σ pos 272 16 t s₀) ∧ PB σ pos 272 (t + 16) (Ac σ (t + 16)) s ∧
      s.zf = some (decide (Lst σ 272 (t + 16)))) ∧ ZK (etaOf σ) s) := by
  refine relI (fun σ s hp _ h => WP.mono (Q := fun s' : State => (PB σ pos 272 (t + 16) (Ac σ (t + 16)) s' ∧
      s'.zf = some (decide (Lst σ 272 (t + 16)))) ∧ ZK (etaOf σ) s') (WP.seq (WP.mono (cand_ok hp h.1 h.2) fun _ h1 =>
    WP.seq (WP.mono (comp_ok h1) fun _ h2 => put_ok hp h2))) fun _ h' => ⟨⟨⟨s, h.1⟩, h'.1⟩, h'.2⟩) ?_
  refine RelCT.seq (relI (I' := fun σ => CZ σ pos t) (fun σ s hp _ h => cand_ok hp h.1 h.2)
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [h₁.2.1.rsi, h₂.2.1.rsi]; exact at_pub (spPub hq) _) (by taint_decide))) ?_
  refine RelCT.seq (relI (I' := fun σ => AZ σ pos t) (fun σ s _ _ h => comp_ok h)
    (rbCompZ_ct fun x y ⟨σ₁, σ₂, p₁, _, hq, h₁, h₂⟩ => ⟨BitVec.eq_of_getLsbD_eq fun j hj => by
      rw [h₁.2.rax j hj, h₂.2.rax j hj]
      by_cases h32 : j < 32
      · rw [ok_pub hq p₁ h₁.2.ls.add_le h32]
      · rw [decide_eq_false h32, Bool.false_and, Bool.false_and],
      zmm_eq fun j hj => by rw [h₁.2.zk.c8 j hj, h₂.2.zk.c8 j hj]⟩)) ?_
  exact taintRel [.r9, .rdi] (fun x y ⟨σ₁, σ₂, p₁, _, hq, h₁, h₂⟩ r hr => by
      have hle := h₁.2.ls.add_le
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h₁.2.ls.r9, h₂.2.ls.r9]; exact at_pub (spPub hq) _
      · rw [h₁.2.ls.rdi, h₂.2.ls.rdi, pub_len hq p₁ (by omega_using [hle])]) (by taint_decide)

include hη

theorem first_ct (pos : BitVec 64) : RelCT isa (RR η fun σ => LS σ pos 272 8 0) (rbLoopZ η)
    fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y := by
  have hc : ∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block (rbConstsZ η)) h).isSome = true := by
    rcases hη with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hc⟩ := hc
  refine RelCT.seq (relI (I' := fun σ s => LS σ pos 272 16 0 s ∧ ZK (etaOf σ) s) (fun σ s hp e h => by subst e; exact start_ok hp h)
    (taintRel [] nil_regs hc)) (RelCT.seq (loopGen_ct (by decide) (by decide) (by decide) body_ct 0) ?_)
  apply RelCT.exists_
  intro t
  exact RelCT.mono (relI (I' := fun σ => LE σ pos 272 t)
    (fun σ s _ _ h => wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil (le_same h g3 m3 r3 w3)) (taintRel [] nil_regs (by taint_decide)))
    (fun _ _ h => h) fun _ _ h => ⟨t, h⟩

end

theorem mx : (rejBoundedWith rbLoopZ rbExpandZ).allInstrs (fun i => !loadsMxcsr i) = true :=
  (by lit_decide : rejBoundedVbmi2.allInstrs (fun i => !loadsMxcsr i) = true)

theorem verified : Verified X86_64.target rejBoundedVbmi2 (Sample.rejBoundedContract X86_64.abi 16) :=
  verifiedWith (fun _ _ _ hp h => first_ok hp h) (fun _ _ _ _ hp h => expandZ_ok hp h) mx (fun _ hη pos => first_ct hη pos)
    fun _ hη => by rcases hη with rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem verified_ret : RetPub (Sample.rejBoundedContract X86_64.abi 16) rejBoundedVbmi2 :=
  retPub verified (correct (fun _ _ _ hp h => first_ok hp h) (fun _ _ _ _ hp h => expandZ_ok hp h) mx)

end VG.Proof.MlDsa.X86_64.Sample.RejBoundedZ
