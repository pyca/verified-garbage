module

-- separate module: the IFMA comb's selection, a leaf of its step whose proof need not rebuild with the comb's

public import VerifiedGarbage.Proof.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384SelKfrt
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

/-!
# P-384 on x86-64 with AVX512_IFMA: an entry from a table stored by columns (`selK`)
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.SelKfrt

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384.SelKfrt
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

theorem shr63 (x : BitVec 64) {b : Nat} (hb : b < 64) : x <<< (63 - b) >>> 63 = if x.getLsbD b then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0
    simp only [show (63 : Nat) < 64 by decide, decide_true, Bool.true_and, show ¬ (63 < 63 - b) by omega, decide_false,
      Bool.not_false, show 63 - (63 - b) = b by omega]
    cases x.getLsbD b <;> decide
  · have h1 : ¬ (63 + i < 64) := by omega
    cases x.getLsbD b <;> simp [h0, h1, BitVec.getLsbD_one]

theorem ix_bit {x : BitVec 64} {e : Nat} (h : Ix x e) {b : Nat} (hb : b < 6) : x.getLsbD b = e.testBit b := by
  have := h b hb
  rw [shr63 x (by omega)] at this
  cases hx : x.getLsbD b <;> cases he : e.testBit b <;> rw [hx, he] at this <;> first | rfl | exact absurd this (by decide)

theorem ix15 {x : BitVec 64} {e : Nat} (h : Ix x e) : x &&& BitVec.signExtend 64 (15 : BitVec 32) = BitVec.ofNat 64 (e % 16) := by
  rw [show BitVec.signExtend 64 (15 : BitVec 32) = BitVec.ofNat 64 15 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, show e % 16 = e % 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
  by_cases h4 : i < 4
  · rw [ix_bit h (by omega)]
    have : Nat.testBit 15 i = true := (by decide : ∀ i < 4, Nat.testBit 15 i = true) i h4
    simp [this, h4, hi]
  · have : Nat.testBit 15 i = false := by
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 15 < 2 ^ 4 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, h4]

/-- The quadword of `zmm10`: doublewords `2 L` and `2 L + 1`. -/
def qI (L : Nat) : BitVec 64 :=
  BitVec.ofNat 64 L + BitVec.ofNat 64 L ||| (BitVec.ofNat 64 L + BitVec.ofNat 64 L + 1) <<< 32

theorem idxA_ok (s : State) {e : Nat} (h8 : Ix (s.gpr .r8) e) :
    WP isa (.block [.mov .rax (.reg .r8), .alu .and .rax (.imm 15), .alu .add .rax (.reg .rax), .mov .rcx (.reg .rax), .alu .add .rcx (.imm 1),
    .shift .shl .rcx 32, .alu .or .rax (.reg .rcx)]) s fun t => (t.gpr .rax = qI (e % 16) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx] s t := by
  refine wpk _ ?_ rfl
  have e1 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  xrun [e1]
  rw [ix15 h8]; rfl

/-- `vmovq` and `vpbroadcastq`: the quadword `v` in every quadword of `zmm i`. -/
theorem vbc_ok {s : State} {i : Nat} {r : Reg} {v : BitVec 64} (hi : i < 16) (hv : s.gpr r = v) :
    WP isa (.block [.vop (.vmovq (xr i) r), .zop (.vpbroadcastq (xr i) (xr i))]) s fun t => VO i (i + 1) s t ∧
      ∀ j < 4, t.zlane (xr i) j = v ++ v := by
  refine WP.block_cons_iff.2 ⟨s.setV .l128 (xr i) ((0 : BitVec 64) ++ s.gpr r) 0, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨⟨rfl, rfl, rfl, rfl, fun r hr hb j hj => ?_⟩, fun j hj => ?_⟩⟩⟩
  · show ((ZOp.vpbroadcastq _ _).exec _).zlane _ _ = _
    rw [zlane_vpbroadcastq _ _ _ _ hj, ite_eq_right (xr_inj hr hi (by omega)), State.zlane_setV128 _ _ _ _ _ hj, ite_eq_right (xr_inj hr hi (by omega))]
  · show ((ZOp.vpbroadcastq _ _).exec _).zlane _ _ = _
    rw [zlane_vpbroadcastq _ _ _ _ hj, ite_eq_left rfl]
    have e : (s.setV .l128 (xr i) ((0 : BitVec 64) ++ s.gpr r) 0).xmm (xr i) = (0 : BitVec 64) ++ s.gpr r := by
      show (if xr i = xr i then _ else _) = _
      rw [ite_eq_left rfl]
    have q : qword ((0 : BitVec 64) ++ v) 0 = v := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
        ↓reduceIte]
    rw [e, hv, q]

theorem qI_dw : ∀ L < 16, ∀ i < 4, dword (qI L ++ qI L) i = BitVec.ofNat 32 (2 * L + i % 2) := by decide

theorem shr4 (x : BitVec 64) : x >>> 4 &&& 1 = if x.getLsbD 4 then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0; cases h : x.getLsbD 4 <;> simp_all
  · cases x.getLsbD 4 <;> simp [h0, BitVec.getLsbD_one]

theorem maskB_ok (s : State) {e : Nat} (h8 : Ix (s.gpr .r8) e) :
    WP isa (.block [.mov .rax (.reg .r8), .shift .shr .rax 4, .alu .and .rax (.imm 1), .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax)]) s
      fun t => (t.gpr .rcx = (if e.testBit 4 then BitVec.allOnes 64 else 0) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx] s t := by
  refine wpk _ ?_ rfl
  xrun []
  rw [shr4, ix_bit h8 (by decide)]
  cases e.testBit 4 <;> decide

/-- The index and the half's mask. -/
theorem selIdx_ok (s : State) {e : Nat} (h8 : Ix (s.gpr .r8) e) :
    WP isa (.block selIdx) s fun t => VK [.rax, .rcx] 10 12 s t ∧ (∀ l < 4, t.zlane (xr 10) l = qI (e % 16) ++ qI (e % 16)) ∧
      ∀ l < 4, t.zlane (xr 11) l = if e.testBit 4 then BitVec.allOnes 128 else 0 := by
  show WP isa (.block ([.mov .rax (.reg .r8), .alu .and .rax (.imm 15), .alu .add .rax (.reg .rax), .mov .rcx (.reg .rax), .alu .add .rcx (.imm 1),
    .shift .shl .rcx 32, .alu .or .rax (.reg .rcx)] ++ ([.vop (.vmovq (xr 10) .rax), .zop (.vpbroadcastq (xr 10) (xr 10))] ++
    ([.mov .rax (.reg .r8), .shift .shr .rax 4, .alu .and .rax (.imm 1), .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax)] ++
    [.vop (.vmovq (xr 11) .rcx), .zop (.vpbroadcastq (xr 11) (xr 11))])))) s _
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl (idxA_ok s h8)) fun a ⟨⟨⟨aa, am⟩, ka⟩, za⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vbc_ok (i := 10) (by decide) aa) fun b ⟨vb, zb⟩ => ?_
  rw [WP.block_append_iff]
  have h8b : Ix (b.gpr .r8) e := by rw [vb.gpr, ka.gpr _ (by decide)]; exact h8
  refine WP.mono (zvk rfl (maskB_ok b h8b)) fun c ⟨⟨⟨cc, cm⟩, kc⟩, zc⟩ => ?_
  refine WP.mono (vmask_ok (i := 11) (by decide) cc) fun d ⟨vd, zd⟩ => ?_
  refine ⟨⟨(ka.trans ⟨fun _ _ => by rw [vb.gpr], vb.rd, vb.wr⟩).trans (kc.trans ⟨fun _ _ => by rw [vd.gpr], vd.rd, vd.wr⟩),
    by rw [vd.mem, cm, vb.mem, am], fun r hr hb j hj => ?_⟩, fun l hl => ?_, zd⟩
  · rw [vd.z r hr (by omega) j hj, zc, vb.z r hr (by omega) j hj, za]
  · rw [vd.z 10 (by decide) (by decide) l hl, zc, zb l hl]

/-! ## A column -/

/-- A lane of `vpermt2d`'s result: the doublewords of the quadword `L` from `A`, twice. -/
def P (m : Mem) (A : Addr) (L : Nat) : BitVec 128 :=
  ofDwords (m.readW (A + BitVec.ofNat 64 (8 * L)) 32) (m.readW (A + BitVec.ofNat 64 (8 * L + 4)) 32)
    (m.readW (A + BitVec.ofNat 64 (8 * L)) 32) (m.readW (A + BitVec.ofNat 64 (8 * L + 4)) 32)

theorem e5load_ok {s : State} {r : Nat} (hr : r < 16) {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 64) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, VO r (r + 1) s t → IsZ t r (s.ea m) → WP isa (.block is) t Q) : WP isa (.block (.e5Load (.lo (xr r)) m :: is)) s Q := by
  have e0 : exec (.e5Load (.lo (xr r)) m) s = some (s.setZ (xr r) ((s.mem.readW (s.ea m) 512).extractLsb' 0 128) ((s.mem.readW (s.ea m) 512).extractLsb' 128 128)
      ((s.mem.readW (s.ea m) 512).extractLsb' 256 128) ((s.mem.readW (s.ea m) 512).extractLsb' 384 128)) := by
    simp only [exec, State.load512, h, ite_true, Option.map_some]; rfl
  refine WP.block_cons_iff.2 ⟨_, e0, k _ ⟨rfl, rfl, rfl, rfl, fun r' hr' hb j hj => ?_⟩ fun j hj => ?_⟩
  · rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_right (xr_inj hr' hr (by omega))]
  · rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_left rfl]
    exact pick4_lanes (fun j => BitVec.extractLsb' (128 * j) 128 (s.mem.readW (s.ea m) 512)) hj

theorem ext_ext (x : BitVec 512) {q r : Nat} (hr : r < 4) :
    dword (x.extractLsb' (128 * q) 128) r = x.extractLsb' (8 * (4 * (4 * q + r))) (8 * 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 32 * r + i < 128 by omega]
  exact congrArg _ (by omega)

theorem zdw_isz {s : State} {r : Nat} {A : Addr} (h : IsZ s r A) {k : Nat} (hk : k < 16) :
    s.zdword (xr r) k = s.mem.readW (A + BitVec.ofNat 64 (4 * k)) 32 := by
  show dword (s.zlane (xr r) (k / 4)) (k % 4) = _
  rw [h _ (by omega), ext_ext _ (Nat.mod_lt _ (by decide)), show 4 * (k / 4) + k % 4 = k by omega]
  exact readW_extract s.mem A (w := 512) (k := 4 * k) (n := 4) (by omega)

theorem zdw10 {s : State} {L : Nat} (hL : L < 16) (h10 : ∀ l < 4, s.zlane (xr 10) l = qI L ++ qI L) {j : Nat} (hj : j < 16) :
    (s.zdword (xr 10) j).toNat % 32 = 2 * L + j % 2 := by
  show (dword (s.zlane (xr 10) (j / 4)) (j % 4)).toNat % 32 = _
  rw [h10 _ (by omega), qI_dw L hL _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat, show j % 4 % 2 = j % 2 by omega]
  rw [Nat.mod_eq_of_lt (by omega : 2 * L + j % 2 < 2 ^ 32)]
  exact Nat.mod_eq_of_lt (by omega)

theorem perm_ok {s : State} {d b L : Nat} (hd : d < 16) (hL : L < 16) {A : Addr} (hA : IsZ s d A) (hB : IsZ s b (A + BitVec.ofNat 64 64))
    (h10 : ∀ l < 4, s.zlane (xr 10) l = qI L ++ qI L) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, VO d (d + 1) s t → (∀ l < 4, t.zlane (xr d) l = P s.mem A L) → WP isa (.block is) t Q) :
    WP isa (.block (.zop (.vpermt2d (xr d) (xr 10) (xr b)) :: is)) s Q := by
  have pd : ∀ j < 16, s.perm2Dword (xr d) (xr 10) (xr b) j = s.mem.readW (A + BitVec.ofNat 64 (8 * L + 4 * (j % 2))) 32 := fun j hj => by
    simp only [State.perm2Dword]
    rw [zdw10 hL h10 hj]
    by_cases h : 2 * L + j % 2 < 16
    · rw [ite_eq_left h, zdw_isz hA (by omega)]
      exact congrArg (fun x => s.mem.readW (A + BitVec.ofNat 64 x) 32) (by omega)
    · rw [ite_eq_right h, zdw_isz hB (by omega), Offset.add_add]
      exact congrArg (fun x => s.mem.readW (A + BitVec.ofNat 64 x) 32) (by omega)
  refine WP.block_cons_iff.2 ⟨_, rfl, k _ ⟨rfl, rfl, rfl, rfl, fun r' hr' hb j hj => ?_⟩ fun l hl => ?_⟩
  · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
    rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_right (xr_inj hr' hd (by omega))]
  · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
    rw [State.zlane_setZ _ _ _ _ _ _ _ hl, ite_eq_left rfl,
      pick4_lanes (fun i => ofDwords (s.perm2Dword (xr d) (xr 10) (xr b) (4 * i)) (s.perm2Dword (xr d) (xr 10) (xr b) (4 * i + 1))
        (s.perm2Dword (xr d) (xr 10) (xr b) (4 * i + 2)) (s.perm2Dword (xr d) (xr 10) (xr b) (4 * i + 3))) hl]
    show ofDwords _ _ _ _ = _
    rw [pd _ (by omega), pd _ (by omega), pd _ (by omega), pd _ (by omega), show 4 * l % 2 = 0 by omega, show (4 * l + 1) % 2 = 1 by omega,
      show (4 * l + 2) % 2 = 0 by omega, show (4 * l + 3) % 2 = 1 by omega, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    rfl

theorem tern_ok {s : State} {X Y : Nat → BitVec 128} {c : Bool} (h0 : ∀ l < 4, s.zlane (xr 0) l = X l) (h2 : ∀ l < 4, s.zlane (xr 2) l = Y l)
    (h11 : ∀ l < 4, s.zlane (xr 11) l = if c then BitVec.allOnes 128 else 0) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, VO 0 1 s t → (∀ l < 4, t.zlane (xr 0) l = if c then Y l else X l) → WP isa (.block is) t Q) :
    WP isa (.block (.e5op (.vpternlogq (.lo (xr 0)) (.lo (xr 2)) (.lo (xr 11)) 216) :: is)) s Q := by
  refine WP.block_cons_iff.2 ⟨_, rfl, k _ ⟨rfl, rfl, rfl, rfl, fun r' hr' hb j hj => ?_⟩ fun l hl => ?_⟩
  · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
    rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_right (xr_inj hr' (by decide : 0 < 16) (by omega))]
  · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
    rw [State.zlane_setZ _ _ _ _ _ _ _ hl, ite_eq_left rfl,
      pick4_lanes (fun i => ternlog (s.vz (.lo (xr 0)) i) (s.vz (.lo (xr 2)) i) (s.vz (.lo (xr 11)) i) 216) hl]
    show ternlog (s.zlane (xr 0) l) (s.zlane (xr 2) l) (s.zlane (xr 11) l) 0xD8 = _
    rw [h11 l hl, ternlogD8, h0 l hl, h2 l hl]

theorem rd64 (m : Mem) (A : Addr) : m.readW A 64 = m.readW (A + BitVec.ofNat 64 4) 32 ++ m.readW A 32 := by
  have h0 := readW_extract m A (w := 64) (k := 0) (n := 4) (by decide)
  have h1 := readW_extract m A (w := 64) (k := 4) (n := 4) (by decide)
  rw [show A + BitVec.ofNat 64 0 = A by simp] at h0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 32
  · rw [ite_eq_left h, ← show (8 * 4 : Nat) = 32 from rfl, ← h0, BitVec.getLsbD_extractLsb']
    simp [h]
  · rw [ite_eq_right h, ← show (8 * 4 : Nat) = 32 from rfl, ← h1, BitVec.getLsbD_extractLsb']
    simp only [show i - 32 < 8 * 4 by omega, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

theorem P_lo (m : Mem) (A : Addr) (L : Nat) : (P m A L).extractLsb' 0 64 = m.readW (A + BitVec.ofNat 64 (8 * L)) 64 := by
  rw [rd64, Offset.add_add]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [P, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 32
  · simp [h]
  · simp [h, show ¬ 32 ≤ i - 32 by omega]

section
variable {base : Addr}

theorem st_ok {s : State} (hs : Scr s base 8192) {d : Nat} (hd : d + 32 ≤ 8192) {m : MemOp} (em : s.ea m = base + BitVec.ofNat 64 d) :
    WP isa (.block [.evStore m (.lo (xr 0))]) s fun t => (KeepRegs [] s t ∧ Unch base [(d, 32)] s.mem t.mem ∧ ∀ r j, t.zlane r j = s.zlane r j) ∧
      word t.mem base d = (s.zlane (xr 0) 0).extractLsb' 0 64 := by
  have r2 : InRegions s.wr (base + BitVec.ofNat 64 d) 32 := in_wr hs hd (by decide)
  have e0 : exec (.evStore m (.lo (xr 0))) s = some (s.setMem (s.mem.writeW (base + BitVec.ofNat 64 d) (s.ymm (xr 0)))) := by
    show s.store256 (s.ea m) (s.ymm (xr 0)) = _
    rw [em, State.store256, ite_eq_left r2]; rfl
  refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun y hy => ?_, fun _ _ => rfl⟩, ?_⟩⟩
  · have h1 := hy (d, 32) (List.mem_singleton.2 rfl)
    refine writeW_byte_off _ _ _ _ ?_
    simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat, Nat.reduceDiv]
    have := (y - base).isLt
    simp only [VG.Proof.Mont.ofs] at h1
    omega
  · have r1 := readW_writeW_inside s.mem (base + BitVec.ofNat 64 d) (s.ymm (xr 0)) (k := 0) (n := 8) (by omega) (by decide)
    rw [show base + BitVec.ofNat 64 d + BitVec.ofNat 64 0 = base + BitVec.ofNat 64 d by simp] at r1
    show (s.mem.writeW (base + BitVec.ofNat 64 d) (s.ymm (xr 0))).readW (base + BitVec.ofNat 64 d) 64 = _
    rw [r1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [State.ymm, State.zlane, State.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show (0 : Nat) < 2 by decide, ↓reduceIte, Nat.mul_zero, Nat.zero_add, show i < 128 by omega]

theorem IsZ.keep {s t : State} {r : Nat} {A : Addr} (h : IsZ s r A) (hm : t.mem = s.mem) (hz : ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j) :
    IsZ t r A := fun j hj => by rw [hz j hj, hm]; exact h j hj

theorem bit4 : ∀ e < 32, e.testBit 4 = decide (16 ≤ e) := by decide

/-- Column `j`: its word of entry `e` to `en + 8 j`. -/
theorem col_ok {s : State} (hs : Scr s base 8192) {en j e : Nat} (he : e < 32) (hd8 : en + 8 * j + 32 ≤ 8192) (h11 : s.gpr .r11 = base + BitVec.ofNat 64 en)
    {T : Addr} (hdx : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 3072) (hj : 256 * j + 256 ≤ 3072)
    (h10 : ∀ l < 4, s.zlane (xr 10) l = qI (e % 16) ++ qI (e % 16)) (hm : ∀ l < 4, s.zlane (xr 11) l = if e.testBit 4 then BitVec.allOnes 128 else 0) :
    WP isa (.block (selCol j)) s fun t => (KeepRegs [] s t ∧ Unch base [(en + 8 * j, 32)] s.mem t.mem ∧
      ∀ r < 16, 4 ≤ r → ∀ l < 4, t.zlane (xr r) l = s.zlane (xr r) l) ∧
      word t.mem base (en + 8 * j) = s.mem.readW (T + BitVec.ofNat 64 (256 * j + 8 * e)) 64 := by
  show WP isa (.block ([.e5Load (.lo (xr 0)) (at_ .rdx (256 * j)), .e5Load (.lo (xr 1)) (at_ .rdx (256 * j + 64)),
    .e5Load (.lo (xr 2)) (at_ .rdx (256 * j + 128)), .e5Load (.lo (xr 3)) (at_ .rdx (256 * j + 192)),
    .zop (.vpermt2d (xr 0) (xr 10) (xr 1)), .zop (.vpermt2d (xr 2) (xr 10) (xr 3)),
    .e5op (.vpternlogq (.lo (xr 0)) (.lo (xr 2)) (.lo (xr 11)) 216)] ++ [.evStore (at_ .r11 (8 * j)) (.lo (xr 0))])) s _
  rw [WP.block_append_iff]
  have ea (t : State) (g : t.gpr = s.gpr) (o : Nat) : t.ea (at_ .rdx o) = T + BitVec.ofNat 64 o := by rw [ea_at, g, hdx]
  have rr (t : State) (g : t.gpr = s.gpr) (rd : t.rd = s.rd) (wr : t.wr = s.wr) (o : Nat) (ho : o + 64 ≤ 256) :
      InRegions (t.rd ++ t.wr) (t.ea (at_ .rdx (256 * j + o))) 64 := by
    rw [ea t g, rd, wr]; exact sub_in hr (by omega)
  have hL : e % 16 < 16 := Nat.mod_lt _ (by decide)
  refine e5load_ok (r := 0) (by decide) (by have := rr s rfl rfl rfl 0 (by decide); rwa [Nat.add_zero] at this) fun t0 v0 z0 => ?_
  refine e5load_ok (r := 1) (by decide) (rr t0 v0.gpr v0.rd v0.wr 64 (by decide)) fun t1 v1 z1 => ?_
  have g1 := v1.gpr.trans v0.gpr
  refine e5load_ok (r := 2) (by decide) (rr t1 g1 (v1.rd.trans v0.rd) (v1.wr.trans v0.wr) 128 (by decide)) fun t2 v2 z2 => ?_
  have g2 := v2.gpr.trans g1
  refine e5load_ok (r := 3) (by decide) (rr t2 g2 (v2.rd.trans (v1.rd.trans v0.rd)) (v2.wr.trans (v1.wr.trans v0.wr)) 192 (by decide)) fun t3 v3 z3 => ?_
  have v03 : VO 0 4 s t3 := ((v0.mono (Nat.le_refl _) (by decide)).trans (v1.mono (by decide) (by decide))).trans
    ((v2.mono (by decide) (by decide)).trans (v3.mono (by decide) (by decide)))
  have A1 : T + BitVec.ofNat 64 (256 * j + 64) = T + BitVec.ofNat 64 (256 * j) + BitVec.ofNat 64 64 := (Offset.add_add _ _ _).symm
  have A3 : T + BitVec.ofNat 64 (256 * j + 192) = T + BitVec.ofNat 64 (256 * j + 128) + BitVec.ofNat 64 64 := by
    rw [Offset.add_add]
  have Z0 : IsZ t3 0 (T + BitVec.ofNat 64 (256 * j)) := by
    rw [ea s rfl] at z0
    exact IsZ.keep z0 (v3.mem.trans (v2.mem.trans v1.mem)) fun l hl => by
      rw [v3.z 0 (by decide) (by decide) l hl, v2.z 0 (by decide) (by decide) l hl, v1.z 0 (by decide) (by decide) l hl]
  have Z1 : IsZ t3 1 (T + BitVec.ofNat 64 (256 * j) + BitVec.ofNat 64 64) := by
    rw [ea t0 v0.gpr, A1] at z1
    exact IsZ.keep z1 (v3.mem.trans v2.mem) fun l hl => by rw [v3.z 1 (by decide) (by decide) l hl, v2.z 1 (by decide) (by decide) l hl]
  have Z2 : IsZ t3 2 (T + BitVec.ofNat 64 (256 * j + 128)) := by
    rw [ea t1 g1] at z2
    exact IsZ.keep z2 v3.mem fun l hl => v3.z 2 (by decide) (by decide) l hl
  have Z3 : IsZ t3 3 (T + BitVec.ofNat 64 (256 * j + 128) + BitVec.ofNat 64 64) := by
    rw [ea t2 g2, A3] at z3; exact z3
  have k10 : ∀ l < 4, t3.zlane (xr 10) l = qI (e % 16) ++ qI (e % 16) := fun l hl => by rw [v03.z 10 (by decide) (by decide) l hl]; exact h10 l hl
  refine perm_ok (d := 0) (b := 1) (by decide) hL Z0 Z1 k10 fun t4 v4 p4 => ?_
  refine perm_ok (d := 2) (b := 3) (by decide) hL (IsZ.keep Z2 v4.mem fun l hl => v4.z 2 (by decide) (by decide) l hl)
    (IsZ.keep Z3 v4.mem fun l hl => v4.z 3 (by decide) (by decide) l hl) (fun l hl => by rw [v4.z 10 (by decide) (by decide) l hl]; exact k10 l hl)
    fun t5 v5 p5 => ?_
  refine tern_ok (c := e.testBit 4) (X := fun _ => P t3.mem (T + BitVec.ofNat 64 (256 * j)) (e % 16))
    (fun l hl => (v5.z 0 (by decide) (by decide) l hl).trans (p4 l hl)) p5
    (fun l hl => by rw [v5.z 11 (by decide) (by decide) l hl, v4.z 11 (by decide) (by decide) l hl, v03.z 11 (by decide) (by decide) l hl]; exact hm l hl)
    fun t6 v6 p6 => WP.block_nil ?_
  have v06 : VO 0 4 s t6 := ((v03.trans (v4.mono (by decide) (by decide))).trans (v5.mono (by decide) (by decide))).trans (v6.mono (by decide) (by decide))
  have hs6 := hs.of_keepRegs (rs := []) ⟨fun _ _ => by rw [v06.gpr], v06.rd, v06.wr⟩ (by decide)
  refine WP.mono (st_ok hs6 hd8 (by rw [ea_at, v06.gpr, h11, BitVec.add_assoc, ← BitVec.ofNat_add])) fun u ⟨⟨ku, uu, zu⟩, wu⟩ => ⟨⟨⟨fun r _ => by rw [ku.gpr r (by simp), v06.gpr], by rw [ku.rd, v06.rd],
    by rw [ku.wr, v06.wr]⟩, by rw [← v06.mem]; exact uu, fun r hr h4 l hl => by rw [zu, v06.z r hr (by omega) l hl]⟩, ?_⟩
  rw [wu, p6 0 (by decide), v4.mem, v03.mem]
  rw [bit4 e he]
  by_cases h16 : 16 ≤ e
  · rw [ite_eq_left (decide_eq_true h16), P_lo, Offset.add_add]
    exact congrArg (fun x => s.mem.readW (T + BitVec.ofNat 64 x) 64) (by omega)
  · rw [ite_eq_right (by simpa using h16), P_lo, Offset.add_add]
    exact congrArg (fun x => s.mem.readW (T + BitVec.ofNat 64 x) 64) (by omega)

/-- After the first `n` columns. -/
structure SK (base T : Addr) (en e : Nat) (s₁ : State) (n : Nat) (t : State) : Prop where
  keep : KeepRegs [] s₁ t
  z : ∀ r < 16, 4 ≤ r → ∀ l < 4, t.zlane (xr r) l = s₁.zlane (xr r) l
  unch : Unch base [(en, 8 * n + 24)] s₁.mem t.mem
  w : ∀ i < n, word t.mem base (en + 8 * i) = s₁.mem.readW (T + BitVec.ofNat 64 (256 * i + 8 * e)) 64

theorem cols_ok {s₁ : State} (hs : Scr s₁ base 8192) {en e : Nat} (he : e < 32) (hen : en + 120 ≤ 8192) (h11 : s₁.gpr .r11 = base + BitVec.ofNat 64 en)
    {T : Addr} (hdx : s₁.gpr .rdx = T)
    (hr : InRegions (s₁.rd ++ s₁.wr) T 3072) (hT : Far base T 3072)
    (h10 : ∀ l < 4, s₁.zlane (xr 10) l = qI (e % 16) ++ qI (e % 16)) (hm : ∀ l < 4, s₁.zlane (xr 11) l = if e.testBit 4 then BitVec.allOnes 128 else 0) :
    ∀ n ≤ 12, WP isa (.block ((List.range n).flatMap selCol)) s₁ (SK base T en e s₁ n)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun _ _ _ _ _ => rfl, Unch.refl _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (cols_ok hs he hen h11 hdx hr hT h10 hm n (by omega)) fun t k => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ht := hs.of_keepRegs k.keep (by decide)
    refine WP.mono (col_ok ht (j := n) (T := T) he (by omega) ((k.keep.gpr _ (by simp)).trans h11) ((k.keep.gpr _ (by simp)).trans hdx) (by rw [k.keep.rd, k.keep.wr]; exact hr) (by omega)
      (fun l hl => by rw [k.z 10 (by decide) (by decide) l hl]; exact h10 l hl) (fun l hl => by rw [k.z 11 (by decide) (by decide) l hl]; exact hm l hl))
      fun u ⟨⟨ku, uu, zu⟩, wu⟩ => ⟨k.keep.trans ku, fun r hr h4 l hl => (zu r hr h4 l hl).trans (k.z r hr h4 l hl), (k.unch.trans uu).cover ?_, fun i hi => ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact ⟨_, List.mem_singleton.2 rfl, by dsimp only; omega, by dsimp only; omega⟩
    · by_cases h : i = n
      · subst h
        rw [wu, Far.word hT k.unch (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      · rw [uu.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
        exact k.w i (by omega)

/-- The entry `e` (`r8`'s low five bits) of the table at `rdx = T`, stored by columns, to the 12 words at `r11 = base + en`; it writes 24 bytes
after them. -/
theorem selK_ok {s : State} (hs : Scr s base 8192) {en : Nat} (hen : en + 120 ≤ 8192) (h11 : s.gpr .r11 = base + BitVec.ofNat 64 en)
    {T : Addr} {e : Nat} (he : e < 32) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T) (hr : InRegions (s.rd ++ s.wr) T 3072) (hT : Far base T 3072) :
    WP isa (.block selK) s fun t => KeepRegs [.rax, .rcx] s t ∧ Unch base [(en, 120)] s.mem t.mem ∧
      ∀ i < 12, word t.mem base (en + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (256 * i + 8 * e)) 64 := by
  unfold selK
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (selIdx_ok s h8) fun a ⟨va, a10, a11⟩ => ?_
  have ha := hs.of_keepRegs va.keep (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (cols_ok ha he hen (by rw [va.keep.gpr _ (by decide)]; exact h11) (by rw [va.keep.gpr _ (by decide)]; exact hd) (by rw [va.keep.rd, va.keep.wr]; exact hr) hT a10 a11 12 (Nat.le_refl _))
    fun t k => WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨va.keep.trans ⟨fun r _ => k.keep.gpr r (by simp), k.keep.rd, k.keep.wr⟩, ?_, fun i hi => ?_⟩⟩
  · show Unch base [(en, 8 * 12 + 24)] s.mem t.mem
    rw [← va.mem]; exact k.unch
  · show word t.mem base _ = _
    rw [k.w i hi, va.mem]

end

end VG.Proof.Fe48.X86_64.P384.SelKfrt
