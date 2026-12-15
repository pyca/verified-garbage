module

-- separate module: AdvSIMD uses one SHA-256 message per lane and its own word-at-a-time round invariant

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2Neon
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2Pair
import VerifiedGarbage.Proof.ChaCha20.AArch64.Neon4.Finish
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.SlhDsa.AArch64.Blocks
import VerifiedGarbage.Proof.MdStream.AArch64.Common
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-! # Four independent SHA-256 rounds in AdvSIMD -/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sha2Neon

open VG VG.AArch64 VG.Impl.SlhDsa.AArch64.Sha2Neon
open VG.Proof.Sha256.AArch64.Sha2 (exec_vop)
open VG.Spec.Sha256 (Word bsig0 bsig1 ssig0 ssig1 ch maj HashValue Block W K)
open VG.Proof.SlhDsa.AArch64.Sha2Pair (VecOnly)

theorem xor_word (x y : BitVec 128) (k : Nat) :
    vword (x ^^^ y) k = vword x k ^^^ vword y k := BitVec.extractLsb'_xor

theorem and_word (x y : BitVec 128) (k : Nat) :
    vword (x &&& y) k = vword x k &&& vword y k := BitVec.extractLsb'_and

theorem ch_word (x y z : Word) : z ^^^ ((z ^^^ y) &&& x) = ch x y z := by
  ext i hi
  simp only [ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> decide

theorem maj_word (x y z : Word) : x ^^^ ((x ^^^ z) &&& (x ^^^ y)) = maj x y z := by
  ext i hi
  simp only [maj, BitVec.getElem_xor, BitVec.getElem_and]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> decide

theorem ror_word (x : Word) {n : Nat} (hn : n < 32) :
    ((x <<< (32 - n)) &&& ~~~(BitVec.allOnes 32 >>> n)) ||| (x >>> n) = x.rotateRight n := by
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hn, BitVec.or_comm]
  congr 1
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h : n + i < 32
  · simp [h, show ¬ 32 - n ≤ i by omega_using [h]]
  · simp [h]

theorem sigma_ok (d x : VReg) {a b c : Nat} (small : Bool)
    (ha : 0 < a ∧ a < 32) (hb : 0 < b ∧ b < 32) (hc : 0 < c ∧ c < 32)
    (hd : d ≠ .v21 ∧ d ≠ .v22) (hx : x ≠ d ∧ x ≠ .v21 ∧ x ≠ .v22) (s : State) :
    WP isa (.block (sigma d x a b c small)) s fun t => VecOnly [d, .v21, .v22] s t ∧
      ∀ k < 4, vword (t.v d) k = (vword (s.v x) k).rotateRight a ^^^ (vword (s.v x) k).rotateRight b ^^^
        (if small then vword (s.v x) k >>> c else (vword (s.v x) k).rotateRight c) := by
  have sh : ∀ n, 0 < n ∧ n < 32 → VShiftOp.shl.ok VArr.s4.esize (32 - n) = true := fun n h => by
    simp only [VShiftOp.ok, VArr.esize, decide_eq_true_eq]; omega_using [h]
  have sr : ∀ n, 0 < n ∧ n < 32 → VShiftOp.sri.ok VArr.s4.esize n = true := fun n h => by
    simp only [VShiftOp.ok, VArr.esize, Bool.and_eq_true, decide_eq_true_eq]; omega_using [h]
  have us : VShiftOp.ushr.ok VArr.s4.esize c = true := sr c hc
  cases small <;> apply WP.of_runBlock <;>
    simp only [sigma, ror, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
      exec_vop, VOp.eval, isa, RegUpd.v_setV, sh a ha, sh b hb, sh c hc, sr a ha, sr b hb, sr c hc, us,
      RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff,
      Option.map_some, Option.some.injEq, exists_eq_left', hd.1, hd.2, Ne.symm hd.1, Ne.symm hd.2, hx.1,
      hx.2.1, hx.2.2, show VReg.v22 ≠ .v21 by decide,
      Bool.false_eq_true, ite_false, ite_true, true_and] <;> constructor
  all_goals
    first
    | intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [hr, ite_false]
    | intro k hk
      simp only [xor_word, vword_map2 _ _ _ hk, VShiftOp.eval, ror_word _ ha.2, ror_word _ hb.2, ror_word _ hc.2]

/-- The two small sigmas and the additions for one schedule word. -/
theorem schedule_ok (s : State) :
    WP isa (.block schedule) s fun t => VecOnly [.v16, .v21, .v22, .v23, .v24] s t ∧
      ∀ k < 4, vword (t.v .v16) k = ssig1 (vword (s.v .v19) k) +
        (ssig0 (vword (s.v .v17) k) + vword (s.v .v16) k) + vword (s.v .v18) k := by
  rw [schedule, List.append_assoc]
  refine WP.block_append (WP.mono (sigma_ok _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) s)
    fun u hu => WP.block_append (WP.mono (sigma_ok _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) u)
      fun v hv => ?_))
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff,
    hv.1.gpr, hu.1.gpr, hv.1.mem, hu.1.mem, hv.1.sp, hu.1.sp, hv.1.rd, hu.1.rd, hv.1.wr, hu.1.wr, true_and]
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
    exact (hv.1.other _ (by simp [hr])).trans (hu.1.other _ (by simp [hr]))
  · intro k hk
    simp only [vword_map2 _ _ _ hk, hv.2 _ hk, hv.1.other .v23 (by decide), hu.2 _ hk,
      hv.1.other .v16 (by decide), hv.1.other .v18 (by decide), hu.1.other .v16 (by decide),
      hu.1.other .v18 (by decide), hu.1.other .v19 (by decide), ite_true, ssig0, ssig1]
    ac_rfl

abbrev lane (s : State) (k : Nat) (r : VReg) := vword (s.v r) k

def t1 (s : State) (k : Nat) := lane s k .v7 + lane s k .v23 + ch (lane s k .v4) (lane s k .v5) (lane s k .v6)

def t2 (s : State) (k : Nat) := lane s k .v24 + maj (lane s k .v0) (lane s k .v1) (lane s k .v2)

/-- Add the round's two temporary words into the new a and e. -/
theorem mix_ok (s : State) :
    WP isa (.block mix) s fun t => VecOnly [.v3, .v7, .v23, .v24, .v25] s t ∧
      ∀ k < 4, lane t k .v3 = lane s k .v3 + t1 s k ∧ lane t k .v24 = t2 s k + t1 s k := by
  apply WP.of_runBlock
  simp only [mix, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff,
    lane, true_and]
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
  · intro k hk
    simp only [vword_map2 _ _ _ hk, VSelOp.eval, xor_word, and_word, maj_word, t1, t2, lane]
    simp only [ch_word, and_self]

def values (s : State) (k : Nat) : HashValue :=
  #v[lane s k .v0, lane s k .v1, lane s k .v2, lane s k .v3,
     lane s k .v4, lane s k .v5, lane s k .v6, lane s k .v7]

def working : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7]

theorem move_ok (s : State) :
    WP isa (.block move) s fun t => VecOnly working s t ∧
      ∀ k, values t k = #v[lane s k .v24, lane s k .v0, lane s k .v1, lane s k .v2,
        lane s k .v3, lane s k .v4, lane s k .v5, lane s k .v6] := by
  apply WP.of_runBlock
  simp only [move, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff,
    values, lane, true_and, implies_true, and_true]
  intro r hr
  simp only [working, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr, ite_false]

theorem vec_trans {s t u : State} {a b c : List VReg} (h : VecOnly a s t) (g : VecOnly b t u)
    (ha : ∀ r ∈ a, r ∈ c) (hb : ∀ r ∈ b, r ∈ c) : VecOnly c s u :=
  ⟨g.gpr.trans h.gpr, g.mem.trans h.mem, g.sp.trans h.sp, g.rd.trans h.rd, g.wr.trans h.wr,
    fun _ hr => (g.other _ fun e => hr (hb _ e)).trans (h.other _ fun e => hr (ha _ e))⟩

def changed : List VReg := working ++ [.v21, .v22, .v23, .v24, .v25]

theorem update_ok (s : State) :
    WP isa (.block update) s fun t => VecOnly changed s t ∧ ∀ k < 4,
      let a := lane s k .v0
      let b := lane s k .v1
      let c := lane s k .v2
      let d := lane s k .v3
      let e := lane s k .v4
      let f := lane s k .v5
      let g := lane s k .v6
      let x := lane s k .v7 + bsig1 e + ch e f g
      let y := bsig0 a + maj a b c
      values t k = #v[y + x, a, b, c, d + x, e, f, g] := by
  simp only [update, List.append_assoc]
  refine WP.block_append (WP.mono (sigma_ok _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) s)
    fun u hu => WP.block_append (WP.mono (sigma_ok _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) u)
      fun v hv => WP.block_append (WP.mono (mix_ok v) fun w hw => WP.mono (move_ok w) fun t ht => ?_)))
  have a : VecOnly changed s v := vec_trans hu.1 hv.1 (by decide) (by decide)
  have b : VecOnly changed v t := vec_trans hw.1 ht.1 (by decide) (by decide)
  refine ⟨vec_trans a b (fun _ h => h) (fun _ h => h), fun k hk => ?_⟩
  rw [ht.2, (hw.2 k hk).1, (hw.2 k hk).2]
  simp only [t1, t2, lane,
    hw.1.other .v0 (by decide), hw.1.other .v1 (by decide), hw.1.other .v2 (by decide),
    hw.1.other .v4 (by decide), hw.1.other .v5 (by decide), hw.1.other .v6 (by decide),
    hv.2 k hk, hv.1.other .v23 (by decide), hu.2 k hk, Bool.false_eq_true, ite_false,
    hv.1.other .v0 (by decide), hv.1.other .v1 (by decide), hv.1.other .v2 (by decide), hv.1.other .v3 (by decide),
    hv.1.other .v4 (by decide), hv.1.other .v5 (by decide), hv.1.other .v6 (by decide), hv.1.other .v7 (by decide),
    hu.1.other .v0 (by decide), hu.1.other .v1 (by decide), hu.1.other .v2 (by decide), hu.1.other .v3 (by decide),
    hu.1.other .v4 (by decide), hu.1.other .v5 (by decide), hu.1.other .v6 (by decide), hu.1.other .v7 (by decide),
    bsig0, bsig1]

theorem dup_word (x : Word) {k : Nat} (hk : k < 4) : vword (ofVWords x x x x) k = x := by
  rw [vword_ofVWords _ _ _ _ hk]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> rfl

theorem addK_ok (s : State) :
    WP isa (.block addK) s fun u => VecOnly [.v7, .v20] s u ∧
      ∀ k < 4, lane u k .v7 = lane s k .v7 + ((s.gpr .x14).setWidth 32 + lane s k .v16) := by
  apply WP.of_runBlock
  simp only [addK, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff,
    lane, true_and]
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
  · intro k hk
    simp only [vword_map2 _ _ _ hk, dup_word _ hk]

theorem round_eq (s : State) (k : Nat) (m : Block) (n : Nat)
    (hc : (s.gpr .x14).setWidth 32 = K n) (hw : lane s k .v16 = W m n) :
    let a := lane s k .v0
    let b := lane s k .v1
    let c := lane s k .v2
    let d := lane s k .v3
    let e := lane s k .v4
    let f := lane s k .v5
    let g := lane s k .v6
    let x := lane s k .v7 + ((s.gpr .x14).setWidth 32 + lane s k .v16) + bsig1 e + ch e f g
    let y := bsig0 a + maj a b c
    #v[y + x, a, b, c, d + x, e, f, g] = Spec.Sha256.round m (values s k) n := by
  dsimp only
  rw [hc, hw]
  have e : lane s k .v7 + (K n + W m n) + bsig1 (lane s k .v4) + ch (lane s k .v4) (lane s k .v5) (lane s k .v6) =
      lane s k .v7 + bsig1 (lane s k .v4) + ch (lane s k .v4) (lane s k .v5) (lane s k .v6) + K n + W m n := by ac_rfl
  rw [e, BitVec.add_comm (bsig0 _ + maj _ _ _)]
  rfl

def ring (m : Nat → Block) (n : Nat) (base : Addr) (mem : Mem) : Prop :=
  ∀ i < 32, ∀ k < 4, vword (mem.readW (base + BitVec.ofNat 64 (16 * i)) 128) k =
    W (m k) (n + ((i + 16 - n % 16) % 16))

theorem ring_read {m : Nat → Block} {n : Nat} {base : Addr} {mem : Mem} (h : ring m n base mem)
    {i k : Nat} (hi : i < 16) (hk : k < 4) :
    vword (mem.readW (base + BitVec.ofNat 64 (16 * (n % 16)) + BitVec.ofNat 64 (16 * i)) 128) k = W (m k) (n + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, h _ (by omega_using [hi]) _ hk,
    show (n % 16 + i + 16 - n % 16) % 16 = i by omega_using [hi]]

theorem read_store (base : Addr) (mem : Mem) (v : BitVec 128) {a b : Nat} (ha : a < 64) (hb : b < 64) :
    (mem.writeW (base + BitVec.ofNat 64 (16 * b)) v).readW (base + BitVec.ofNat 64 (16 * a)) 128 =
      if a = b then v else mem.readW (base + BitVec.ofNat 64 (16 * a)) 128 := by
  by_cases h : a = b
  · subst b; rw [ite_eq_left rfl]; exact Mem.readW_writeW_self _ _ 16 _ (by decide)
  · rw [ite_eq_right h]
    exact Mem.readW_writeW_sep (Offset.sep _ (by omega_using [h]) (by omega_using [ha]) (by omega_using [hb]))
      (by decide)

def putRing (base : Addr) (mem : Mem) (n : Nat) (v : BitVec 128) : Mem :=
  (mem.writeW (base + BitVec.ofNat 64 (16 * (n % 16))) v).writeW
    (base + BitVec.ofNat 64 (16 * (n % 16 + 16))) v

theorem ring_write {m : Nat → Block} {n : Nat} {base : Addr} {mem : Mem} (h : ring m n base mem)
    {v : BitVec 128} (hv : ∀ k < 4, vword v k = W (m k) (n + 16)) : ring m (n + 1) base (putRing base mem n v) := by
  intro i hi k hk
  rw [putRing, read_store _ _ _ (by omega_using [hi]) (by omega_using []),
    read_store _ _ _ (by omega_using [hi]) (by omega_using [])]
  split
  · next e => rw [hv _ hk]; congr 1; omega_using [e]
  · next e =>
    split
    · next e' => rw [hv _ hk]; congr 1; omega_using [e']
    · next e' => rw [h _ hi _ hk]; congr 1; omega_using [hi, e, e']

theorem ring_preserve {n : Nat} {base : Addr} {mem : Mem} (v : BitVec 128) {a : Nat}
    (ha : 512 ≤ a ∧ a + 4 ≤ 768) :
    (putRing base mem n v).readW (base + BitVec.ofNat 64 a) 32 = mem.readW (base + BitVec.ofNat 64 a) 32 := by
  unfold putRing
  rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [ha]) (by omega_using [ha]) (by omega_using [])) (by decide),
      Mem.readW_writeW_sep (Offset.sep _ (by omega_using [ha]) (by omega_using [ha]) (by omega_using [])) (by decide)]

open VG.Proof.SlhDsa.AArch64.Thash4Sha2 (tabHV rw_work wr_work frame_work_store)
open VG.Proof.SlhDsa.AArch64.Sha2Pair (laneBlock)
open VG.Proof.Sha256.AArch64.Sha2 (abcd efgh)
open VG.Proof.MlKem.AArch64 (wp_ldrq wp_strq VUpd VMem)
open VG.Proof.Sha3.AArch64 (Upd WP.cons wp_addImm wp_subImm wp_movz wp_add eval_nonzero)

abbrev buf (σ : State) : Addr := σ.gpr .x4

structure Base (σ s : State) : Prop where
  abi : abiPreserved σ s
  wr : s.wr = σ.wr
  p : s.gpr .x0 = σ.gpr .x0
  stride : s.gpr .x1 = σ.gpr .x1
  work : s.gpr .x4 = buf σ
  ab : s.v .v28 = abcd (tabHV σ)
  ef : s.v .v29 = efgh (tabHV σ)
  frame : Frame [⟨buf σ, 936⟩] σ.mem s.mem

variable {σ s t : State}

def keepR : List Reg := [.x0, .x1, .x4] ++ preserved
def keepV : List VReg := [.v28, .v29] ++ preservedV

theorem Base.up {r : Reg} {v : BitVec 64} (b : Base σ s) (h : Upd s t r v) (hr : r ∉ keepR) : Base σ t := by
  have g : ∀ x ∈ keepR, t.gpr x = s.gpr x := fun x hx => h.other x fun e => hr (e ▸ hx)
  refine ⟨⟨fun x hx => (g _ (List.mem_append_right _ hx)).trans (b.abi.1 x hx), h.sp.trans b.abi.2.1,
    by rw [h.vec]; exact b.abi.2.2⟩, h.wr.trans b.wr, (g _ (by decide)).trans b.p,
    (g _ (by decide)).trans b.stride, (g _ (by decide)).trans b.work, by rw [h.vec, b.ab], by rw [h.vec, b.ef],
    by rw [h.mem]; exact b.frame⟩

theorem Base.vec {rs : List VReg} (b : Base σ s) (h : VecOnly rs s t) (hr : ∀ r ∈ keepV, r ∉ rs) : Base σ t := by
  refine ⟨⟨by rw [h.gpr]; exact b.abi.1, h.sp.trans b.abi.2.1, fun r e => ?_⟩,
    h.wr.trans b.wr, by rw [h.gpr, b.p], by rw [h.gpr, b.stride], by rw [h.gpr, b.work],
    (h.other _ (hr _ (by decide))).trans b.ab, (h.other _ (hr _ (by decide))).trans b.ef,
    by rw [h.mem]; exact b.frame⟩
  rw [h.other _ (hr _ (List.mem_append_right _ e)), b.abi.2.2 r e]

theorem Base.store (b : Base σ s) {m : Mem} (h : VMem s t m) (hf : Frame [⟨buf σ, 936⟩] σ.mem m) : Base σ t :=
  ⟨⟨by rw [h.gpr]; exact b.abi.1, h.sp.trans b.abi.2.1, by rw [h.v]; exact b.abi.2.2⟩, h.wr.trans b.wr,
    by rw [h.gpr, b.p], by rw [h.gpr, b.stride], by rw [h.gpr, b.work], by rw [h.v, b.ab],
    by rw [h.v, b.ef], by rw [h.mem]; exact hf⟩

theorem only_one {r : VReg} {v : BitVec 128} (h : VUpd s t r v) : VecOnly [r] s t :=
  ⟨h.gpr, h.mem, h.sp, h.rd, h.wr, fun x hx => h.other _ (by simpa using hx)⟩

def table (base : Addr) (mem : Mem) : Prop :=
  ∀ i < 64, mem.readW (base + BitVec.ofNat 64 (512 + 4 * i)) 32 = K i

structure Inv (σ : State) (n : Nat) (s : State) : Prop extends Base σ s where
  keys : table (buf σ) s.mem
  words : ring (laneBlock σ) n (buf σ) s.mem
  state : ∀ k < 4, values s k = Spec.Sha256.rounds (tabHV σ) (laneBlock σ k) n
  keyPtr : s.gpr .x12 = buf σ + BitVec.ofNat 64 (512 + 4 * n)

theorem Inv.up {n : Nat} {r : Reg} {v : BitVec 64} (b : Inv σ n s) (h : Upd s t r v)
    (hr : r ∉ keepR) (hp : r ≠ .x12) : Inv σ n t :=
  ⟨b.toBase.up h hr, by rw [h.mem]; exact b.keys, by rw [h.mem]; exact b.words,
   fun k hk => by unfold values lane; rw [h.vec]; exact b.state k hk, by rw [h.other _ (Ne.symm hp), b.keyPtr]⟩

theorem values_eq {rs : List VReg} (h : VecOnly rs s t) (hr : ∀ r ∈ working, r ∉ rs) (k : Nat) :
    values t k = values s k := by
  unfold values lane
  rw [h.other _ (hr _ (by decide)), h.other _ (hr _ (by decide)), h.other _ (hr _ (by decide)),
      h.other _ (hr _ (by decide)), h.other _ (hr _ (by decide)), h.other _ (hr _ (by decide)),
      h.other _ (hr _ (by decide)), h.other _ (hr _ (by decide))]

abbrev pos (n : Nat) := 16 * (n % 16)

structure Loaded (σ : State) (n : Nat) (t : State) : Prop extends Inv σ n t where
  ptr : t.gpr .x11 = buf σ + BitVec.ofNat 64 (pos n)
  key : (t.gpr .x14).setWidth 32 = K n
  w0 : ∀ k < 4, lane t k .v16 = W (laneBlock σ k) n
  w1 : ∀ k < 4, lane t k .v17 = W (laneBlock σ k) (n + 1)
  w9 : ∀ k < 4, lane t k .v18 = W (laneBlock σ k) (n + 9)
  w14 : ∀ k < 4, lane t k .v19 = W (laneBlock σ k) (n + 14)

theorem loadStep_ok {n : Nat} (hp : Thash4Pre sha2Fam 16 σ) (hn : n < 64) (b : Inv σ n s)
    (ptr : s.gpr .x11 = buf σ + BitVec.ofNat 64 (pos n)) :
    WP isa (.block loadStep) s fun t => Loaded σ n t ∧ t.gpr .x10 = s.gpr .x10 ∧ t.gpr .x13 = s.gpr .x13 := by
  have rd : ∀ i < 16, InRegions (s.rd ++ s.wr) (s.gpr .x11 + BitVec.ofNat 64 (16 * i)) 16 := by
    intro i hi
    rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rw_work hp b.wr (by unfold pos workLen; omega_using [hi])
  have get : ∀ i < 16, ∀ k < 4, vword (s.mem.read (s.gpr .x11 + BitVec.ofNat 64 (16 * i)) 16) k =
      W (laneBlock σ k) (n + i) := fun i hi k hk => by rw [ptr]; exact ring_read b.words hi hk
  unfold loadStep
  refine wp_ldrq (by decide) rfl (rd 0 (by decide)) fun a ha =>
    wp_ldrq (by decide) (by rw [ha.gpr]) (by rw [ha.rd, ha.wr]; exact rd 1 (by decide)) fun c hc =>
    wp_ldrq (by decide) (by rw [hc.gpr, ha.gpr]) (by rw [hc.rd, hc.wr, ha.rd, ha.wr]; exact rd 9 (by decide))
      fun d hd => wp_ldrq (by decide) (by rw [hd.gpr, hc.gpr, ha.gpr])
        (by rw [hd.rd, hd.wr, hc.rd, hc.wr, ha.rd, ha.wr]; exact rd 14 (by decide)) fun e he => ?_
  have h : VecOnly [.v16, .v17, .v18, .v19] s e := by
    have ac : VecOnly [.v16, .v17] s c := vec_trans (only_one ha) (only_one hc) (by decide) (by decide)
    have de : VecOnly [.v18, .v19] c e := vec_trans (only_one hd) (only_one he) (by decide) (by decide)
    exact vec_trans ac de (by decide) (by decide)
  have g : Inv σ n e := ⟨b.toBase.vec h (by decide), by rw [h.mem]; exact b.keys, by rw [h.mem]; exact b.words,
    fun k hk => by rw [values_eq h (by decide), b.state _ hk], by rw [h.gpr, b.keyPtr]⟩
  have addr : e.gpr .x12 + BitVec.ofNat 64 0 = buf σ + BitVec.ofNat 64 (512 + 4 * n) := by simp [g.keyPtr]
  have hr : InRegions (e.rd ++ e.wr) (e.gpr .x12 + BitVec.ofNat 64 0) 4 := by
    rw [addr]; exact rw_work hp g.wr (by unfold workLen; omega_using [hn])
  let v := e.mem.readW (e.gpr .x12 + BitVec.ofNat 64 0) 32
  have hu := Upd.write e .w .x14 v
  refine WP.cons (exec_ldr_w (by decide) hr) (WP.block_nil
    ⟨⟨g.up hu (by decide) (by decide), by rw [hu.other _ (by decide), h.gpr, ptr], ?_, ?_, ?_, ?_, ?_⟩,
      by rw [hu.other _ (by decide), h.gpr], by rw [hu.other _ (by decide), h.gpr]⟩)
  · rw [hu.gpr]; unfold v
    rw [addr, g.keys _ hn]; simp [Size.bits]
  · intro k hk; unfold lane
    rw [hu.vec, he.other _ (by decide), hd.other _ (by decide), hc.other _ (by decide), ha.v]
    exact get 0 (by decide) k hk
  · intro k hk; unfold lane
    rw [hu.vec, he.other _ (by decide), hd.other _ (by decide), hc.v, ha.mem]
    exact get 1 (by decide) k hk
  · intro k hk; unfold lane
    rw [hu.vec, he.other _ (by decide), hd.v, hc.mem, ha.mem]
    exact get 9 (by decide) k hk
  · intro k hk; unfold lane
    rw [hu.vec, he.v, hd.mem, hc.mem, ha.mem]
    exact get 14 (by decide) k hk

theorem saveStep_ok {n : Nat} (hp : Thash4Pre sha2Fam 16 σ) (b : Base σ s)
    (ptr : s.gpr .x11 = buf σ + BitVec.ofNat 64 (pos n)) :
    WP isa (.block saveStep) s fun t => Base σ t ∧ t.v = s.v ∧ t.gpr = s.gpr ∧
      t.mem = putRing (buf σ) s.mem n (s.v .v16) := by
  have h₀ : s.gpr .x11 + BitVec.ofNat 64 0 = buf σ + BitVec.ofNat 64 (pos n) := by simp [ptr]
  have h₁ : s.gpr .x11 + BitVec.ofNat 64 256 = buf σ + BitVec.ofNat 64 (16 * (n % 16 + 16)) := by
    rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  unfold saveStep
  refine wp_strq (by decide) h₀ (wr_work hp b.wr (by unfold pos workLen; omega_using [])) fun u hu =>
    wp_strq (by decide) (by rw [hu.gpr]; exact h₁)
      (wr_work hp (hu.wr.trans b.wr) (by unfold workLen; omega_using [])) fun v hv =>
      WP.block_nil ⟨?_, hv.v.trans hu.v, hv.gpr.trans hu.gpr, by rw [hv.mem, hu.mem, hu.v]; rfl⟩
  have bu := b.store hu (frame_work_store hp b.frame (w := 128) (by unfold pos; omega_using []) _)
  exact bu.store hv (frame_work_store hp bu.frame (w := 128) (by omega_using []) _)

theorem next_word {n : Nat} (h : Loaded σ n s) (g : VecOnly [.v7, .v20] s t) {u : State}
    (e : ∀ k < 4, lane u k .v16 = ssig1 (lane t k .v19) + (ssig0 (lane t k .v17) + lane t k .v16) + lane t k .v18) :
    ∀ k < 4, lane u k .v16 = W (laneBlock σ k) (n + 16) := by
  intro k hk
  rw [e k hk, Proof.Sha256.AArch64.Sha2.W_ge']
  unfold lane
  rw [g.other _ (by decide), g.other _ (by decide), g.other _ (by decide), g.other _ (by decide)]
  have a := h.w14 k hk
  have b := h.w1 k hk
  have c := h.w0 k hk
  have d := h.w9 k hk
  unfold lane at a b c d
  rw [a, b, c, d]

theorem next_values {n : Nat} (h : Loaded σ n s) (g : VecOnly [.v7, .v20] s t) {u v : State}
    (h7 : ∀ k < 4, lane t k .v7 = lane s k .v7 + ((s.gpr .x14).setWidth 32 + lane s k .v16))
    (hu : VecOnly [.v16, .v21, .v22, .v23, .v24] t u) (hv : v.v = u.v) :
    WP isa (.block update) v fun w => VecOnly changed v w ∧
      ∀ k < 4, values w k = Spec.Sha256.rounds (tabHV σ) (laneBlock σ k) (n + 1) := by
  refine WP.mono (update_ok v) fun w hw => ⟨hw.1, fun k hk => ?_⟩
  rw [hw.2 k hk, Proof.Sha256.rounds_succ, ← h.state k hk, ← round_eq _ _ _ _ h.key (h.w0 _ hk)]
  have h7' := h7 k hk
  unfold lane at h7' ⊢
  rw [hv, hu.other .v0 (by decide), hu.other .v1 (by decide), hu.other .v2 (by decide), hu.other .v3 (by decide),
    hu.other .v4 (by decide), hu.other .v5 (by decide), hu.other .v6 (by decide), hu.other .v7 (by decide),
    h7', g.other .v0 (by decide), g.other .v1 (by decide), g.other .v2 (by decide), g.other .v3 (by decide),
    g.other .v4 (by decide), g.other .v5 (by decide), g.other .v6 (by decide)]

theorem step_ok {n : Nat} (hp : Thash4Pre sha2Fam 16 σ) (hn : n < 64) (b : Inv σ n s)
    (ptr : s.gpr .x11 = buf σ + BitVec.ofNat 64 (pos n)) :
    WP isa step s fun t => Inv σ (n + 1) t ∧ t.gpr .x10 = s.gpr .x10 ∧
      t.gpr .x11 = s.gpr .x11 + BitVec.ofNat 64 16 ∧ t.gpr .x13 = s.gpr .x13 - 1 := by
  unfold step
  refine WP.block_append (WP.mono (loadStep_ok hp hn b ptr) fun a ⟨ha, h10, h13⟩ =>
    WP.block_append (WP.mono (addK_ok a) fun c hc =>
      WP.block_append (WP.mono (schedule_ok c) fun d hd => ?_)))
  have bd := (ha.toBase.vec hc.1 (by decide)).vec hd.1 (by decide)
  have gd : d.gpr = a.gpr := hd.1.gpr.trans hc.1.gpr
  have md : d.mem = a.mem := hd.1.mem.trans hc.1.mem
  have nx := next_word ha hc.1 (u := d) hd.2
  refine WP.block_append (WP.mono (saveStep_ok hp bd (n := n) (by rw [gd, ha.ptr])) fun v hv =>
    WP.block_append (WP.mono (next_values ha hc.1 hc.2 hd.1 hv.2.1) fun w hw => ?_))
  have bw := hv.1.vec hw.1 (by decide)
  have gw : w.gpr = a.gpr := hw.1.gpr.trans (hv.2.2.1.trans gd)
  have mw : w.mem = putRing (buf σ) a.mem n (d.v .v16) := by rw [hw.1.mem, hv.2.2.2, md]
  unfold bump
  refine wp_addImm (by decide) fun x hx => wp_addImm (by decide) fun y hy =>
    wp_subImm (by decide) fun z hz => WP.block_nil ?_
  have bz := ((bw.up hx (by decide)).up hy (by decide)).up hz (by decide)
  have mz : z.mem = putRing (buf σ) a.mem n (d.v .v16) := by rw [hz.mem, hy.mem, hx.mem, mw]
  refine ⟨⟨bz, ?_, by rw [mz]; exact ring_write ha.words nx, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    rw [mz, ring_preserve _ (by omega_using [hi]), ha.keys i hi]
  · intro k hk; unfold values lane
    rw [hz.vec, hy.vec, hx.vec]
    exact hw.2 k hk
  · rw [hz.other _ (by decide), hy.gpr, hx.other _ (by decide), gw, ha.keyPtr,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · rw [hz.other _ (by decide), hy.other _ (by decide), hx.other _ (by decide), gw, h10]
  · rw [hz.other _ (by decide), hy.other _ (by decide), hx.gpr, gw, ha.ptr, ptr]
  · rw [hz.gpr, hy.other _ (by decide), hx.other _ (by decide), gw, h13]; rfl

open VG.Proof.SlhDsa.AArch64.Thash4Sha2 (count_loop)

theorem cycle_ok {i : Nat} (hp : Thash4Pre sha2Fam 16 σ) (hi : i < 4) (b : Inv σ (16 * i) s) :
    WP isa cycle s fun t => Inv σ (16 * (i + 1)) t ∧ t.gpr .x10 = s.gpr .x10 - 1 := by
  unfold cycle
  refine WP.seq (wp_addImm (by decide) fun a ha => wp_movz fun u hu => WP.block_nil (WP.seq ?_))
  have bu := (b.up ha (by decide) (by decide)).up hu (by decide) (by decide)
  refine WP.mono (count_loop .x13 (N := 16) (by decide) (by decide) (P := fun j v => Inv σ (16 * i + j) v ∧
    v.gpr .x10 = s.gpr .x10 ∧ v.gpr .x11 = buf σ + BitVec.ofNat 64 (16 * j))
    ?_ ⟨bu, by rw [hu.other _ (by decide), ha.other _ (by decide)],
      by rw [hu.other _ (by decide), ha.gpr, b.work]⟩ (by rw [hu.gpr]; rfl)) fun v hv => ?_
  · intro j hj v hv hc
    refine WP.mono (step_ok hp (by omega_using [hi, hj]) hv.1
      (by rw [hv.2.2, pos, show (16 * i + j) % 16 = j by omega_using [hj]])) fun w hw => ?_
    refine ⟨⟨hw.1, hw.2.1.trans hv.2.1, ?_⟩, ?_⟩
    · rw [hw.2.2.1, hv.2.2, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
    · rw [hw.2.2.2, hc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        Proof.MdStream.AArch64.sub_ofNat (by omega_using [hj])]
      congr 1
  · refine wp_subImm (by decide) fun t ht => WP.block_nil ⟨?_, by rw [ht.gpr, hv.2.1]; rfl⟩
    rw [Nat.mul_add, Nat.mul_one]
    exact hv.1.up ht (by decide) (by decide)

theorem rounds_ok (hp : Thash4Pre sha2Fam 16 σ) (b : Inv σ 0 s) (cnt : s.gpr .x10 = 4) :
    WP isa rounds s (Inv σ 64) := by
  refine count_loop .x10 (N := 4) (by decide) (by decide) (P := fun i => Inv σ (16 * i)) ?_ b cnt
  intro i hi u hu hc
  refine WP.mono (cycle_ok hp hi hu) fun t ht => ⟨ht.1, ?_⟩
  rw [ht.2, hc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Proof.MdStream.AArch64.sub_ofNat (by omega_using [hi])]
  congr 1

open VG.Proof.ChaCha20.AArch64.Neon4 (zip1_s4 zip2_s4 zip1_d2 zip2_d2)

def row (i : Nat) : VReg := rows.getD i .v16

def transposed : List VReg := [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23]

theorem four {i : Nat} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega_using [h]

theorem transpose_ok (s : State) :
    WP isa (.block transpose) s fun t => VecOnly transposed s t ∧
      ∀ i < 4, t.v (row i) = ofVWords (lane s i .v16) (lane s i .v17) (lane s i .v18) (lane s i .v19) := by
  apply WP.of_runBlock
  simp only [transpose, transposeFrom, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff, true_and]
  constructor
  · intro r hr
    simp only [transposed, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
  · intro i hi
    rcases four hi with rfl | rfl | rfl | rfl <;>
      simp only [show row 0 = .v16 by rfl, show row 1 = .v17 by rfl, show row 2 = .v18 by rfl,
        show row 3 = .v19 by rfl, reduceCtorEq, ↓reduceIte, zip1_d2, zip2_d2, zip1_s4, zip2_s4,
        vword_ofVWords_0, vword_ofVWords_1, vword_ofVWords_2, vword_ofVWords_3, lane]

theorem transpose_word (s : State) :
    WP isa (.block transpose) s fun t => VecOnly transposed s t ∧
      ∀ i < 4, ∀ j < 4, lane t j (row i) = lane s i (row j) := by
  refine WP.mono (transpose_ok s) fun t h => ⟨h.1, fun i hi j hj => ?_⟩
  unfold lane
  rw [h.2 i hi]
  rcases four hj with rfl | rfl | rfl | rfl
  · exact vword_ofVWords_0 _ _ _ _
  · exact vword_ofVWords_1 _ _ _ _
  · exact vword_ofVWords_2 _ _ _ _
  · exact vword_ofVWords_3 _ _ _ _

theorem seed_ok (b : Base σ s) :
    WP isa (.block seed) s fun t => VecOnly working s t ∧ ∀ k < 4, values t k = tabHV σ := by
  apply WP.of_runBlock
  simp only [seed, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff,
    values, lane, true_and, show 0 < 128 / VArr.s4.esize by decide, show 1 < 128 / VArr.s4.esize by decide,
    show 2 < 128 / VArr.s4.esize by decide, show 3 < 128 / VArr.s4.esize by decide]
  constructor
  · intro r hr
    simp only [working, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
  · intro k hk
    simp only [vword_map2 _ _ _ hk, b.ab, b.ef, abcd, efgh, show ∀ x i, BitVec.extractLsb' (32 * i) 32 (x : BitVec 128) = vword x i from fun _ _ => rfl, vword_ofVWords_0, vword_ofVWords_1,
      vword_ofVWords_2, vword_ofVWords_3]
    apply Vector.ext
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega_using [hi])
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem finish_ok (s : State) :
    WP isa (.block finish) s fun t => VecOnly transposed s t ∧
      ∀ i < 4, t.v (row i) = abcd (values s i) := by
  apply WP.of_runBlock
  simp only [finish, transposeFrom, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
    exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff, true_and]
  constructor
  · intro r hr
    simp only [transposed, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
  · intro i hi
    rcases four hi with rfl | rfl | rfl | rfl <;>
      simp only [show row 0 = .v16 by rfl, show row 1 = .v17 by rfl, show row 2 = .v18 by rfl,
        show row 3 = .v19 by rfl, reduceCtorEq, ↓reduceIte, zip1_d2, zip2_d2, zip1_s4, zip2_s4,
        vword_ofVWords_0, vword_ofVWords_1, vword_ofVWords_2, vword_ofVWords_3] <;> rfl

open VG.Proof.SlhDsa.AArch64.Sha2Pair (result Progress)
open VG.Proof.Sha256.AArch64.Sha2 (add_abcd)

theorem swap_ok (s : State) :
    WP isa (.block swap) s fun t => VecOnly rows s t ∧
      ∀ i < 4, t.v (row i) = VRevOp.rev32b.eval (VArr.s4.map2 (fun _ x y => x + y) (s.v (row i)) (s.v .v28)) := by
  apply WP.of_runBlock
  simp only [swap, feed, List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some,
    runBlock_nil, exec_vop, VOp.eval, isa, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.sp_setV, RegUpd.rd_setV, RegUpd.wr_setV, VecOnly.iff, true_and]
  constructor
  · intro r hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr, ite_false]
  · intro i hi
    rcases four hi with rfl | rfl | rfl | rfl <;> rfl

theorem digest_ok (b : Inv σ 64 s) :
    WP isa (.block (finish ++ swap)) s fun t => Base σ t ∧
      ∀ i < 4, t.v (row i) = result (tabHV σ) (msg σ i) := by
  refine WP.block_append (WP.mono (finish_ok s) fun u hu => WP.mono (swap_ok u) fun t ht => ?_)
  have bu := b.toBase.vec hu.1 (by decide)
  refine ⟨bu.vec ht.1 (by decide), fun i hi => ?_⟩
  rw [ht.2 i hi, hu.2 i hi, b.state i hi, bu.ab, add_abcd]
  rfl

open VG.Proof.SlhDsa.AArch64.Thash4Sha2 (laneP laneP_succ wr_lane len dims length_msg lane_work)

structure Out (σ : State) (i : Nat) (s : State) : Prop where
  abi : abiPreserved σ s
  wr : s.wr = σ.wr
  stride : s.gpr .x1 = σ.gpr .x1
  ptr : s.gpr .x0 = laneP σ i
  progress : Progress σ i s.mem
  data : ∀ j < 4, s.v (row j) = result (tabHV σ) (msg σ j)

theorem out_step {i : Nat} (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64) (hi : i < 4)
    (h : Out σ i s) {is : List Instr} {Q : State → Prop}
    (next : ∀ t, Out σ (i + 1) t → WP isa (.block is) t Q) :
    WP isa (.block (.strq (row i) .x0 48 :: .add .x .x0 .x0 .x1 :: is)) s Q := by
  have hs := (dims hp).str_lo
  refine wp_strq (a := laneP σ i + BitVec.ofNat 64 48) (by decide) (by rw [h.ptr])
    (wr_lane hp h.wr hi (by omega_using [hs]) (by decide)) fun u hu => wp_add fun v hv =>
    next v ⟨⟨fun r hr => by rw [hv.other _ (by revert r; decide), hu.gpr, h.abi.1 _ hr],
      hv.sp.trans (hu.sp.trans h.abi.2.1), by rw [hv.vec, hu.v]; exact h.abi.2.2⟩, hv.wr.trans (hu.wr.trans h.wr),
      by rw [hv.other _ (by decide), hu.gpr, h.stride], by rw [hv.gpr, hu.gpr, h.ptr, h.stride, laneP_succ],
      ?_, by rw [hv.vec, hu.v]; exact h.data⟩
  rw [hv.mem, hu.mem, h.data i hi]
  exact h.progress.store hp (.inl l) hi

theorem output_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64) (h : Out σ 0 s) :
    WP isa (.block output) s fun t => abiPreserved σ t ∧ Progress σ 4 t.mem := by
  have hs := (dims hp).str_lo
  unfold output
  refine out_step hp l (by decide) h fun a ha => out_step hp l (by decide) ha fun b hb =>
    out_step hp l (by decide) hb fun c hc => wp_strq (a := laneP σ 3 + BitVec.ofNat 64 48)
      (by decide) (by rw [hc.ptr]) (wr_lane hp hc.wr (by decide) (by omega_using [hs]) (by decide))
      fun t ht => WP.block_nil ⟨⟨by rw [ht.gpr]; exact hc.abi.1, ht.sp.trans hc.abi.2.1,
        by rw [ht.v]; exact hc.abi.2.2⟩, ?_⟩
  rw [ht.mem, show c.v .v19 = _ from hc.data 3 (by decide)]
  exact hc.progress.store hp (.inl l) (by decide)

theorem end_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64) (b : Inv σ 64 s) :
    WP isa (.block (finish ++ (swap ++ output))) s fun t => abiPreserved σ t ∧ Progress σ 4 t.mem := by
  rw [← List.append_assoc]
  refine WP.block_append (WP.mono (digest_ok b) fun u hu =>
    output_ok hp l ⟨hu.1.abi, hu.1.wr, hu.1.stride, by rw [hu.1.p]; simp [laneP], ?_, hu.2⟩)
  refine ⟨hu.1.frame.sub ?_, fun k _ hk j hj => lane_work hp hu.1.frame hk (Nat.lt_of_lt_of_le hj hp.len_le),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  subst r
  exact ⟨⟨buf σ, workUsed⟩, by simp [thash4Changes, buf], Region.sub_prefix (by decide)⟩

/-! ## Scratch matrix, indexed in units of one 128-bit register -/

def slot (σ : State) (m : Mem) (i : Nat) := m.readW (buf σ + BitVec.ofNat 64 (16 * i)) 128

def store4 (σ s : State) (j : Nat) : Mem :=
  (((s.mem.writeW (buf σ + BitVec.ofNat 64 (16 * j)) (s.v .v16)).writeW
    (buf σ + BitVec.ofNat 64 (16 * (j + 1))) (s.v .v17)).writeW
    (buf σ + BitVec.ofNat 64 (16 * (j + 2))) (s.v .v18)).writeW
    (buf σ + BitVec.ofNat 64 (16 * (j + 3))) (s.v .v19)

theorem store4_outside {j i : Nat} (hj : j ≤ 44) (hi : i < 64) (h : i < j ∨ j + 4 ≤ i) :
    slot σ (store4 σ s j) i = slot σ s.mem i := by
  unfold slot store4
  rw [read_store _ _ _ hi (by omega_using [hj]), ite_eq_right (by omega_using [h]),
      read_store _ _ _ hi (by omega_using [hj]), ite_eq_right (by omega_using [h]),
      read_store _ _ _ hi (by omega_using [hj]), ite_eq_right (by omega_using [h]),
      read_store _ _ _ hi (by omega_using [hj]), ite_eq_right (by omega_using [h])]

theorem store4_inside {j i : Nat} (hj : j ≤ 44) (hi : i < 4) :
    slot σ (store4 σ s j) (j + i) = s.v (row i) := by
  have he : j + i < 64 := by omega_using [hi, hj]
  unfold slot store4
  rw [read_store _ _ _ he (by omega_using [hj]), read_store _ _ _ he (by omega_using [hj]),
      read_store _ _ _ he (by omega_using [hj]), read_store _ _ _ he (by omega_using [hj])]
  rcases four hi with rfl | rfl | rfl | rfl <;> simp only [Nat.add_left_cancel_iff, ↓reduceIte,
    show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide,
    show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 2 by decide, show (2 : Nat) ≠ 3 by decide] <;> first | rfl | rw [ite_eq_left (show j + 0 = j by rfl)]; rfl

theorem storeRows_ok (hp : Thash4Pre sha2Fam 16 σ) (b : Base σ s) {j off : Nat}
    (hj : j ≤ 44) (ho : off = 0 ∨ off = 256)
    (ptr : s.gpr .x11 + BitVec.ofNat 64 off = buf σ + BitVec.ofNat 64 (16 * j)) :
    WP isa (.block (storeRows off)) s fun t =>
      Base σ t ∧ t.gpr = s.gpr ∧ t.v = s.v ∧ t.mem = store4 σ s j := by
  have add : ∀ i, s.gpr .x11 + BitVec.ofNat 64 (off + 16 * i) = buf σ + BitVec.ofNat 64 (16 * (j + i)) := by
    intro i
    rw [Nat.mul_add, BitVec.ofNat_add off, ← BitVec.add_assoc, ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold storeRows
  refine wp_strq (by omega_using [ho]) ptr (wr_work hp b.wr (by unfold workLen; omega_using [hj])) fun a ha => ?_
  have ba := b.store ha (frame_work_store hp b.frame (w := 128) (by omega_using [hj]) _)
  refine wp_strq (by omega_using [ho]) (by rw [ha.gpr]; exact add 1)
    (wr_work hp ba.wr (by unfold workLen; omega_using [hj])) fun c hc => ?_
  have bc := ba.store hc (frame_work_store hp ba.frame (w := 128) (by omega_using [hj]) _)
  refine wp_strq (by omega_using [ho]) (by rw [hc.gpr, ha.gpr]; exact add 2)
    (wr_work hp bc.wr (by unfold workLen; omega_using [hj])) fun d hd => ?_
  have bd := bc.store hd (frame_work_store hp bc.frame (w := 128) (by omega_using [hj]) _)
  refine wp_strq (by omega_using [ho]) (by rw [hd.gpr, hc.gpr, ha.gpr]; exact add 3)
    (wr_work hp bd.wr (by unfold workLen; omega_using [hj])) fun e he => WP.block_nil
      ⟨bd.store he (frame_work_store hp bd.frame (w := 128) (by omega_using [hj]) _),
       by rw [he.gpr, hd.gpr, hc.gpr, ha.gpr], by rw [he.v, hd.v, hc.v, ha.v], ?_⟩
  rw [he.mem, hd.mem, hc.mem, ha.mem, hd.v, hc.v, ha.v]; rfl

open VG.Proof.SlhDsa.AArch64.Sha2Pair (loadMask pack_ok selectMask)
open VG.Impl.SlhDsa.AArch64.Sha2Pair (maskName masks)
open VG.Proof.Sha256.AArch64.Sha2 (read_abcd read_efgh quad)

structure Packing (σ : State) (i : Nat) (s : State) : Prop extends Base σ s where
  src : s.gpr .x10 = laneP σ i
  dst : s.gpr .x11 = buf σ + BitVec.ofNat 64 (16 * (32 + 4 * i))
  sel : s.v .v24 = selectMask
  pad : s.v .v25 = 128
  last : s.v .v26 = 0x30030000000000000000
  data : ∀ k < i, ∀ j < 4, slot σ s.mem (32 + 4 * k + j) = quad (laneBlock σ k) j

theorem init_ok (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa (.block init) σ fun s => Packing σ 0 s ∧ s.gpr .x12 = 4 := by
  have o : tabOff = 3072 := rfl
  have w : tabLen = 32 := rfl
  have rd : ∀ d, 3072 ≤ d → d ≤ 3088 → InRegions (σ.rd ++ σ.wr) (buf σ + BitVec.ofNat 64 d) 16 := by
    intro d lo hi
    refine ⟨tabR (buf σ), List.mem_append_left _ (by rw [hp.rd]; simp [sha2Fam]), ?_⟩
    exact Offset.contains (buf σ) (e := tabOff) (d := d) (n := 16) (k := tabLen) (by omega_using [o, lo])
      (by omega_using [hi, o, w]) (by omega_using [o, w])
  let a := σ.write .x .x13 (σ.syms maskName)
  have ha := Upd.write64 σ .x13 (σ.syms maskName)
  let b := a.setV .v24 selectMask
  let c := b.setV .v25 128
  let d := c.setV .v26 0x30030000000000000000
  unfold init
  refine WP.cons exec_adrSym (WP.cons (s' := b) (loadMask a .v24 0 (by decide) ha.gpr)
    (WP.cons (s' := c) (loadMask b .v25 1 (by decide) ha.gpr)
      (WP.cons (s' := d) (loadMask c .v26 2 (by decide) ha.gpr) ?_)))
  refine wp_ldrq (a := buf σ + BitVec.ofNat 64 3072) (by decide) rfl (rd _ (by decide) (by decide)) fun e he =>
    wp_ldrq (a := buf σ + BitVec.ofNat 64 3088) (by decide) (by rw [he.gpr]; rfl)
      (by rw [he.rd, he.wr]; exact rd _ (by decide) (by decide)) fun f hf =>
      wp_addImm (by decide) fun g hg => wp_addImm (by decide) fun h hh => wp_movz fun t ht => WP.block_nil ?_
  have gp : ∀ r, r ≠ .x13 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → t.gpr r = σ.gpr r := fun r h₁ h₂ h₃ h₄ => by
    rw [ht.other _ h₄, hh.other _ h₃, hg.other _ h₂, hf.gpr, he.gpr]; exact ha.other _ h₁
  have vec : ∀ r, r ≠ .v28 → r ≠ .v29 → t.v r = d.v r := fun r h₁ h₂ => by
    rw [ht.vec, hh.vec, hg.vec, hf.other _ h₂, he.other _ h₁]
  have eq : t.mem = σ.mem := by rw [ht.mem, hh.mem, hg.mem, hf.mem, he.mem]; rfl
  refine ⟨⟨⟨⟨fun r hr => gp _ (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r; decide),
    by rw [ht.sp, hh.sp, hg.sp, hf.sp, he.sp]; rfl, fun r hr => ?_⟩,
    by rw [ht.wr, hh.wr, hg.wr, hf.wr, he.wr]; rfl,
    gp _ (by decide) (by decide) (by decide) (by decide), gp _ (by decide) (by decide) (by decide) (by decide),
    gp _ (by decide) (by decide) (by decide) (by decide), ?_, ?_, by rw [eq]; exact Frame.refl _ _⟩,
    ?_, ?_, vec _ (by decide) (by decide), vec _ (by decide) (by decide), vec _ (by decide) (by decide),
    fun _ h => False.elim (Nat.not_lt_zero _ h)⟩, by rw [ht.gpr]; rfl⟩
  · rw [vec _ (by revert r; decide) (by revert r; decide)]
    unfold d c b
    rw [RegUpd.v_setV_of_ne _ _ (by revert r; decide), RegUpd.v_setV_of_ne _ _ (by revert r; decide),
      RegUpd.v_setV_of_ne _ _ (by revert r; decide)]; rfl
  · rw [ht.vec, hh.vec, hg.vec, hf.other _ (by decide), he.v]
    have e := read_abcd σ.mem (buf σ + BitVec.ofNat 64 3072)
    rw [Offset.add_add] at e
    exact e
  · rw [ht.vec, hh.vec, hg.vec, hf.v, he.mem]
    have e := read_efgh σ.mem (buf σ + BitVec.ofNat 64 3072)
    rw [Offset.add_add] at e
    exact e
  · rw [ht.other _ (by decide), hh.other _ (by decide), hg.gpr, hf.gpr, he.gpr]
    change σ.gpr .x0 + BitVec.ofNat 64 0 = _
    simp [laneP]
  · rw [ht.other _ (by decide), hh.gpr, hg.other _ (by decide), hf.gpr, he.gpr]; rfl

theorem packOne_ok {i : Nat} (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64)
    (hi : i < 4) (h : Packing σ i s) :
    WP isa packOne s fun t => Packing σ (i + 1) t ∧ t.gpr .x12 = s.gpr .x12 - 1 := by
  let a := s.setV .v19 (s.v .v25)
  have hv : VecOnly [.v19] s a := ⟨rfl, rfl, rfl, rfl, rfl, fun r hr =>
    RegUpd.v_setV_of_ne _ _ (by simpa using hr)⟩
  have he : exec (.vop (.mov .v19 .v25)) s = some a := by rw [exec_vop]; rfl
  have ha : Sha2Pair.Unread σ a i := fun _ hj => lane_work hp h.frame hi (Nat.lt_of_lt_of_le hj hp.len_le)
  have hx : Sha2Pair.Ending (msg σ i) (a.v .v19) (a.v .v26) :=
    .inl ⟨by rw [length_msg, l], by unfold a; rw [RegUpd.v_setV_self, h.pad], h.last⟩
  unfold packOne
  rw [List.singleton_append]
  refine WP.cons he (WP.block_append (WP.mono (pack_ok hp (.inl l) hi ha h.wr h.src
    (by decide) (by decide) rfl ⟨h.sel, h.ab, h.ef⟩ hx) fun c hc => ?_))
  have bc := (h.toBase.vec hv (by decide)).vec hc.2 (by decide)
  have pc : c.gpr .x11 + BitVec.ofNat 64 0 = buf σ + BitVec.ofNat 64 (16 * (32 + 4 * i)) := by
    rw [hc.2.gpr, hv.gpr, h.dst]; simp
  refine WP.block_append (WP.mono (storeRows_ok hp bc (by omega_using [hi]) (.inl rfl) pc) fun d hd =>
    wp_addImm (by decide) fun e he' => wp_add fun f hf => wp_subImm (by decide) fun t ht => WP.block_nil ?_)
  have gd : d.gpr = s.gpr := hd.2.1.trans (hc.2.gpr.trans hv.gpr)
  have keep : ∀ r ∈ [VReg.v24, .v25, .v26], t.v r = s.v r := fun r hr => by
    rw [ht.vec, hf.vec, he'.vec, hd.2.2.1, hc.2.other _ (by revert r; decide), hv.other _ (by revert r; decide)]
  refine ⟨⟨((hd.1.up he' (by decide)).up hf (by decide)).up ht (by decide), ?_, ?_,
    (keep _ (by decide)).trans h.sel, (keep _ (by decide)).trans h.pad, (keep _ (by decide)).trans h.last, ?_⟩,
    by rw [ht.gpr, hf.other _ (by decide), he'.other _ (by decide), gd]; rfl⟩
  · rw [ht.other _ (by decide), hf.gpr, he'.other _ (by decide), he'.other _ (by decide), gd,
      h.src, h.stride, laneP_succ]
  · rw [ht.other _ (by decide), hf.other _ (by decide), he'.gpr, gd, h.dst, Offset.add_add]
    congr 2
  · intro k hk j hj
    rw [ht.mem, hf.mem, he'.mem, hd.2.2.2]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [store4_outside (by omega_using [hi]) (by omega_using [hi, hk, hj]) (by omega_using [hk, hj]),
        hc.2.mem, hv.mem, h.data _ hk _ hj]
    · rw [store4_inside (by omega_using [hi]) hj]
      rcases four hj with rfl | rfl | rfl | rfl
      · exact hc.1.m0
      · exact hc.1.m1
      · exact hc.1.m2
      · exact hc.1.m3

theorem prep_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64) :
    WP isa prep σ (Packing σ 4) := by
  refine WP.seq (WP.mono (init_ok hp) fun s hs =>
    count_loop .x12 (N := 4) (by decide) (by decide) (P := Packing σ) ?_ hs.1 hs.2)
  intro i hi u hu hc
  refine WP.mono (packOne_ok hp l hi hu) fun t ht => ⟨ht.1, ?_⟩
  rw [ht.2, hc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Proof.MdStream.AArch64.sub_ofNat (by omega_using [hi])]
  congr 1

/-! ## Convert the four blocks into two copies of the initial schedule -/

structure Copying (σ : State) (i : Nat) (s : State) : Prop extends Base σ s where
  src : s.gpr .x10 = buf σ + BitVec.ofNat 64 (16 * (32 + i))
  dst : s.gpr .x11 = buf σ + BitVec.ofNat 64 (16 * (4 * i))
  data : ∀ k < 4, ∀ j < 4, slot σ s.mem (32 + 4 * k + j) = quad (laneBlock σ k) j
  done : ∀ j < 4 * i, ∀ k < 4, ∀ a < 2, vword (slot σ s.mem (16 * a + j)) k = W (laneBlock σ k) j

theorem loadRows_ok {i : Nat} (hp : Thash4Pre sha2Fam 16 σ) (hi : i < 4) (h : Copying σ i s) :
    WP isa (.block loadRows) s fun t => VecOnly rows s t ∧ ∀ k < 4, t.v (row k) = quad (laneBlock σ k) i := by
  have ptr : ∀ k, s.gpr .x10 + BitVec.ofNat 64 (64 * k) = buf σ + BitVec.ofNat 64 (16 * (32 + 4 * k + i)) := by
    intro k; rw [h.src, Offset.add_add]; congr 2; omega_using []
  have rd : ∀ k < 4, InRegions (s.rd ++ s.wr) (buf σ + BitVec.ofNat 64 (16 * (32 + 4 * k + i))) 16 := by
    intro k hk; exact rw_work hp h.wr (by unfold workLen; omega_using [hi, hk])
  unfold loadRows
  refine wp_ldrq (by decide) (ptr 0) (rd 0 (by decide)) fun a ha =>
    wp_ldrq (a := buf σ + BitVec.ofNat 64 (16 * (32 + 4 * 1 + i))) (by decide) (by rw [ha.gpr]; exact ptr 1) (by rw [ha.rd, ha.wr]; exact rd 1 (by decide)) fun c hc =>
    wp_ldrq (a := buf σ + BitVec.ofNat 64 (16 * (32 + 4 * 2 + i))) (by decide) (by rw [hc.gpr, ha.gpr]; exact ptr 2) (by rw [hc.rd, hc.wr, ha.rd, ha.wr]; exact rd 2 (by decide))
      fun d hd => wp_ldrq (a := buf σ + BitVec.ofNat 64 (16 * (32 + 4 * 3 + i))) (by decide) (by rw [hd.gpr, hc.gpr, ha.gpr]; exact ptr 3)
        (by rw [hd.rd, hd.wr, hc.rd, hc.wr, ha.rd, ha.wr]; exact rd 3 (by decide)) fun e he => WP.block_nil ⟨?_, ?_⟩
  · have ac : VecOnly [.v16, .v17] s c := vec_trans (only_one ha) (only_one hc) (by decide) (by decide)
    have de : VecOnly [.v18, .v19] c e := vec_trans (only_one hd) (only_one he) (by decide) (by decide)
    exact vec_trans ac de (by decide) (by decide)
  · intro k hk
    rcases four hk with rfl | rfl | rfl | rfl
    · rw [he.other _ (by decide), hd.other _ (by decide), hc.other _ (by decide), show row 0 = .v16 by rfl, ha.v]
      exact h.data 0 (by decide) i hi
    · rw [he.other _ (by decide), hd.other _ (by decide), show row 1 = .v17 by rfl, hc.v, ha.mem]
      exact h.data 1 (by decide) i hi
    · rw [he.other _ (by decide), show row 2 = .v18 by rfl, hd.v, hc.mem, ha.mem]
      exact h.data 2 (by decide) i hi
    · rw [show row 3 = .v19 by rfl, he.v, hd.mem, hc.mem, ha.mem]
      exact h.data 3 (by decide) i hi

theorem quad_word (m : Block) (i : Nat) {j : Nat} (hj : j < 4) :
    vword (quad m i) j = W m (4 * i + j) := by
  unfold quad
  rcases four hj with rfl | rfl | rfl | rfl
  · exact vword_ofVWords_0 _ _ _ _
  · exact vword_ofVWords_1 _ _ _ _
  · exact vword_ofVWords_2 _ _ _ _
  · exact vword_ofVWords_3 _ _ _ _

theorem copyOne_ok {i : Nat} (hp : Thash4Pre sha2Fam 16 σ) (hi : i < 4) (h : Copying σ i s) :
    WP isa copyOne s fun t => Copying σ (i + 1) t ∧ t.gpr .x12 = s.gpr .x12 - 1 := by
  unfold copyOne
  refine WP.block_append (WP.mono (loadRows_ok hp hi h) fun a ha =>
    WP.block_append (WP.mono (transpose_word a) fun c hc => ?_))
  have bc := (h.toBase.vec ha.1 (by decide)).vec hc.1 (by decide)
  have gc : c.gpr = s.gpr := hc.1.gpr.trans ha.1.gpr
  have mc : c.mem = s.mem := hc.1.mem.trans ha.1.mem
  refine WP.block_append (WP.mono (storeRows_ok hp bc (j := 4 * i) (by omega_using [hi]) (.inl rfl)
    (by rw [gc, h.dst]; simp)) fun d hd =>
    WP.block_append (WP.mono (storeRows_ok hp hd.1 (j := 16 + 4 * i) (by omega_using [hi]) (.inr rfl)
      (by rw [hd.2.1, gc, h.dst, Offset.add_add]; congr 2; omega_using [])) fun e he =>
      wp_addImm (by decide) fun f hf => wp_addImm (by decide) fun g hg =>
      wp_subImm (by decide) fun t ht => WP.block_nil ?_))
  have ge := he.2.1.trans (hd.2.1.trans gc)
  have mt := ht.mem.trans (hg.mem.trans (hf.mem.trans he.2.2.2))
  refine ⟨⟨((he.1.up hf (by decide)).up hg (by decide)).up ht (by decide), ?_, ?_, ?_, ?_⟩,
    by rw [ht.gpr, hg.other _ (by decide), hf.other _ (by decide), ge]; rfl⟩
  · rw [ht.other _ (by decide), hg.other _ (by decide), hf.gpr, ge, h.src, Offset.add_add]
    congr 2
  · rw [ht.other _ (by decide), hg.gpr, hf.other _ (by decide), ge, h.dst, Offset.add_add]
    congr 2
  · intro k hk j hj
    rw [mt, store4_outside (by omega_using [hi]) (by omega_using [hk, hj]) (by omega_using [hi, hk, hj]),
      hd.2.2.2, store4_outside (by omega_using [hi]) (by omega_using [hk, hj]) (by omega_using [hi, hk, hj]),
      mc, h.data _ hk _ hj]
  · intro j hj k hk a' ha'
    rw [mt]
    by_cases old : j < 4 * i
    · rw [store4_outside (by omega_using [hi]) (by omega_using [hi, hj, ha']) (by omega_using [old, ha']),
        hd.2.2.2, store4_outside (by omega_using [hi]) (by omega_using [hi, hj, ha']) (by omega_using [old, hi, ha']),
        mc, h.done _ old _ hk _ ha']
    · have he' : j - 4 * i < 4 := by omega_using [old, hj]
      have hv : vword (c.v (row (j - 4 * i))) k = W (laneBlock σ k) j := by
        have e := hc.2 _ he' _ hk
        unfold lane at e
        rw [e, ha.2 k hk, quad_word _ _ he', Nat.add_sub_cancel' (by omega_using [old])]
      rcases (show a' = 0 ∨ a' = 1 by omega_using [ha']) with rfl | rfl
      · rw [store4_outside (by omega_using [hi]) (by omega_using [hi, hj]) (by omega_using [hi, hj]), hd.2.2.2,
          show 16 * 0 + j = 4 * i + (j - 4 * i) by omega_using [old], store4_inside (by omega_using [hi]) he']
        exact hv
      · rw [show 16 * 1 + j = 16 + 4 * i + (j - 4 * i) by omega_using [old],
          store4_inside (by omega_using [hi]) he', hd.2.2.1]
        exact hv

theorem copy_ok (hp : Thash4Pre sha2Fam 16 σ) (b : Packing σ 4 s) :
    WP isa copy s fun t => Base σ t ∧ ring (laneBlock σ) 0 (buf σ) t.mem := by
  unfold copy
  refine WP.seq (wp_addImm (by decide) fun a ha => wp_addImm (by decide) fun c hc => wp_movz fun d hd => WP.block_nil ?_)
  have bd := ((b.toBase.up ha (by decide)).up hc (by decide)).up hd (by decide)
  have cd : Copying σ 0 d := ⟨bd,
    by rw [hd.other _ (by decide), hc.other _ (by decide), ha.gpr, b.work],
    by rw [hd.other _ (by decide), hc.gpr, ha.other _ (by decide), b.work],
    by rw [hd.mem, hc.mem, ha.mem]; exact b.data, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  refine WP.mono (count_loop .x12 (N := 4) (by decide) (by decide) (P := Copying σ)
    ?_ cd (by rw [hd.gpr]; rfl)) fun t ht => ⟨ht.toBase, ?_⟩
  · intro i hi u hu cnt
    refine WP.mono (copyOne_ok hp hi hu) fun v hv => ⟨hv.1, ?_⟩
    rw [hv.2, cnt, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Proof.MdStream.AArch64.sub_ofNat (by omega_using [hi])]
    congr 1
  · intro i hi k hk
    have e := ht.done (i % 16) (by omega_using []) k hk (i / 16) (by omega_using [hi])
    rw [Nat.div_add_mod] at e
    rw [show 0 + (i + 16 - 0 % 16) % 16 = i % 16 by omega_using []]
    exact e

open VG.Proof.Sha256.AArch64.Sha2 (kQuad)
open VG.Impl.Sha256.AArch64.Sha2 (kName)
open VG.Proof.SlhDsa.AArch64.Sha2Pair (ldK)
open VG.Proof.SlhDsa.AArch64.Blocks (wp_range_flatMap)

theorem slot_part (σ : State) (m : Mem) (i : Nat) {j : Nat} (hj : j < 4) :
    m.readW (buf σ + BitVec.ofNat 64 (512 + 4 * (4 * i + j))) 32 = vword (slot σ m (32 + i)) j := by
  change m.read _ 4 = _
  refine Mem.read_eq_of_bytes fun b hb => ?_
  unfold vword slot
  have sub : ∀ x : BitVec 128, (x.extractLsb' (32 * j) 32).extractLsb' (8 * b) 8 = x.extractLsb' (32 * j + 8 * b) 8 := by
    intro x; ext q hq
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', Nat.add_assoc,
      show 8 * b + q < 32 by omega_using [hb, hq], decide_true, Bool.true_and]
  rw [sub]
  change _ = (m.read _ 16).extractLsb' _ 8
  rw [show 32 * j + 8 * b = 8 * (4 * j + b) by omega_using [],
    Mem.extractLsb'_read _ _ (by omega_using [hj, hb]), Offset.add_add, Offset.add_add]
  congr 3 <;> omega_using []

structure KeyCopy (σ : State) (i : Nat) (s : State) : Prop extends Base σ s where
  ring0 : ring (laneBlock σ) 0 (buf σ) s.mem
  ptr : s.gpr .x9 = s.syms kName
  data : ∀ j < i, slot σ s.mem (32 + j) = kQuad j

theorem copyK_ok {i : Nat} (hp : Thash4Pre sha2Fam 16 σ) (hi : i < 16) (h : KeyCopy σ i s) :
    WP isa (.block (copyK i)) s (KeyCopy σ (i + 1)) := by
  let a := s.setV .v16 (kQuad i)
  have ha : VecOnly [.v16] s a := ⟨rfl, rfl, rfl, rfl, rfl, fun r hr =>
    RegUpd.v_setV_of_ne _ _ (by simpa using hr)⟩
  have ba := h.toBase.vec ha (by decide)
  have ptr : a.gpr .x4 + BitVec.ofNat 64 (512 + 16 * i) = buf σ + BitVec.ofNat 64 (16 * (32 + i)) := by
    rw [ba.work, Nat.mul_add]
  unfold copyK
  refine WP.of_syms (WP.cons (ldK .v16 hi h.ptr) (wp_strq (by omega_using [hi]) ptr
    (wr_work hp ba.wr (by unfold workLen; omega_using [hi])) fun t ht => WP.block_nil fun sy => ?_))
  have mt : t.mem = s.mem.writeW (buf σ + BitVec.ofNat 64 (16 * (32 + i))) (kQuad i) := by
    rw [ht.mem]; change a.mem.write _ 16 (a.v .v16) = _; unfold a; rw [RegUpd.v_setV_self]; rfl
  refine ⟨ba.store ht (frame_work_store hp ba.frame (d := 16 * (32 + i)) (w := 128) (by omega_using [hi]) (a.v .v16)), ?_,
    by rw [ht.gpr, ha.gpr, sy, h.ptr], ?_⟩
  · intro j hj k hk
    rw [mt, read_store _ _ _ (by omega_using [hj]) (by omega_using [hi]), ite_eq_right (by omega_using [hj])]
    exact h.ring0 j hj k hk
  · intro j hj
    unfold slot
    rw [mt, read_store _ _ _ (by omega_using [hj, hi]) (by omega_using [hi])]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [ite_eq_right (by omega_using [hj])]; exact h.data j hj
    · rw [ite_eq_left rfl]

theorem table_ok (h : KeyCopy σ 16 s) : table (buf σ) s.mem := by
  intro i hi
  have eq := slot_part σ s.mem (i / 4) (j := i % 4) (by omega_using [])
  rw [Nat.div_add_mod, h.data _ (by omega_using [hi])] at eq
  rw [eq]
  have word : ∀ a j, j < 4 → vword (kQuad a) j = K (4 * a + j) := by
    intro a j hj
    unfold kQuad
    rcases four hj with rfl | rfl | rfl | rfl
    · exact vword_ofVWords_0 _ _ _ _
    · exact vword_ofVWords_1 _ _ _ _
    · exact vword_ofVWords_2 _ _ _ _
    · exact vword_ofVWords_3 _ _ _ _
  rw [word _ _ (by omega_using []), Nat.div_add_mod]

theorem start_ok (hp : Thash4Pre sha2Fam 16 σ) (b : Base σ s) (h : ring (laneBlock σ) 0 (buf σ) s.mem) :
    WP isa start s fun t => Inv σ 0 t ∧ t.gpr .x10 = 4 := by
  let a := s.write .x .x9 (s.syms kName)
  have ha := Upd.write64 s .x9 (s.syms kName)
  have ca : KeyCopy σ 0 a := ⟨b.up ha (by decide), h, ha.gpr, fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  unfold start
  refine WP.cons exec_adrSym (WP.block_append (WP.mono (wp_range_flatMap 16 ca
    fun _ hi _ hc => copyK_ok hp hi hc) fun c hc => WP.block_append (WP.mono (seed_ok hc.toBase) fun d hd =>
      wp_addImm (by decide) fun e he => wp_movz fun t ht => WP.block_nil ?_)))
  have bd := hc.toBase.vec hd.1 (by decide)
  have mt : t.mem = c.mem := ht.mem.trans (he.mem.trans hd.1.mem)
  refine ⟨⟨(bd.up he (by decide)).up ht (by decide), by rw [mt]; exact table_ok hc,
    by rw [mt]; exact hc.ring0, ?_, by rw [ht.other _ (by decide), he.gpr, bd.work]⟩, by rw [ht.gpr]; rfl⟩
  intro k hk
  unfold values lane
  rw [ht.vec, he.vec]
  exact hd.2 k hk

open VG.Proof.SlhDsa.Thash4Sha2 (sha2Th_blocks)
open VG.Proof.Sha256 (md)

theorem fast_ok (hp : Thash4Pre sha2Fam 16 σ) (l : len σ = 64) :
    WP isa fast σ fun t => abiPreserved σ t ∧ (thash4Contract sha2Fam 16).post σ t := by
  unfold fast
  refine WP.seq (WP.mono (prep_ok hp l) fun a ha => WP.seq (WP.mono (copy_ok hp ha) fun b hb =>
    WP.seq (WP.mono (start_ok hp hb.1 hb.2) fun c hc => WP.seq (WP.mono (rounds_ok hp hc.1 hc.2)
      fun d hd => WP.mono (end_ok hp l hd) fun t ht => ⟨ht.1, fun he k hk => ?_, ht.2.frame⟩))))
  have e : tabHV σ = md.compressList Spec.Sha256.H0 (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)) 1 := he
  rw [ht.2.done k hk, e]
  show _ = sha2Th (key σ 16) (msg σ k) 16
  rw [sha2Th_blocks (key σ 16) (msg σ k) (by rw [length_msg]; omega_using [l])]
  rfl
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
  suffices main : WP isa (.ite (.nonzero .x .x14) (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 C.name C.code) fast) s
      (fun u => abiPreserved s u ∧ (thash4Contract sha2Fam 16).post s u) from
    WP.mono main fun t ⟨a, p⟩ => ⟨⟨fun r hr => (a.1 r hr).trans (e.other _ (by revert r; decide)), a.2⟩, p⟩
  refine WP.ite _ (eval_nonzero s .x14) (fun _ => Thash4Sha2.correct C pre) fun h => fast_ok pre ?_
  have hx : s.gpr .x14 = 0 := by simpa using h
  rw [e.gpr] at hx
  have m := congrArg BitVec.toNat hx
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at m
  change (σ.gpr .x2).toNat = 64
  omega_using [m]

end VG.Proof.SlhDsa.AArch64.Sha2Neon
