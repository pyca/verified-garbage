module

public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86.SseDword
import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Sym

/-!
# P-384 on x86-64 with AVX512_IFMA: the pair of entries into slot `SN`

`pairC` (`Impl/Fe48/X86_64/P384HComb4.lean`) converts the two entries selected,
each 96 bytes of `x` and `y`, into limbs in the halves of slot `SN`: what the
quadwords of each `zmm` register are after each instruction (`Z1`), as `Q1` in
`Joint.lean` for `ymm` registers.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Pair

open VG VG.X86_64
open VG.Proof.Fe48.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qword_lane256 qword256_bcast vi vi_vreg)
open VG.Proof.Poly1305.X86_64.Avx2 (qword_and qword_psrlq)
open VG.Proof.X25519.X86_64.Ifma (qword_psubq qword_xor)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384.HComb4
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- Quadword `k < 8` of `zmm r`. -/
def zq (s : State) (r : VReg) (k : Nat) : BitVec 64 := qword (s.vz r (k / 2)) (k % 2)

/-- A step that writes only `zmm d`, whose quadwords are `f`. -/
structure Z1 (d : Nat) (f : Nat → BitVec 64) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  new : ∀ k < 8, zq t (v d) k = f k
  old : ∀ r < 32, r ≠ d → ∀ k < 8, zq t (v r) k = zq s (v r) k

section
variable {d : Nat} {f : Nat → BitVec 64} {s : State}

theorem z1_setVz (hd : d < 32) {L : Nat → BitVec 128} (h : ∀ k < 8, qword (L (k / 2)) (k % 2) = f k) :
    Z1 d f s (s.setVz (v d) (L 0) (L 1) (L 2) (L 3)) := by
  refine ⟨?_, ?_, ?_, ?_, fun k hk => ?_, fun r hr hrd k hk => ?_⟩
  · cases v d <;> rfl
  · cases v d <;> rfl
  · cases v d <;> rfl
  · cases v d <;> rfl
  · unfold zq; rw [vz_setVz _ _ _ _ (by omega), ite_eq_left rfl, h k hk]
  · unfold zq; rw [vz_setVz _ _ _ _ (by omega), ite_eq_right fun h => hrd ((v_inj hr hd).1 h)]

theorem z1_setVy (hd : d < 32) {x : BitVec 256} (h : ∀ k < 8, (if k < 4 then qword256 x k else 0) = f k) :
    Z1 d f s (s.setVy (v d) x) := by
  refine ⟨?_, ?_, ?_, ?_, fun k hk => ?_, fun r hr hrd k hk => ?_⟩
  · cases v d <;> rfl
  · cases v d <;> rfl
  · cases v d <;> rfl
  · cases v d <;> rfl
  · unfold zq; rw [vz_setVy _ _ _ _ (by omega), ite_eq_left rfl, ← h k hk]
    by_cases hk4 : k < 4
    · rw [ite_eq_left (show k / 2 < 2 by omega), ite_eq_left hk4, lane256, ← qword_lane256 x k]
    · rw [ite_eq_right (show ¬ k / 2 < 2 by omega), ite_eq_right hk4]; exact BitVec.eq_of_getLsbD_eq fun j hj => by simp [qword]
  · unfold zq; rw [vz_setVy _ _ _ _ (by omega), ite_eq_right fun h => hrd ((v_inj hr hd).1 h)]

theorem z1_wp {i : Instr} {is : List Instr} {t : State} {Q : State → Prop} (e : exec i s = some t)
    (h : Z1 d f s t) (k : ∀ t, Z1 d f s t → WP isa (.block is) t Q) : WP isa (.block (i :: is)) s Q :=
  WP.block_cons_iff.2 ⟨t, e, k t h⟩

end

section
variable {s : State} {d a b : Nat} {is : List Instr} {Q : State → Prop}

theorem zbcast (hd : d < 32) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8)
    (k : ∀ t, Z1 d (fun k => if k < 4 then s.mem.readW (s.ea m) 64 else 0) s t → WP isa (.block is) t Q) :
    WP isa (.block (.evBroadcastLoad (v d) m :: is)) s Q :=
  z1_wp (t := s.setVy (v d) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64))
    (by simp only [exec, State.load64, hr, ite_true, Option.map_some])
    (z1_setVy hd fun k hk => by split <;> [rw [qword256_bcast _ (by omega)]; rfl]) k

theorem zins (hd : d < 32) (k : ∀ t, Z1 d (fun k => if k < 4 then zq s (v a) k else zq s (v b) (k - 4)) s t → WP isa (.block is) t Q) :
    WP isa (.block (.e5op (.vinserti64x4 (v d) (v a) (v b) 1) :: is)) s Q :=
  z1_wp rfl (z1_setVz (L := fun i => insert64x4 (s.vz (v a)) (s.vy (v b)) 1 i) hd fun k hk => by
    unfold insert64x4 zq
    rw [show (1 : BitVec 8).getLsbD 0 = true from rfl, ite_eq_left rfl]
    by_cases hk4 : k < 4
    · rw [ite_eq_left (show k / 2 < 2 by omega), ite_eq_left hk4]
    · rw [ite_eq_right (show ¬ k / 2 < 2 by omega), ite_eq_right hk4, ← vz_lo _ _ (by omega),
        show (k - 4) / 2 = k / 2 - 2 by omega, show (k - 4) % 2 = k % 2 by omega]) k

theorem zbl (hd : d < 32) (k : ∀ t, Z1 d (fun k => (zq s (v b) k &&& zq s (v a) k) ||| (~~~zq s (v b) k &&& zq s (v d) k)) s t →
    WP isa (.block is) t Q) : WP isa (.block (.e5op (.vpternlogq (v d) (v a) (v b) 0xD8) :: is)) s Q :=
  z1_wp rfl (z1_setVz (L := fun i => ternlog (s.vz (v d) i) (s.vz (v a) i) (s.vz (v b) i) 0xD8) hd fun k hk => by
    unfold zq
    rw [ternlogD8, qword_or', qword_and, qword_and, qword_not _ (Nat.mod_lt _ (by decide))]) k

theorem zshr (hd : d < 32) {n : BitVec 8} (hn : n.toNat < 64)
    (k : ∀ t, Z1 d (fun k => zq s (v a) k >>> n.toNat) s t → WP isa (.block is) t Q) :
    WP isa (.block (.e5op (.shift .vpsrlq (v d) (v a) n) :: is)) s Q :=
  z1_wp rfl (z1_setVz (L := fun i => ZShiftOp.vpsrlq.sse.eval (s.vz (v a) i) n) hd fun k hk => by
    unfold zq; simp only [ZShiftOp.sse]; rw [qword_psrlq _ hn (Nat.mod_lt _ (by decide))]) k

theorem zxor (hd : d < 32) (k : ∀ t, Z1 d (fun k => zq s (v a) k ^^^ zq s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.e5op (.bin .vpxorq (v d) (v a) (v b)) :: is)) s Q :=
  z1_wp rfl (z1_setVz (L := fun i => EBinOp.vpxorq.sse.eval (s.vz (v a) i) (s.vz (v b) i)) hd fun k hk => by
    unfold zq; simp only [EBinOp.sse, XBinOp.eval]; rw [qword_xor]) k

theorem zsub (hd : d < 32) (k : ∀ t, Z1 d (fun k => zq s (v a) k - zq s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.e5op (.bin .vpsubq (v d) (v a) (v b)) :: is)) s Q :=
  z1_wp rfl (z1_setVz (L := fun i => EBinOp.vpsubq.sse.eval (s.vz (v a) i) (s.vz (v b) i)) hd fun k hk => by
    unfold zq; simp only [EBinOp.sse]; rw [qword_psubq _ _ (Nat.mod_lt _ (by decide))]) k

end

theorem vxr {d : Nat} (hd : d < 16) : v d = .lo (xr d) := by
  have : ∀ d < 16, vreg d = .lo (xr d) := by decide
  exact this d hd

theorem qword_cat (w : BitVec 64) {b : Nat} (hb : b < 2) : qword (w ++ w) b = w := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> exact BitVec.eq_of_getLsbD_eq fun j hj => by
      simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hj]

section
variable {s : State} {d : Nat} {is : List Instr} {Q : State → Prop}

theorem zand (hd : d < 16) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8)
    (k : ∀ t, Z1 d (fun k => zq s (v d) k &&& s.mem.readW (s.ea m) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.zbcst .vpandq (xr d) (xr d) m :: is)) s Q := by
  refine z1_wp (t := s.setVz (v d) (XBinOp.pand.eval (s.vz (v d) 0) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64))
    (XBinOp.pand.eval (s.vz (v d) 1) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64))
    (XBinOp.pand.eval (s.vz (v d) 2) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64))
    (XBinOp.pand.eval (s.vz (v d) 3) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64))) ?_
    (z1_setVz (L := fun i => XBinOp.pand.eval (s.vz (v d) i) (s.mem.readW (s.ea m) 64 ++ s.mem.readW (s.ea m) 64)) (by omega) fun k hk => by
      unfold zq; simp only [XBinOp.eval]; rw [qword_and, qword_cat _ (Nat.mod_lt _ (by decide))]) k
  simp only [exec, State.load64, hr, ite_true, Option.map_some, vxr hd, ZBcstOp.sse]
  rfl

theorem zld (hd : d < 32) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 64)
    (k : ∀ t, Z1 d (fun k => s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * k)) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.e5Load (v d) m :: is)) s Q :=
  z1_wp (t := s.setVz (v d) ((s.mem.readW (s.ea m) 512).extractLsb' (128 * 0) 128) ((s.mem.readW (s.ea m) 512).extractLsb' (128 * 1) 128)
      ((s.mem.readW (s.ea m) 512).extractLsb' (128 * 2) 128) ((s.mem.readW (s.ea m) 512).extractLsb' (128 * 3) 128))
    (by simp only [exec, State.load512, hr, ite_true, Option.map_some])
    (z1_setVz (L := fun i => (s.mem.readW (s.ea m) 512).extractLsb' (128 * i) 128) hd fun k hk => by
      unfold qword
      rw [VG.Proof.X25519.X86_64.Ifma.extract_extract _ _ _ _ _ (by omega)]
      have := readW_extract s.mem (s.ea m) (w := 512) (k := 8 * k) (n := 8) (by omega)
      rw [show 128 * (k / 2) + 64 * (k % 2) = 8 * (8 * k) by omega]
      exact this) k

theorem zms (hd : d < 32) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32)
    (k : ∀ t, Z1 d (fun k => s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * (k % 4))) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.e5Broadcast (v d) m :: is)) s Q :=
  z1_wp (t := s.setVz (v d) ((s.mem.readW (s.ea m) 256).extractLsb' (128 * (0 % 2)) 128) ((s.mem.readW (s.ea m) 256).extractLsb' (128 * (1 % 2)) 128)
      ((s.mem.readW (s.ea m) 256).extractLsb' (128 * (2 % 2)) 128) ((s.mem.readW (s.ea m) 256).extractLsb' (128 * (3 % 2)) 128))
    (by simp only [exec, State.load256, hr, ite_true, Option.map_some])
    (z1_setVz (L := fun i => (s.mem.readW (s.ea m) 256).extractLsb' (128 * (i % 2)) 128) hd fun k hk => by
      unfold qword
      rw [VG.Proof.X25519.X86_64.Ifma.extract_extract _ _ _ _ _ (by omega)]
      have := readW_extract s.mem (s.ea m) (w := 256) (k := 8 * (k % 4)) (n := 8) (by omega)
      rw [show 128 * (k / 2 % 2) + 64 * (k % 2) = 8 * (8 * (k % 4)) by omega]
      exact this) k

/-- The quadwords of a `zmm` register stored. -/
theorem zst_read (m : Mem) (a : Addr) (s : State) (r : VReg) {k : Nat} (hk : k < 8) :
    (m.writeW a (s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0)).readW (a + BitVec.ofNat 64 (8 * k)) 64 = zq s r k := by
  have := readW_extract (m.writeW a (s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0)) a (w := 512) (k := 8 * k) (n := 8) (by omega)
  rw [← this, Mem.readW_writeW_self m a 64 _ (by decide)]
  clear this
  unfold zq qword
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact BitVec.eq_of_getLsbD_eq fun j hj => by
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp +arith [hj]
      try (split <;> (try split) <;> (try split) <;> first | omega | exact congrArg _ (by omega))
      try (intro h; omega)

theorem zst {r : Nat} {m : MemOp} (hr : InRegions s.wr (s.ea m) 64)
    (k : WP isa (.block is) (s.setMem (s.mem.writeW (s.ea m) (s.vz (v r) 3 ++ s.vz (v r) 2 ++ s.vz (v r) 1 ++ s.vz (v r) 0))) Q) :
    WP isa (.block (.e5Store m (v r) :: is)) s Q :=
  WP.block_cons_iff.2 ⟨_, by show s.store512 _ _ = _; rw [State.store512_eq, ite_eq_left hr], k⟩

end

end VG.Proof.Fe48.X86_64.P384.Pair
