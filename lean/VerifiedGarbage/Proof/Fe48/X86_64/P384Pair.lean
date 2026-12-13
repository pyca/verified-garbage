module

public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Quad
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Sym

-- separate module: the symbolic runs of the pair conversion, which no change to the loop's proof should repeat
/-!
# P-384 on x86-64 with AVX512_IFMA: the pair of entries into slot `SN`

`pairP` (`Impl/Fe48/X86_64/P384HComb4.lean`) converts the two entries selected,
each 96 bytes of `x` and `y`, into limbs in the halves of slot `SN`: what the
quadwords of each `zmm` register are after each instruction (`Z1`), as `Q1` in
`Joint.lean` for `ymm` registers.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Pair

open VG VG.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384
open VG.Proof.Weierstrass (Unch)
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

/-! ## The conversion -/

section
variable {base : Addr} {s₀ : State} {bA bB : Bool} {f : Nat}

/-- Quadword `k` of limb `j` of slot `SN`: of the first entry, then of the second; lane 1 of each is `y`, the others `x`. -/
def pv (m : Mem) (base : Addr) (bA bB : Bool) (j k : Nat) : BitVec 64 :=
  if k < 4 then limL m (base + BitVec.ofNat 64 EN4) bA j (if k = 1 then 1 else 0)
  else limL m (base + BitVec.ofNat 64 EN24) bB j (if k = 5 then 1 else 0)

/-- After `i` limbs. -/
structure PI (f : Nat) (base : Addr) (s₀ : State) (bA bB : Bool) (i : Nat) (s : State) : Prop where
  gpr : s.gpr = s₀.gpr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  m29 : ∀ k < 8, zq s (v 29) k = if k = 1 ∨ k = 5 then BitVec.allOnes 64 else 0
  m30 : ∀ k < 8, zq s (v 30) k = if k = 1 then sg bA else if k = 5 then sg bB else 0
  mem : Unch base [((4096 + 512 * f), 64 * i)] s₀.mem s.mem
  out : ∀ j < i, ∀ k < 8, s.mem.readW (base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * j + 8 * k)) 64 = pv s₀.mem base bA bB j k

theorem and48_shr (x : BitVec 64) : (x >>> 16) &&& BitVec.ofNat 64 (2 ^ 48 - 1) = x >>> 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [and48, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt]
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by have := x.isLt; omega)


theorem and48_shr' (x : BitVec 64) : (x >>> 16) &&& 281474976710655#64 = x >>> 16 := and48_shr x
end

section
variable {base : Addr} {s₀ : State} {bA bB : Bool} {f : Nat}

theorem pi_read {i : Nat} {s : State} (hs : Scr s₀ base 8192) (h : PI f base s₀ bA bB i s) {d : Nat} (hd : d + 8 ≤ 4096) :
    s.mem.readW (base + BitVec.ofNat 64 d) 64 = s₀.mem.readW (base + BitVec.ofNat 64 d) 64 := by
  have hn := hs.nowrap
  refine Mem.readW_congr fun j hj => h.mem _ fun w hw => ?_
  simp only [List.mem_singleton] at hw; subst hw
  left
  show VG.Proof.Mont.ofs base _ < (4096 + 512 * f)
  rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
  omega

set_option linter.unusedSimpArgs false in
theorem pairL_ok (hf : f < 6) (hs : Scr s₀ base 8192) (h10 : s₀.gpr .r10 = base + BitVec.ofNat 64 3296)
    (hm : s₀.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1)) (h11 : s₀.gpr .r11 = base + BitVec.ofNat 64 (4096 + 512 * f)) {i : Nat} (hi : i < 8) {s : State}
    (h : PI f base s₀ bA bB i s) : WP isa (.block (pairLimb i)) s (PI f base s₀ bA bB (i + 1)) := by
  have hn := hs.nowrap
  have hdi : s.gpr .rdi = base := by rw [h.gpr, hs.rdi]
  have ea (t : State) (ht : t.gpr = s.gpr) (d : Nat) : t.ea (at_ .rdi d) = base + BitVec.ofNat 64 d := by rw [ea_at, ht, hdi]
  have rr (t : State) (ht : t.rd = s.rd ∧ t.wr = s.wr) {d n : Nat} (hd : d + n ≤ 8192) (hn0 : 0 < n) :
      InRegions (t.rd ++ t.wr) (base + BitVec.ofNat 64 d) n := by rw [ht.1, ht.2, h.rd, h.wr]; exact in_rd hs hd hn0
  unfold pairLimb
  by_cases h7 : i = 7
  · subst h7
    simp only [ite_true, List.cons_append, List.nil_append]
    refine zbcast (by decide) (by rw [ea s rfl]; exact rr s ⟨rfl, rfl⟩ (by unfold EN4; omega) (by decide)) fun s1 q1 => ?_
    refine zbcast (by decide) (by rw [ea s1 q1.gpr]; exact rr s1 ⟨q1.rd, q1.wr⟩ (by unfold EN24; omega) (by decide)) fun s2 q2 => ?_
    refine zins (by omega) fun s3 q3 => ?_
    refine zbcast (by decide) (by rw [ea s3 (q3.gpr.trans (q2.gpr.trans q1.gpr))]; exact rr s3 ⟨q3.rd.trans (q2.rd.trans q1.rd), q3.wr.trans (q2.wr.trans q1.wr)⟩ (by unfold EN4; omega) (by decide)) fun s4 q4 => ?_
    refine zbcast (by decide) (by rw [ea s4 (q4.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr)))]; exact rr s4 ⟨q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd)), q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr))⟩ (by unfold EN24; omega) (by decide)) fun s5 q5 => ?_
    refine zins (by decide) fun s6 q6 => ?_
    refine zbl (by omega) fun s7 q7 => ?_
    have g7 : s7.gpr = s.gpr := q7.gpr.trans (q6.gpr.trans (q5.gpr.trans (q4.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr)))))
    have r7 : s7.rd = s.rd ∧ s7.wr = s.wr := ⟨q7.rd.trans (q6.rd.trans (q5.rd.trans (q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd))))),
      q7.wr.trans (q6.wr.trans (q5.wr.trans (q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr)))))⟩
    have m7 : s7.mem = s.mem := q7.mem.trans (q6.mem.trans (q5.mem.trans (q4.mem.trans (q3.mem.trans (q2.mem.trans q1.mem)))))
    refine zshr (by decide) (by decide) fun s8 q8 => ?_
    refine zxor (by omega) fun s9 q9 => ?_
    refine zsub (by omega) fun s10 q10 => ?_
    have g10 : s10.gpr = s.gpr := q10.gpr.trans (q9.gpr.trans (q8.gpr.trans g7))
    have r10' : s10.rd = s.rd ∧ s10.wr = s.wr := ⟨q10.rd.trans (q9.rd.trans (q8.rd.trans r7.1)), q10.wr.trans (q9.wr.trans (q8.wr.trans r7.2))⟩
    have m10 : s10.mem = s.mem := q10.mem.trans (q9.mem.trans (q8.mem.trans m7))
    have eS : s10.ea (at_ .r11 (64 * 7)) = base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * 7) := by
      rw [ea_at, g10, h.gpr, h11, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine zst (r := 7) (m := at_ .r11 (64 * 7)) (by rw [eS, r10'.2, h.wr]; exact in_wr hs (by omega) (by decide)) (WP.block_nil ?_)
    rw [eS]
    -- the quadwords of the limb
    have val : ∀ k < 8, zq s10 (v 7) k = pv s₀.mem base bA bB 7 k := by
      have aA : s.mem.readW (s.ea (at_ .rdi (EN4 + 40))) 64 = s₀.mem.readW (base + BitVec.ofNat 64 EN4 + BitVec.ofNat 64 (0 + 40)) 64 := by
        rw [ea s rfl, pi_read hs h (by unfold EN4; omega)]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have aB : s1.mem.readW (s1.ea (at_ .rdi (EN24 + 40))) 64 = s₀.mem.readW (base + BitVec.ofNat 64 EN24 + BitVec.ofNat 64 (0 + 40)) 64 := by
        rw [ea s1 q1.gpr, q1.mem, pi_read hs h (by unfold EN24; omega)]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have yA : s3.mem.readW (s3.ea (at_ .rdi (EN4 + 48 + 40))) 64 = s₀.mem.readW (base + BitVec.ofNat 64 EN4 + BitVec.ofNat 64 (48 + 40)) 64 := by
        rw [ea s3 (q3.gpr.trans (q2.gpr.trans q1.gpr)), q3.mem, q2.mem, q1.mem, pi_read hs h (by unfold EN4; omega)]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have yB : s4.mem.readW (s4.ea (at_ .rdi (EN24 + 48 + 40))) 64 = s₀.mem.readW (base + BitVec.ofNat 64 EN24 + BitVec.ofNat 64 (48 + 40)) 64 := by
        rw [ea s4 (q4.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr))), q4.mem, q3.mem, q2.mem, q1.mem, pi_read hs h (by unfold EN24; omega)]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      intro k hk
      rw [q10.new k hk, q9.new k hk, q9.old 30 (by decide) (by omega) k hk, q8.new k hk, q8.old 30 (by decide) (by omega) k hk,
        q7.new k hk, q7.old 30 (by decide) (by omega) k hk, q6.new k hk, q6.old 29 (by decide) (by decide) k hk,
        q6.old 7 (by omega) (by omega) k hk, q6.old 30 (by decide) (by decide) k hk,
        q5.old 29 (by decide) (by decide) k hk, q5.old 7 (by omega) (by omega) k hk, q5.old 30 (by decide) (by decide) k hk,
        q4.old 29 (by decide) (by decide) k hk, q4.old 7 (by omega) (by omega) k hk, q4.old 30 (by decide) (by decide) k hk,
        q3.new k hk, q3.old 29 (by decide) (by omega) k hk, q3.old 30 (by decide) (by omega) k hk,
        q2.old 29 (by decide) (by decide) k hk, q2.old 30 (by decide) (by decide) k hk,
        q1.old 29 (by decide) (by omega) k hk, q1.old 30 (by decide) (by omega) k hk, h.m29 k hk, h.m30 k hk]
      have z17 : ∀ k < 4, zq s5 (v 17) k = s₀.mem.readW (base + BitVec.ofNat 64 EN4 + BitVec.ofNat 64 (48 + 40)) 64 := fun k hk => by
        rw [q5.old 17 (by decide) (by decide) k (by omega), q4.new k (by omega), ite_eq_left hk, yA]
      have z18 : ∀ k < 4, zq s5 (v 18) k = s₀.mem.readW (base + BitVec.ofNat 64 EN24 + BitVec.ofNat 64 (48 + 40)) 64 := fun k hk => by
        rw [q5.new k (by omega), ite_eq_left hk, yB]
      have zi : ∀ k < 4, zq s2 (v 7) k = s₀.mem.readW (base + BitVec.ofNat 64 EN4 + BitVec.ofNat 64 (0 + 40)) 64 := fun k hk => by
        rw [q2.old 7 (by omega) (by omega) k (by omega), q1.new k (by omega), ite_eq_left hk, aA]
      have z16 : ∀ k < 4, zq s2 (v 16) k = s₀.mem.readW (base + BitVec.ofNat 64 EN24 + BitVec.ofNat 64 (0 + 40)) 64 := fun k hk => by
        rw [q2.new k (by omega), ite_eq_left hk, aB]
      unfold pv limL rawL
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [z17, z18, zi, z16, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false, Nat.reduceEqDiff, or_true, true_or,
          or_false, or_self, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, BitVec.not_zero,
          BitVec.allOnes_and, BitVec.xor_zero, BitVec.sub_zero, reduceCtorEq] <;> simp [and48_shr] <;>
        (try rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]) <;>
        (try rw [and48_shr'])
    refine ⟨g10.trans h.gpr, r10'.1.trans h.rd, r10'.2.trans h.wr, fun k hk => ?_, fun k hk => ?_, fun x hx => ?_, fun j hj k hk => ?_⟩
    · show zq s10 (v 29) k = _
      rw [q10.old 29 (by decide) (by omega) k hk, q9.old 29 (by decide) (by omega) k hk, q8.old 29 (by decide) (by omega) k hk,
        q7.old 29 (by decide) (by omega) k hk, q6.old 29 (by decide) (by decide) k hk, q5.old 29 (by decide) (by decide) k hk,
        q4.old 29 (by decide) (by decide) k hk, q3.old 29 (by decide) (by omega) k hk, q2.old 29 (by decide) (by decide) k hk,
        q1.old 29 (by decide) (by omega) k hk, h.m29 k hk]
    · show zq s10 (v 30) k = _
      rw [q10.old 30 (by decide) (by omega) k hk, q9.old 30 (by decide) (by omega) k hk, q8.old 30 (by decide) (by omega) k hk,
        q7.old 30 (by decide) (by omega) k hk, q6.old 30 (by decide) (by decide) k hk, q5.old 30 (by decide) (by decide) k hk,
        q4.old 30 (by decide) (by decide) k hk, q3.old 30 (by decide) (by omega) k hk, q2.old 30 (by decide) (by decide) k hk,
        q1.old 30 (by decide) (by omega) k hk, h.m30 k hk]
    · have hx1 := hx _ List.mem_cons_self
      show (s10.mem.writeW _ _) x = s₀.mem x
      have hb : 64 ≤ (x - (base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * 7))).toNat := by
        rw [Offset.sub_add_eq, Offset.toNat_sub_ofNat]
        have := (x - base).isLt
        simp only [VG.Proof.Mont.ofs] at hx1
        rw [Nat.mod_eq_of_lt (show (4096 + 512 * f) + 64 * 7 < 2 ^ 64 by omega)]
        omega
      rw [writeW_byte_off _ _ _ _ (by simpa using hb), m10]
      exact h.mem x fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; simp only at hx1 ⊢; omega
    · show (s10.mem.writeW _ _).readW _ 64 = _
      by_cases hji : j < 7
      · rw [Mem.readW_writeW_sep (Offset.sep base (by omega) (by omega) (by omega)) (by decide), m10]
        exact h.out j hji k hk
      · obtain rfl : j = 7 := by omega
        rw [show base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * 7 + 8 * k) = base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * 7) + BitVec.ofNat 64 (8 * k) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add], zst_read _ _ _ _ hk]
        exact val k hk
  · simp only [h7, ite_false, List.cons_append, List.nil_append]
    refine zbcast (by omega) (by rw [ea s rfl]; exact rr s ⟨rfl, rfl⟩ (by unfold EN4; omega) (by decide)) fun s1 q1 => ?_
    refine zbcast (by decide) (by rw [ea s1 q1.gpr]; exact rr s1 ⟨q1.rd, q1.wr⟩ (by unfold EN24; omega) (by decide)) fun s2 q2 => ?_
    refine zins (by omega) fun s3 q3 => ?_
    refine zbcast (by decide) (by rw [ea s3 (q3.gpr.trans (q2.gpr.trans q1.gpr))]; exact rr s3 ⟨q3.rd.trans (q2.rd.trans q1.rd), q3.wr.trans (q2.wr.trans q1.wr)⟩ (by unfold EN4; omega) (by decide)) fun s4 q4 => ?_
    refine zbcast (by decide) (by rw [ea s4 (q4.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr)))]; exact rr s4 ⟨q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd)), q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr))⟩ (by unfold EN24; omega) (by decide)) fun s5 q5 => ?_
    refine zins (by decide) fun s6 q6 => ?_
    refine zbl (by omega) fun s7 q7 => ?_
    have g7 : s7.gpr = s.gpr := q7.gpr.trans (q6.gpr.trans (q5.gpr.trans (q4.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr)))))
    have r7 : s7.rd = s.rd ∧ s7.wr = s.wr := ⟨q7.rd.trans (q6.rd.trans (q5.rd.trans (q4.rd.trans (q3.rd.trans (q2.rd.trans q1.rd))))),
      q7.wr.trans (q6.wr.trans (q5.wr.trans (q4.wr.trans (q3.wr.trans (q2.wr.trans q1.wr)))))⟩
    have m7 : s7.mem = s.mem := q7.mem.trans (q6.mem.trans (q5.mem.trans (q4.mem.trans (q3.mem.trans (q2.mem.trans q1.mem)))))
    have e96 : s7.ea (at_ .r10 96) = base + BitVec.ofNat 64 (3296 + 96) := by
      rw [ea_at, g7, h.gpr, h10, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine zand (by omega) (by rw [e96]; exact rr s7 r7 (by omega) (by decide)) fun s8 q8 => ?_
    refine zxor (by omega) fun s9 q9 => ?_
    refine zsub (by omega) fun s10 q10 => ?_
    have g10 : s10.gpr = s.gpr := q10.gpr.trans (q9.gpr.trans (q8.gpr.trans g7))
    have r10' : s10.rd = s.rd ∧ s10.wr = s.wr := ⟨q10.rd.trans (q9.rd.trans (q8.rd.trans r7.1)), q10.wr.trans (q9.wr.trans (q8.wr.trans r7.2))⟩
    have m10 : s10.mem = s.mem := q10.mem.trans (q9.mem.trans (q8.mem.trans m7))
    have eS : s10.ea (at_ .r11 (64 * i)) = base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * i) := by
      rw [ea_at, g10, h.gpr, h11, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine zst (r := i) (m := at_ .r11 (64 * i)) (by rw [eS, r10'.2, h.wr]; exact in_wr hs (by omega) (by decide)) (WP.block_nil ?_)
    rw [eS]
    -- the quadwords of the limb
    have val : ∀ k < 8, zq s10 (v i) k = pv s₀.mem base bA bB i k := by
      have aA : s.mem.readW (s.ea (at_ .rdi (EN4 + 6 * i))) 64 = rawL s₀.mem (base + BitVec.ofNat 64 EN4) 0 i := by
        rw [ea s rfl, pi_read hs h (by unfold EN4; omega)]; unfold rawL; rw [ite_eq_right h7, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add]
      have aB : s1.mem.readW (s1.ea (at_ .rdi (EN24 + 6 * i))) 64 = rawL s₀.mem (base + BitVec.ofNat 64 EN24) 0 i := by
        rw [ea s1 q1.gpr, q1.mem, pi_read hs h (by unfold EN24; omega)]; unfold rawL; rw [ite_eq_right h7, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add]
      have yA : s3.mem.readW (s3.ea (at_ .rdi (EN4 + 48 + 6 * i))) 64 = rawL s₀.mem (base + BitVec.ofNat 64 EN4) 48 i := by
        rw [ea s3 (q3.gpr.trans (q2.gpr.trans q1.gpr)), q3.mem, q2.mem, q1.mem, pi_read hs h (by unfold EN4; omega)]; unfold rawL
        rw [ite_eq_right h7, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have yB : s4.mem.readW (s4.ea (at_ .rdi (EN24 + 48 + 6 * i))) 64 = rawL s₀.mem (base + BitVec.ofNat 64 EN24) 48 i := by
        rw [ea s4 (q4.gpr.trans (q3.gpr.trans (q2.gpr.trans q1.gpr))), q4.mem, q3.mem, q2.mem, q1.mem, pi_read hs h (by unfold EN24; omega)]; unfold rawL
        rw [ite_eq_right h7, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have mM : s7.mem.readW (s7.ea (at_ .r10 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1) := by
        rw [e96, m7, pi_read hs h (by omega), hm]
      intro k hk
      have hi' : i < 16 := by omega
      rw [q10.new k hk, q9.new k hk, q9.old 30 (by decide) (by omega) k hk, q8.new k hk, q8.old 30 (by decide) (by omega) k hk, mM,
        q7.new k hk, q7.old 30 (by decide) (by omega) k hk, q6.new k hk, q6.old 29 (by decide) (by decide) k hk,
        q6.old i (by omega) (by omega) k hk, q6.old 30 (by decide) (by decide) k hk,
        q5.old 29 (by decide) (by decide) k hk, q5.old i (by omega) (by omega) k hk, q5.old 30 (by decide) (by decide) k hk,
        q4.old 29 (by decide) (by decide) k hk, q4.old i (by omega) (by omega) k hk, q4.old 30 (by decide) (by decide) k hk,
        q3.new k hk, q3.old 29 (by decide) (by omega) k hk, q3.old 30 (by decide) (by omega) k hk,
        q2.old 29 (by decide) (by decide) k hk, q2.old 30 (by decide) (by decide) k hk,
        q1.old 29 (by decide) (by omega) k hk, q1.old 30 (by decide) (by omega) k hk, h.m29 k hk, h.m30 k hk]
      have z17 : ∀ k < 4, zq s5 (v 17) k = rawL s₀.mem (base + BitVec.ofNat 64 EN4) 48 i := fun k hk => by
        rw [q5.old 17 (by decide) (by decide) k (by omega), q4.new k (by omega), ite_eq_left hk, yA]
      have z18 : ∀ k < 4, zq s5 (v 18) k = rawL s₀.mem (base + BitVec.ofNat 64 EN24) 48 i := fun k hk => by
        rw [q5.new k (by omega), ite_eq_left hk, yB]
      have zi : ∀ k < 4, zq s2 (v i) k = rawL s₀.mem (base + BitVec.ofNat 64 EN4) 0 i := fun k hk => by
        rw [q2.old i (by omega) (by omega) k (by omega), q1.new k (by omega), ite_eq_left hk, aA]
      have z16 : ∀ k < 4, zq s2 (v 16) k = rawL s₀.mem (base + BitVec.ofNat 64 EN24) 0 i := fun k hk => by
        rw [q2.new k (by omega), ite_eq_left hk, aB]
      unfold pv limL
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [z17, z18, zi, z16, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false, Nat.reduceEqDiff, or_true, true_or,
          or_false, or_self, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.or_zero, BitVec.zero_or, BitVec.not_zero,
          BitVec.allOnes_and, BitVec.xor_zero, BitVec.sub_zero, reduceCtorEq] <;> simp <;>
        rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]
    refine ⟨g10.trans h.gpr, r10'.1.trans h.rd, r10'.2.trans h.wr, fun k hk => ?_, fun k hk => ?_, fun x hx => ?_, fun j hj k hk => ?_⟩
    · show zq s10 (v 29) k = _
      rw [q10.old 29 (by decide) (by omega) k hk, q9.old 29 (by decide) (by omega) k hk, q8.old 29 (by decide) (by omega) k hk,
        q7.old 29 (by decide) (by omega) k hk, q6.old 29 (by decide) (by decide) k hk, q5.old 29 (by decide) (by decide) k hk,
        q4.old 29 (by decide) (by decide) k hk, q3.old 29 (by decide) (by omega) k hk, q2.old 29 (by decide) (by decide) k hk,
        q1.old 29 (by decide) (by omega) k hk, h.m29 k hk]
    · show zq s10 (v 30) k = _
      rw [q10.old 30 (by decide) (by omega) k hk, q9.old 30 (by decide) (by omega) k hk, q8.old 30 (by decide) (by omega) k hk,
        q7.old 30 (by decide) (by omega) k hk, q6.old 30 (by decide) (by decide) k hk, q5.old 30 (by decide) (by decide) k hk,
        q4.old 30 (by decide) (by decide) k hk, q3.old 30 (by decide) (by omega) k hk, q2.old 30 (by decide) (by decide) k hk,
        q1.old 30 (by decide) (by omega) k hk, h.m30 k hk]
    · have hx1 := hx _ List.mem_cons_self
      show (s10.mem.writeW _ _) x = s₀.mem x
      have hb : 64 ≤ (x - (base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * i))).toNat := by
        rw [Offset.sub_add_eq, Offset.toNat_sub_ofNat]
        have := (x - base).isLt
        simp only [VG.Proof.Mont.ofs] at hx1
        rw [Nat.mod_eq_of_lt (show (4096 + 512 * f) + 64 * i < 2 ^ 64 by omega)]
        omega
      rw [writeW_byte_off _ _ _ _ (by simpa using hb), m10]
      exact h.mem x fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; simp only at hx1 ⊢; omega
    · show (s10.mem.writeW _ _).readW _ 64 = _
      by_cases hji : j < i
      · rw [Mem.readW_writeW_sep (Offset.sep base (by omega) (by omega) (by omega)) (by decide), m10]
        exact h.out j hji k hk
      · obtain rfl : j = i := by omega
        rw [show base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * j + 8 * k) = base + BitVec.ofNat 64 ((4096 + 512 * f) + 64 * j) + BitVec.ofNat 64 (8 * k) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add], zst_read _ _ _ _ hk]
        exact val k hk

end

section
variable {base : Addr} {s₀ : State} {bA bB : Bool} {f : Nat}

theorem pairLs_ok (hf : f < 6) (hs : Scr s₀ base 8192) (h10 : s₀.gpr .r10 = base + BitVec.ofNat 64 3296)
    (hm : s₀.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1)) (h11 : s₀.gpr .r11 = base + BitVec.ofNat 64 (4096 + 512 * f)) :
    ∀ n ≤ 8, ∀ {s : State}, PI f base s₀ bA bB 0 s → WP isa (.block ((List.range n).flatMap pairLimb)) s (PI f base s₀ bA bB n)
  | 0, _, _, h => WP.block_nil h
  | n + 1, hn, s, h => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (pairLs_ok hf hs h10 hm h11 n (by omega) h) fun t ht => ?_
    rw [List.flatMap_singleton]
    exact pairL_ok hf hs h10 hm h11 (by omega) ht

/-- The pair conversion: the limbs of slot `f`, at `r11`, from the entries at `EN4` and `EN24` and the signs at `SG4`. -/
theorem pairP_ok (hf : f < 6) (hs : Scr s₀ base 8192) (h10 : s₀.gpr .r10 = base + BitVec.ofNat 64 3296)
    (hm : s₀.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1))
    (hmk : ∀ j < 4, s₀.mem.readW (base + BitVec.ofNat 64 (3296 + 136 + 8 * j)) 64 = if j = 1 then BitVec.allOnes 64 else 0)
    (hsg : ∀ k < 8, s₀.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = if k = 1 then sg bA else if k = 5 then sg bB else 0)
    (h11 : s₀.gpr .r11 = base + BitVec.ofNat 64 (4096 + 512 * f)) :
    WP isa (.block pairP) s₀ (PI f base s₀ bA bB 8) := by
  have hn := hs.nowrap
  unfold pairP
  rw [WP.block_append_iff]
  refine zld (d := 30) (by decide) (by rw [ea_at, hs.rdi]; exact in_rd hs (by unfold SG4; omega) (by decide)) fun s1 q1 => ?_
  refine zms (d := 29) (by decide) (by rw [ea_at, q1.gpr, h10, BitVec.add_assoc, ← BitVec.ofNat_add]; exact q1.rd ▸ q1.wr ▸ in_rd hs (by show 3296 + (128 + 8 * 1) + 32 ≤ 8192; omega) (by decide))
    fun s2 q2 => WP.block_nil ?_
  refine pairLs_ok hf hs h10 hm h11 8 (Nat.le_refl _) ⟨q2.gpr.trans q1.gpr, q2.rd.trans q1.rd, q2.wr.trans q1.wr, fun k hk => ?_, fun k hk => ?_,
    fun x _ => by rw [q2.mem, q1.mem], fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rw [q2.new k hk, ea_at, q1.gpr, h10, q1.mem, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have := hmk (k % 4) (Nat.mod_lt _ (by decide))
    rw [show 3296 + (128 + 8 * maskAt 2 + 8 * (k % 4)) = 3296 + 136 + 8 * (k % 4) by show 3296 + (128 + 8 * 1 + _) = _; omega, this]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [q2.old 30 (by decide) (by decide) k hk, q1.new k hk, ea_at, hs.rdi, BitVec.add_assoc, ← BitVec.ofNat_add, hsg k hk]

end

/-! ## The entries, as each half has them -/

section
variable {base : Addr} {s₀ : State} {bA bB : Bool} {f : Nat}
open VG.Proof.Fe48.X86_64.Wide VG.Proof.Fe48.X86_64.P384.Quad
open VG.Proof.Weierstrass.OddComb (sgn)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

theorem nmem_word4 {m : Mem} {h j k : Nat} (hj : 32 * j + 32 ≤ 1536) (hk : k < 4) :
    (nmem geo4 base h m).readW (base + BitVec.ofNat 64 (4096 + 32 * j + 8 * k)) 64 = m.readW (base + BitVec.ofNat 64 (4096 + 64 * j + 32 * h + 8 * k)) 64 :=
  readW_congr2 fun i hi => by
    rw [Offset.add_add, Offset.add_add]
    refine (nmem_off (g := geo4) (by have := hi; omega)).trans ?_
    have e := geo4.src_slot (h := h) (j := j) hj (i := 8 * k + i) (by have := hi; omega)
    rw [show geo4.n + 32 * j + (8 * k + i) = 4096 + 32 * j + 8 * k + i by show 4096 + _ + _ = _; omega] at e
    rw [e]; show m (base + BitVec.ofNat 64 (4096 + 64 * j + 32 * h + (8 * k + i))) = _; rw [Nat.add_assoc (4096 + 64 * j + 32 * h)]

/-- The entry of half `h`. -/
def ent (m : Mem) (base : Addr) (bA bB : Bool) (h : Nat) : Fin p × Fin p :=
  let A := base + BitVec.ofNat 64 (if h = 0 then EN4 else EN24)
  (Fin.ofNat p (wordsVal m A 0 6), sgn (if h = 0 then bA else bB) (Fin.ofNat p (wordsVal m A 48 6)))

/-- The entry's limbs, as `limbs_hold` has them. -/
theorem key_hold {t : State} {h : Nat} (A : Addr) (b : Bool) (hA : ∀ j < 8, ∀ k < 2, pl 0 (view geo4 base h t) ((160 + 8 * f) + j) k = (limL s₀.mem A b j k).toInt) :
    Holdsu U8 0 8 (view geo4 base h t) [⟨(160 + 8 * f), 0, 1⟩, ⟨(160 + 8 * f), 1, 1⟩]
      (fun i => if i = 0 then Fin.ofNat p (wordsVal s₀.mem A 0 6) else sgn b (Fin.ofNat p (wordsVal s₀.mem A 48 6))) := by
  have lt (o j : Nat) : (rawL s₀.mem A o j &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat < 2 ^ 48 := by rw [and48]; exact Nat.mod_lt _ (by decide)
  have e0 (j : Nat) : (limL s₀.mem A b j 0).toInt = ((rawL s₀.mem A 0 j &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) := toInt48 (lt 0 j)
  have e1 (j : Nat) : (limL s₀.mem A b j 1).toInt = if b then -((rawL s₀.mem A 48 j &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) else
      ((rawL s₀.mem A 48 j &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) := sg_int (lt 48 j) b
  intro i hi
  rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl
  · show Hdu U8 0 8 _ ⟨(160 + 8 * f), 0, 1⟩ _
    refine ⟨fun j hj => ?_, ?_⟩
    · show _ ≤ pl 0 _ ((160 + 8 * f) + j) 0 ∧ pl 0 _ ((160 + 8 * f) + j) 0 ≤ _
      rw [hA j hj 0 (by decide), e0]; have := lt 0 j; simp only [U8]; omega
    · show ofI p (numL (fun j => pl 0 _ ((160 + 8 * f) + j) 0) 8) = _
      have hs : numL (fun j => pl 0 (view geo4 base h t) ((160 + 8 * f) + j) 0) 8 = (wordsVal s₀.mem A 0 6 : Nat) :=
        sum_limbs (wordsVal_lt s₀.mem A 0 6) _ fun j hj => by rw [hA j hj 0 (by decide), e0, rawL_val s₀.mem A 0 hj]
      rw [hs, ofI_natCast]; rfl
  · show Hdu U8 0 8 _ ⟨(160 + 8 * f), 1, 1⟩ _
    refine ⟨fun j hj => ?_, ?_⟩
    · show _ ≤ pl 0 _ ((160 + 8 * f) + j) 1 ∧ pl 0 _ ((160 + 8 * f) + j) 1 ≤ _
      rw [hA j hj 1 (by decide), e1]; have := lt 48 j; simp only [U8]; split <;> omega
    · show ofI p (numL (fun j => pl 0 _ ((160 + 8 * f) + j) 1) 8) = _
      have hs := sum_limbs (wordsVal_lt s₀.mem A 48 6) (fun i => ((rawL s₀.mem A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int)) fun i hi => by
        rw [rawL_val s₀.mem A 48 hi]
      cases b with
      | false =>
        have h1 : numL (fun j => pl 0 (view geo4 base h t) ((160 + 8 * f) + j) 1) 8 = (wordsVal s₀.mem A 48 6 : Nat) := by
          rw [← hs]; exact sumL_congr fun j hj => by rw [hA j (List.mem_range.1 hj) 1 (by decide), e1]; rfl
        rw [h1, ofI_natCast]; rfl
      | true =>
        have h1 : numL (fun j => pl 0 (view geo4 base h t) ((160 + 8 * f) + j) 1) 8 = 0 + (-1) * (wordsVal s₀.mem A 48 6 : Nat) := by
          rw [← hs]
          have := sumL_lin (fun _ => 0) (fun i => ((rawL s₀.mem A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int)) (-1) (wds 8) (List.range 8)
          refine Eq.trans ?_ this
          exact sumL_congr fun j hj => by rw [hA j (List.mem_range.1 hj) 1 (by decide), e1]; simp only [ite_true]; omega
        rw [h1, show (0 : Int) + (-1) * (wordsVal s₀.mem A 48 6 : Nat) = 0 - (wordsVal s₀.mem A 48 6 : Nat) by omega, ofI_sub, ofI_natCast]
        show ofI p 0 - _ = -_
        rw [ofI_zero]
        grind

theorem ent_zero (m : Mem) (base : Addr) (bA bB : Bool) :
    ent m base bA bB 0 = (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 EN4) 0 6), sgn bA (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 EN4) 48 6))) := by
  simp only [ent, ↓reduceIte]

theorem ent_one (m : Mem) (base : Addr) (bA bB : Bool) :
    ent m base bA bB 1 = (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 EN24) 0 6), sgn bB (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 EN24) 48 6))) := by
  simp only [ent, Nat.one_ne_zero, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem pair_hold (hf : f < 6) {t : State} (hP : PI f base s₀ bA bB 8 t) (hrdi : t.gpr .rdi = base) {h : Nat} (hh : h < 2) :
    Holdsu U8 0 8 (view geo4 base h t) [⟨(160 + 8 * f), 0, 1⟩, ⟨(160 + 8 * f), 1, 1⟩]
      (fun i => if i = 0 then (ent s₀.mem base bA bB h).1 else (ent s₀.mem base bA bB h).2) := by
  have pl_eq (j k : Nat) (hj : j < 8) (hk : k < 2) : pl 0 (view geo4 base h t) ((160 + 8 * f) + j) k = (pv s₀.mem base bA bB j (4 * h + k)).toInt := by
    unfold pl leafP
    rw [show Nat.blt ((160 + 8 * f) + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
    show ((nmem geo4 base h t.mem).readW (t.gpr .rdi + BitVec.ofNat 64 (Nat.add 0 (Nat.mul 32 (Nat.sub ((160 + 8 * f) + j) 32)) + 8 * k)) 64).toInt = _
    rw [hrdi, show Nat.add 0 (Nat.mul 32 (Nat.sub ((160 + 8 * f) + j) 32)) + 8 * k = 4096 + 32 * (8 * f + j) + 8 * k by
      show 0 + 32 * ((160 + 8 * f) + j - 32) + 8 * k = _; omega, nmem_word4 (by omega) (by omega),
      show 4096 + 64 * (8 * f + j) + 32 * h + 8 * k = (4096 + 512 * f) + 64 * j + 8 * (4 * h + k) by omega, hP.out j (by omega) (4 * h + k) (by omega)]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · rw [ent_zero]
    refine key_hold (base + BitVec.ofNat 64 EN4) bA fun j hj k hk => ?_
    rw [pl_eq j k hj hk]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [pv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
    · simp only [pv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
  · rw [ent_one]
    refine key_hold (base + BitVec.ofNat 64 EN24) bB fun j hj k hk => ?_
    rw [pl_eq j k hj hk]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [pv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
    · simp only [pv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]

end

end VG.Proof.Fe48.X86_64.P384.Pair
