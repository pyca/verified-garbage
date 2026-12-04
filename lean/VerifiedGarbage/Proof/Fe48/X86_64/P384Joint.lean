module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointMul
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointInvariant
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointGenerator
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointPrepFields
public import VerifiedGarbage.Proof.Weierstrass.FastNaf
public import VerifiedGarbage.Proof.Weierstrass.Joint
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointMulTiming
public import VerifiedGarbage.Proof.Weierstrass.X86_64.RegFieldTiming
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedLoad
import VerifiedGarbage.Proof.Weierstrass.X86_64.NafDigitRead
import VerifiedGarbage.Proof.Weierstrass.X86_64.FastNaf16State
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacZero

-- separate module: the loop for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX512_IFMA: the joint multiplication
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy qword256_lanes qword_lane256 qword256_low qword256_bcast gpr_setVy vi vi_vreg)
open VG.Proof.Poly1305.X86_64.Avx2 (mod2_lt qword256_perm sel4 qword_and qword_psrlq)
open VG.Proof.X25519.X86_64.Ifma (qword_psubq qword_xor)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

/-! ## Words into the vectors' limbs -/

theorem v_inj {a b : Nat} (ha : a < 32) (hb : b < 32) : v a = v b ↔ a = b :=
  ⟨fun h => by have := congrArg vi h; rwa [vi_vreg a ha, vi_vreg b hb] at this, fun h => h ▸ rfl⟩

/-- A step that writes only register `d`, whose quadwords are `f`. -/
structure Q1 (d : Nat) (f : Nat → BitVec 64) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  new : ∀ k < 4, qv t (v d) k = f k
  old : ∀ r < 32, r ≠ d → ∀ k, qv t (v r) k = qv s (v r) k

theorem q1_set {d : Nat} (hd : d < 32) {f : Nat → BitVec 64} {s : State} {x : BitVec 256} (h : ∀ k < 4, qword256 x k = f k) :
    Q1 d f s (s.setVy (v d) x) := by
  refine ⟨funext fun r => gpr_setVy .., mem_setVy .., ?_, ?_, fun k hk => ?_, fun r hr hrd k => ?_⟩
  · cases v d <;> rfl
  · cases v d <;> rfl
  · rw [qv_setVy, ite_eq_left rfl, h k hk]
  · rw [qv_setVy, ite_eq_right fun h => hrd ((v_inj hr hd).1 h)]

theorem q1_wp {i : Instr} {is : List Instr} {s t : State} {Q : State → Prop} {d : Nat} {f : Nat → BitVec 64} (e : exec i s = some t)
    (h : Q1 d f s t) (k : ∀ t, Q1 d f s t → WP isa (.block is) t Q) : WP isa (.block (i :: is)) s Q :=
  WP.block_cons_iff.2 ⟨t, e, k t h⟩

section
variable {s : State} {d a b : Nat} {is : List Instr} {Q : State → Prop}

theorem wbl (hd : d < 32) (k : ∀ t, Q1 d (fun k => (qv s (v b) k &&& qv s (v a) k) ||| (~~~qv s (v b) k &&& qv s (v d) k)) s t →
    WP isa (.block is) t Q) : WP isa (.block (bl d a b :: is)) s Q :=
  q1_wp rfl (q1_set hd fun _ hk => qword256_ternD8 _ _ _ hk) k

theorem wpan (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k &&& qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (pan d a b :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [EBinOp.sse, XBinOp.eval]; rw [qword_and, qword_lane256, qword_lane256]; rfl) k

theorem wxor (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k ^^^ qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (.eop (.bin .vpxorq (v d) (v a) (v b)) :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [EBinOp.sse, XBinOp.eval]; rw [qword_xor, qword_lane256, qword_lane256]; rfl) k

theorem wpsb (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k - qv s (v b) k) s t → WP isa (.block is) t Q) :
    WP isa (.block (psb d a b :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [EBinOp.sse]; rw [qword_psubq _ _ (mod2_lt k), qword_lane256, qword_lane256]; rfl) k

theorem wshr (hd : d < 32) (k : ∀ t, Q1 d (fun k => qv s (v a) k >>> 16) s t → WP isa (.block is) t Q) :
    WP isa (.block (.eop (.shift .vpsrlq (v d) (v a) 16) :: is)) s Q :=
  q1_wp rfl (q1_set hd fun k hk => by
    rw [qword256_lanes _ _ _ hk]; simp only [ZShiftOp.sse]; rw [qword_psrlq _ (by decide) (mod2_lt k), qword_lane256]; rfl) k

theorem wprm (hd : d < 32) {i0 i1 i2 i3 : Nat} (k : ∀ t, Q1 d (fun k => qv s (v a) (sel4 (BitVec.ofNat 8 (i0 + 4 * i1 + 16 * i2 + 64 * i3)).toNat k)) s t →
    WP isa (.block is) t Q) : WP isa (.block (prm d a i0 i1 i2 i3 :: is)) s Q :=
  q1_wp rfl (q1_set hd fun _ hk => qword256_perm _ _ hk) k

theorem wmovq (hd : d < 32) {r : Reg} (k : ∀ t, Q1 d (fun k => if k = 0 then s.gpr r else 0) s t → WP isa (.block is) t Q) :
    WP isa (.block (.eop (.vmovq (v d) r) :: is)) s Q :=
  q1_wp rfl (q1_set hd fun _ hk => qword256_low _ hk) k

theorem wbcast (hd : d < 32) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8)
    (k : ∀ t, Q1 d (fun _ => s.mem.readW (s.ea m) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.evBroadcastLoad (v d) m :: is)) s Q :=
  q1_wp (by simp only [exec, State.load64, hr, ite_true, Option.map_some]) (q1_set hd fun _ hk => qword256_bcast _ hk) k

theorem wld (hd : d < 32) {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32)
    (k : ∀ t, Q1 d (fun k => s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * k)) 64) s t → WP isa (.block is) t Q) :
    WP isa (.block (.evLoad (v d) m :: is)) s Q :=
  q1_wp (t := s.setVy (v d) (s.mem.readW (s.ea m) 256)) (by simp only [exec, State.load256, hr, ite_true, Option.map_some]) (q1_set hd fun k hk => by
    have := readW_extract s.mem (s.ea m) (w := 256) (k := 8 * k) (n := 8) (by omega)
    rw [← Nat.mul_assoc] at this
    exact this) k

end

/-- Limb `i` of the words at `A + o`, before its mask. -/
def rawL (m : Mem) (A : Addr) (o i : Nat) : BitVec 64 :=
  if i = 7 then m.readW (A + BitVec.ofNat 64 (o + 40)) 64 >>> 16 else m.readW (A + BitVec.ofNat 64 (o + 6 * i)) 64

theorem rawL_val (m : Mem) (A : Addr) (o : Nat) {i : Nat} (hi : i < 8) :
    (rawL m A o i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat = wordsVal m A o 6 / 2 ^ (48 * i) % 2 ^ 48 := by
  have e : ∀ k, k + 8 ≤ 48 → (m.readW (A + BitVec.ofNat 64 (o + k)) 64).toNat = wordsVal m A o 6 / 2 ^ (8 * k) % 2 ^ 64 := fun k hk => by
    have h := readW_extract m (A + BitVec.ofNat 64 o) (w := 384) (k := k) (n := 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h'
    have hw : (m.readW (A + BitVec.ofNat 64 o) 384).toNat = wordsVal m A o 6 := by
      rw [← read_eq_wordsVal m A 6 o]
      show ((m.read _ 48).setWidth 384).toNat = _
      exact BitVec.toNat_setWidth_of_le (by decide)
    rw [hw] at h'
    exact h'.symm
  rw [and48]
  have hV := wordsVal_lt m A o 6
  unfold rawL
  by_cases h7 : i = 7
  · subst h7
    rw [ite_eq_left rfl, BitVec.toNat_ushiftRight, e 40 (by decide), Nat.shiftRight_eq_div_pow]
    omega
  · rw [ite_eq_right h7, e (6 * i) (by omega), show 8 * (6 * i) = 48 * i by omega]
    omega

theorem sum_aux (q : Nat → Nat) (h : ∀ i, q (i + 1) = q i / 2 ^ 48) (h8 : q 8 = 0) (f : Nat → Int) (hf : ∀ i < 8, f i = (q i % 2 ^ 48 : Nat)) : num48 f 8 = q 0 := by
  show f 0 + 2 ^ 48 * (f 1 + 2 ^ 48 * (f 2 + 2 ^ 48 * (f 3 + 2 ^ 48 * (f 4 + 2 ^ 48 * (f 5 + 2 ^ 48 * (f 6 + 2 ^ 48 * (f 7 + 2 ^ 48 * 0))))))) = _
  rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide), hf 5 (by decide), hf 6 (by decide), hf 7 (by decide)]
  have e1 := h 0; have e2 := h 1; have e3 := h 2; have e4 := h 3; have e5 := h 4; have e6 := h 5; have e7 := h 6; have e8 := h 7
  simp only [Nat.reduceAdd] at e1 e2 e3 e4 e5 e6 e7 e8
  omega

/-- The eight limbs' sum. -/
theorem sum_limbs {V : Nat} (hV : V < 2 ^ (64 * 6)) (f : Nat → Int) (hf : ∀ i < 8, f i = (V / 2 ^ (48 * i) % 2 ^ 48 : Nat)) : num48 f 8 = V := by
  have := sum_aux (fun i => V / 2 ^ (48 * i)) (fun i => by
    show V / 2 ^ (48 * (i + 1)) = V / 2 ^ (48 * i) / 2 ^ 48
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]) (Nat.div_eq_of_lt (by rw [show 48 * 8 = 64 * 6 from rfl]; exact hV)) f hf
  rw [this]
  exact congrArg _ (Nat.div_one V)

theorem ea_at (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d := by
  simp only [State.ea, at_, BitVec.ofInt_natCast]

/-- The sign of an entry's `y`, as `r9` has it. -/
def sg (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

/-- Lane `k` of limb `i` of the entry at `A`. -/
def limL (m : Mem) (A : Addr) (b : Bool) (i k : Nat) : BitVec 64 :=
  if k = 0 then rawL m A 0 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)
  else if k = 1 then ((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)) ^^^ sg b) - sg b else 0

/-- After `n` limbs. -/
structure LI (b : Bool) (n : Nat) (s₀ s : State) : Prop where
  gpr : s.gpr = s₀.gpr
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  m29 : ∀ k < 4, qv s (v 29) k = if k = 1 then BitVec.allOnes 64 else 0
  m28 : ∀ k < 4, qv s (v 28) k = if k < 2 then BitVec.ofNat 64 (2 ^ 48 - 1) else 0
  m30 : ∀ k < 4, qv s (v 30) k = if k = 1 then sg b else 0
  lim : ∀ i < n, ∀ k < 4, qv s (v i) k = limL s₀.mem (s₀.gpr .rdx) b i k

/-- A step that writes a register above those done. -/
theorem LI.q1 {b : Bool} {n d : Nat} {f : Nat → BitVec 64} {s₀ s t : State} (h : LI b n s₀ s) (q : Q1 d f s t) (hd : n ≤ d ∧ d < 28) : LI b n s₀ t :=
  ⟨q.gpr.trans h.gpr, q.mem.trans h.mem, q.rd.trans h.rd, q.wr.trans h.wr, fun k hk => by rw [q.old 29 (by decide) (by omega), h.m29 k hk],
    fun k hk => by rw [q.old 28 (by decide) (by omega), h.m28 k hk], fun k hk => by rw [q.old 30 (by decide) (by omega), h.m30 k hk],
    fun i hi k hk => by rw [q.old i (by omega) (by omega), h.lim i hi k hk]⟩

/-- The end of a limb's step. -/
theorem limb_end {b : Bool} {i : Nat} (hi : i < 8) {s₀ s : State} (h : LI b i s₀ s)
    (hx : ∀ k < 4, qv s (v i) k = rawL s₀.mem (s₀.gpr .rdx) 0 i) (hy : ∀ k < 4, qv s (v 17) k = rawL s₀.mem (s₀.gpr .rdx) 48 i) :
    WP isa (.block [bl i 17 29, pan i i 28, .eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30]) s (LI b (i + 1) s₀) := by
  refine wbl (by omega) fun s₁ q1 => wpan (by omega) fun s₂ q2 => wxor (by omega) fun s₃ q3 => wpsb (by omega) fun s₄ q4 => WP.block_nil ?_
  have h4 := (((h.q1 q1 (by omega)).q1 q2 (by omega)).q1 q3 (by omega)).q1 q4 (by omega)
  refine ⟨h4.gpr, h4.mem, h4.rd, h4.wr, h4.m29, h4.m28, h4.m30, fun j hj k hk => ?_⟩
  by_cases e : j = i
  · subst e
    rw [q4.new k hk, q3.new k hk, q2.new k hk, q1.new k hk, q3.old 30 (by decide) (by omega), q2.old 30 (by decide) (by omega),
      q1.old 30 (by decide) (by omega), q1.old 28 (by decide) (by omega), h.m30 k hk, h.m29 k hk, h.m28 k hk, hx k hk, hy k hk]
    unfold limL
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp
    all_goals rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]
  · exact h4.lim j (by omega) k hk

theorem limb_ok {b : Bool} {i : Nat} (hi : i < 8) {s₀ s : State} (h : LI b i s₀ s)
    (hr : ∀ o, o + 8 ≤ 96 → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdx + BitVec.ofNat 64 o) 8) :
    WP isa (.block ((if i = 7 then [.evBroadcastLoad (v 7) (at_ .rdx 40), .evBroadcastLoad (v 17) (at_ .rdx 88),
        .eop (.shift .vpsrlq (v 7) (v 7) 16), .eop (.shift .vpsrlq (v 17) (v 17) 16)]
     else [.evBroadcastLoad (v i) (at_ .rdx (6 * i)), .evBroadcastLoad (v 17) (at_ .rdx (48 + 6 * i))]) ++
    [bl i 17 29, pan i i 28, .eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30])) s (LI b (i + 1) s₀) := by
  have ea (t : State) (hg : t.gpr = s₀.gpr) (o : Nat) : t.ea (at_ .rdx o) = s₀.gpr .rdx + BitVec.ofNat 64 o := by rw [ea_at, hg]
  have rr (t : State) (hg : LI b i s₀ t) (o : Nat) (ho : o + 8 ≤ 96) : InRegions (t.rd ++ t.wr) (t.ea (at_ .rdx o)) 8 := by
    rw [ea t hg.gpr, hg.rd, hg.wr]; exact hr o ho
  rw [WP.block_append_iff]
  by_cases h7 : i = 7
  · subst h7
    rw [ite_eq_left rfl]
    refine wbcast (by decide) (rr s h 40 (by decide)) fun s₁ q1 => ?_
    have h1 := h.q1 q1 (by decide)
    refine wbcast (by decide) (rr s₁ h1 88 (by decide)) fun s₂ q2 => ?_
    have h2 := h1.q1 q2 (by decide)
    refine wshr (by decide) fun s₃ q3 => wshr (by decide) fun s₄ q4 => WP.block_nil ?_
    refine limb_end hi ((h2.q1 q3 (by decide)).q1 q4 (by decide)) (fun k hk => ?_) (fun k hk => ?_)
    · rw [q4.old 7 (by decide) (by decide), q3.new k hk, q2.old 7 (by decide) (by decide), q1.new k hk, ea s h.gpr, h.mem]
      unfold rawL; rw [ite_eq_left rfl]
    · rw [q4.new k hk, q3.old 17 (by decide) (by decide), q2.new k hk, ea s₁ h1.gpr, h1.mem]
      unfold rawL; rw [ite_eq_left rfl]
  · rw [ite_eq_right h7]
    refine wbcast (by omega) (rr s h (6 * i) (by omega)) fun s₁ q1 => ?_
    have h1 := h.q1 q1 (by omega)
    refine wbcast (by decide) (rr s₁ h1 (48 + 6 * i) (by omega)) fun s₂ q2 => WP.block_nil ?_
    refine limb_end hi (h1.q1 q2 (by omega)) (fun k hk => ?_) (fun k hk => ?_)
    · rw [q2.old i (by omega) (by omega), q1.new k hk, ea s h.gpr, h.mem]
      unfold rawL; rw [ite_eq_right h7, Nat.zero_add]
    · rw [q2.new k hk, ea s₁ h1.gpr, h1.mem]
      unfold rawL; rw [ite_eq_right h7]

/-- A vector of the constants. -/
theorem kq {base : Addr} {s : State} (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : KOk base s.mem) {i : Nat} (hi : i + 4 ≤ 30) {k : Nat} (hk4 : k < 4) :
    s.mem.readW (s.ea (at_ .r10 (8 * i)) + BitVec.ofNat 64 (8 * k)) 64 = BitVec.ofNat 64 (kwLit.getD (i + k) 0) := by
  rw [ea_at, h10, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← hk (i + k) (by omega), Nat.mul_add]

/-- The words of a point `(x, y)`, or `(x, -y)`, as limbs in lanes 0 and 1. -/
theorem limbsV_ok {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hz : 3536 ≤ size) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296)
    (hk : KOk base s.mem) {b : Bool} (h9 : s.gpr .r9 = sg b)
    (hr : ∀ o, o + 8 ≤ 96 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) :
    WP isa (.block limbsV) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      ∀ i < 8, ∀ k < 4, qv t (v i) k = limL s.mem (s.gpr .rdx) b i k := by
  have hn := hs.nowrap
  have ea (t : State) (hg : t.gpr = s.gpr) (o : Nat) : t.ea (at_ .r10 o) = base + BitVec.ofNat 64 (3296 + o) := by
    rw [ea_at, hg, h10, BitVec.add_assoc, ← BitVec.ofNat_add]
  have rr (t : State) (hg : t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr) (o : Nat) (ho : o + 32 ≤ 240) : InRegions (t.rd ++ t.wr) (t.ea (at_ .r10 o)) 32 := by
    rw [ea t hg.1, hg.2.1, hg.2.2]; exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  unfold limbsV
  rw [WP.block_append_iff]
  refine wmovq (by decide) fun s₁ q1 => wprm (by decide) fun s₂ q2 => ?_
  have g2 : s₂.gpr = s.gpr := q2.gpr.trans q1.gpr
  have m2 : s₂.mem = s.mem := q2.mem.trans q1.mem
  have r2 := q2.rd.trans q1.rd
  have w2 := q2.wr.trans q1.wr
  refine wld (by decide) (rr s₂ ⟨g2, r2, w2⟩ _ (by decide)) fun s₃ q3 => ?_
  refine wld (by decide) (rr s₃ ⟨q3.gpr.trans g2, q3.rd.trans r2, q3.wr.trans w2⟩ _ (by decide)) fun s₄ q4 => ?_
  have g4 := q4.gpr.trans (q3.gpr.trans g2)
  have m4 := q4.mem.trans (q3.mem.trans m2)
  refine wld (by decide) (rr s₄ ⟨g4, q4.rd.trans (q3.rd.trans r2), q4.wr.trans (q3.wr.trans w2)⟩ _ (by decide)) fun s₅ q5 => ?_
  refine wpan (by decide) fun s₆ q6 => WP.block_nil ?_
  have L0 : LI b 0 s s₆ := by
    refine ⟨q6.gpr.trans (q5.gpr.trans g4), q6.mem.trans (q5.mem.trans m4), q6.rd.trans (q5.rd.trans (q4.rd.trans (q3.rd.trans r2))),
      q6.wr.trans (q5.wr.trans (q4.wr.trans (q3.wr.trans w2))), fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [q6.old 29 (by decide) (by decide), q5.old 29 (by decide) (by decide), q4.old 29 (by decide) (by decide), q3.new k hk']
      have := kq (g2 ▸ h10) (m2 ▸ hk) (i := 16 + maskAt 2) (by decide) hk'
      refine Eq.trans this ?_
      clear this; revert k; decide
    · rw [q6.new k hk', q5.old 28 (by decide) (by decide), q4.new k hk', q5.new k hk']
      have g3 := q3.gpr.trans g2
      have a := kq (g3 ▸ h10) (by rw [q3.mem, m2]; exact hk) (i := 16 + maskAt 3) (by decide) hk'
      have b := kq (g4 ▸ h10) (m4 ▸ hk) (i := 12) (by decide) hk'
      refine Eq.trans (congr (congrArg _ a) b) ?_
      clear a b; revert k; decide
    · rw [q6.old 30 (by decide) (by decide), q5.old 30 (by decide) (by decide), q4.old 30 (by decide) (by decide), q3.old 30 (by decide) (by decide), q2.new k hk']
      rcases VG.X86_64.cases4 hk' with rfl | rfl | rfl | rfl
      · exact q1.new 1 (by decide)
      · exact (q1.new 0 (by decide)).trans h9
      · exact q1.new 1 (by decide)
      · exact q1.new 1 (by decide)
  have key : ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap fun i =>
      (if i = 7 then [.evBroadcastLoad (v 7) (at_ .rdx 40), .evBroadcastLoad (v 17) (at_ .rdx 88),
        .eop (.shift .vpsrlq (v 7) (v 7) 16), .eop (.shift .vpsrlq (v 17) (v 17) 16)]
       else [.evBroadcastLoad (v i) (at_ .rdx (6 * i)), .evBroadcastLoad (v 17) (at_ .rdx (48 + 6 * i))]) ++
      [bl i 17 29, pan i i 28, .eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30])) s₆ (LI b n s) := fun n => by
    induction n with
    | zero => exact fun _ => WP.block_nil L0
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ht => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact limb_ok (by omega) ht hr
  exact WP.mono (key 8 (by decide)) fun t h => ⟨⟨h.gpr, h.mem, h.rd, h.wr⟩, h.lim⟩

/-- `x`, or `-x`. -/
def sgn (b : Bool) (x : Fin p) : Fin p := if b then -x else x

theorem toInt48 {x : BitVec 64} (h : x.toNat < 2 ^ 48) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem sg_int {x : BitVec 64} (h : x.toNat < 2 ^ 48) (b : Bool) : ((x ^^^ sg b) - sg b).toInt = if b then -(x.toNat : Int) else x.toNat := by
  cases b with
  | false => simp only [sg, Bool.false_eq_true, ite_false]; rw [← toInt48 h]; congr 1; simp
  | true =>
    simp only [sg, ite_true]
    rw [show (x ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = -x by rw [BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]; congr 1, ← toInt48 h, BitVec.toInt_neg]
    have := toInt48 h
    rw [this]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ofI_zero {m : Nat} [NeZero m] : ofI m 0 = 0 := by rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, ofI_natCast]; rfl

theorem limbs_hold {m : Mem} {A : Addr} {b : Bool} {t : State} (h : ∀ i < 8, ∀ k < 4, qv t (v i) k = limL m A b i k) :
    Holds 0 8 t one4 (e4 (Fin.ofNat p (wordsVal m A 0 6)) (sgn b (Fin.ofNat p (wordsVal m A 48 6)))) := by
  have e (i : Nat) (hi : i < 8) (k : Nat) (hk : k < 4) : (envOf t).v (0 + i) k = (limL m A b i k).toInt := by
    rw [Nat.zero_add, ← h i hi k hk]; rfl
  have lt (o i : Nat) : (rawL m A o i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat < 2 ^ 48 := by rw [and48]; exact Nat.mod_lt _ (by decide)
  have e0 (i : Nat) : (limL m A b i 0).toInt = ((rawL m A 0 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) := toInt48 (lt 0 i)
  have e1 (i : Nat) : (limL m A b i 1).toInt = if b then -((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) else
      ((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int) := sg_int (lt 48 i) b
  have z (k : Nat) (hk : 2 ≤ k) (hk4 : k < 4) : Hd 0 8 t ⟨0, k, 1⟩ (0 : Fin p) := by
    have e2 (i : Nat) (hi : i < 8) : (envOf t).v (0 + i) k = 0 := by
      rw [e i hi k hk4]; unfold limL
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [e2 j hj]; decide, ?_⟩
    have : nR 8 t 0 k = num48 (fun _ => 0) 8 := sum48_congr fun j hj => e2 j (List.mem_range.1 hj)
    rw [this, show num48 (fun _ => 0) 8 = 0 by decide]; exact ofI_zero
  intro i hi
  rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl
  · refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [e j hj 0 (by decide), e0]; have := lt 0 j; omega, ?_⟩
    have hs : nR 8 t 0 0 = (wordsVal m A 0 6 : Nat) := sum_limbs (wordsVal_lt m A 0 6) _ fun i hi => by
      rw [e i hi 0 (by decide), e0, rawL_val m A 0 hi]
    rw [hs, ofI_natCast]; rfl
  · refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [e j hj 1 (by decide), e1]; have := lt 48 j; split <;> omega, ?_⟩
    have hs := sum_limbs (wordsVal_lt m A 48 6) (fun i => ((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int)) fun i hi => by
      rw [rawL_val m A 48 hi]
    cases b with
    | false =>
      have h1 : nR 8 t 0 1 = (wordsVal m A 48 6 : Nat) := by
        rw [← hs]; exact sum48_congr fun j hj => by rw [e j (List.mem_range.1 hj) 1 (by decide), e1]; rfl
      rw [h1, ofI_natCast]; rfl
    | true =>
      have h1 : nR 8 t 0 1 = 0 + (-1) * (wordsVal m A 48 6 : Nat) := by
        rw [← hs]
        have := sum48_lin (fun _ => 0) (fun i => ((rawL m A 48 i &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat : Int)) (-1) (List.range 8)
        refine Eq.trans ?_ this
        exact sum48_congr fun j hj => by rw [e j (List.mem_range.1 hj) 1 (by decide), e1]; simp only [ite_true]; omega
      rw [h1, show (0 : Int) + (-1) * (wordsVal m A 48 6 : Nat) = 0 - (wordsVal m A 48 6 : Nat) by omega, ofI_sub, ofI_natCast]
      show ofI p 0 - _ = -_
      rw [ofI_zero]
      grind
  · exact z 2 (by decide) (by decide)
  · exact z 3 (by decide) (by decide)

/-! ## An entry added to the accumulator -/

/-- The accumulator, if it is set: `r15` says so. -/
abbrev Acc3 := Option (Fin p × Fin p × Fin p)

/-- `r15`, and the coordinates in the vectors. -/
def flg : Acc3 → BitVec 64
  | none => 0
  | some _ => 1

def tr : Acc3 → Fin p × Fin p × Fin p
  | none => (0, 0, 0)
  | some a => a

/-- The accumulator in the vectors. -/
structure AccSt (s : State) (acc : Acc3) : Prop where
  r15 : s.gpr .r15 = flg acc
  h : Holds 0 8 s accK (accX (tr acc).1 (tr acc).2.1 (tr acc).2.2)

/-- The accumulator in its slots, where the registers hold something else. -/
structure AccS (s : State) (acc : Acc3) : Prop where
  r15 : s.gpr .r15 = flg acc
  h : Holds 0 8 s accT fun i => accX (tr acc).1 (tr acc).2.1 (tr acc).2.2 (i + 4)

theorem AccSt.sl {s : State} {acc : Acc3} (h : AccSt s acc) : AccS s acc := ⟨h.r15, fun i hi => h.h (i + 4) (by
  have hi : i < 6 := hi
  show i + 4 < 10; omega)⟩

theorem AccS.vk {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem) {rs : List Reg} (k : KeepRegs rs s t)
    (hd : .rdi ∉ rs ∧ .r15 ∉ rs) {acc : Acc3} (h : AccS s acc) : AccS t acc :=
  ⟨(k.gpr _ hd.2).trans h.r15, holds_vk hv hm (k.gpr _ hd.1) h.h⟩

theorem AccSt.vk {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem) {rs : List Reg} (k : KeepRegs rs s t)
    (hd : .rdi ∉ rs ∧ .r15 ∉ rs) {acc : Acc3} (h : AccSt s acc) : AccSt t acc :=
  ⟨(k.gpr _ hd.2).trans h.r15, holds_vk hv hm (k.gpr _ hd.1) h.h⟩

/-- Code that writes only vector registers. -/
theorem AccS.mem {s t : State} (hg : t.gpr = s.gpr) (hm : t.mem = s.mem) {acc : Acc3} (h : AccS s acc) : AccS t acc :=
  ⟨by rw [hg]; exact h.r15, holds_unch rfl (by rw [hg]) (by rw [hm]; exact Unch.refl _ [] _) (by simp) (by decide) h.h⟩

/-- `(X, Y, Z)`, as `add` adds `(x, y)` to it. -/
def add3 (x y : Fin p) (a : Fin p × Fin p × Fin p) : Fin p × Fin p × Fin p :=
  let h := x * (a.2.2 * a.2.2) - a.1
  let r := 2 * (y * a.2.2 * (a.2.2 * a.2.2)) - 2 * a.2.1
  let X := r * r - 4 * h * h * h - 8 * a.1 * h * h
  (X, r * (4 * a.1 * h * h - X) - 8 * a.2.1 * h * h * h, 2 * a.2.2 * h)

def accAdd (x y : Fin p) : Acc3 → Acc3
  | none => some (x, y, 1)
  | some a => some (add3 x y a)

/-- What the loop's blocks write. -/
def lW : List (Nat × Nat) := [(2240, 1056)]

/-- What the loop's blocks keep. -/
structure LK (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base lW s.mem t.mem

theorem LK.refl (base : Addr) (rs : List Reg) (s : State) : LK base rs s s := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩

theorem LK.trans {base : Addr} {rs : List Reg} {s t u : State} (h : LK base rs s t) (h' : LK base rs t u) : LK base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem LK.mono {base : Addr} {rs rs' : List Reg} {s t : State} (h : LK base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : LK base rs' s t :=
  ⟨h.keep.mono hr, h.unch⟩

theorem LK.regs {base : Addr} {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : LK base rs s t :=
  ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem LK.vs0 {base : Addr} {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par0 s t) : LK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this⟩

theorem LK.vs {base : Addr} {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par s t) : LK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by
    have : Unch base [(2496, 800)] s.mem t.mem := by have := v.mem; rw [hdi] at this; exact this
    exact this.cover (by simp [lW])⟩

/-- What the blocks need. -/
structure Rdy (base : Addr) (size : Nat) (s : State) : Prop where
  scr : Scr s base size
  kok : KOk base s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 3296

theorem Rdy.lk {base : Addr} {size : Nat} {rs : List Reg} {s t : State} (h : Rdy base size s) (k : LK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) :
    Rdy base size t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by simp [lW]), (k.keep.gpr _ hr.2).trans h.r10⟩

section
variable {base : Addr} {size : Nat}

/-- The accumulator's slots into the registers. -/
theorem load_ok (hz : 3536 ≤ size) {s : State} (h : Rdy base size s) {X Y Z : Fin p} (hH : Holds 0 8 s accS fun i => accX X Y Z (i + 4)) :
    WP isa (.block (load SLOTS)) s fun t => Vs par s t ∧ Holds 0 8 t accK (accX X Y Z) := by
  have hc := ctx_ok h.scr hz h.r10 h.kok
  refine WP.mono (lin_ok (by decide) hc hH load_chk) fun t ⟨⟨_, r⟩, ht⟩ => ⟨r.vs hc.small, holds_le ht (by decide) ?_⟩
  intro i hi
  have hi : i < 10 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [outX, loadO, evF, accX, fin1, Fin.one_mul]

/-- The limbs of the entry's last lane zero but the first. -/
theorem zl_ok {s : State} (hs : Scr s base size) (hz : 3536 ≤ size) (hax : s.gpr .rax = 0) : ∀ n ≤ 7,
    WP isa (.block ((List.range n).map fun i => .store (sc (la SE 3 (i + 1))) .rax)) s fun t =>
      (∀ i < n, word t.mem base (2264 + 32 * (i + 1)) = 0) ∧
        Unch base ((List.range n).map fun i => (2264 + 32 * (i + 1), 8)) s.mem t.mem ∧ KeepRegs [] s t
  | 0, _ => WP.block_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero i), Unch.refl _ _ _, ⟨fun _ _ => rfl, rfl, rfl⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (zl_ok hs hz hax n (by omega)) fun t ⟨z, U, k⟩ => ?_
    have hw := hs.nowrap
    have st := hs.of_keepRegs k (by simp)
    have e : t.ea (sc (la SE 3 (n + 1))) = base + BitVec.ofNat 64 (2264 + 32 * (n + 1)) := by
      rw [ea_sc, st.rdi]; unfold la SE SLOTS off; congr 2; omega
    have w : InRegions t.wr (base + BitVec.ofNat 64 (2264 + 32 * (n + 1))) 8 := ⟨_, st.wr, Offset.contains_base base (by omega) (by omega)⟩
    refine WP.block_cons_iff.2 ⟨{ t with mem := t.mem.writeW (base + BitVec.ofNat 64 (2264 + 32 * (n + 1))) (t.gpr .rax) }, by
      simp only [exec, e, State.store64, w, ite_true], WP.block_nil ?_⟩
    have U' : Unch base [(2264 + 32 * (n + 1), 8)] t.mem (t.mem.writeW (base + BitVec.ofNat 64 (2264 + 32 * (n + 1))) (t.gpr .rax)) :=
      (writeW_outside t.mem base _ (by omega)).unch
    refine ⟨fun i hi => ?_, by rw [List.map_append]; exact U.trans U', k.trans ⟨fun _ _ => rfl, rfl, rfl⟩⟩
    by_cases h : i = n
    · subst h
      rw [word_writeW_self, k.gpr _ (by simp), hax]
    · rw [U'.word (by simp; omega) (by omega), z i (by omega)]

theorem jset_ok (hz : 3536 ≤ size) {s : State} (h : Rdy base size s) {x y : Fin p} (hE : E4 x y s) :
    WP isa jset.inline s fun t => LK base [.rax, .r15] s t ∧ t.gpr .r15 = 1 ∧ Holds 0 8 t accS fun i => accX x y 1 (i + 4) := by
  have hn := h.scr.nowrap
  have e0 : jset.inline = .seq (.block ((([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ (((List.range 7).map fun i => .store (sc (la SE 3 (i + 1))) .rax) ++
    (([.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] : List Instr) ++ (List.range 8).map fun i => lds SLOTS i SE i)))))
    (.seq (.block (carI ++ sqrI)) (.block (set1 SLOTS ++ [.mov32 .r15 (.imm 1)]))) := by
    simp only [jset, Code.inline, List.append_assoc]; rfl
  rw [e0]
  apply WP.seq
  rw [WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := h.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa hz ax 7 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (st3_ok sb hz (Or.inl ⟨rfl, rfl⟩)) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have L3 : Lane base 3 (BitVec.ofNat 64 1) c.mem := ⟨c3, fun i hi h1 => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Uc.word (by simp; omega) (by omega)]; exact zb j (by omega)⟩
  have hW : ∀ w ∈ ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 2496 := by decide
  have kl (l : Nat) (hl : l < 3) {z : Fin p} (h' : Hd 0 8 s ⟨102, l, 1⟩ z) : Hd 0 8 c ⟨102, l, 1⟩ z :=
    hd_unch h.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 102), (by decide : 102 ≤ 126), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 8 c fstK (xyX x y) := lt4 (kl 0 (by decide) (hE 0 (by decide))) (kl 1 (by decide) (hE 1 (by decide))) (kl 2 (by decide) (hE 2 (by decide)))
    (L3.hd sc'.rdi (by decide) (by decide))
  have lc : LK base [.rax] s c := ⟨(ka.trans (kb.mono (by simp))).trans kc, U.cover fun w hw => ⟨_, List.mem_singleton.2 rfl, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := h.lk lc (by decide)
  have hc := ctx_ok rc.scr hz rc.r10 rc.kok
  refine WP.mono (lin_ok (by decide) hc Hc fst_chk) fun f ⟨⟨_, rf⟩, hf⟩ => ?_
  have vf := rf.vs hc.small
  apply WP.seq
  refine WP.mono (fld.sqr_ok (hc.vs cst4 vf) (by decide) hf) fun g ⟨vg, hg⟩ => ?_
  have vg' := vf.trans vg
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (by decide) (hc.vs cst4 vg') hg set1_chk) fun i ⟨⟨_, ri⟩, hi⟩ => ?_
  have vi := vg'.trans (ri.vs (hc.vs cst4 vg').small)
  have h15 : WP isa (.block [.mov32 .r15 (.imm 1)]) i fun t => (t.gpr .r15 = 1 ∧ t.mem = i.mem) ∧ KeepRegs [.r15] i t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono (vk rfl h15) fun t ⟨⟨⟨t15, tm⟩, kt⟩, tv⟩ => ⟨((lc.mono (by decide)).trans (.vs rc.scr.rdi vi)).trans ((LK.regs kt tm).mono (by decide)), t15, ?_⟩
  refine holds_vk tv tm (kt.gpr _ (by decide)) (holds_le hi (by decide) fun i hi => ?_)
  have hi : i < 6 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [outX, set1O, fstO, evF, List.getD_cons_zero, List.getD_cons_succ, accX, xyX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin6] <;> grind -lia

theorem addOrSet_ok (hz : 3536 ≤ size) {s : State} (h : Rdy base size s) {x y : Fin p} (hE : E4 x y s) {acc : Acc3} (hA : AccS s acc) :
    WP isa addOrSet.inline s fun t => LK base [.rax, .r15] s t ∧ AccSt t (accAdd x y acc) := by
  have e0 : addOrSet.inline = .seq (.block [.alu .test .r15 (.reg .r15)]) (.seq (.ite .e jset.inline addC) (.block (load SLOTS))) := rfl
  rw [e0]
  apply WP.seq
  have ht : WP isa (.block [.alu .test .r15 (.reg .r15)]) s fun t => (t.zf = some (decide (s.gpr .r15 = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [] s t := by
    refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨⟨?_, rfl⟩, ⟨fun _ _ => rfl, rfl, rfl⟩⟩⟩
    show some ((s.gpr .r15 &&& s.gpr .r15) == 0) = _
    rw [BitVec.and_self]; rfl
  refine WP.mono (vk rfl ht) fun a ⟨⟨⟨az, am⟩, ka⟩, av⟩ => ?_
  have la : LK base [.rax, .r15] s a := (LK.regs ka am).mono (by decide)
  have ra := h.lk la (by decide)
  have Ea : E4 x y a := holds_vk av am (ka.gpr _ (by decide)) hE
  apply WP.seq
  cases acc with
  | none =>
    refine WP.ite true (by show a.zf = _; rw [az, hA.r15]; rfl) (fun _ => ?_) (fun h => nomatch h)
    refine WP.mono (jset_ok hz ra Ea) fun b ⟨lb, b15, hb⟩ => ?_
    have rb := ra.lk lb (by decide)
    exact WP.mono (load_ok hz rb hb) fun t ⟨vt, Ht⟩ => ⟨(la.trans lb).trans (.vs rb.scr.rdi vt), by rw [vt.gpr]; exact b15, Ht⟩
  | some c =>
    obtain ⟨X, Y, Z⟩ := c
    refine WP.ite false (by show a.zf = _; rw [az, hA.r15]; rfl) (fun h => nomatch h) (fun _ => ?_)
    have Ha := (hA.vk av am ka (by decide)).h
    have Ke : Holds 0 8 a entK (addX X Y Z x y) := by
      intro i hi
      have hi : i < 10 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Ha 0 (by decide)
      · exact Ha 1 (by decide)
      · exact Ha 2 (by decide)
      · exact Ha 3 (by decide)
      · exact Ha 4 (by decide)
      · exact Ha 5 (by decide)
      · exact Ea 0 (by decide)
      · exact Ea 1 (by decide)
      · exact Ea 2 (by decide)
      · exact Ea 3 (by decide)
    refine WP.mono (add_ok (ctx_ok ra.scr hz ra.r10 ra.kok) Ke rfl rfl rfl rfl rfl) fun b ⟨vb, hb⟩ => ?_
    have lb : LK base [.rax, .r15] a b := .vs ra.scr.rdi vb
    have rb := ra.lk lb (by decide)
    refine WP.mono (load_ok hz rb (fun i hi => by
      have hi : i < 6 := hi
      have := hb (i + 4) (show i + 4 < 10 by omega)
      rwa [show accA.getD (i + 4) .zero = accS.getD i .zero from rfl] at this)) fun t ⟨vt, Ht⟩ => ⟨(la.trans lb).trans (.vs rb.scr.rdi vt), ?_, Ht⟩
    rw [vt.gpr, vb.gpr, ka.gpr _ (by decide)]; exact hA.r15

/-- The accumulator after a doubling. -/
def accDbl : Acc3 → Acc3
  | none => none
  | some (X, Y, Z) =>
    let X' := 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y
    some (X', 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y, 4 * Y * Z)

theorem accDbl_ok (hz : 3536 ≤ size) {s : State} (h : Rdy base size s) {acc : Acc3} (hA : AccSt s acc) :
    WP isa dbl.inline s fun t => LK base [] s t ∧ AccSt t (accDbl acc) := by
  have hc := ctx_ok h.scr hz h.r10 h.kok
  show WP isa dblC s _
  cases acc with
  | none =>
    exact WP.mono (dbl_ok (X := 0) (Y := 0) (Z := 0) hc hA.h (X' := 0) (Y' := 0) (Z' := 0) (by grind -lia) (by grind -lia) (by grind -lia)) fun t ⟨v, ht⟩ =>
      ⟨.vs h.scr.rdi v, by rw [v.gpr]; exact hA.r15, ht⟩
  | some c =>
    obtain ⟨X, Y, Z⟩ := c
    exact WP.mono (dbl_ok hc hA.h rfl rfl rfl) fun t ⟨v, ht⟩ => ⟨.vs h.scr.rdi v, by rw [v.gpr]; exact hA.r15, ht⟩

/-! ## Digits -/

theorem sign_val {w : Nat} (hw : w = 8 ∨ w = 16) (x : BitVec 64) (hx : x.toNat < 2 ^ w) :
    (x ^^^ (0 - x >>> (w - 1))) - (0 - x >>> (w - 1)) &&& BitVec.ofNat 64 (2 ^ w - 1) =
      BitVec.ofNat 64 (if x.toNat < 2 ^ (w - 1) then x.toNat else 2 ^ w - x.toNat) ∧
      0 - x >>> (w - 1) = sg (decide (2 ^ (w - 1) ≤ x.toNat)) := by
  have e (d : Nat) (hd : d < 2) (h : x.toNat / 2 ^ (w - 1) = d) : x >>> (w - 1) = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, BitVec.toNat_ofNat]; omega
  by_cases h : x.toNat < 2 ^ (w - 1)
  · rw [e 0 (by decide) (Nat.div_eq_of_lt h), ite_eq_left h, show decide (2 ^ (w - 1) ≤ x.toNat) = false from decide_eq_false (by omega)]
    refine ⟨?_, rfl⟩
    rw [show (0 : BitVec 64) - BitVec.ofNat 64 0 = 0 by decide, show (x ^^^ (0 : BitVec 64)) - 0 = x by simp]
    apply BitVec.eq_of_toNat_eq
    rcases hw with rfl | rfl <;>
      (rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]; omega)
  · have hd : x.toNat / 2 ^ (w - 1) = 1 := by rcases hw with rfl | rfl <;> omega
    rw [e 1 (by decide) hd, ite_eq_right h, show decide (2 ^ (w - 1) ≤ x.toNat) = true from decide_eq_true (by omega)]
    refine ⟨?_, rfl⟩
    rw [show (0 : BitVec 64) - BitVec.ofNat 64 1 = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    have ha : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := rfl
    rcases hw with rfl | rfl <;>
      (rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_sub, BitVec.toNat_not, ha]; omega)

/-- A digit's magnitude and sign. -/
theorem signMag_ok {w : Nat} (hw : w = 8 ∨ w = 16) (s : State) (hx : (s.gpr .r8).toNat < 2 ^ w) :
    WP isa (.block (signMag w)) s fun t =>
      ((t.gpr .r8 = BitVec.ofNat 64 (if (s.gpr .r8).toNat < 2 ^ (w - 1) then (s.gpr .r8).toNat else 2 ^ w - (s.gpr .r8).toNat) ∧
        t.gpr .r9 = sg (decide (2 ^ (w - 1) ≤ (s.gpr .r8).toNat))) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .r8, .r9] s t := by
  obtain ⟨h1, h2⟩ := sign_val hw (s.gpr .r8) hx
  rw [← h1, ← h2]
  clear h1 h2
  have z : (0 : BitVec 32).setWidth 64 = 0 := rfl
  rcases hw with rfl | rfl
  · refine wpk _ ?_ rfl
    unfold signMag
    have e : (BitVec.ofNat 32 (2 ^ 8 - 1)).signExtend 64 = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
    xrun [e, z]
  · refine wpk _ ?_ rfl
    unfold signMag
    have e : (BitVec.ofNat 32 (2 ^ 16 - 1)).signExtend 64 = BitVec.ofNat 64 (2 ^ 16 - 1) := by decide
    xrun [e, z]

/-- `rdx` at the entry of the odd multiple `2 m - 1`. -/
theorem qAddr_ok (J : Impl.Weierstrass.X86_64.JacWinCfg) (ht : J.tbl < 2 ^ 31) (s : State) {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) (hr : s.gpr .r8 = BitVec.ofNat 64 (2 * m - 1)) :
    WP isa (.block (qAddr J)) s fun t => (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (J.tbl + 240 * (m - 1)) ∧ t.mem = s.mem) ∧ KeepRegs [.rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold qAddr
  have e := VG.Proof.Mont.X86_64.se_imm ht
  have e2 : ((BitVec.ofNat 64 (2 * m - 1) - 1) <<< 3) <<< 4 - (BitVec.ofNat 64 (2 * m - 1) - 1) <<< 3 = BitVec.ofNat 64 (240 * (m - 1)) := by
    have : ∀ m < 9, 1 ≤ m → ((BitVec.ofNat 64 (2 * m - 1) - 1) <<< 3) <<< 4 - (BitVec.ofNat 64 (2 * m - 1) - 1) <<< 3 = BitVec.ofNat 64 (240 * (m - 1)) := by decide
    exact this m (by omega) h1
  have e1 : (1 : BitVec 32).signExtend 64 = 1 := by decide
  xrun [e, hr, e1]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (240 * (m - 1))), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm J.tbl]

end

/-! ## What the loop has of the joint multiplication -/

open VG.Impl.Weierstrass.X86_64 (JacWinCfg)
open VG.Proof.X25519.X86_64 (Keeps)

/-- The loop's parts of the working space are apart. -/
structure JLay (J : JacWinCfg) (c : Impl.Weierstrass.X86_64.Joint.Cfg) (size : Nat) : Prop where
  n : c.K.M.n = 6
  g9 : c.gw = 9
  sz : 6080 ≤ size
  tbl : 3296 ≤ J.tbl ∧ J.tbl + 1920 ≤ size ∧ J.tbl < 2 ^ 31
  live : ∀ x ∈ winRo c.K, (x + 8 * c.K.M.n ≤ 2240 ∨ 3296 ≤ x) ∧ x + 8 * c.K.M.n ≤ size
  mo : c.K.M.mo + 8 * c.K.M.n ≤ 2240 ∨ 3296 ≤ c.K.M.mo
  bits : ∀ r ∈ [(c.K.bits, 64 * c.K.M.n + 1), (c.gBits, jointGLen c)], (r.1 + r.2 ≤ 2240 ∨ 3296 ≤ r.1) ∧ r.1 + r.2 ≤ size

theorem p_lt' : p < 2 ^ (64 * 6) := by unfold VG.Spec.P384.p; decide +kernel

/-- The generator's table at `T`: readable, and outside the working space. -/
def GTab (base T : Addr) (size : Nat) (s : State) : Prop :=
  InRegions (s.rd ++ s.wr) T 24480 ∧ ∀ d, d < 24480 → size ≤ ofs base (T + BitVec.ofNat 64 d)

/-- The table of `Q`'s odd multiples holds the points `Tq`. -/
def TabQ (J : JacWinCfg) (base : Addr) (Tq : Nat → Fin p × Fin p) (m : Mem) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 8 → Fin.ofNat p (wordsVal m base (J.tbl + 240 * (i - 1)) 6) = (Tq i).1 ∧
    Fin.ofNat p (wordsVal m base (J.tbl + 240 * (i - 1) + 48) 6) = (Tq i).2

/-- The limbs of `ri` at `RI`. -/
def RiOk (base : Addr) (ri : Nat) (m : Mem) : Prop := ∀ i < 8, word m base (RI + 8 * i) = BitVec.ofNat 64 (ri / 2 ^ (48 * i) % 2 ^ 48)

/-- What the fallback needs, and the generator's table: the fields only read, whose values are `E`, and both scalars' digits. -/
structure JIn (c : Impl.Weierstrass.X86_64.Joint.Cfg) (base T : Addr) (size u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (s : State) : Prop where
  field : VG.Proof.Weierstrass.X86_64.Inv c.K.M base size Cv.p (· ∈ nafSlots c.K) (winRo c.K) E s
  input : JointWindowInput c Cv base T size u v Q row s
  gtab : GTab base T size s

/-- The places `W` are apart from it. -/
structure JApart (c : Impl.Weierstrass.X86_64.Joint.Cfg) (size : Nat) (W : List (Nat × Nat)) : Prop where
  live : ∀ x ∈ winRo c.K, (∀ w ∈ W, x + 8 * c.K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) ∧ x + 8 * c.K.M.n ≤ size
  mo : ∀ w ∈ W, c.K.M.mo + 8 * c.K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ c.K.M.mo
  bits : ∀ r ∈ [(c.K.bits, 64 * c.K.M.n + 1), (c.gBits, jointGLen c)], (∀ w ∈ W, r.1 + r.2 ≤ w.1 ∨ w.1 + w.2 ≤ r.1) ∧ r.1 + r.2 ≤ size
  sz : ∀ w ∈ W, w.1 + w.2 ≤ size

/-- What the loop reads: that, and the table of `Q`'s multiples, and `2^-384`. -/
structure JCore (J : JacWinCfg) (c : Impl.Weierstrass.X86_64.Joint.Cfg) (base T : Addr) (size u v ri : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p) (E : Nat → Fe Cv) (s : State) : Prop extends JIn c base T size u v Q row E s where
  tab : TabQ J base Tq s.mem
  ri : RiOk base ri s.mem

section
variable {J : JacWinCfg} {c : Impl.Weierstrass.X86_64.Joint.Cfg} {base T : Addr} {size u v ri : Nat} {G Q : Point Cv}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {Tq : Nat → Fin p × Fin p} {E : Nat → Fe Cv}

theorem JIn.unch {W : List (Nat × Nat)} (hW : JApart c size W) {s t : State} (h : JIn c base T size u v Q row E s) (st : Scr t base size)
    (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) (hu : Unch base W s.mem t.mem) (hs : t.syms = s.syms) : JIn c base T size u v Q row E t := by
  have hnw := h.field.scr.nowrap
  have hi := Inv.of_unch h.field st hu (fun x hx => (hW.live x hx).2) (fun x hx => (hW.live x hx).1) hW.mo
  have ro (x : Nat) (hx : x ∈ winRo c.K) : tmv Cv c.K.M.n base t x = tmv Cv c.K.M.n base s x := (hi.val x hx).trans (h.field.val x hx).symm
  have hbits (d l : Nat) (ho : (d, l) ∈ [(c.K.bits, 64 * c.K.M.n + 1), (c.gBits, jointGLen c)]) (j : Nat)
      (hj : j < l) : t.mem (off base (d + j)) = s.mem (off base (d + j)) := by
    obtain ⟨h1, h2⟩ := hW.bits _ ho
    dsimp only at h1 h2
    exact hu.byte (fun w hw => by have := h1 w hw; omega) (by omega)
  refine ⟨hi, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by rw [hrd, hwr]; exact h.gtab.1, h.gtab.2⟩⟩
  · rw [ro _ (by simp [winRo]), ro _ (by simp [winRo]), ro _ (by simp [winRo])]
    exact h.input.point
  · rw [ro _ (by simp [winRo])]
    exact h.input.affine
  · rw [ro _ (by simp [winRo])]
    exact h.input.zero
  · intro j hj
    rw [hbits c.K.bits _ (by simp) j hj]
    exact h.input.peer j hj
  · intro j hj
    rw [hbits c.gBits _ (by simp) j hj]
    exact h.input.generator j hj
  · intro a ha hb ho
    refine (h.input.external a ha hb ho).keep_of_mem hs hrd hwr fun z hz' => ?_
    exact hu z fun w hw => by have := hW.sz w hw; omega

theorem JApart.append {W W' : List (Nat × Nat)} (h : JApart c size W) (h' : JApart c size W') : JApart c size (W ++ W') where
  live x hx := ⟨fun w hw => (List.mem_append.1 hw).elim ((h.live x hx).1 w) ((h'.live x hx).1 w), (h.live x hx).2⟩
  mo w hw := (List.mem_append.1 hw).elim (h.mo w) (h'.mo w)
  bits r hr := ⟨fun w hw => (List.mem_append.1 hw).elim ((h.bits r hr).1 w) ((h'.bits r hr).1 w), (h.bits r hr).2⟩
  sz w hw := (List.mem_append.1 hw).elim (h.sz w) (h'.sz w)

theorem JLay.ap (hL : JLay J c size) : JApart c size lW where
  live x hx := ⟨fun w hw => by have := (hL.live x hx).1; cases List.mem_singleton.1 hw; dsimp only; omega, (hL.live x hx).2⟩
  mo w hw := by have := hL.mo; cases List.mem_singleton.1 hw; dsimp only; omega
  bits r hr := ⟨fun w hw => by have := (hL.bits r hr).1; cases List.mem_singleton.1 hw; dsimp only; omega, (hL.bits r hr).2⟩
  sz w hw := by have := hL.sz; cases List.mem_singleton.1 hw; dsimp only; omega

theorem JCore.lk (hL : JLay J c size) {s t : State} (h : JCore J c base T size u v ri Q row Tq E s) {rs : List Reg} (k : LK base rs s t)
    (hr : .rdi ∉ rs) (hs : t.syms = s.syms) : JCore J c base T size u v ri Q row Tq E t := by
  have hnw := h.field.scr.nowrap
  have hz := hL.sz
  have ht := hL.tbl
  have wv (d : Nat) (hd : 3296 ≤ d) (hd' : d + 48 ≤ size) : wordsVal t.mem base d 6 = wordsVal s.mem base d 6 :=
    k.unch.wordsVal (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega) (by omega)
  refine ⟨h.toJIn.unch hL.ap (h.field.scr.of_keepRegs k.keep hr) k.keep.rd k.keep.wr k.unch hs, ?_, ?_⟩
  · intro i h1 h8
    rw [wv _ (by omega) (by omega), wv _ (by omega) (by omega)]
    exact h.tab i h1 h8
  · intro i hi
    rw [k.unch.word (fun w hw => by cases List.mem_singleton.1 hw; unfold RI; dsimp only; omega) (by unfold RI; omega)]
    exact h.ri i hi

/-! ### The entries -/

theorem wordsVal_off (m : Mem) (base : Addr) (x : Nat) : ∀ k d, wordsVal m (off base x) d k = wordsVal m base (x + d) k
  | 0, _ => rfl
  | k + 1, d => by
    show (word m (off base x) d).toNat + 2 ^ 64 * wordsVal m (off base x) (d + 8) k = (word m base (x + d)).toNat + 2 ^ 64 * wordsVal m base (x + d + 8) k
    rw [wordsVal_off m base x k (d + 8), Nat.add_assoc]
    unfold Mont.word
    simp only [off, Offset.add_add]

/-- The registers the passes change. -/
def pR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r15]

def entO : List Out := [⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩,
  ⟨110, 2, [⟨4, 1, false⟩]⟩, ⟨110, 3, [⟨5, 1, false⟩]⟩, ⟨118, 0, [⟨6, 1, false⟩]⟩, ⟨118, 1, [⟨7, 1, false⟩]⟩, ⟨118, 2, [⟨8, 1, false⟩]⟩, ⟨118, 3, [⟨9, 1, false⟩]⟩]
theorem ent_chk : linChk par0 8 (one4 ++ accT) entO saveE = some () := by decide +kernel

/-- Elements in the registers and the accumulator's slots. -/
def rsX (x y : Fin p) (acc : Acc3) (i : Nat) : Fin p := if i < 4 then e4 x y i else accX (tr acc).1 (tr acc).2.1 (tr acc).2.2 i

/-- An element of the registers to the entry's slot. -/
theorem saveE_ok {base : Addr} {size : Nat} (hz : 3536 ≤ size) {s : State} (h : Rdy base size s) {x y : Fin p} {acc : Acc3}
    (hh : Holds 0 8 s (one4 ++ accT) (rsX x y acc)) (h15 : s.gpr .r15 = flg acc) :
    WP isa (.block saveE) s fun t => LK base [] s t ∧ E4 x y t ∧ AccS t acc := by
  have hc := ctx0_ok h.scr hz h.r10 h.kok
  refine WP.mono (lin_ok (by decide) hc hh ent_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  have v := r.vs hc.small
  have Ht : Holds 0 8 t ([⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩] ++ accT) (rsX x y acc) := holds_le ht (by decide) fun i hi => by
    have hi : i < 10 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [outX, entO, evF, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_false, fin1, Fin.zero_add, Fin.one_mul]
  refine ⟨.vs0 h.scr.rdi v, fun i hi => ?_, by rw [v.gpr]; exact h15, fun i hi => ?_⟩
  · have hi : i < 4 := hi
    have := Ht i (show i < 10 by omega)
    unfold rsX at this
    rw [ite_eq_left hi] at this
    rcases VG.X86_64.cases4 hi with rfl | rfl | rfl | rfl <;> exact this
  · have hi : i < 6 := hi
    have := Ht (i + 4) (show i + 4 < 10 by omega)
    unfold rsX at this
    rw [ite_eq_right (by omega)] at this
    exact this

/-- The limbs of an entry, in the registers. -/
theorem entry_ok' {base : Addr} {size : Nat} (hz : 3536 ≤ size) {s : State} (h : Rdy base size s) {b : Bool} (h9 : s.gpr .r9 = sg b)
    (hr : ∀ o, o + 8 ≤ 96 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) {acc : Acc3} (hA : AccS s acc) :
    WP isa (.block limbsV) s fun t => LK base [] s t ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ Holds 0 8 t (one4 ++ accT)
      (rsX (Fin.ofNat p (wordsVal s.mem (s.gpr .rdx) 0 6)) (sgn b (Fin.ofNat p (wordsVal s.mem (s.gpr .rdx) 48 6))) acc) := by
  refine WP.mono (limbsV_ok h.scr hz h.r10 h.kok h9 hr) fun t ⟨⟨tg, tm, tr, tw⟩, hl⟩ => ⟨.regs ⟨fun r _ => by rw [tg], tr, tw⟩ tm, tg, tm, fun i hi => ?_⟩
  have hi : i < 10 := hi
  unfold rsX
  by_cases h4 : i < 4
  · rw [ite_eq_left h4]
    have := limbs_hold hl i h4
    rcases VG.X86_64.cases4 h4 with rfl | rfl | rfl | rfl <;> exact this
  · rw [ite_eq_right h4]
    have := (hA.mem tg tm).h (i - 4) (show i - 4 < 6 by omega)
    dsimp only at this
    rw [show i - 4 + 4 = i by omega] at this
    rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact this

/-- The accumulator after digit `j` of `Q`'s scalar. -/
def qNext (Tq : Nat → Fin p × Fin p) (v j : Nat) (acc : Acc3) : Acc3 :=
  if FastNaf.byte 5 v j = 0 then acc
  else accAdd (Tq ((FastNaf.magnitude 5 v j + 1) / 2)).1 (sgn (FastNaf.negative 5 v j) (Tq ((FastNaf.magnitude 5 v j + 1) / 2)).2) acc

/-- A digit of `Q`'s scalar. -/
theorem qPass_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay J c size) {s : State} (h : Rdy base size s)
    (hc : JCore J c base T size u v ri Q row Tq E s) {j : Nat} (hj : j < 385) (hb : s.gpr .rbx = BitVec.ofNat 64 j) {acc : Acc3} (hA : AccSt s acc) :
    WP isa (qPass J c add).inline s fun t => LK base pR s t ∧ AccSt t (qNext Tq v j acc) := by
  have hn := hL.n
  have hz := hL.sz
  have hz' : 3536 ≤ size := by omega
  have ht := hL.tbl
  have e0 : (qPass J c add).inline = .seq (.block (Impl.Weierstrass.X86_64.Naf.digitRead c.K)) (.ite .e (.block [])
    (.seq (.block (signMag 8 ++ (qAddr J ++ (limbsV ++ saveE)))) addOrSet.inline)) := by
    rw [← hadd]; simp only [qPass, Code.inline, List.append_assoc]
  rw [e0]
  apply WP.seq
  have hbytes : c.K.bits + j < size := by
    have := (hL.bits (c.K.bits, 64 * c.K.M.n + 1) (by simp)).2
    rw [hn] at this
    dsimp only at this
    omega
  refine WP.mono (VG.Proof.Fe48.X86_64.P384.vk rfl (nafRead_ok h.scr hbytes hb (hc.input.peer j (by rw [hn]; omega)))) fun a ⟨⟨a8, az, ka⟩, av⟩ => ?_
  have ka' : KeepRegs [.r8] s a := Keeps.regs ka
  have la : LK base pR s a := (LK.regs ka' ka.2.1).mono (by decide)
  have ra := h.lk la (by decide)
  have Aa := hA.vk av ka.2.1 ka' (by decide)
  refine WP.ite (decide (FastNaf.byte 5 v j = 0)) az (fun hz0 => ?_) (fun hnz => ?_)
  · refine WP.block_nil ⟨la, ?_⟩
    unfold qNext; rw [ite_eq_left (of_decide_eq_true hz0)]; exact Aa
  · have hnz' : ¬FastNaf.byte 5 v j = 0 := of_decide_eq_false hnz
    have hmag : FastNaf.magnitude 5 v j ≠ 0 := fun he => hnz' ((FastNaf.byte_zero_iff 5 v j).mpr he)
    have hl := FastNaf.magnitude_le (Or.inl rfl) v j
    have ho := (FastNaf.magnitude_odd_or_zero 5 v j).resolve_left hmag
    have em := FastNaf.byte_magnitude 5 v j
    have en := FastNaf.byte_negative 5 v j
    have e8 : (a.gpr .r8).toNat = (FastNaf.byte 5 v j).toNat := by rw [a8, BitVec.toNat_setWidth]; have := (FastNaf.byte 5 v j).isLt; omega
    have sm := signMag_ok (Or.inl rfl) a (by rw [e8]; exact BitVec.isLt _)
    rw [e8, show 2 ^ (8 - 1) = 128 from rfl, show 2 ^ 8 = 256 from rfl, em, en] at sm
    unfold qNext; rw [ite_eq_right hnz']
    generalize FastNaf.magnitude 5 v j = M at *
    generalize FastNaf.negative 5 v j = N at *
    obtain ⟨m, hm⟩ : ∃ m, m = (M + 1) / 2 := ⟨_, rfl⟩
    have hM : M = 2 * m - 1 := by omega
    rw [← hm]
    apply WP.seq
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.Fe48.X86_64.P384.vk rfl sm) fun b ⟨⟨⟨⟨b8, b9⟩, bm⟩, kb⟩, bv⟩ => ?_
    have lb : LK base pR a b := (LK.regs kb bm).mono (by decide)
    have rb := ra.lk lb (by decide)
    have Ab := Aa.vk bv bm kb (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.Fe48.X86_64.P384.vk rfl (qAddr_ok J ht.2.2 b (m := m) (by omega) (by omega) (by rw [b8, hM]))) fun d ⟨⟨⟨dd, dm⟩, kd⟩, dv⟩ => ?_
    have ld : LK base pR b d := (LK.regs kd dm).mono (by decide)
    have rd := rb.lk ld (by decide)
    have Ad := Ab.vk dv dm kd (by decide)
    have e2 : d.gpr .rdx = off base (J.tbl + 240 * (m - 1)) := by rw [dd, rb.scr.rdi]
    have dms : d.mem = s.mem := dm.trans (bm.trans ka.2.1)
    obtain ⟨tx, ty⟩ := hc.tab m (by omega) (by omega)
    rw [WP.block_append_iff]
    refine WP.mono (entry_ok' hz' rd (b := N) (by rw [kd.gpr _ (by decide)]; exact b9) (fun o ho' => by
      rw [e2, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨_, List.mem_append_right _ rd.scr.wr, Offset.contains_base base (by omega) (by have := rd.scr.nowrap; omega)⟩) Ad.sl)
      fun e ⟨le, eg, em', He⟩ => ?_
    rw [e2, wordsVal_off, wordsVal_off, dms, Nat.add_zero, tx, ty] at He
    have re := rd.lk le (by decide)
    refine WP.mono (saveE_ok hz' re He (by rw [eg]; exact Ad.r15)) fun f ⟨lf, Ef, Af⟩ => ?_
    have rf := re.lk lf (by decide)
    refine WP.mono (addOrSet_ok hz' rf Ef Af) fun t ⟨lt, At⟩ => ⟨?_, At⟩
    exact ((((la.trans lb).trans ld).trans (le.mono (by simp))).trans (lf.mono (by simp))).trans (lt.mono (by decide))

/-! ### The generator's -/

/-- The broadcast limbs of `R⁻¹`, in `ymm8`–`ymm15`. -/
theorem rib_ok {s : State} (hs : Scr s base size) (hz : 6080 ≤ size) (hr : RiOk base ri s.mem) : ∀ n ≤ 8,
    WP isa (.block ((List.range n).map fun i => .evBroadcastLoad (vreg (8 + i)) (sc (RI + 8 * i)))) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
        (∀ i < n, ∀ k < 4, qv t (vreg (8 + i)) k = BitVec.ofNat 64 (ri / 2 ^ (48 * i) % 2 ^ 48)) ∧ ∀ r < 8, ∀ k, qv t (vreg r) k = qv s (vreg r) k
  | 0, _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ => rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (rib_ok hs hz hr n (by omega)) fun t ⟨⟨tg, tm, td, tw⟩, hi, ho⟩ => ?_
    have e : t.ea (sc (RI + 8 * n)) = off base (RI + 8 * n) := by rw [ea_sc, tg, hs.rdi]
    refine wbcast (by omega) (by
      rw [e, td, tw]; exact ⟨_, List.mem_append_right _ hs.wr, hs.contains (by unfold RI; omega) (by decide)⟩) fun u q => WP.block_nil ?_
    refine ⟨⟨q.gpr.trans tg, q.mem.trans tm, q.rd.trans td, q.wr.trans tw⟩, fun i hi' k hk => ?_, fun r hr k => ?_⟩
    · by_cases h : i = n
      · subst h
        rw [q.new k hk, e, tm]; exact hr i (by omega)
      · rw [q.old _ (by omega) (by omega)]; exact hi i (by omega) k hk
    · rw [q.old _ (by omega) (by omega)]; exact ho r hr k

theorem rih_ok {t : State} (hri : ri < p) (h : ∀ i < 8, ∀ k < 4, qv t (vreg (8 + i)) k = BitVec.ofNat 64 (ri / 2 ^ (48 * i) % 2 ^ 48)) {k : Nat} (hk : k < 4) :
    Hd 0 8 t ⟨8, k, 1⟩ (Fin.ofNat p ri) := by
  have hv : ∀ i < 8, (envOf t).v (8 + i) k = (ri / 2 ^ (48 * i) % 2 ^ 48 : Nat) := fun i hi => by
    have hlt : ri / 2 ^ (48 * i) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
    have e : (BitVec.ofNat 64 (ri / 2 ^ (48 * i) % 2 ^ 48)).toNat = ri / 2 ^ (48 * i) % 2 ^ 48 := by rw [BitVec.toNat_ofNat]; omega
    have : (envOf t).v (8 + i) k = (qv t (vreg (8 + i)) k).toInt := rfl
    rw [this, h i hi k hk, toInt48 (by rw [e]; exact hlt), e]
  refine (hd_reg (by decide)).2 ⟨fun j hj => by rw [hv j hj]; have := Nat.mod_lt (ri / 2 ^ (48 * j)) (show 0 < 2 ^ 48 by decide); omega, ?_⟩
  have hs : nR 8 t 8 k = (ri : Nat) := sum_limbs (Nat.lt_trans hri p_lt') _ fun i hi => hv i hi
  rw [hs, ofI_natCast]

/-- The product by `R⁻¹` of an entry in the registers, and the registers to the entry's slot. -/
theorem out_ok' (hz : 6080 ≤ size) (hri : ri < p) {s : State} (h : Rdy base size s) (hR : RiOk base ri s.mem) {x y : Fin p} {acc : Acc3}
    (hh : Holds 0 8 s (one4 ++ accT) (rsX x y acc)) (h15 : s.gpr .r15 = flg acc) :
    WP isa (.seq (.block ((List.range 8).map fun i => .evBroadcastLoad (vreg (8 + i)) (sc (RI + 8 * i)))) (.seq (.block (car2I ++ mulI)) (.block saveE))) s
      fun t => LK base [] s t ∧ E4 (x * Fin.ofNat p ri) (y * Fin.ofNat p ri) t ∧ AccS t acc := by
  have hz' : 3536 ≤ size := by omega
  apply WP.seq
  refine WP.mono (rib_ok h.scr hz hR 8 (by decide)) fun a ⟨⟨ag, am, ad, aw⟩, hr, ho⟩ => ?_
  have la : LK base [] s a := .regs ⟨fun r _ => by rw [ag], ad, aw⟩ am
  have ra := h.lk la (by simp)
  have H10 : ∀ i < 10, Hd 0 8 a ((one4 ++ accT).getD i .zero) (rsX x y acc i) := fun i hi => by
    have h' := hh i hi
    have e : ∀ q k, (q < 8 ∨ 32 ≤ q) → pl 0 a q k = pl 0 s q k := fun q k hq => by
      rcases hq with hq | hq
      · rw [pl_reg 0 a (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (ho q hq k)
      · rw [pl_slot rfl hq, pl_slot rfl hq, am, ag]
    have hb : ∀ i < 10, ((one4 ++ accT).getD i .zero).b = 0 ∨ 32 ≤ ((one4 ++ accT).getD i .zero).b := by decide
    have hb' := hb i hi
    generalize (one4 ++ accT).getD i .zero = q at *
    have e' : ∀ j < 8, pl 0 a (q.b + j) q.k = pl 0 s (q.b + j) q.k := fun j hj => e _ _ (by omega)
    exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sum48_congr fun j hj => e' j (List.mem_range.1 hj))⟩
  have H : Holds 0 8 a (one4 ++ ([⟨8, 0, 1⟩, ⟨8, 1, 1⟩, ⟨8, 2, 1⟩, ⟨8, 3, 1⟩] ++ accT))
      fun i => if i < 4 then rsX x y acc i else if i < 8 then Fin.ofNat p ri else rsX x y acc (i - 4) := by
    intro i hi
    have hi : i < 14 := hi
    dsimp only
    by_cases h4 : i < 4
    · rw [ite_eq_left h4]
      have := H10 i (by omega)
      rcases VG.X86_64.cases4 h4 with rfl | rfl | rfl | rfl <;> exact this
    · rw [ite_eq_right h4]
      by_cases h8 : i < 8
      · rw [ite_eq_left h8]
        rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl
        · exact rih_ok hri hr (k := 0) (by decide)
        · exact rih_ok hri hr (k := 1) (by decide)
        · exact rih_ok hri hr (k := 2) (by decide)
        · exact rih_ok hri hr (k := 3) (by decide)
      · rw [ite_eq_right h8]
        have := H10 (i - 4) (by omega)
        rcases (by omega : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact this
  apply WP.seq
  refine WP.mono (fld.mul_ok (ctx_ok ra.scr hz' ra.r10 ra.kok) (by decide) H) fun b ⟨vb, hb⟩ => ?_
  have lb : LK base [] a b := .vs ra.scr.rdi vb
  have rb := ra.lk lb (by simp)
  refine WP.mono (saveE_ok hz' rb (x := x * Fin.ofNat p ri) (y := y * Fin.ofNat p ri) (acc := acc) (fun i hi => ?_) (by rw [vb.gpr, ag]; exact h15))
    fun t ⟨lt, h⟩ => ⟨(la.trans lb).trans lt, h⟩
  have hi : i < 10 := hi
  have := hb i (show i < 10 from hi)
  dsimp only at this
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact this
  · exact this
  · exact (congrArg (Hd 0 8 b ⟨0, 2, 1⟩) (Fin.zero_mul (Fin.ofNat p ri))).mp this
  · exact (congrArg (Hd 0 8 b ⟨0, 3, 1⟩) (Fin.zero_mul (Fin.ofNat p ri))).mp this
  all_goals exact this

/-- The accumulator after digit `j` of the generator's scalar. -/
def gNext (c : Impl.Weierstrass.X86_64.Joint.Cfg) {G : Point Cv} (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (u j : Nat) (acc : Acc3) : Acc3 :=
  if FastNaf.magnitude 9 u j = 0 then acc
  else accAdd (toM p (2 ^ (64 * c.K.M.n)) (row.x (FastNaf.magnitude 9 u j)))
    (sgn (FastNaf.negative 9 u j) (toM p (2 ^ (64 * c.K.M.n)) (row.y (FastNaf.magnitude 9 u j)))) acc

/-- The read of the generator's digit. -/
theorem gRead_ok (hL : JLay J c size) {s : State} (hs : Scr s base size) (hc : JCore J c base T size u v ri Q row Tq E s) {j : Nat} (hj : j < 385)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) : WP isa (.block (Impl.Weierstrass.X86_64.Joint.fixedRead c)) s fun a =>
      a.gpr .r8 = (FastNaf.word u j).setWidth 64 ∧ a.zf = some (decide (FastNaf.magnitude 9 u j = 0)) ∧ Keeps [.r8] s a := by
  have h9 := hL.g9
  have hn := hL.n
  have hh := (hL.bits (c.gBits, jointGLen c) (by simp)).2
  dsimp only at hh
  rw [Impl.Weierstrass.X86_64.Joint.fixedRead, ite_eq_left h9]
  have hl : jointGLen c = 2 * (64 * c.K.M.n + 1) := by rw [jointGLen, ite_eq_left h9]
  have g0 := hc.input.generator (2 * j) (by omega)
  have g1 := hc.input.generator (2 * j + 1) (by omega)
  rw [jointGByte, ite_eq_left h9, FastNaf.wbyte] at g0 g1
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, Nat.mul_zero] at g0
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, Nat.mul_one, ← Nat.add_assoc] at g1
  refine WP.mono (nafRead16_ok hs (by omega) hb g0 g1) fun a ⟨a8, az, ka⟩ => ⟨a8, ?_, ka⟩
  rw [az]
  congr 1
  exact decide_eq_decide.mpr (FastNaf.word_zero_iff u j)

theorem sgn_mul (b : Bool) (y r : Fin p) : sgn b y * r = sgn b (y * r) := by
  unfold sgn; cases b
  · rfl
  · simp only [ite_true]; grind -lia

theorem toM_of {m R ri : Nat} [NeZero m] (h : Fin.ofNat m ri = rinv m R) (x : Nat) : Fin.ofNat m x * Fin.ofNat m ri = toM m R x := by
  unfold toM; rw [h]

/-- A digit of the generator's scalar. -/
theorem gPass_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay J c size) (hri : ri < p)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) {s : State} (h : Rdy base size s)
    (hc : JCore J c base T size u v ri Q row Tq E s) {j : Nat} (hj : j < 385) (hb : s.gpr .rbx = BitVec.ofNat 64 j) {acc : Acc3} (hA : AccSt s acc) :
    WP isa (gPass c add).inline s fun t => LK base pR s t ∧ AccSt t (gNext c row u j acc) := by
  have hn := hL.n
  have hz := hL.sz
  have hz' : 3536 ≤ size := by omega
  have h9 := hL.g9
  have e0 : (gPass c add).inline = .seq (.block (Impl.Weierstrass.X86_64.Joint.fixedRead c)) (.ite .e (.block [])
    (.seq (.block (signMag 16 ++ (Impl.Weierstrass.X86_64.Joint.fixedAddress c.K.M.n c.tsym ++ (limbsV ++
      (List.range 8).map fun i => .evBroadcastLoad (vreg (8 + i)) (sc (RI + 8 * i))))))
      (.seq (.block (car2I ++ mulI)) (.seq (.block saveE) addOrSet.inline)))) := by
    rw [← hadd]; simp only [gPass, Code.inline, List.append_assoc, mul4]
  rw [e0]
  apply WP.seq
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk (by rw [Impl.Weierstrass.X86_64.Joint.fixedRead, ite_eq_left h9]; rfl) (gRead_ok hL h.scr hc hj hb)) fun a ⟨⟨a8, az, ka⟩, av⟩ sa => ?_
  have ka' : KeepRegs [.r8] s a := Keeps.regs ka
  have la : LK base pR s a := (LK.regs ka' ka.2.1).mono (by decide)
  have ra := h.lk la (by decide)
  have Aa := hA.vk av ka.2.1 ka' (by decide)
  refine WP.ite (decide (FastNaf.magnitude 9 u j = 0)) az (fun hz0 => ?_) (fun hnz => ?_)
  · refine WP.block_nil ⟨la, ?_⟩
    unfold gNext; rw [ite_eq_left (of_decide_eq_true hz0)]; exact Aa
  · have hnz' : ¬FastNaf.magnitude 9 u j = 0 := of_decide_eq_false hnz
    have e9 : FastNaf.magnitude 9 u j = FastNaf9.magnitude u j := by
      simp only [FastNaf.magnitude, FastNaf.ne_9_7, ↓reduceIte]
    have hl : FastNaf.magnitude 9 u j ≤ 255 := by rw [e9]; exact FastNaf9.magnitude_le u j
    have ho : FastNaf.magnitude 9 u j % 2 = 1 := by
      rw [e9] at hnz' ⊢; exact (FastNaf9.magnitude_odd_or_zero u j).resolve_left hnz'
    have em : (if (FastNaf.word u j).toNat < 256 then (FastNaf.word u j).toNat else 65536 - (FastNaf.word u j).toNat) = FastNaf.magnitude 9 u j := by
      rw [e9]; exact FastNaf9.word_magnitude u j
    have en : decide (256 ≤ (FastNaf.word u j).toNat) = FastNaf.negative 9 u j := by
      simp only [FastNaf.negative, FastNaf.ne_9_7, ↓reduceIte]; exact FastNaf9.word_negative u j
    have h16 := (FastNaf.word u j).isLt
    have e8 : (a.gpr .r8).toNat = (FastNaf.word u j).toNat := by rw [a8, BitVec.toNat_setWidth]; omega
    have sm := signMag_ok (Or.inr rfl) a (by rw [e8]; exact h16)
    have t1 : (if (FastNaf.word u j).toNat < 2 ^ (16 - 1) then (FastNaf.word u j).toNat else 2 ^ 16 - (FastNaf.word u j).toNat) = FastNaf.magnitude 9 u j := by
      rw [← em] at hl ⊢; split at hl <;> rename_i h1
      · rw [ite_eq_left (by omega), ite_eq_left h1]
      · rw [ite_eq_right (by omega), ite_eq_right h1]
    have t2 : decide (2 ^ (16 - 1) ≤ (FastNaf.word u j).toNat) = FastNaf.negative 9 u j := by
      rw [← en, decide_eq_decide]; rw [← em] at hl; split at hl <;> omega
    rw [e8, t1, t2] at sm
    have hrow := hc.input.external (FastNaf.magnitude 9 u j) (by omega) (by rw [jointGTop, ite_eq_left h9]; exact hl) ho
    unfold gNext; rw [ite_eq_right hnz']
    generalize FastNaf.magnitude 9 u j = M at *
    generalize FastNaf.negative 9 u j = N at *
    apply WP.seq
    rw [WP.block_append_iff]
    refine WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk rfl sm) fun b ⟨⟨⟨⟨b8, b9⟩, bm⟩, kb⟩, bv⟩ sb => ?_
    have lb : LK base pR a b := (LK.regs kb bm).mono (by decide)
    have rb := ra.lk lb (by decide)
    have Ab := Aa.vk bv bm kb (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.Fe48.X86_64.P384.vk (by rw [hn]; rfl) (jointFixedAddress_ok (s := b) (n := c.K.M.n) (T := T) (tsym := c.tsym) (a := M) (by omega) (by omega) (by omega) b8
      (by rw [sb, sa]; exact hrow.symbol))) fun d ⟨⟨dd, kd'⟩, dv⟩ => ?_
    have kd : KeepRegs [.rax, .rcx, .rdx] b d := Keeps.regs kd'
    have dm := kd'.2.1
    have ld : LK base pR b d := (LK.regs kd dm).mono (by decide)
    have rd := rb.lk ld (by decide)
    have Ad := Ab.vk dv dm kd (by decide)
    have dms : d.mem = s.mem := dm.trans (bm.trans ka.2.1)
    have drd : d.rd ++ d.wr = s.rd ++ s.wr := by rw [kd.rd, kd.wr, kb.rd, kb.wr, ka'.rd, ka'.wr]
    rw [WP.block_append_iff]
    have xv := hrow.xval
    have yv := hrow.yval
    obtain ⟨xv, yv⟩ : wordsVal s.mem (off T (96 * (M - 1))) 0 6 = row.x M ∧ wordsVal s.mem (off T (96 * (M - 1))) 48 6 = row.y M := by
      have : ∀ n x y, n = 6 → wordsVal s.mem (off T (16 * n * (M - 1))) 0 n = x → wordsVal s.mem (off T (16 * n * (M - 1))) (8 * n) n = y →
          wordsVal s.mem (off T (96 * (M - 1))) 0 6 = x ∧ wordsVal s.mem (off T (96 * (M - 1))) 48 6 = y := by
        intro n x y h h1 h2; subst h; exact ⟨h1, h2⟩
      exact this _ _ _ hn xv yv
    rw [hn] at dd
    refine WP.mono (entry_ok' hz' rd (b := N) (by rw [kd.gpr _ (by decide)]; exact b9) (fun o ho' => by
      obtain ⟨r, hr, hreg⟩ := hc.gtab.1
      rw [dd, drd, off, Offset.add_add]
      exact ⟨r, hr, Region.contains_off hreg (by omega)⟩) Ad.sl)
      fun e ⟨le, eg, em', He⟩ => ?_
    rw [dd, dms, xv, yv] at He
    have re := rd.lk le (by decide)
    have hR : RiOk base ri e.mem := by rw [em', dms]; exact hc.ri
    refine WP.mono (WP.seq_iff.1 (out_ok' hz hri re hR He (by rw [eg]; exact Ad.r15))) fun f hf => WP.seq (WP.mono (WP.seq_iff.1 hf) fun g hg => WP.seq
      (WP.mono hg fun i ⟨li, Ei, Ai⟩ => ?_))
    have r' := re.lk li (by decide)
    rw [sgn_mul, toM_of hrv, toM_of hrv] at Ei
    refine WP.mono (addOrSet_ok hz' r' Ei Ai) fun t ⟨lt, At⟩ => ⟨?_, At⟩
    exact ((((la.trans lb).trans ld).trans (le.mono (by simp))).trans (li.mono (by simp))).trans (lt.mono (by decide))

/-! ### The accumulator's point -/

/-- What the accumulator stands for: `none` is no point yet, and one whose `Z` is zero stays so. -/
def AccPt (acc : Acc3) (A : Point Cv) : Prop :=
  match acc with
  | none => A = .infinity
  | some a => a.2.2 = 0 ∨ InvJ Cv a.1 a.2.1 a.2.2 A

/-- A sum of points by the formula of distinct ones: where they are not, `Z'` is zero. -/
theorem add_pt' {C : Curve} (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {A B : Point C} {X Y Z x y X' Y' Z' h r : Fe C} (hA : onCurve C A = true)
    (hB : onCurve C B = true) (hI : Z = 0 ∨ InvJ C X Y Z A) (hE : InvJ C x y 1 B) (hh : h = x * (Z * Z) - X)
    (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y) (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h)
    (h2' : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) : Z' = 0 ∨ InvJ C X' Y' Z' (Spec.Weierstrass.add A B) := by
  by_cases hz : Z = 0
  · left; subst h3 hz; grind -lia
  replace hI := hI.resolve_left hz
  cases B with
  | infinity => exact absurd ((hE.z_zero_iff hC).mpr rfl) hC.one_ne_zero
  | affine x2 y2 =>
  obtain ⟨ex2, ey2⟩ := hE.affine_coords hC
  obtain rfl : x = x2 := by rw [ex2]; grind
  obtain rfl : y = y2 := by rw [ey2]; grind
  by_cases hne : A = .affine x y
  · left
    subst hne
    obtain ⟨e, -⟩ := hI.affine_coords hC
    subst h3 hh e; grind -lia
  · refine Or.inr ((hI.madd hC ha hA hB hz hne).rescale hC h2 hC.one_ne_zero ?_ ?_ ?_)
    all_goals simp only [maddJF]; subst h1 h2' h3 hh hr; grind -lia

theorem z_dbl {C : Curve} {Y Z : Fe C} (h : Z = 0) : 4 * Y * Z = 0 := by subst h; grind -lia

theorem accPt_dbl (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0) {acc : Acc3} {A : Point Cv} (hA : onCurve Cv A = true) (h : AccPt acc A) :
    AccPt (accDbl acc) (Spec.Weierstrass.add A A) := by
  cases acc with
  | none => obtain rfl : A = .infinity := h; rfl
  | some a =>
    obtain ⟨X, Y, Z⟩ := a
    rcases h with h | h
    · exact Or.inl (z_dbl (C := Cv) h)
    · exact Or.inr (dbl_pt hC ha h2 hA h rfl rfl rfl)

theorem accPt_add (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0) {acc : Acc3} {A B : Point Cv} {x y : Fe Cv} (hA : onCurve Cv A = true)
    (hB : onCurve Cv B = true) (h : AccPt acc A) (hE : InvJ Cv x y 1 B) : AccPt (accAdd x y acc) (Spec.Weierstrass.add A B) := by
  cases acc with
  | none =>
    have hi : A = .infinity := h
    have e : Spec.Weierstrass.add A B = B := by rw [hi]; cases B <;> rfl
    have h1 : AccPt (accAdd x y none) B := by unfold accAdd AccPt; exact Or.inr hE
    exact (congrArg (AccPt (accAdd x y none)) e).mpr h1
  | some a =>
    have h : a.2.2 = 0 ∨ InvJ Cv a.1 a.2.1 a.2.2 A := h
    have := add_pt' (C := Cv) hC ha h2 hA hB h hE rfl rfl rfl rfl rfl
    exact this

theorem sgn_pt {b : Bool} {x y : Fe Cv} {B : Point Cv} (h : InvJ Cv x y 1 B) : InvJ Cv x (sgn b y) 1 (if b then negPt B else B) := by
  cases b
  · exact h
  · exact h.negY

theorem point_zero {P : Point Cv} {w k j : Nat} (h : FastNaf.magnitude w k j = 0) : FastNaf.point Cv P w k j = .infinity := by
  have h0 : Spec.Weierstrass.mul 0 P = .infinity := by rw [Spec.Weierstrass.mul]; rfl
  rw [FastNaf.point, h, h0]
  split <;> rfl

/-- `Tq` are the odd multiples of `Q`. -/
def QPts (Tq : Nat → Fin p × Fin p) (Q : Point Cv) : Prop := ∀ i, 1 ≤ i → i ≤ 8 → InvJ Cv (Tq i).1 (Tq i).2 1 (mul (2 * i - 1) Q)

theorem accPt_qNext (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0) {Tq : Nat → Fin p × Fin p} {v : Nat} {Q A : Point Cv} (hT : QPts Tq Q)
    (hQ : onCurve Cv Q = true) (hA : onCurve Cv A = true) {acc : Acc3} (hacc : AccPt acc A) (j : Nat) :
    AccPt (qNext Tq v j acc) (Spec.Weierstrass.add A (FastNaf.point Cv Q 5 v j)) := by
  unfold qNext
  split
  · rename_i hz
    rw [point_zero ((FastNaf.byte_zero_iff 5 v j).mp hz), add_infinity]
    exact hacc
  · rename_i hz
    have hmag : FastNaf.magnitude 5 v j ≠ 0 := fun he => hz ((FastNaf.byte_zero_iff 5 v j).mpr he)
    have hl := FastNaf.magnitude_le (Or.inl rfl) v j
    have ho := (FastNaf.magnitude_odd_or_zero 5 v j).resolve_left hmag
    have ht := hT ((FastNaf.magnitude 5 v j + 1) / 2) (by omega) (by omega)
    rw [show 2 * ((FastNaf.magnitude 5 v j + 1) / 2) - 1 = FastNaf.magnitude 5 v j by omega] at ht
    exact accPt_add hC ha h2 hA (FastNaf.onCurve_point hC hQ 5 v j) hacc (sgn_pt ht)

theorem accPt_gNext (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0) {c : Impl.Weierstrass.X86_64.Joint.Cfg} {G A : Point Cv}
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (h9 : c.gw = 9) (hG : onCurve Cv G = true) (hA : onCurve Cv A = true) {acc : Acc3}
    (hacc : AccPt acc A) (u j : Nat) : AccPt (gNext c row u j acc) (Spec.Weierstrass.add A (FastNaf.point Cv G 9 u j)) := by
  unfold gNext
  split
  · rename_i hz
    rw [point_zero hz, add_infinity]
    exact hacc
  · rename_i hz
    have e9 : FastNaf.magnitude 9 u j = FastNaf9.magnitude u j := by
      simp only [FastNaf.magnitude, FastNaf.ne_9_7, ↓reduceIte]
    have hl : FastNaf.magnitude 9 u j ≤ 255 := by rw [e9]; exact FastNaf9.magnitude_le u j
    have ho : FastNaf.magnitude 9 u j % 2 = 1 := by
      rw [e9] at hz ⊢; exact (FastNaf9.magnitude_odd_or_zero u j).resolve_left hz
    have hp := row.point (FastNaf.magnitude 9 u j) (by omega_using [hz]) (by rw [jointGTop, ite_eq_left h9]; exact hl) ho
    exact accPt_add hC ha h2 hA (FastNaf.onCurve_point hC hG 9 u j) hacc (sgn_pt hp)

/-- The accumulator after digit `j` of both scalars. -/
def stepAcc (c : Impl.Weierstrass.X86_64.Joint.Cfg) {G : Point Cv} (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p)
    (u v j : Nat) (acc : Acc3) : Acc3 :=
  gNext c row u j (qNext Tq v j (accDbl acc))

/-- The accumulator after the `k` digits from the top of both scalars. -/
def accN (c : Impl.Weierstrass.X86_64.Joint.Cfg) {G : Point Cv} (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p)
    (u v : Nat) : Nat → Acc3
  | 0 => none
  | k + 1 => stepAcc c row Tq u v (384 - k) (accN c row Tq u v k)

theorem accN_pt (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0) {c : Impl.Weierstrass.X86_64.Joint.Cfg} {G Q : Point Cv}
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) {Tq : Nat → Fin p × Fin p} {u v : Nat} (h9 : c.gw = 9) (hT : QPts Tq Q)
    (hG : onCurve Cv G = true) (hQ : onCurve Cv Q = true) {B : Nat} (hB : B = 384) (hu : u < 2 ^ B) (hv : v < 2 ^ B) :
    ∀ k, k ≤ 385 → AccPt (accN c row Tq u v k) (jointPoint G Q u v (385 - k) 9)
  | 0, _ => by
    have := jointPoint_topB G Q hu hv 9
    rw [hB] at this; exact this
  | k + 1, hk => by
    have ih := accN_pt hC ha h2 row h9 hT hG hQ hB hu hv k (by omega_using [hk])
    have hA := jointPoint_curve hC hG hQ u v (385 - k) 9
    have e : 385 - k = 384 - k + 1 := by omega_using [hk]
    rw [e] at ih hA
    have h1 := accPt_qNext hC ha h2 (v := v) hT hQ (hC.onCurve_add hA hA) (accPt_dbl hC ha h2 hA ih) (384 - k)
    have h3 := accPt_gNext hC ha h2 row h9 hG
      (hC.onCurve_add (hC.onCurve_add hA hA) (FastNaf.onCurve_point hC hQ 5 v (384 - k))) h1 u (384 - k)
    rw [jointPoint_step hC hG hQ u v (384 - k) 9] at h3
    rw [show 385 - (k + 1) = 384 - k by omega_using []]
    exact h3

/-! ### The loop -/

/-- The loop's invariant before digit `j - 1`. -/
structure JInv (J : JacWinCfg) (c : Impl.Weierstrass.X86_64.Joint.Cfg) (base T : Addr) (size u v ri : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p) (E : Nat → Fe Cv) (j : Nat) (acc : Acc3) (t : State) : Prop where
  rdy : Rdy base size t
  core : JCore J c base T size u v ri Q row Tq E t
  acc : AccSt t acc
  rbx : t.gpr .rbx = BitVec.ofNat 64 j

theorem JInv.lk (hL : JLay J c size) {j j' : Nat} {acc acc' : Acc3} {s t : State} (h : JInv J c base T size u v ri Q row Tq E j acc s) {rs : List Reg}
    (k : LK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) (hs : t.syms = s.syms) (hA : AccSt t acc') (hb : t.gpr .rbx = BitVec.ofNat 64 j') :
    JInv J c base T size u v ri Q row Tq E j' acc' t := ⟨h.rdy.lk k hr, h.core.lk hL k hr.1 hs, hA, hb⟩

/-- A digit of both scalars. -/
theorem jstep_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay J c size) (hri : ri < p)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) {s : State} {j : Nat} (hj : j < 385) {acc : Acc3}
    (h : JInv J c base T size u v ri Q row Tq E (j + 1) acc s) : WP isa (jstep J c add).inline s fun t =>
      (JInv J c base T size u v ri Q row Tq E j (stepAcc c row Tq u v j acc) t ∧ t.zf = some (decide (j = 0))) ∧ LK base (.rbx :: pR) s t := by
  have hz := hL.sz
  have hz' : 3536 ≤ size := by omega
  have hr : .rdi ∉ .rbx :: pR ∧ .r10 ∉ .rbx :: pR := by decide
  apply WP.seq
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk rfl (decRbx_ok s (by omega) (by omega) h.rbx)) fun a ⟨⟨ab, ka⟩, av⟩ sa => ?_
  have la : LK base (.rbx :: pR) s a := (LK.regs (Keeps.regs ka) ka.2.1).mono (by decide)
  have ia := h.lk hL la hr sa (h.acc.vk av ka.2.1 (Keeps.regs ka) (by decide)) ab
  apply WP.seq
  refine WP.mono_syms (accDbl_ok hz' ia.rdy ia.acc) fun b ⟨lb, Ab⟩ sb => ?_
  have ib := ia.lk hL lb (by simp) sb Ab ((lb.keep.gpr .rbx (by simp)).trans ab)
  apply WP.seq
  refine WP.mono_syms (qPass_ok hadd hL ib.rdy ib.core hj ib.rbx ib.acc) fun d ⟨ld, Ad⟩ sd => ?_
  have id := ib.lk hL ld (by decide) sd Ad ((ld.keep.gpr .rbx (by decide)).trans ib.rbx)
  apply WP.seq
  refine WP.mono_syms (gPass_ok hadd hL hri hrv id.rdy id.core hj id.rbx id.acc) fun e ⟨le, Ae⟩ se => ?_
  have ie := id.lk hL le (by decide) se Ae ((le.keep.gpr .rbx (by decide)).trans id.rbx)
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk rfl (testRbx_ok e (by omega) ie.rbx)) fun f ⟨⟨fz, kf⟩, fv⟩ sf => ?_
  have lf : LK base [] e f := LK.regs (Keeps.regs kf) kf.2.1
  refine ⟨⟨ie.lk hL lf (by simp) sf (ie.acc.vk fv kf.2.1 (Keeps.regs kf) (by simp)) ((kf.1 .rbx (by simp)).trans ie.rbx), fz⟩, ?_⟩
  exact (((la.trans (lb.mono (by simp))).trans (ld.mono (by decide))).trans (le.mono (by decide))).trans (lf.mono (by simp))

/-- All the digits. -/
theorem jloop_ok {add : Prog isa} (hadd : add.inline = addOrSet.inline) (hL : JLay J c size) (hri : ri < p)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) {s : State} (h : JInv J c base T size u v ri Q row Tq E 385 none s) :
    WP isa (Code.loop (jstep J c add) .ne).inline s fun t =>
      JInv J c base T size u v ri Q row Tq E 0 (accN c row Tq u v 385) t ∧ LK base (.rbx :: pR) s t := by
  show WP isa (.loop (jstep J c add).inline .ne) s _
  refine WP.loop (M := isa) (fun n (t : State) => n ≤ 385 ∧ 1 ≤ n ∧ JInv J c base T size u v ri Q row Tq E n (accN c row Tq u v (385 - n)) t ∧ LK base (.rbx :: pR) s t)
    (fun n t ⟨hn, h1, hI, hk⟩ => ?_) 385 s ⟨by omega, by omega, by exact h, LK.refl _ _ _⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  refine WP.mono (jstep_ok hadd hL hri hrv (by omega) hI) fun t' ⟨⟨I', z⟩, k'⟩ => ?_
  have e : stepAcc c row Tq u v j (accN c row Tq u v (385 - (j + 1))) = accN c row Tq u v (385 - j) := by
    rw [show 385 - j = 385 - (j + 1) + 1 by omega]
    show _ = stepAcc c row Tq u v (384 - (385 - (j + 1))) _
    rw [show 384 - (385 - (j + 1)) = j by omega]
  rw [e] at I'
  by_cases h0 : j = 0
  · subst h0
    exact Or.inl ⟨by simp only [eval, z]; rfl, I', hk.trans k'⟩
  · exact Or.inr ⟨by simp only [eval, z, h0]; rfl, j, by omega, by omega, by omega, I', hk.trans k'⟩

/-! ### What is around the loop -/

def zeroJ : List Out := accK.map fun e => ⟨e.b, e.k, []⟩

theorem zeroA_chk : linChk par0 8 [] zeroJ (zeroA ++ load SLOTS) = some () := by decide +kernel

theorem accX_zero (i : Nat) : accX (0 : Fin p) 0 0 i = 0 := by
  unfold accX
  split <;> grind -lia

theorem ctr_ok (s : State) {N : Nat} (hN : N < 2 ^ 31) :
    WP isa (.block [.alu32 .xor .r15 (.reg .r15), .mov32 .rbx (.imm (BitVec.ofNat 32 N))]) s fun t =>
      ((t.gpr .r15 = 0 ∧ t.gpr .rbx = BitVec.ofNat 64 N) ∧ t.mem = s.mem) ∧ KeepRegs [.r15, .rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The accumulator with no point yet, the counter and the pointer to the constants. -/
theorem jinit_ok (hL : JLay J c size) (hR : JApart c size [(RI, 64)]) (hT : J.tbl + 1920 ≤ RI) (hri : limbWords ri < 2 ^ (64 * 8))
    (hrl : ∀ i < 8, limbWords ri / 2 ^ (64 * i) % 2 ^ 64 = ri / 2 ^ (48 * i) % 2 ^ 48) {s : State} (h : JIn c base T size u v Q row E s)
    (hq : TabQ J base Tq s.mem) (hk : KOk base s.mem) :
    WP isa (.block (jinit c ri)) s fun t =>
      JInv J c base T size u v ri Q row Tq E 385 none t ∧ Unch base ((RI, 64) :: lW) s.mem t.mem := by
  have hz := hL.sz
  have hn := h.field.scr.nowrap
  unfold jinit
  refine WP.mono_syms (Q := fun t => (Rdy base size t ∧ TabQ J base Tq t.mem ∧ RiOk base ri t.mem ∧ AccSt t none ∧ t.gpr .rbx = BitVec.ofNat 64 385) ∧
    (t.rd = s.rd ∧ t.wr = s.wr) ∧ Unch base ((RI, 64) :: lW) s.mem t.mem) ?_
    fun t ⟨⟨r, q, ri', A, b⟩, ⟨rd, wr⟩, U⟩ st => ⟨⟨r, ⟨h.unch (hR.append hL.ap) r.scr rd wr U st, q, ri'⟩, A, b⟩, U⟩
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok h.field.scr (n := 8) (o := RI) (by unfold RI; omega) hri) fun a ⟨a1, ka, Oa⟩ => ?_
  have sca := h.field.scr.of_keepRegs ka (by decide)
  have Ka : KOk base a.mem := hk.unch Oa.unch (by simp [RI])
  have Ra : RiOk base ri a.mem := fun i hi => by
    apply BitVec.eq_of_toNat_eq
    rw [← wordsVal_word (o := RI) hi, a1, hrl i hi, BitVec.toNat_ofNat]
    have : ri / 2 ^ (48 * i) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
    omega
  refine ptr_ok a _ _ fun b b10 bm kb bv => ?_
  have lb : LK base [.r10] a b := .regs kb bm
  have scb := sca.of_keepRegs kb (by decide)
  rw [sca.rdi] at b10
  have hc := ctx0_ok scb (by omega) b10 (by rw [bm]; exact Ka)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (lin_ok (m := p) (x := fun _ => 0) (by decide) hc (holds_nil _ _) zeroA_chk) fun d ⟨⟨_, rd⟩, hd⟩ => ?_
  have ld : LK base [] b d := .vs0 scb.rdi (rd.vs hc.small)
  have hd : Holds 0 8 d accK (accX 0 0 0) := holds_le hd (by decide) fun i hi => by
    rw [accX_zero]
    have hi : i < 10 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine WP.mono (VG.Proof.Fe48.X86_64.P384.vk rfl (ctr_ok d (N := 64 * c.K.M.n + 1) (by rw [hL.n]; decide))) fun t ⟨⟨⟨⟨t15, tb⟩, tm⟩, kt⟩, tv⟩ => ?_
  have lt : LK base [.r15, .rbx] d t := .regs kt tm
  have l : LK base [.r10, .r15, .rbx] a t := ((lb.mono (by simp)).trans (ld.mono (by simp))).trans (lt.mono (by simp))
  have U : Unch base ((RI, 64) :: lW) s.mem t.mem := Oa.unch.trans l.unch
  refine ⟨⟨⟨sca.of_keepRegs l.keep (by decide), Ka.unch l.unch (by simp [lW]), ?_⟩, fun i h1 h8 => ?_, fun i hi => ?_,
    ⟨t15, (holds_vk tv tm (kt.gpr _ (by decide)) hd)⟩, by rw [tb, hL.n]⟩, ⟨l.keep.rd.trans ka.rd, l.keep.wr.trans ka.wr⟩, U⟩
  · rw [lt.keep.gpr _ (by decide), ld.keep.gpr _ (by simp)]; exact b10
  · have wv (x : Nat) (hd : x + 48 ≤ RI) (h' : 3296 ≤ x) : wordsVal t.mem base x 6 = wordsVal s.mem base x 6 :=
      U.wordsVal (fun w hw => by
        simp only [lW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> dsimp only <;> omega) (by unfold RI at hd; omega)
    have := hL.tbl
    rw [wv _ (by omega) (by omega), wv _ (by omega) (by omega)]
    exact hq i h1 h8
  · rw [l.unch.word (fun w hw => by cases List.mem_singleton.1 hw; unfold RI; dsimp only; omega) (by unfold RI; omega)]
    exact Ra i hi

end

end VG.Proof.Fe48.X86_64.P384

/-!
## The whole of the joint multiplication

`jwindow` leaves `[u]G + [v]Q` in `R` (`jwindow_ok`), and two runs of it from equal scalars and
points take the same branches and addresses (`jwindow_relCT`), given the taint checks of its parts (`JChecks`).
-/

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

/-- The table's and the digits' working spaces are one: the same slots, and what each part writes is apart from
what the others read. `V` is what the table's code writes besides its slots. -/
structure JWLay (J : JacWinCfg) (c : Joint.Cfg) (size srcU srcV : Nat) (V : List (Nat × Nat)) : Prop where
  vl : VLay J size
  jl : JLay J c size
  zero : J.zero = c.K.zero
  pt : J.P = c.K.P
  res : J.R = c.K.R
  tmp : c.K.M.tmp = J.M.tmp
  mod : ∀ {mem : Mem} {base : Addr}, ModOkW c.K.M size Cv.p mem base → ModOkW J.M size Cv.p mem base
  live : ∀ x ∈ srcU :: srcV :: winRo c.K, (∀ w ∈ jwW J ++ V, x + 8 * c.K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) ∧ x + 8 * c.K.M.n ≤ size
  mo : ∀ w ∈ jwW J ++ V, c.K.M.mo + 8 * c.K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ c.K.M.mo
  sz : ∀ w ∈ jwW J ++ V, w.1 + w.2 ≤ size
  prep : ∀ w ∈ jointPrepRanges c, (J.tbl + 1920 ≤ w.1 ∨ w.1 + w.2 ≤ J.tbl) ∧ (3536 ≤ w.1 ∨ w.1 + w.2 ≤ 3296)
  ri : JApart c size [(RI, 64)]
  tri : J.tbl + 1920 ≤ RI
  out : JApart c size (oW J)

/-- The affine coordinates of a point. -/
def xyOf : Point Cv → Fin p × Fin p
  | .infinity => (0, 0)
  | .affine x y => (x, y)

/-- The coordinates of `Q`'s odd multiples. -/
def qTab (Q : Point Cv) (i : Nat) : Fin p × Fin p := xyOf (mul (2 * i - 1) Q)

theorem xyOf_inv (hC : Law Cv) {x y : Fe Cv} {A : Point Cv} (h : InvJ Cv x y 1 A) (h1 : (1 : Fe Cv) ≠ 0) :
    x = (xyOf A).1 ∧ y = (xyOf A).2 ∧ A ≠ .infinity := by
  cases A with
  | infinity => exact absurd ((h.z_zero_iff hC).mpr rfl) h1
  | affine a b =>
    have e := h.affine_coords hC
    refine ⟨?_, ?_, nofun⟩
    · have := e.1; show x = a; grind
    · have := e.2; show y = b; grind

section
variable {J : JacWinCfg} {c : Joint.Cfg} {base T : Addr} {size u v ri srcU srcV : Nat} {G Q : Point Cv} {V IW : List (Nat × Nat)}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv}

/-- What the code starts from. -/
structure JSt (c : Joint.Cfg) (base T : Addr) (size srcU srcV u v : Nat) {G : Point Cv} (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c))
    (E : Nat → Fe Cv) (s : State) : Prop where
  field : Weierstrass.X86_64.Inv c.K.M base size Cv.p (· ∈ nafSlots c.K) (winRo c.K) E s
  gen : JointGenerator c Cv base T size row s
  u : wordsVal s.mem base srcU c.K.M.n = u
  v : wordsVal s.mem base srcV c.K.M.n = v
  gtab : GTab base T size s

/-- `Q`, whose coordinates `E` gives. -/
structure JPt {C : Curve} (c : Joint.Cfg) (E : Nat → Fe C) (Q : Point C) : Prop where
  rep : Rep C (E c.K.P.x) (E c.K.P.y) (E c.K.P.z) Q
  inv : InvJ C (E c.K.P.x) (E c.K.P.y) (E c.K.P.z) Q
  one : E c.K.P.z = 1
  zero : E c.K.zero = 0

/-- With the table of `Q`'s odd multiples. -/
structure JTb (J : JacWinCfg) (c : Joint.Cfg) (base T : Addr) (size srcU srcV u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (s : State) : Prop extends JSt c base T size srcU srcV u v row E s where
  tab : TabQ J base (qTab Q) s.mem
  kok : KOk base s.mem

/-- With the scalars' digits. -/
structure JDg (J : JacWinCfg) (c : Joint.Cfg) (base T : Addr) (size u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (s : State) : Prop extends JIn c base T size u v Q row E s where
  tab : TabQ J base (qTab Q) s.mem
  kok : KOk base s.mem

theorem JSt.jacWinPt (hL : JWLay J c size srcU srcV V) (hp : UnitMod Cv.p (2 ^ (64 * c.K.M.n))) (hQ : JPt c E Q) {s : State}
    (h : JSt c base T size srcU srcV u v row E s) : JacWinPt J Cv base s Q := by
  have en : J.M.n = c.K.M.n := hL.vl.n6.trans hL.jl.n.symm
  have m (x : Nat) (hx : x ∈ [c.K.P.x, c.K.P.y, c.K.P.z]) : x ∈ winRo c.K := by
    simp only [winRo, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; grind
  have mz : c.K.zero ∈ winRo c.K := by simp [winRo]
  have va (x : Nat) (hx : x ∈ [c.K.P.x, c.K.P.y, c.K.P.z]) : tmv Cv J.M.n base s x = E x := by
    rw [en]; exact h.field.val x (m x hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [en, hL.zero]
    exact (toM_eq_zero_iff hp (h.field.lt _ mz)).mp ((h.field.val _ mz).trans hQ.zero)
  · rw [en, hL.pt]
    exact fun x hx => h.field.lt x (m x hx)
  · rw [hL.pt, va _ (by simp), va _ (by simp), va _ (by simp)]
    exact hQ.rep
  · rw [hL.pt, va _ (by simp)]
    exact hQ.one

/-- The table of `Q`'s odd multiples. -/
theorem jtab_ok (hL : JWLay J c size srcU srcV V) (hV : VW J V IW) (hp : UnitMod Cv.p (2 ^ (64 * c.K.M.n)))
    (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv) (h1 : (1 : Fe Cv) ≠ 0) {inv : Prog isa} (hri : ri < Cv.p)
    (hri' : toM Cv.p (2 ^ (64 * c.K.M.n)) ri = toM Cv.p (2 ^ (64 * c.K.M.n)) 1 * toM Cv.p (2 ^ (64 * c.K.M.n)) 1)
    (hQ : onCurve Cv Q = true) (hQp : JPt c E Q) (hI : InvSpecJ J Cv base size inv IW) {s : State}
    (h : JSt c base T size srcU srcV u v row E s) :
    WP isa (vtab J 7 inv ri).inline s fun t => (JTb J c base T size srcU srcV u v Q row E t ∧ QPts (qTab Q) Q) ∧
      Unch base (jwW J ++ V) s.mem t.mem := by
  have en : J.M.n = c.K.M.n := hL.vl.n6.trans hL.jl.n.symm
  have hnw := h.field.scr.nowrap
  have hQ0 : Q ≠ .infinity := (xyOf_inv hC (by have := hQp.inv; rw [hQp.one] at this; exact this) h1).2.2
  refine WP.mono_syms (vtab_ok hL.vl hV (by rw [en]; exact hp) hC hO hM3 hQ hQ0 hI (n := 7) (by decide) (by decide) hri (by rw [en]; exact hri')
    h.field.scr (hL.mod h.field.mod) (h.jacWinPt hL hp hQp)) fun t ⟨st, _, kt, Ut, kk, Et⟩ sy => ?_
  have ws (x : Nat) (hx : x ∈ srcU :: srcV :: winRo c.K) : wordsVal t.mem base x c.K.M.n = wordsVal s.mem base x c.K.M.n :=
    Ut.wordsVal (hL.live x hx).1 (by have := (hL.live x hx).2; omega)
  have xy (i : Nat) (h1' : 1 ≤ i) (h8 : i ≤ 8) := xyOf_inv hC (Et i h1' h8).2.2 h1
  refine ⟨⟨⟨⟨Weierstrass.X86_64.Inv.of_unch h.field st Ut (fun x hx => (hL.live x (by simp [hx])).2) (fun x hx => (hL.live x (by simp [hx])).1) hL.mo,
    fun a ha hb ho => (h.gen a ha hb ho).keep_of_mem sy kt.rd kt.wr fun z hz => Ut z fun w hw => by have := hL.sz w hw; omega,
    (ws _ (by simp)).trans h.u, (ws _ (by simp)).trans h.v, by rw [kt.rd, kt.wr]; exact h.gtab.1, h.gtab.2⟩,
    fun i h1' h8 => ⟨(xy i h1' h8).1, (xy i h1' h8).2.1⟩, kk⟩, fun i h1' h8 => ?_⟩, Ut⟩
  have e := xy i h1' h8
  have := (Et i h1' h8).2.2
  rw [e.1, e.2.1] at this
  exact this

/-- The scalars' digits. -/
theorem jprep_ok (hL : JWLay J c size srcU srcV V) (hP : JointPrepLayout c size srcU srcV) (hN : Lay c.K.M size (· ∈ nafSlots c.K))
    (hQp : JPt c E Q) {s : State} (h : JTb J c base T size srcU srcV u v Q row E s) :
    WP isa (Joint.prep c srcU srcV) s fun t => JDg J c base T size u v Q row E t ∧ Unch base (jointPrepRanges c) s.mem t.mem := by
  have hnw := h.field.scr.nowrap
  have hz := hL.vl.sz
  have ht := hL.jl.tbl
  refine WP.mono (jointMulPrep_ok hP hN h.field hQp.inv hQp.one hQp.zero h.gen h.u h.v) fun t ⟨it, wt, kt, ut⟩ => ?_
  have wv (d : Nat) (hd : J.tbl ≤ d) (hd' : d + 48 ≤ J.tbl + 1920) : wordsVal t.mem base d 6 = wordsVal s.mem base d 6 :=
    ut.wordsVal (fun w hw => by have := (hL.prep w hw).1; omega) (by omega)
  refine ⟨⟨⟨it, wt, by rw [kt.rd, kt.wr]; exact h.gtab.1, h.gtab.2⟩, fun i h1 h8 => ?_, fun i hi => ?_⟩, ut⟩
  · rw [wv _ (by omega) (by omega), wv _ (by omega) (by omega)]
    exact h.tab i h1 h8
  · rw [ut.word (fun w hw => by have := (hL.prep w hw).2; omega) (by omega)]
    exact h.kok i hi

/-- `R` as the accumulator in the vectors was. -/
structure JRes (c : Joint.Cfg) (base T : Addr) (size u v : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (E : Nat → Fe Cv) (acc : Acc3) (t : State) : Prop extends JIn c base T size u v Q row E t where
  lt : ∀ x ∈ [c.K.R.x, c.K.R.y, c.K.R.z], wordsVal t.mem base x c.K.M.n < Cv.p
  x : tmv Cv c.K.M.n base t c.K.R.x = (4 * (tr acc).1 : Fin p)
  y : tmv Cv c.K.M.n base t c.K.R.y = (8 * (tr acc).2.1 : Fin p)
  z : tmv Cv c.K.M.n base t c.K.R.z = (2 * (tr acc).2.2 : Fin p)

theorem jout_ok (hL : JWLay J c size srcU srcV V) (hp : UnitMod Cv.p (2 ^ (64 * c.K.M.n))) {acc : Acc3} {s : State} {j : Nat}
    (h : JInv J c base T size u v ri Q row (qTab Q) E j acc s) :
    WP isa (outR J (2 * (2 ^ (64 * c.K.M.n) * 2 ^ (64 * c.K.M.n)) % Cv.p)).inline s fun t => JRes c base T size u v Q row E acc t ∧
      Unch base (oW J) s.mem t.mem := by
  have en : J.M.n = c.K.M.n := hL.vl.n6.trans hL.jl.n.symm
  rw [← en]
  refine WP.mono_syms (outR_core hL.vl (by rw [en]; exact hp) h.rdy.scr (hL.mod h.core.field.mod) h.rdy.kok h.rdy.r10 h.acc.sl.h) fun t ⟨ft, _, lt, ex, ey, ez⟩ sy => ?_
  rw [en, hL.res] at lt ex ey ez
  exact ⟨⟨h.core.toJIn.unch hL.out ft.scr ft.keep.rd ft.keep.wr ft.unch sy, lt, ex, ey, ez⟩, ft.unch⟩

theorem jzero_ok (hL : JWLay J c size srcU srcV V) (hN : Lay c.K.M size (· ∈ nafSlots c.K))
    (hp : UnitMod Cv.p (2 ^ (64 * c.K.M.n))) {acc : Acc3} {s : State} (h : JRes c base T size u v Q row E acc s) :
    WP isa (.block (Jacobian.zeroTest c.K.M.n c.K.R.z)) s fun t => (JRes c base T size u v Q row E acc t ∧
      t.zf = some (decide (2 * (tr acc).2.2 = 0))) ∧ Unch base (oW J) s.mem t.mem := by
  have rs (x : Nat) (hx : x ∈ [c.K.R.x, c.K.R.y, c.K.R.z]) : x ∈ nafSlots c.K := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [nafSlots, winOther, List.mem_append, List.mem_cons]
    rcases hx with rfl | rfl | rfl <;> simp
  have i0 : Weierstrass.X86_64.Inv c.K.M base size Cv.p (· ∈ nafSlots c.K) [c.K.R.x, c.K.R.y, c.K.R.z] (tmv Cv c.K.M.n base s) s :=
    ⟨h.field.scr, h.field.mod, rs, h.lt, fun _ _ => rfl⟩
  refine WP.mono_syms (zeroField_ok hN hp i0 (a := c.K.R.z) (by simp)) fun t ⟨ez, ie, ke⟩ sy => ?_
  have U : Unch base (oW J) s.mem t.mem := fun x hx => ke.mem x (fun _ h => absurd h List.not_mem_nil) (by
    have := hx (J.M.tmp, 48) (by simp [oW])
    rw [hL.tmp, hL.jl.n]; dsimp only at this; omega)
  exact ⟨⟨⟨h.toJIn.unch hL.out ie.scr ke.rd ke.wr U sy, ie.lt, (ie.val _ (by simp)).trans h.x, (ie.val _ (by simp)).trans h.y,
    (ie.val _ (by simp)).trans h.z⟩, ez.trans (congrArg (fun z : Fin p => some (decide (z = 0))) h.z)⟩, U⟩

/-- `[u]G + [v]Q` in `R`. -/
structure JFin {C : Curve} (c : Joint.Cfg) (base : Addr) (size : Nat) (A : Point C) (t : State) : Prop where
  scr : Scr t base size
  x : wordsVal t.mem base c.K.R.x c.K.M.n < C.p
  z : wordsVal t.mem base c.K.R.z c.K.M.n < C.p
  point : InvJ C (tmv C c.K.M.n base t c.K.R.x) (tmv C c.K.M.n base t c.K.R.y) (tmv C c.K.M.n base t c.K.R.z) A

/-- What `jwindow` writes. -/
def jwWr (J : JacWinCfg) (c : Joint.Cfg) (V : List (Nat × Nat)) : List (Nat × Nat) :=
  (jwW J ++ V) ++ jointPrepRanges c ++ (RI, 64) :: lW ++ oW J ++
    ((jointInitWork c ++ jointWork c).map (·, 8 * c.K.M.n) ++ [(c.K.M.tmp, 8 * c.K.M.n)])

/-- `jwindow` with its calls inlined. -/
theorem jwindow_inline (J : JacWinCfg) (c : Joint.Cfg) (inv : Prog isa) (r2 ri u v : Nat) (win : Prog isa) :
    (jwindow J c inv r2 ri u v win).inline = .seq (vtab J 7 inv ri).inline (.seq (Joint.prep c u v)
      (.seq (.block (jinit c ri))
      (.seq (Code.loop (jstep J c addOrSet) .ne).inline (.seq (outR J r2).inline
        (.seq (.block (Jacobian.zeroTest c.K.M.n c.K.R.z)) (.ite .e win.inline (.block []))))))) := by
  rw [← jointPrep_inline (c := c)]; rfl

theorem jwindow_ok (hL : JWLay J c size srcU srcV V) (hV : VW J V IW) (hA : JointAddLayout c size) (hN : JointInitLayout c size)
    (hP : JointPrepLayout c size srcU srcV) (hp : UnitMod Cv.p (2 ^ (64 * c.K.M.n)))
    (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv) (h1 : (1 : Fe Cv) ≠ 0) (h2 : (2 : Fe Cv) ≠ 0) {inv double : Prog isa} (hri : ri < Cv.p)
    (hri' : toM Cv.p (2 ^ (64 * c.K.M.n)) ri = toM Cv.p (2 ^ (64 * c.K.M.n)) 1 * toM Cv.p (2 ^ (64 * c.K.M.n)) 1)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) (hrb : limbWords ri < 2 ^ (64 * 8))
    (hrl : ∀ i < 8, limbWords ri / 2 ^ (64 * i) % 2 ^ 64 = ri / 2 ^ (48 * i) % 2 ^ 48)
    (hd : JDblOk Cv c.dbl) (hD : JointDoubler c Cv size double) (hOne : c.K.one < Cv.p) (hOneVal : toM Cv.p (2 ^ (64 * c.K.M.n)) c.K.one = 1)
    (hG : onCurve Cv G = true) (hQ : onCurve Cv Q = true) (hZ : c.coZ = true → PrimeOrder Cv ∧ 17 ≤ Cv.n ∧ AM3 Cv)
    (hu : u < 2 ^ (64 * c.K.M.n)) (hv : v < 2 ^ (64 * c.K.M.n))
    (hQp : JPt c E Q) (hI : InvSpecJ J Cv base size inv IW) {s : State} (h : JSt c base T size srcU srcV u v row E s) :
    WP isa (jwindow J c inv (2 * (2 ^ (64 * c.K.M.n) * 2 ^ (64 * c.K.M.n)) % Cv.p) ri srcU srcV (Joint.window c double)).inline s fun t =>
      JFin c base size (add (mul u G) (mul v Q)) t ∧ Unch base (jwWr J c V) s.mem t.mem := by
  rw [jwindow_inline]
  refine WP.seq (WP.mono (jtab_ok hL hV hp hC hM3 hO h1 hri hri' hQ hQp hI h) fun a ⟨⟨ja, hT⟩, ua⟩ => ?_)
  refine WP.seq (WP.mono (jprep_ok hL hP hN.naf.lay hQp ja) fun b ⟨jb, ub⟩ => ?_)
  refine WP.seq (WP.mono (jinit_ok hL.jl hL.ri hL.tri hrb hrl jb.toJIn jb.tab jb.kok) fun d ⟨jd, ud⟩ => ?_)
  refine WP.seq (WP.mono (jloop_ok rfl hL.jl hri hrv jd) fun e ⟨je, ke⟩ => ?_)
  refine WP.seq (WP.mono (jout_ok hL hp je) fun f ⟨jf, uf⟩ => ?_)
  refine WP.seq (WP.mono (jzero_ok hL hN.naf.lay hp jf) fun g ⟨⟨jg, zg⟩, ug⟩ => ?_)
  have U : Unch base (jwWr J c V) s.mem g.mem := ((((((ua.trans ub).trans ud).trans ke.unch).trans uf).trans ug)).mono fun w hw => by
    simp only [jwWr, List.mem_append, List.mem_cons] at hw ⊢
    grind
  have hpt := accN_pt hC hM3 h2 row hL.jl.g9 hT hG hQ (B := 64 * c.K.M.n) (by rw [hL.jl.n]) hu hv 385 (Nat.le_refl _)
  rw [show 385 - 385 = 0 from rfl, jointPoint_zero (gw := 9)] at hpt
  generalize accN c row (qTab Q) u v 385 = acc at jg zg hpt
  refine WP.ite _ zg (fun _ => ?_) (fun hz => ?_)
  · refine WP.mono (jointMulWindow_ok hA hN hp hC hd hD hOne hOneVal hG hQ hZ hu hv (jg.field.to_tmv (C := Cv)) jg.input) fun t ⟨kt, ct, _⟩ => ?_
    refine ⟨⟨ct.field.scr, ct.field.lt _ (jointLive_R c _ (by simp [jacCoords])), ct.field.lt _ (jointLive_R c _ (by simp [jacCoords])), ct.point⟩,
      (U.trans kt.unch).mono fun w hw => by
        simp only [jwWr, List.mem_append, List.mem_cons] at hw ⊢
        grind⟩
  · refine WP.block_nil ⟨⟨jg.field.scr, jg.lt _ (by simp), jg.lt _ (by simp), ?_⟩, U⟩
    have hz' := of_decide_eq_false hz
    cases acc with
    | none => exact absurd (show (2 : Fe Cv) * 0 = 0 by grind) hz'
    | some a =>
      have hi : InvJ Cv a.1 a.2.1 a.2.2 (add (mul u G) (mul v Q)) := hpt.resolve_left fun h0 =>
        hz' ((congrArg (fun z : Fin p => 2 * z) h0).trans (show (2 : Fe Cv) * 0 = 0 by grind))
      have := InvJ2 hC h2 hi
      have ex := jg.x
      have ey := jg.y
      have ez := jg.z
      show InvJ Cv _ _ _ _
      exact (congr (congr (congrArg (InvJ Cv) ex) ey) ez ▸ this)

end

/-! ## Timing -/

/-- The taint checks of the code's parts. -/
structure JChecks (J : JacWinCfg) (c : Joint.Cfg) (inv : Prog isa) (r2 ri : Nat) : Prop where
  tab : RegCT [.rdi] (vtab J 7 inv ri).inline
  init : RegCT [.rdi] (.block (jinit c ri))
  head : RegCT [.rdi, .r10, .rbx] (.seq (.block [.alu .sub .rbx (.imm 1)]) dbl.inline)
  qRead : RegCT [.rdi, .rbx] (.block (Naf.digitRead c.K))
  qBody : RegCT [.rdi, .r10, .r8, .r15] (.seq (.block (signMag 8 ++ qAddr J ++ limbsV ++ saveE)) addOrSet.inline)
  gRead : RegCT [.rdi, .rbx] (.block (Joint.fixedRead c))
  gBody : ConstantTime isa (fun _ => True) (X86_64.Taint.AgreeS [c.tsym] (Taint.ofRegs [.rdi, .r10, .r8, .r15]))
    (.seq (.block (signMag 16 ++ Joint.fixedAddress c.K.M.n c.tsym ++ limbsV ++
      (List.range 8).map fun i => .evBroadcastLoad (v (8 + i)) (sc (RI + 8 * i)))) (.seq mul4.inline (.seq (.block saveE) addOrSet.inline)))
  test : RegCT [.rbx] (.block [.alu .test .rbx (.reg .rbx)])
  out : RegCT [.rdi, .r10] (outR J r2).inline
  zero : RegCT [.rdi] (.block (Jacobian.zeroTest c.K.M.n c.K.R.z))

/-- A part of the code: constant time from registers that agree, where each run leaves `F`. -/
theorem rel_stage {rs : List Reg} {c : Prog isa} (hc : RegCT rs c) {I F : State → Prop}
    (hr : ∀ s t, I s → I t → ∀ r ∈ rs, s.gpr r = t.gpr r) (hw : ∀ s, I s → WP isa c s F) :
    RelCT isa (fun s t => I s ∧ I t) c (fun s t => F s ∧ F t) :=
  (RelCT.wp (Q := fun _ _ => True) (fun _ _ _ _ _ _ h es et => ⟨hc _ _ _ _ _ _ trivial trivial (Taint.agree_ofRegs (hr _ _ h.1 h.2)) es et, trivial⟩)
    (fun s t h => ⟨hw s h.1, hw t h.2⟩)).mono (fun _ _ h => h) (fun _ _ h => h.2)

section
variable {J : JacWinCfg} {c : Joint.Cfg} {base T : Addr} {size u v ri srcU srcV : Nat} {G Q : Point Cv} {V IW : List (Nat × Nat)}
  {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv} {Tq : Nat → Fin p × Fin p} {inv : Prog isa} {r2 : Nat}

/-- The registers the loop's code reads through or branches on are the same in two runs. -/
theorem JInv.regs {j : Nat} {acc : Acc3} {s t : State}
    (hs : JInv J c base T size u v ri Q row Tq E j acc s) (ht : JInv J c base T size u v ri Q row Tq E j acc t) :
    ∀ r ∈ [Reg.rdi, .r10, .r15, .rbx], s.gpr r = t.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hs.rdy.scr.rdi.trans ht.rdy.scr.rdi.symm
  · exact hs.rdy.r10.trans ht.rdy.r10.symm
  · exact hs.acc.r15.trans ht.acc.r15.symm
  · exact hs.rbx.trans ht.rbx.symm

/-- The state after a digit is read: `r8` and the flag are the same in two runs. -/
def JRd (J : JacWinCfg) (c : Joint.Cfg) (base T : Addr) (size u v ri : Nat) {G : Point Cv} (Q : Point Cv)
    (row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)) (Tq : Nat → Fin p × Fin p) (E : Nat → Fe Cv) (j : Nat) (acc : Acc3)
    (x : BitVec 64) (z : Bool) (t : State) : Prop :=
  JInv J c base T size u v ri Q row Tq E j acc t ∧ t.gpr .r8 = x ∧ t.zf = some z

theorem jqRead_ok (hL : JLay J c size) {j : Nat} (hj : j < 385) {acc : Acc3} {s : State} (h : JInv J c base T size u v ri Q row Tq E j acc s) :
    WP isa (.block (Naf.digitRead c.K)) s
      (JRd J c base T size u v ri Q row Tq E j acc ((FastNaf.byte 5 v j).setWidth 64) (decide (FastNaf.byte 5 v j = 0))) := by
  have hn := hL.n
  have hbytes : c.K.bits + j < size := by
    have := (hL.bits (c.K.bits, 64 * c.K.M.n + 1) (by simp)).2
    rw [hn] at this; dsimp only at this; omega
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk rfl (nafRead_ok h.rdy.scr hbytes h.rbx (h.core.input.peer j (by rw [hn]; omega)))) fun a ⟨⟨a8, az, ka⟩, av⟩ sa => ?_
  exact ⟨h.lk hL (LK.regs (Keeps.regs ka) ka.2.1) (by decide) sa (h.acc.vk av ka.2.1 (Keeps.regs ka) (by decide)) ((ka.1 .rbx (by decide)).trans h.rbx), a8, az⟩

theorem jgRead_ok (hL : JLay J c size) {j : Nat} (hj : j < 385) {acc : Acc3} {s : State} (h : JInv J c base T size u v ri Q row Tq E j acc s) :
    WP isa (.block (Joint.fixedRead c)) s
      (JRd J c base T size u v ri Q row Tq E j acc ((FastNaf.word u j).setWidth 64) (decide (FastNaf.magnitude 9 u j = 0))) := by
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk (by rw [Joint.fixedRead, ite_eq_left hL.g9]; rfl) (gRead_ok hL h.rdy.scr h.core hj h.rbx)) fun a ⟨⟨a8, az, ka⟩, av⟩ sa => ?_
  exact ⟨h.lk hL (LK.regs (Keeps.regs ka) ka.2.1) (by decide) sa (h.acc.vk av ka.2.1 (Keeps.regs ka) (by decide)) ((ka.1 .rbx (by decide)).trans h.rbx), a8, az⟩

theorem JRd.regs {j : Nat} {acc : Acc3} {x : BitVec 64} {z : Bool} {s t : State}
    (hs : JRd J c base T size u v ri Q row Tq E j acc x z s) (ht : JRd J c base T size u v ri Q row Tq E j acc x z t) :
    ∀ r ∈ [Reg.rdi, .r10, .r8, .r15], s.gpr r = t.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hs.1.regs ht.1 _ (by simp)
  · exact hs.1.regs ht.1 _ (by simp)
  · exact hs.2.1.trans ht.2.1.symm
  · exact hs.1.regs ht.1 _ (by simp)

/-- A digit of `Q`'s scalar, in two runs. -/
theorem jq_relCT (hk : JChecks J c inv r2 ri) (hL : JLay J c size) {j : Nat} (hj : j < 385) {acc : Acc3} :
    RelCT isa (fun s t => JInv J c base T size u v ri Q row Tq E j acc s ∧ JInv J c base T size u v ri Q row Tq E j acc t)
      (qPass J c addOrSet).inline (fun s t => JInv J c base T size u v ri Q row Tq E j (qNext Tq v j acc) s ∧
        JInv J c base T size u v ri Q row Tq E j (qNext Tq v j acc) t) := by
  have tr : RelCT isa (fun s t => JInv J c base T size u v ri Q row Tq E j acc s ∧ JInv J c base T size u v ri Q row Tq E j acc t)
      (qPass J c addOrSet).inline (fun _ _ => True) := by
    refine RelCT.seq (rel_stage hk.qRead (fun s t hs ht r hr => hs.regs ht r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp)) (fun s h => jqRead_ok hL hj h)) ?_
    refine RelCT.ite (fun s t h => ?_) (RelCT.block_nil fun _ _ _ => trivial) ?_
    · show s.zf = t.zf
      exact h.1.2.2.trans h.2.2.2.symm
    · exact fun s t _ _ _ _ h es et => ⟨hk.qBody _ _ _ _ _ _ trivial trivial (Taint.agree_ofRegs (h.1.1.regs h.1.2)) es et, trivial⟩
  have w (s : State) (h : JInv J c base T size u v ri Q row Tq E j acc s) :
      WP isa (qPass J c addOrSet).inline s (JInv J c base T size u v ri Q row Tq E j (qNext Tq v j acc)) :=
    WP.mono_syms (qPass_ok rfl hL h.rdy h.core hj h.rbx h.acc) fun d ⟨ld, Ad⟩ sd =>
      h.lk hL ld (by decide) sd Ad ((ld.keep.gpr .rbx (by decide)).trans h.rbx)
  exact (tr.wp (fun s t h => ⟨w s h.1, w t h.2⟩)).mono (fun _ _ h => h) (fun _ _ h => h.2)

theorem JInv.tsym {j : Nat} {acc : Acc3} {s : State} (hs : JInv J c base T size u v ri Q row Tq E j acc s) : s.syms c.tsym = T :=
  (hs.core.input.external 1 (Nat.le_refl 1) (by unfold jointGTop; split <;> omega) (by decide)).symbol

/-- A digit of the generator's scalar, in two runs. -/
theorem jg_relCT (hk : JChecks J c inv r2 ri) (hL : JLay J c size) (hri : ri < p)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) {j : Nat} (hj : j < 385) {acc : Acc3} :
    RelCT isa (fun s t => JInv J c base T size u v ri Q row Tq E j acc s ∧ JInv J c base T size u v ri Q row Tq E j acc t)
      (gPass c addOrSet).inline (fun s t => JInv J c base T size u v ri Q row Tq E j (gNext c row u j acc) s ∧
        JInv J c base T size u v ri Q row Tq E j (gNext c row u j acc) t) := by
  have tr : RelCT isa (fun s t => JInv J c base T size u v ri Q row Tq E j acc s ∧ JInv J c base T size u v ri Q row Tq E j acc t)
      (gPass c addOrSet).inline (fun _ _ => True) := by
    refine RelCT.seq (rel_stage hk.gRead (fun s t hs ht r hr => hs.regs ht r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp)) (fun s h => jgRead_ok hL hj h)) ?_
    refine RelCT.ite (fun s t h => ?_) (RelCT.block_nil fun _ _ _ => trivial) ?_
    · show s.zf = t.zf
      exact h.1.2.2.trans h.2.2.2.symm
    · refine fun s t _ _ _ _ h es et => ⟨hk.gBody _ _ _ _ _ _ trivial trivial ⟨Taint.agree_ofRegs (h.1.1.regs h.1.2), fun n hn => ?_⟩ es et, trivial⟩
      rw [List.mem_singleton] at hn; subst hn
      exact h.1.1.1.tsym.trans h.1.2.1.tsym.symm
  have w (s : State) (h : JInv J c base T size u v ri Q row Tq E j acc s) :
      WP isa (gPass c addOrSet).inline s (JInv J c base T size u v ri Q row Tq E j (gNext c row u j acc)) :=
    WP.mono_syms (gPass_ok rfl hL hri hrv h.rdy h.core hj h.rbx h.acc) fun d ⟨ld, Ad⟩ sd =>
      h.lk hL ld (by decide) sd Ad ((ld.keep.gpr .rbx (by decide)).trans h.rbx)
  exact (tr.wp (fun s t h => ⟨w s h.1, w t h.2⟩)).mono (fun _ _ h => h) (fun _ _ h => h.2)

/-- The accumulator's doubling, with the counter. -/
theorem jhead_ok (hL : JLay J c size) {j : Nat} (hj : j < 385) {acc : Acc3} {s : State}
    (h : JInv J c base T size u v ri Q row Tq E (j + 1) acc s) :
    WP isa (.seq (.block [.alu .sub .rbx (.imm 1)]) dbl.inline) s (JInv J c base T size u v ri Q row Tq E j (accDbl acc)) := by
  have hz := hL.sz
  apply WP.seq
  refine WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk rfl (decRbx_ok s (by omega) (by omega) h.rbx)) fun a ⟨⟨ab, ka⟩, av⟩ sa => ?_
  have ia := h.lk hL (LK.regs (Keeps.regs ka) ka.2.1) (by decide) sa (h.acc.vk av ka.2.1 (Keeps.regs ka) (by decide)) ab
  exact WP.mono_syms (accDbl_ok (by omega) ia.rdy ia.acc) fun b ⟨lb, Ab⟩ sb => ia.lk hL lb (by simp) sb Ab ((lb.keep.gpr .rbx (by simp)).trans ab)

/-- The test of the counter. -/
theorem jtest_ok (hL : JLay J c size) {j : Nat} (hj : j < 385) {acc : Acc3} {s : State} (h : JInv J c base T size u v ri Q row Tq E j acc s) :
    WP isa (.block [.alu .test .rbx (.reg .rbx)]) s fun t => JInv J c base T size u v ri Q row Tq E j acc t ∧ t.zf = some (decide (j = 0)) :=
  WP.mono_syms (VG.Proof.Fe48.X86_64.P384.vk rfl (testRbx_ok s (by omega) h.rbx)) fun _ ⟨⟨fz, kf⟩, fv⟩ sf =>
    ⟨h.lk hL (LK.regs (Keeps.regs kf) kf.2.1) (by simp) sf (h.acc.vk fv kf.2.1 (Keeps.regs kf) (by simp)) ((kf.1 .rbx (by simp)).trans h.rbx), fz⟩

/-- A digit of each scalar, in two runs. -/
theorem jstep_relCT (hk : JChecks J c inv r2 ri) (hL : JLay J c size) (hri : ri < p)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) {j : Nat} (hj : j < 385) {acc : Acc3} :
    RelCT isa (fun s t => JInv J c base T size u v ri Q row Tq E (j + 1) acc s ∧ JInv J c base T size u v ri Q row Tq E (j + 1) acc t)
      (jstep J c addOrSet).inline
      (fun s t => (JInv J c base T size u v ri Q row Tq E j (stepAcc c row Tq u v j acc) s ∧ s.zf = some (decide (j = 0))) ∧
        JInv J c base T size u v ri Q row Tq E j (stepAcc c row Tq u v j acc) t ∧ t.zf = some (decide (j = 0))) := by
  show RelCT isa _ (.seq (.block [.alu .sub .rbx (.imm 1)]) (.seq dbl.inline (.seq (qPass J c addOrSet).inline
    (.seq (gPass c addOrSet).inline (.block [.alu .test .rbx (.reg .rbx)]))))) _
  apply RelCT.assoc
  refine RelCT.seq (rel_stage hk.head (fun s t hs ht r hr => hs.regs ht r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl <;> simp)) (fun s h => jhead_ok hL hj h)) ?_
  refine RelCT.seq (jq_relCT hk hL hj) ?_
  refine RelCT.seq (jg_relCT hk hL hri hrv hj) ?_
  exact rel_stage hk.test (fun s t hs ht r hr => hs.regs ht r (by
    rw [List.mem_singleton] at hr; subst hr; simp)) (fun s h => jtest_ok hL hj h)

/-- The loop over the digits, in two runs. -/
theorem jloop_relCT (hk : JChecks J c inv r2 ri) (hL : JLay J c size) (hri : ri < p)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) :
    RelCT isa (fun s t => JInv J c base T size u v ri Q row Tq E 385 none s ∧ JInv J c base T size u v ri Q row Tq E 385 none t)
      (Code.loop (jstep J c addOrSet) .ne).inline
      (fun s t => JInv J c base T size u v ri Q row Tq E 0 (accN c row Tq u v 385) s ∧
        JInv J c base T size u v ri Q row Tq E 0 (accN c row Tq u v 385) t) := by
  let R := fun (j : Nat) (s t : State) => JInv J c base T size u v ri Q row Tq E j (accN c row Tq u v (385 - j)) s ∧
    JInv J c base T size u v ri Q row Tq E j (accN c row Tq u v (385 - j)) t
  let I := fun (j : Nat) (s t : State) => 1 ≤ j ∧ j ≤ 385 ∧ R j s t
  have hs : ∀ j, RelCT isa (I j) (jstep J c addOrSet).inline (fun s t =>
      eval .ne s = eval .ne t ∧ (eval .ne s = some false → R 0 s t) ∧
      (eval .ne s = some true → ∃ n < j, I n s t)) := by
    intro j
    by_cases hj : 1 ≤ j
    · by_cases hb : j ≤ 385
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have ea : accN c row Tq u v (385 - i) = stepAcc c row Tq u v i (accN c row Tq u v (385 - (i + 1))) := by
          rw [show 385 - i = (385 - (i + 1)) + 1 by omega, accN, show 384 - (385 - (i + 1)) = i by omega]
        refine (jstep_relCT hk hL hri hrv (j := i) (by omega) (acc := accN c row Tq u v (385 - (i + 1)))).mono
          (P' := I (i + 1)) (fun _ _ h => h.2.2) ?_
        intro s t ⟨⟨is, sz⟩, it, tz⟩
        have se : eval .ne s = some (!decide (i = 0)) := by change s.zf.map (!·) = _; rw [sz]; rfl
        have te : eval .ne t = some (!decide (i = 0)) := by change t.zf.map (!·) = _; rw [tz]; rfl
        have hp : R i s t := by
          show JInv J c base T size u v ri Q row Tq E i (accN c row Tq u v (385 - i)) s ∧ _
          rw [ea]; exact ⟨is, it⟩
        refine ⟨se.trans te.symm, ?_, ?_⟩
        · intro he'
          have hz : i = 0 := by
            by_contra hz
            simp only [se, hz, decide_false, Bool.not_false] at he'
            cases he'
          exact hz ▸ hp
        · intro he'
          have hz : i ≠ 0 := by
            intro hz
            simp only [se, hz, decide_true, Bool.not_true] at he'
            cases he'
          exact ⟨i, by omega, by omega, by omega, hp⟩
      · exact RelCT.of_false (fun _ _ h => hb h.2.1)
    · exact RelCT.of_false (fun _ _ h => hj h.1)
  exact (RelCT.loop I hs 385).mono (fun _ _ h => ⟨by decide, by decide, h⟩) (fun _ _ h => h)

/-- `jwindow`, in two runs from the same scalars and point. -/
theorem jwindow_relCT (hL : JWLay J c size srcU srcV V) (hV : VW J V IW) (hA : JointAddLayout c size) (hN : JointInitLayout c size)
    (hP : JointPrepLayout c size srcU srcV) (hp : UnitMod Cv.p (2 ^ (64 * c.K.M.n)))
    (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv) (h1 : (1 : Fe Cv) ≠ 0) {inv double : Prog isa} (hri : ri < Cv.p)
    (hri' : toM Cv.p (2 ^ (64 * c.K.M.n)) ri = toM Cv.p (2 ^ (64 * c.K.M.n)) 1 * toM Cv.p (2 ^ (64 * c.K.M.n)) 1)
    (hrv : Fin.ofNat p ri = rinv p (2 ^ (64 * c.K.M.n))) (hrb : limbWords ri < 2 ^ (64 * 8))
    (hrl : ∀ i < 8, limbWords ri / 2 ^ (64 * i) % 2 ^ 64 = ri / 2 ^ (48 * i) % 2 ^ 48)
    (hd : JDblOk Cv c.dbl) (hD : JointDoubler c Cv size double) (hOne : c.K.one < Cv.p) (hOneVal : toM Cv.p (2 ^ (64 * c.K.M.n)) c.K.one = 1)
    (hG : onCurve Cv G = true) (hQ : onCurve Cv Q = true) (hZ : c.coZ = true → PrimeOrder Cv ∧ 17 ≤ Cv.n ∧ AM3 Cv)
    (hu : u < 2 ^ (64 * c.K.M.n)) (hv : v < 2 ^ (64 * c.K.M.n))
    (hk : JChecks J c inv (2 * (2 ^ (64 * c.K.M.n) * 2 ^ (64 * c.K.M.n)) % Cv.p) ri)
    (hcG : JointPrepGChecks c srcU) (hcQ : JointPrepQChecks c srcV)
    (hc : JointCachedChecks c) (hf : JointFixedChecks c) (ht : JointTableChecks c)
    (hcache : ScratchCT (Joint.cacheCode c).inline) (hseed : ScratchCT (.block (Jacobian.infinity c.K c.K.R)))
    (hctr : ScratchCT (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (Joint.top c)))]))
    (hQp : JPt c E Q) (hI : InvSpecJ J Cv base size inv IW) :
    RelCT isa (fun s t => JSt c base T size srcU srcV u v row E s ∧ JSt c base T size srcU srcV u v row E t)
      (jwindow J c inv (2 * (2 ^ (64 * c.K.M.n) * 2 ^ (64 * c.K.M.n)) % Cv.p) ri srcU srcV (Joint.window c double)).inline
      (fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base) := by
  rw [jwindow_inline]
  have d1 {I : State → Prop} (hi : ∀ s, I s → Scr s base size) (s t : State) (hs : I s) (ht : I t) : ∀ r ∈ [Reg.rdi], s.gpr r = t.gpr r := by
    intro r hr; rw [List.mem_singleton] at hr; subst hr
    exact (hi s hs).rdi.trans (hi t ht).rdi.symm
  refine RelCT.seq (rel_stage hk.tab (d1 fun _ h => h.field.scr)
    (fun s h => WP.mono (jtab_ok hL hV hp hC hM3 hO h1 hri hri' hQ hQp hI h) fun _ x => x.1.1)) ?_
  refine RelCT.seq (R := fun s t => JDg J c base T size u v Q row E s ∧ JDg J c base T size u v Q row E t) ?_ ?_
  · exact (((jointMulPrep_relCT (u := u) (v := v) (row := row) (T := T) hP hN.naf.lay hQp.inv hQp.one hQp.zero hcG hcQ).mono
      (P' := fun s t => JTb J c base T size srcU srcV u v Q row E s ∧ JTb J c base T size srcU srcV u v Q row E t)
      (fun s t h => ⟨⟨h.1.field, h.2.field⟩, h.1.gen, h.2.gen, h.1.u, h.1.v, h.2.u, h.2.v⟩) (fun _ _ h => h)).wp
      (fun s t h => ⟨WP.mono (jprep_ok hL hP hN.naf.lay hQp h.1) fun _ x => x.1, WP.mono (jprep_ok hL hP hN.naf.lay hQp h.2) fun _ x => x.1⟩)).mono
      (fun _ _ h => h) (fun _ _ h => h.2)
  refine RelCT.seq (rel_stage hk.init (d1 fun _ h => h.field.scr)
    (fun s h => WP.mono (jinit_ok hL.jl hL.ri hL.tri hrb hrl h.toJIn h.tab h.kok) fun _ x => x.1)) ?_
  refine RelCT.seq (jloop_relCT hk hL.jl hri hrv) ?_
  refine RelCT.seq (rel_stage hk.out (fun s t hs ht r hr => hs.regs ht r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl <;> simp)) (fun s h => WP.mono (jout_ok hL hp h) fun _ x => x.1)) ?_
  refine RelCT.seq (rel_stage hk.zero (d1 fun _ h => h.field.scr) (fun s h => WP.mono (jzero_ok hL hN.naf.lay hp h) fun _ x => x.1)) ?_
  refine RelCT.ite (fun s t h => ?_) ?_ ?_
  · show s.zf = t.zf
    exact h.1.2.trans h.2.2.symm
  · exact (jointMulWindow_relCT (base := base) (T := T) (row := row) (E := E) hA hN hp hC hd hD hOne hOneVal
      hG hQ hZ hc hf ht hcache hseed hctr hu hv).mono (fun s t h => ⟨⟨h.1.1.1.field, h.1.2.1.field⟩, h.1.1.1.input, h.1.2.1.input⟩)
      (fun s t h => ⟨h.2.1.field.scr.rdi, h.2.2.1.field.scr.rdi⟩)
  · exact RelCT.block_nil fun s t h => ⟨h.1.1.1.field.scr.rdi, h.1.2.1.field.scr.rdi⟩

end

end VG.Proof.Fe48.X86_64.P384
