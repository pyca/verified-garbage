module

public import VerifiedGarbage.Impl.MlKem.X86_64.Frag
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.X86_64.Round

/-!
# ML-KEM-768 on x86-64: moves, byte stores and copies

The address of a pointer (`pa`), and what `setB`, `setW` and `copy` do.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.Sha3 (bytesAt)

/-- The address of the pointer `p` in `s`. -/
abbrev pa (s : State) (p : Ptr) : Addr := s.gpr p.1 + BitVec.ofNat 64 p.2

theorem sw_ofNat {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_setWidth64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega_using [h])]

/-- A byte of a range. -/
theorem inRegions_byte {rs : List Region} {a : Addr} {n k : Nat} (h : InRegions rs a n) (hk : k < n)
    (hn : n < 2 ^ 64) : InRegions rs (a + BitVec.ofNat 64 k) 1 := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, hr, hc.byte (by rw [Mem.sub_ofNat_toNat a (by omega_using [hk, hn])]; exact hk)⟩

/-! ## A byte -/

theorem b8_ofNat {v : Nat} (_hv : v < 256) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 v)) = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_using []

theorem setB_ok (p : Ptr) (v : Nat) (hr : p.1 ≠ .rax) (hv : v < 256) (s : State)
    (hw : InRegions s.wr (pa s p) 1) :
    WP isa (.block (setB p v)) s fun s' =>
      s'.mem = s.mem.writeW (pa s p) (BitVec.ofNat 8 v) ∧ Keep [.rax] s s' := by
  unfold setB
  rcases loadImm_cases .rax (BitVec.ofNat 32 v) with h | ⟨z, h⟩ <;> rw [h] <;> refine WP.keep [.rax] ?_ (by rfl)
  · xrun [hw, hr, b8_ofNat hv]
  · rw [← b8_ofNat hv, z]
    xrun [hw, hr, BitVec.xor_self]

theorem setW_ok (p : Ptr) (v : Nat) (hr : p.1 ≠ .rax) (hv : v < 2 ^ 31) (s : State)
    (hw : InRegions s.wr (pa s p) 8) :
    WP isa (.block (setW p v)) s fun s' => s'.mem = s.mem.writeW (pa s p) (BitVec.ofNat 64 v) ∧ Keep [.rax] s s' := by
  unfold setW
  rw [← sw_ofNat (show v < 2 ^ 32 by omega_using [hv])]
  rcases loadImm_cases .rax (BitVec.ofNat 32 v) with h | ⟨z, h⟩ <;> rw [h] <;> refine WP.keep [.rax] ?_ (by rfl)
  · xrun [hw, hr]
  · rw [z]
    xrun [hw, hr, BitVec.xor_self]

/-! ## A copy -/

theorem b8b (x : Byte) : BitVec.setWidth 8 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega_using []

/-- Byte `j` of eight bytes at `p + e` copied from `q + e`, for `e ≤ j < e + 8`. -/
theorem copy8_in (m : Mem) (p q : Addr) {e j : Nat} (h₁ : e ≤ j) (h₂ : j < e + 8) :
    (m.writeW (p + BitVec.ofNat 64 e) (m.readW (q + BitVec.ofNat 64 e) 64)) (p + BitVec.ofNat 64 j) =
      m (q + BitVec.ofNat 64 j) := by
  have ej : ∀ r : Addr, r + BitVec.ofNat 64 j = r + BitVec.ofNat 64 e + BitVec.ofNat 64 (j - e) := fun r => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show e + (j - e) = j by omega_using [h₁]]
  rw [ej p, writeW_byte _ _ _ (show 8 * (j - e + 1) ≤ 64 by omega_using [h₂]) (by decide), byte_readW _ _ (by omega_using [h₂]), ← ej q]

theorem copyWord_ok (d r : Reg) (od os : Nat) (hd : d ≠ .rax) (s : State)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr r + BitVec.ofNat 64 os) 8)
    (h1 : InRegions s.wr (s.gpr d + BitVec.ofNat 64 od) 8) :
    WP isa (.block [.mov .rax (.mem (at_ r os)), .store (at_ d od) .rax]) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr d + BitVec.ofNat 64 od) (s.mem.readW (s.gpr r + BitVec.ofNat 64 os) 64) ∧
      Keep [.rax] s s' := by
  refine WP.keep _ ?_ (by rfl)
  xrun [h0, h1, hd]

/-- What copying the first `n` of `N` bytes from `q` to `p` has done to the memory. -/
structure Copied (p q : Addr) (N n : Nat) (m m' : Mem) : Prop where
  frame : Frame [⟨p, N⟩] m m'
  bytes : ∀ j < n, m' (p + BitVec.ofNat 64 j) = m (q + BitVec.ofNat 64 j)

/-- Eight more bytes. -/
theorem Copied.step {p q : Addr} {N n : Nat} {m m' : Mem} (h : Copied p q N n m m') (hn : n + 8 ≤ N) (hN : N < 2 ^ 31)
    (hdj : Region.Disjoint ⟨q, N⟩ ⟨p, N⟩) :
    Copied p q N (n + 8) m (m'.writeW (p + BitVec.ofNat 64 n) (m'.readW (q + BitVec.ofNat 64 n) 64)) := by
  refine ⟨h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hn (by omega_using [hN, hn])), fun j hj => ?_⟩
  by_cases e : n ≤ j
  · rw [copy8_in _ _ _ e hj]
    exact h.frame.bytes (R := ⟨q, N⟩) (by simpa using hdj) (show N ≤ 2 ^ 64 by omega_using [hN]) (show j < N by omega_using [hj, hn])
  · have hj' : j < n := by omega_using [e]
    have := readW_writeW_off m' p (m'.readW (q + BitVec.ofNat 64 n) 64)
      (d := j) (e := n) (n := 1) (by omega_using [hN, hn, hj]) (by omega_using [hN, hn]) (by omega_using [e])
    rw [Nat.mul_one, readW_8, readW_8] at this
    rw [this, h.bytes j hj']

/-- `copyWords`, of `m` words after the first `n` bytes. -/
theorem copyWords_ok (dst src : Ptr) (hda : dst.1 ≠ .rax) (hsa : src.1 ≠ .rax) {p q : Addr} {N n : Nat} {m₀ : Mem}
    (hN : N < 2 ^ 31) (hdj : Region.Disjoint ⟨q, N⟩ ⟨p, N⟩) (m : Nat) (hm : n + 8 * m ≤ N) (s : State) (hp : pa s dst = p + BitVec.ofNat 64 n) (hq : pa s src = q + BitVec.ofNat 64 n)
    (hrd : InRegions (s.rd ++ s.wr) q N) (hwr : InRegions s.wr p N) (h : Copied p q N n m₀ s.mem) :
    WP isa (.block (copyWords dst src m)) s fun s' => Copied p q N (n + 8 * m) m₀ s'.mem ∧ Keep [.rax] s s' := by
  induction m with
  | zero => exact WP.block_nil_iff.mpr ⟨h, Keep.refl _ _⟩
  | succ m ih =>
    unfold copyWords
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega_using [hm])) fun s1 ⟨h1, k1⟩ => ?_
    have e : ∀ (r : Ptr) (x : Addr), r.1 ≠ .rax → pa s r = x + BitVec.ofNat 64 n →
        s1.gpr r.1 + BitVec.ofNat 64 (r.2 + 8 * m) = x + BitVec.ofNat 64 (n + 8 * m) := fun r x hr hx => by
      rw [k1.gpr (by simpa using hr), BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact congrArg (· + BitVec.ofNat 64 (8 * m)) hx
    have sub : ∀ {rs : List Region} {x : Addr}, InRegions rs x N → InRegions rs (x + BitVec.ofNat 64 (n + 8 * m)) 8 :=
      fun ⟨r, hr, hc⟩ => ⟨r, hr, CallLay.contains_trans hc (by omega_using [hm]) (by omega_using [hN])⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (copyWord_ok dst.1 src.1 _ _ hda s1
      (by rw [e src q hsa hq, k1.2.1, k1.2.2]; exact sub hrd) (by rw [e dst p hda hp, k1.2.2]; exact sub hwr))
      fun s2 ⟨h2, k2⟩ => ⟨?_, (k1.trans k2).mono (by decide)⟩
    rw [h2, e src q hsa hq, e dst p hda hp]
    exact h1.step (by omega_using [hm]) hN hdj

theorem copyNext_ok {l : Nat} (hl : l < 2 ^ 31) (s : State) :
    WP isa (.block [.alu .add .rdi (.imm (BitVec.ofNat 32 l)), .alu .add .rsi (.imm (BitVec.ofNat 32 l)),
      .alu .sub .rcx (.imm 1)]) s fun s' =>
      (s'.mem = s.mem ∧ s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 l ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 l ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) ∧ Keep [.rdi, .rsi, .rcx] s s' := by
  refine WP.keep _ ?_ (by rfl)
  xrun [sx_ofNat hl]

/-- What `copyLen` gives. -/
theorem copyLen_spec {n : Nat} (hn0 : 0 < n) (h8 : n % 8 = 0) :
    copyLen n / 8 * 8 = copyLen n ∧ copyLen n * (n / copyLen n) = n ∧ 0 < copyLen n ∧ copyLen n ≤ 32 ∧ 0 < n / copyLen n := by
  unfold copyLen
  split
  · rename_i h
    have := h.2
    omega_using [hn0, this]
  · omega_using [hn0, h8]

theorem copy_ok (dst src : Ptr) (n : Nat) (hn0 : 0 < n) (h8 : n % 8 = 0) (hn : n < 2 ^ 31) (hd : dst.2 < 2 ^ 31)
    (hs : src.2 < 2 ^ 31) (hsr : src.1 ≠ .rdi) (s : State)
    (hrd : InRegions (s.rd ++ s.wr) (pa s src) n) (hwr : InRegions s.wr (pa s dst) n)
    (hdj : Region.Disjoint ⟨pa s src, n⟩ ⟨pa s dst, n⟩) :
    WP isa (copy dst src n) s fun s' =>
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
        Keep [.rax, .rcx, .rsi, .rdi] s s' := by
  unfold copy lea
  obtain ⟨h1, h2, h3, h4, h5⟩ := copyLen_spec hn0 h8
  generalize copyLen n = l at h1 h2 h3 h4 h5 ⊢
  have hN : n / l < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  refine WP.seq (WP.mono (WP.keep [.rdi, .rsi, .rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = pa s dst ∧
      s'.gpr .rsi = pa s src ∧ s'.gpr .rcx = BitVec.ofNat 64 (n / l))
    (by xrun [sx_ofNat hd, sx_ofNat hs, hsr, List.cons_append, List.nil_append,
      sw_ofNat (show n / l < 2 ^ 32 by omega_using [hN])])
    (by rfl)) fun s1 ⟨⟨hm1, hdi1, hsi1, hcx1⟩, k1⟩ => ?_)
  have base : ∀ (t : State) (r : Reg) (x : Addr), t.gpr r = x → pa t (r, 0) = x := fun t r x h => h ▸ BitVec.add_zero _
  refine wp_countdown (cnt := .rcx) (N := n / l) (by omega_using [hN]) h5 (fun k s' =>
      s'.gpr .rdi = pa s dst + BitVec.ofNat 64 (l * k) ∧ s'.gpr .rsi = pa s src + BitVec.ofNat 64 (l * k) ∧
      Copied (pa s dst) (pa s src) n (l * k) s.mem s'.mem ∧ Keep [.rax, .rcx, .rsi, .rdi] s s')
    (fun k hk s' ⟨hdi, hsi, hc, kk⟩ _ => ?_) (fun s' ⟨_, _, hc, kk⟩ => ?_)
    ⟨by rw [hdi1]; simp, by rw [hsi1]; simp, by
      rw [hm1]; exact ⟨Frame.refl _ _, fun j hj => absurd hj (by simp)⟩, k1.mono (by decide)⟩ hcx1
  · have hk1 : l * k + 8 * (l / 8) = l * (k + 1) := by rw [Nat.mul_comm 8, h1, Nat.mul_succ]
    have hk2 : l * (k + 1) ≤ n := Nat.le_trans (Nat.mul_le_mul_left l hk) (Nat.le_of_eq h2)
    rw [WP.block_append_iff]
    refine WP.mono (copyWords_ok (.rdi, 0) (.rsi, 0) (by decide) (by decide) hn hdj (l / 8) (n := l * k)
      (by rw [hk1]; exact hk2) s' (base _ _ _ hdi) (base _ _ _ hsi)
      (by rw [kk.2.1, kk.2.2]; exact hrd) (by rw [kk.2.2]; exact hwr) hc) fun s2 ⟨h2', k2⟩ => ?_
    refine WP.mono (copyNext_ok (by omega_using [h4]) s2) fun s3 ⟨⟨hm3, hd3, hs3, hc3, hz3⟩, k3⟩ => ?_
    rw [k2.gpr (by decide)] at hd3 hs3 hc3 hz3
    rw [hk1] at h2'
    exact ⟨⟨by rw [hd3, hdi, off_add, Nat.mul_succ], by rw [hs3, hsi, off_add, Nat.mul_succ],
      by rw [hm3]; exact h2', ((kk.trans k2).trans k3).mono (by decide)⟩, hc3, hz3⟩
  · rw [h2] at hc
    exact ⟨List.map_congr_left fun i hi => hc.bytes i (List.mem_range.mp hi), hc.frame, kk⟩

/-! ## A copy through `ymm0` -/

/-- Two zero halves. -/
theorem zero256 : (0#128 ++ 0#128 : BitVec 256) = 0 := by decide

/-- A value read where the same bytes are. -/
theorem readW_moved {m m' : Mem} {p q : Addr} {w : Nat}
    (h : ∀ i < w / 8, m' (q + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) : m'.readW q w = m.readW p w := by
  suffices H : ∀ n (p q : Addr), (∀ i < n, m' (q + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) → m'.read q n = m.read p n by
    simp only [Mem.readW, H _ p q h]
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p q h
    have h0 := h 0 (Nat.succ_pos _)
    simp only [BitVec.add_zero] at h0
    simp only [Mem.read]
    rw [h0, ih (p + 1) (q + 1) fun i hi => ?_]
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rwa [Offset.add_ofNat_succ, Offset.add_ofNat_succ] at this

theorem ymm0_setV (s : State) (lo hi : BitVec 128) : (s.setV .l256 .xmm0 lo hi).ymm .xmm0 = hi ++ lo := by
  simp [State.ymm, State.setV]

theorem split256 (v : BitVec 256) : v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 128
  · simp [h]
  · simp [h, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]

theorem copyYStep_ok (s : State) (h0 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 32) (h1 : InRegions s.wr (s.gpr .rdi) 32) :
    WP isa (.block copyYStep) s fun s' =>
      (s'.mem = s.mem.writeW (s.gpr .rdi) (s.mem.readW (s.gpr .rsi) 256) ∧ s'.gpr .rdi = s.gpr .rdi + 32 ∧
        s'.gpr .rsi = s.gpr .rsi + 32 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) ∧
      Keep [.rdi, .rsi, .rcx] s s' := by
  refine WP.keep _ ?_ (by decide)
  unfold copyYStep
  xrun [h0, h1, State.load256, State.store256, ea_at, State.setV_wr, State.setV_gpr, State.setV_ea, State.setV_mem,
    ymm0_setV, split256]

/-- Byte `j` of 32 bytes at `p + e` copied from `q + e`, for `e ≤ j < e + 32`. -/
theorem copy32_in (m : Mem) (p q : Addr) {e j : Nat} (h₁ : e ≤ j) (h₂ : j < e + 32) :
    (m.writeW (p + BitVec.ofNat 64 e) (m.readW (q + BitVec.ofNat 64 e) 256)) (p + BitVec.ofNat 64 j) =
      m (q + BitVec.ofNat 64 j) := by
  have ej : ∀ r : Addr, r + BitVec.ofNat 64 j = r + BitVec.ofNat 64 e + BitVec.ofNat 64 (j - e) := fun r => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show e + (j - e) = j by omega_using [h₁]]
  rw [ej p, writeW_byte _ _ _ (show 8 * (j - e + 1) ≤ 256 by omega_using [h₂]) (by decide), byte_readW _ _ (by omega_using [h₂]), ← ej q]

theorem copyY_ok (dst src : Ptr) (n : Nat) (hn0 : 0 < n) (h32 : n % 32 = 0) (hn : n < 2 ^ 31) (hd : dst.2 < 2 ^ 31)
    (hs : src.2 < 2 ^ 31) (hsr : src.1 ≠ .rdi) (s : State)
    (hrd : InRegions (s.rd ++ s.wr) (pa s src) n) (hwr : InRegions s.wr (pa s dst) n)
    (hdj : Region.Disjoint ⟨pa s src, n⟩ ⟨pa s dst, n⟩) :
    WP isa (copyY dst src n) s fun s' =>
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
        Keep [.rcx, .rsi, .rdi] s s' := by
  unfold copyY lea
  refine WP.seq (WP.mono (WP.keep [.rdi, .rsi, .rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = pa s dst ∧
      s'.gpr .rsi = pa s src ∧ s'.gpr .rcx = BitVec.ofNat 64 (n / 32))
    (by xrun [sx_ofNat hd, sx_ofNat hs, hsr, List.cons_append, List.nil_append,
      sw_ofNat (show n / 32 < 2 ^ 32 by omega_using [hn])])
    (by rfl)) fun s1 ⟨⟨hm1, hdi1, hsi1, hcx1⟩, k1⟩ => ?_)
  refine WP.mono (wp_countdown (cnt := .rcx) (N := n / 32) (by omega_using [hn]) (by omega_using [hn0, h32]) (fun k s' =>
      s'.gpr .rdi = pa s dst + BitVec.ofNat 64 (32 * k) ∧ s'.gpr .rsi = pa s src + BitVec.ofNat 64 (32 * k) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
      (∀ j < 32 * k, s'.mem (pa s dst + BitVec.ofNat 64 j) = s.mem (pa s src + BitVec.ofNat 64 j)) ∧
      Keep [.rcx, .rsi, .rdi] s s')
    (fun k hk s' ⟨hdi, hsi, hrd', hwr', hf, hc, kk⟩ _ => ?_) (fun _ h => h)
    ⟨by rw [hdi1]; simp, by rw [hsi1]; simp, k1.2.1, k1.2.2, by rw [hm1]; exact Frame.refl _ _,
      fun j hj => absurd hj (by omega_using []), k1.mono (by decide)⟩ hcx1)
    fun s' ⟨_, _, _, _, hf, hc, kk⟩ => ⟨?_, hf, kk⟩
  · have r32 : InRegions (s'.rd ++ s'.wr) (s'.gpr .rsi) 32 := by
      rw [hrd', hwr', hsi]
      obtain ⟨r, hr, hcr⟩ := hrd
      exact ⟨r, hr, CallLay.contains_trans hcr (by omega_using [hk]) (by omega_using [hn])⟩
    have w32 : InRegions s'.wr (s'.gpr .rdi) 32 := by
      rw [hwr', hdi]
      obtain ⟨r, hr, hcr⟩ := hwr
      exact ⟨r, hr, CallLay.contains_trans hcr (by omega_using [hk]) (by omega_using [hn])⟩
    refine WP.mono (copyYStep_ok s' r32 w32) fun s'' ⟨⟨hm, hdi', hsi', hcx, hz⟩, k'⟩ =>
        ⟨⟨by rw [hdi', hdi, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_add]; rfl,
          by rw [hsi', hsi, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_add]; rfl,
          k'.2.1.trans hrd', k'.2.2.trans hwr', ?_, fun j hj => ?_, (kk.trans k').mono (by decide)⟩, hcx, hz⟩
    · rw [hm, hdi]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hn, hk]))
    · have hsrc : ∀ t < n, s'.mem (pa s src + BitVec.ofNat 64 t) = s.mem (pa s src + BitVec.ofNat 64 t) :=
        fun t ht => hf.bytes (R := ⟨pa s src, n⟩) (by simpa using hdj) (show n ≤ 2 ^ 64 by omega_using [hn]) ht
      rw [hm, hdi, hsi]
      by_cases e : 32 * k ≤ j
      · rw [copy32_in _ _ _ e (by omega_using [hj]), hsrc j (by omega_using [hk, hj])]
      · have hj' : j < 32 * k := by omega_using [e]
        have := readW_writeW_off s'.mem (pa s dst) (s'.mem.readW (pa s src + BitVec.ofNat 64 (32 * k)) 256)
          (d := j) (e := 32 * k) (n := 1) (by omega_using [hn, hk, hj]) (by omega_using [hn, hk]) (by omega_using [e])
        rw [Nat.mul_one, readW_8, readW_8] at this
        rw [this, hc j hj']
  · simp only [bytesAt]
    exact List.map_congr_left fun i hi => hc i (by have := List.mem_range.mp hi; omega_using [h32, this])

theorem copyYPair_ok (d r : Reg) (od os : Nat) (s : State)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr r + BitVec.ofNat 64 os) 32)
    (h1 : InRegions s.wr (s.gpr d + BitVec.ofNat 64 od) 32) :
    WP isa (.block [.vmovdquLoad .l256 .xmm0 (at_ r os), .vmovdquStore .l256 (at_ d od) .xmm0]) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr d + BitVec.ofNat 64 od) (s.mem.readW (s.gpr r + BitVec.ofNat 64 os) 256) ∧
      Keep [] s s' := by
  refine WP.keep _ ?_ (by rfl)
  xrun [h0, h1, State.load256, State.store256, ea_at, State.setV_wr, State.setV_gpr, State.setV_ea, State.setV_mem,
    ymm0_setV, split256]

/-- 32 more bytes. -/
theorem Copied.step32 {p q : Addr} {N n : Nat} {m m' : Mem} (h : Copied p q N n m m') (hn : n + 32 ≤ N) (hN : N < 2 ^ 31)
    (hdj : Region.Disjoint ⟨q, N⟩ ⟨p, N⟩) :
    Copied p q N (n + 32) m (m'.writeW (p + BitVec.ofNat 64 n) (m'.readW (q + BitVec.ofNat 64 n) 256)) := by
  refine ⟨h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hn (by omega_using [hN, hn])), fun j hj => ?_⟩
  by_cases e : n ≤ j
  · rw [copy32_in _ _ _ e hj]
    exact h.frame.bytes (R := ⟨q, N⟩) (by simpa using hdj) (show N ≤ 2 ^ 64 by omega_using [hN]) (show j < N by omega_using [hj, hn])
  · have hj' : j < n := by omega_using [e]
    have := readW_writeW_off m' p (m'.readW (q + BitVec.ofNat 64 n) 256)
      (d := j) (e := n) (n := 1) (by omega_using [hN, hn, hj]) (by omega_using [hN, hn]) (by omega_using [e])
    rw [Nat.mul_one, readW_8, readW_8] at this
    rw [this, h.bytes j hj']

/-- `copyYs`, of the first `32 m` bytes. -/
theorem copyYs_ok (dst src : Ptr) {N : Nat} (hN : N < 2 ^ 31) (s : State)
    (hdj : Region.Disjoint ⟨pa s src, N⟩ ⟨pa s dst, N⟩) (hrd : InRegions (s.rd ++ s.wr) (pa s src) N)
    (hwr : InRegions s.wr (pa s dst) N) (m : Nat) (hm : 32 * m ≤ N) :
    WP isa (.block (copyYs dst src m)) s fun s' => Copied (pa s dst) (pa s src) N (32 * m) s.mem s'.mem ∧ Keep [] s s' := by
  induction m with
  | zero => exact WP.block_nil_iff.mpr ⟨⟨Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, Keep.refl _ _⟩
  | succ m ih =>
    unfold copyYs
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega_using [hm])) fun s1 ⟨h1, k1⟩ => ?_
    have e : ∀ r : Ptr, s1.gpr r.1 + BitVec.ofNat 64 (r.2 + 32 * m) = pa s r + BitVec.ofNat 64 (32 * m) := fun r => by
      rw [k1.gpr List.not_mem_nil, BitVec.ofNat_add, ← BitVec.add_assoc]
    have sub : ∀ {rs : List Region} {x : Addr}, InRegions rs x N → InRegions rs (x + BitVec.ofNat 64 (32 * m)) 32 :=
      fun ⟨r, hr, hc⟩ => ⟨r, hr, CallLay.contains_trans hc (by omega_using [hm]) (by omega_using [hN])⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (copyYPair_ok dst.1 src.1 _ _ s1
      (by rw [e src, k1.2.1, k1.2.2]; exact sub hrd) (by rw [e dst, k1.2.2]; exact sub hwr))
      fun s2 ⟨h2, k2⟩ => ⟨?_, (k1.trans k2).mono (by decide)⟩
    rw [h2, e src, e dst]
    exact h1.step32 (by omega_using [hm]) hN hdj

/-- The registers of a pointer that `copyV` uses after its loop. -/
def viaReg (r : Reg) : Bool := !([.rax, .rcx, .rsi, .rdi] : List Reg).contains r

/-- The pointers that `copyV` may be given for `n` bytes. -/
def viaOk (dst src : Ptr) (n : Nat) : Bool :=
  if n ≤ 128 then dst.1 != .rax && src.1 != .rax else viaReg dst.1 && viaReg src.1

theorem via_ok {dst src : Ptr} {n : Nat} (h : (viaReg dst.1 && viaReg src.1) = true) : viaOk dst src n = true := by
  have ax : ∀ {r : Reg}, viaReg r = true → (r != .rax) = true := by intro r; cases r <;> decide
  unfold viaOk
  split
  · rw [Bool.and_eq_true] at h
    rw [ax h.1, ax h.2, Bool.and_self]
  · exact h

/-- 32 bytes need no loop. -/
theorem via_32 {dst src : Ptr} (hd : dst.1 ≠ .rax) (hs : src.1 ≠ .rax) : viaOk dst src 32 = true := by
  show (dst.1 != .rax && src.1 != .rax) = true
  rw [bne_iff_ne.mpr hd, bne_iff_ne.mpr hs, Bool.and_self]

theorem copyV_ok (dst src : Ptr) (n : Nat) (h8 : n % 8 = 0) (hn : n < 2 ^ 31) (hd : dst.2 < 2 ^ 31)
    (hs : src.2 < 2 ^ 31) (hr : viaOk dst src n = true) (s : State)
    (hrd : InRegions (s.rd ++ s.wr) (pa s src) n) (hwr : InRegions s.wr (pa s dst) n)
    (hdj : Region.Disjoint ⟨pa s src, n⟩ ⟨pa s dst, n⟩) :
    WP isa (copyV dst src n) s fun s' =>
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
        Keep [.rax, .rcx, .rsi, .rdi] s s' := by
  have hle : 32 * (n / 32) ≤ n := Nat.mul_div_le _ _
  have tot : 32 * (n / 32) + 8 * (n % 32 / 8) = n := by omega_using [h8]
  have fin : ∀ s1 : State, Copied (pa s dst) (pa s src) n (32 * (n / 32)) s.mem s1.mem → Keep [.rax, .rcx, .rsi, .rdi] s s1 →
      s1.gpr dst.1 = s.gpr dst.1 → s1.gpr src.1 = s.gpr src.1 → dst.1 ≠ .rax → src.1 ≠ .rax →
      WP isa (.block (copyEnd dst src n)) s1 fun s' =>
        bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n ∧ Frame [⟨pa s dst, n⟩] s.mem s'.mem ∧
          Keep [.rax, .rcx, .rsi, .rdi] s s' := fun s1 hc k1 ed es hda hsa => by
    unfold copyEnd
    have e : ∀ r : Ptr, s1.gpr r.1 = s.gpr r.1 → pa s1 (r.1, r.2 + 32 * (n / 32)) = pa s r + BitVec.ofNat 64 (32 * (n / 32)) :=
      fun r h => by
        rw [show pa s1 (r.1, r.2 + 32 * (n / 32)) = s1.gpr r.1 + BitVec.ofNat 64 (r.2 + 32 * (n / 32)) from rfl, h,
          BitVec.ofNat_add, ← BitVec.add_assoc]
    refine WP.mono (copyWords_ok (dst.1, dst.2 + 32 * (n / 32)) (src.1, src.2 + 32 * (n / 32)) hda hsa hn hdj (n % 32 / 8) (Nat.le_of_eq tot) s1 (e dst ed) (e src es)
      (by rw [k1.2.1, k1.2.2]; exact hrd) (by rw [k1.2.2]; exact hwr) hc) fun s2 ⟨h2, k2⟩ => ?_
    rw [tot] at h2
    exact ⟨List.map_congr_left fun i hi => h2.bytes i (List.mem_range.mp hi), h2.frame, (k1.trans k2).mono (by decide)⟩
  unfold copyV
  unfold viaOk at hr
  split
  · rename_i hle'
    rw [ite_eq_left hle', Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hr
    rw [WP.block_append_iff]
    exact WP.mono (copyYs_ok dst src hn s hdj hrd hwr _ hle) fun s1 ⟨hc, k⟩ =>
      fin s1 hc (k.mono (by decide)) (k.gpr List.not_mem_nil) (k.gpr List.not_mem_nil) hr.1 hr.2
  · rename_i hgt
    rw [ite_eq_right hgt, Bool.and_eq_true] at hr
    have nr : ∀ {r : Reg}, viaReg r = true → r ≠ .rax ∧ r ≠ .rdi ∧ r ∉ ([.rcx, .rsi, .rdi] : List Reg) := by
      intro r; cases r <;> decide
    obtain ⟨da, -, dk⟩ := nr hr.1
    obtain ⟨sa, sd, sk⟩ := nr hr.2
    have pre : ∀ {rs : List Region} {x : Addr}, InRegions rs x n → InRegions rs x (32 * (n / 32)) :=
      fun ⟨r, hr, hc⟩ => ⟨r, hr, by simpa using CallLay.contains_trans (off := 0) hc (by omega_using [hle]) (by omega_using [hn])⟩
    have grow : ∀ {x a : Addr}, (⟨x, 32 * (n / 32)⟩ : Region).Contains a 1 → (⟨x, n⟩ : Region).Contains a 1 := fun h => by
      simp only [Region.Contains] at h ⊢
      exact Nat.le_trans h hle
    refine WP.seq (WP.mono (copyY_ok dst src _ (by omega_using [hgt]) (Nat.mul_mod_right _ _) (by omega_using [hle, hn]) hd hs sd s
      (pre hrd) (pre hwr) (fun a ha hb => hdj a (grow ha) (grow hb))) fun s1 ⟨hb, hf, k⟩ => ?_)
    refine fin s1 ⟨fun x hx => hf x fun r hr hc => ?_, fun j hj => ?_⟩ (k.mono (by decide)) (k.gpr dk) (k.gpr sk) da sa
    · rw [List.mem_singleton] at hr
      subst hr
      exact hx _ (List.mem_singleton_self _) (grow hc)
    · have := congrArg (·[j]?) hb
      simpa only [bytesAt, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] using this

end VG.Proof.MlKem.X86_64
