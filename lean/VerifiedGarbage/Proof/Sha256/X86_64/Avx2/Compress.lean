module

public import VerifiedGarbage.Proof.Sha256.X86_64.Avx2.Rounds
public import VerifiedGarbage.Proof.Sha256.X86_64.Compress
public import VerifiedGarbage.Proof.Sha256.X86_64.ShaNi.Spec
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Sha256.X86_64.Avx2.Lit
import VerifiedGarbage.Proof.Sha256.X86_64.ShaNi.Compress
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.X86_64.StartTaint
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Sha256.X86_64.Avx2.Rounds
meta import VerifiedGarbage.Proof.Sha256.X86_64.Compress
meta import VerifiedGarbage.Proof.Sha256.X86_64.ShaNi.Spec
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Sha256.X86_64.Avx2.Lit
meta import VerifiedGarbage.Proof.Sha256.X86_64.ShaNi.Compress
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.StartTaint
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# SHA-256 with AVX2 on x86-64: the two loops of rounds

Group `i` of iteration `j` runs rounds `t = 16j + 4i … 16j + 4i + 3` of the first
block, which read `Kₜ + Wₜ` from the scratch space, computes the message words
sixteen further on, and stores their sums of both blocks: the first block's to
one of four places (`RMem`), and the second's one after the other (`KMem`), for
its own rounds.
-/

@[expose] public section

namespace VG.Proof.Sha256.X86_64.Avx2

open VG VG.X86_64 VG.Impl.Sha256.X86_64.Avx2
open VG.Spec.Sha256 (HashValue Word Block K W)
open VG.Proof.Sha256.X86_64.ShaNi (quad)
open VG.Proof.Sha256.X86_64 (ofInt_natCast contains_offset')

/-- Where the sums `4k … 4k+3` of the second block are kept. -/
abbrev wAddr (scr : Addr) (k : Nat) : Addr := scr + BitVec.ofNat 64 (16 * k)

/-- `K₄ₖ + W₄ₖ … K₄ₖ₊₃ + W₄ₖ₊₃`. -/
def kw (M : Block) (k : Nat) : BitVec 128 :=
  ofDwords (K (4 * k) + W M (4 * k)) (K (4 * k + 1) + W M (4 * k + 1)) (K (4 * k + 2) + W M (4 * k + 2))
    (K (4 * k + 3) + W M (4 * k + 3))

/-- The sums `4k … 4k+3` of `M` are kept. -/
def KMem (m : Mem) (scr : Addr) (M : Block) (k : Nat) : Prop := m.readW (wAddr scr k) 128 = kw M k

/-- Where the sums `4k … 4k+3` of the first block are kept until they are read. -/
abbrev rAddr (scr : Addr) (k : Nat) : Addr := scr + BitVec.ofNat 64 (320 + 16 * (k % 4))

/-- The sums `4k … 4k+3` of `M` are among the four kept for the first block. -/
def RMem (m : Mem) (scr : Addr) (M : Block) (k : Nat) : Prop := m.readW (rAddr scr k) 128 = kw M k

/-- The part of the scratch space that the loops write. -/
abbrev kRegion (scr : Addr) : Region := ⟨scr, 384⟩

/-- The masks that `schedule` and `load` use. -/
def Masks (s : State) : Prop :=
  s.xmm mBA = maskBA ∧ s.ymmHi mBA = maskBA ∧ s.xmm mDC = maskDC ∧ s.ymmHi mDC = maskDC ∧
    s.xmm mBswap = bswapMask ∧ s.ymmHi mBswap = bswapMask

theorem extract_dword (x : BitVec 128) (q : Nat) : x.extractLsb' (8 * (4 * q)) (8 * 4) = dword x q := by
  rw [show 8 * (4 * q) = 32 * q by omega_arith]; rfl

theorem dword_kw (M : Block) (k : Nat) {q : Nat} (hq : q < 4) :
    dword (kw M k) q = K (4 * k + q) + W M (4 * k + q) := by
  rcases (by omega_arith : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    simp only [kw, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3, Nat.add_zero]

theorem in_scr {s : State} {scr : Addr} (hR : (⟨scr, 560⟩ : Region) ∈ s.wr) {d n : Nat} (hd : d + n ≤ 560) :
    InRegions s.wr (scr + BitVec.ofNat 64 d) n :=
  ⟨_, hR, Offset.contains_base scr hd (by omega_arith)⟩

/-- What a round reads at `[rcx + rsi + d]`, with `rsi = r`. -/
theorem wok_idx {s : State} {scr : Addr} {r d : Nat} {x : Word} (hrcx : s.gpr .rcx = scr)
    (hrsi : s.gpr .rsi = BitVec.ofNat 64 r) (hR : (⟨scr, 560⟩ : Region) ∈ s.wr) (hd : r + d + 4 ≤ 560)
    (h : s.mem.readW (scr + BitVec.ofNat 64 (r + d)) 32 = x) :
    WOk (Impl.Sha256.X86_64.Avx2.idx .rcx d) x s := by
  have e : s.ea (Impl.Sha256.X86_64.Avx2.idx .rcx d) = scr + BitVec.ofNat 64 (r + d) := by
    simp only [State.ea, Impl.Sha256.X86_64.Avx2.idx, hrcx, hrsi, ofInt_natCast, BitVec.mul_one]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [WOk, e]
  obtain ⟨r', hr, hc⟩ := in_scr hR (d := r + d) (n := 4) hd
  exact ⟨⟨r', List.mem_append_right _ hr, hc⟩, h⟩

/-- What a round reads at `[rcx + d]`. -/
theorem wok_at {s : State} {scr : Addr} {d : Nat} {x : Word} (hrcx : s.gpr .rcx = scr)
    (hR : (⟨scr, 560⟩ : Region) ∈ s.wr) (hd : d + 4 ≤ 560)
    (h : s.mem.readW (scr + BitVec.ofNat 64 d) 32 = x) : WOk (at_ .rcx d) x s := by
  rw [WOk, ea_at, hrcx, ofInt_natCast]
  obtain ⟨r', hr, hc⟩ := in_scr hR (d := d) (n := 4) hd
  exact ⟨⟨r', List.mem_append_right _ hr, hc⟩, h⟩

theorem read_first {m : Mem} {scr : Addr} {M : Block} {k q : Nat} (hq : q < 4) (h : RMem m scr M k) :
    m.readW (scr + BitVec.ofNat 64 (320 + 16 * (k % 4) + 4 * q)) 32 = K (4 * k + q) + W M (4 * k + q) := by
  rw [BitVec.ofNat_add (320 + 16 * (k % 4)), ← BitVec.add_assoc]
  refine (readW_extract m _ (w := 128) (k := 4 * q) (n := 4) (by omega_arith)).symm.trans ?_
  rw [h, extract_dword, dword_kw _ _ hq]

theorem read_second {m : Mem} {scr : Addr} {M : Block} {k q : Nat} (hq : q < 4) (h : KMem m scr M k) :
    m.readW (scr + BitVec.ofNat 64 (16 * k + 4 * q)) 32 = K (4 * k + q) + W M (4 * k + q) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  refine (readW_extract m _ (w := 128) (k := 4 * q) (n := 4) (by omega_arith)).symm.trans ?_
  rw [h, extract_dword, dword_kw _ _ hq]

theorem kmem_write {m : Mem} {scr : Addr} {M : Block} {k e w : Nat} (v : BitVec w)
    (h : 16 * k + 16 ≤ e) (he : e + w / 8 ≤ 2 ^ 63) (hk : KMem m scr M k) (h8 : w / 8 < 2 ^ 63 := by decide) :
    KMem (m.writeW (scr + BitVec.ofNat 64 e) v) scr M k :=
  (Mem.readW_writeW_sep (Offset.sep scr (.inl (by omega_arith)) (by omega_arith) (by omega_arith)) (by decide)).trans hk

theorem rmem_write {m : Mem} {scr : Addr} {M : Block} {k e w : Nat} (v : BitVec w)
    (h : e + w / 8 ≤ 320 + 16 * (k % 4) ∨ 320 + 16 * (k % 4) + 16 ≤ e) (he : e + w / 8 ≤ 2 ^ 63)
    (hk : RMem m scr M k) (h8 : w / 8 < 2 ^ 63 := by decide) :
    RMem (m.writeW (scr + BitVec.ofNat 64 e) v) scr M k :=
  (Mem.readW_writeW_sep (Offset.sep scr (h.elim (fun h => .inr (by omega_arith)) fun h => .inl (by omega_arith))
    (by omega_arith) (by omega_arith)) (by decide)).trans hk

/-! ## The sums -/

theorem ks_get : ∀ g < 20, Ks.getD (4 * g) 0 = kq (4 * g) ∧ Ks.getD (4 * g + 1) 0 = kq (4 * g + 2) ∧
    Ks.getD (4 * g + 2) 0 = kq (4 * g) ∧ Ks.getD (4 * g + 3) 0 = kq (4 * g + 2) := by
  decide +kernel

theorem ks_length : Ks.length = 80 := by decide +kernel

theorem kq_quad (g : Nat) : kq (4 * g + 2) ++ kq (4 * g) =
    ofDwords (K (4 * g)) (K (4 * g + 1)) (K (4 * g + 2)) (K (4 * g + 3)) := by
  simp only [kq, append_pairs]

/-- Both lanes of `t0` get the constants of rounds `4g … 4g+3`. -/
theorem exec_table (s : State) {i j : Nat} (hi : i < 8) (hj : j < 4) (ht : s.gpr .r15 = s.syms kSym)
    (hrsi : s.gpr .rsi = BitVec.ofNat 64 (64 * j)) :
    X86_64.exec (.vmovdquTbl t0 { base := .r15, index := some .rsi, scale := 2, disp := ((32 * i : Nat) : Int) }
      kSym Ks) s = some (s.setV .l256 t0
        (ofDwords (K (4 * (4 * j + i))) (K (4 * (4 * j + i) + 1)) (K (4 * (4 * j + i) + 2)) (K (4 * (4 * j + i) + 3)))
        (ofDwords (K (4 * (4 * j + i))) (K (4 * (4 * j + i) + 1)) (K (4 * (4 * j + i) + 2))
          (K (4 * (4 * j + i) + 3)))) := by
  have e : s.ea { base := .r15, index := some .rsi, scale := 2, disp := ((32 * i : Nat) : Int) } - s.syms kSym =
      BitVec.ofNat 64 (8 * (4 * (4 * j + i))) := by
    simp only [State.ea, hrsi, ht, ofInt_natCast]
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
    exact congrArg _ (by omega_arith)
  have e' : (BitVec.ofNat 64 (8 * (4 * (4 * j + i)))).toNat = 8 * (4 * (4 * j + i)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
  have hl : 4 * (4 * j + i) + 4 ≤ 80 := by omega_arith
  obtain ⟨k0, k1, k2, k3⟩ := ks_get (4 * j + i) (by omega_arith)
  simp only [X86_64.exec, ht, e, e', Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 8), ks_length, hl,
    and_self, ↓reduceIte, Nat.add_zero, k0, k1, k2, k3, kq_quad]

theorem msg_t0 (n : Nat) : msg n ≠ t0 := by
  have h := (msg_nodup n)
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact h.1.2.2.2.1

/-- `addK` stores the sums of both blocks. -/
theorem addK_ok {i j : Nat} (hi : i < 8) (hj : j < 4) (s : State) {scr : Addr} {M₀ M₁ : Block}
    (hrcx : s.gpr .rcx = scr) (hrsi : s.gpr .rsi = BitVec.ofNat 64 (64 * j))
    (hx : s.xmm (msg i) = quad M₁ (4 * j + i)) (hy : s.ymmHi (msg i) = quad M₀ (4 * j + i))
    (hin : InRegions s.wr (wAddr scr (4 * j + i)) 16) (hin' : InRegions s.wr (rAddr scr (4 * j + i)) 16) :
    WP isa (.block (addK i)) s fun s' =>
      s'.mem = (s.mem.writeW (wAddr scr (4 * j + i)) (kw M₁ (4 * j + i))).writeW (rAddr scr (4 * j + i))
        (kw M₀ (4 * j + i)) ∧
      (∀ r, r ≠ .r15 → s'.gpr r = s.gpr r) ∧ (∀ r, r ≠ t0 → s'.xmm r = s.xmm r ∧ s'.ymmHi r = s.ymmHi r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hne := msg_t0 i
  have ea : ∀ s' : State, s'.gpr .rcx = scr → s'.gpr .rsi = BitVec.ofNat 64 (64 * j) →
      s'.ea (Impl.Sha256.X86_64.Avx2.idx .rcx (16 * i)) = wAddr scr (4 * j + i) := fun s' h₁ h₂ => by
    simp only [State.ea, Impl.Sha256.X86_64.Avx2.idx, h₁, h₂, ofInt_natCast, BitVec.mul_one, wAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun x => scr + BitVec.ofNat 64 x) (by omega_arith)
  have ea' : ∀ s' : State, s'.gpr .rcx = scr →
      s'.ea (at_ .rcx (320 + 16 * (i % 4))) = rAddr scr (4 * j + i) := fun s' h₁ => by
    rw [ea_at, h₁, ofInt_natCast, rAddr, show (4 * j + i) % 4 = i % 4 by omega_arith]
  have e1 : ((1 : BitVec 8).getLsbD 0) = true := by decide
  apply WP.of_runBlock
  rw [addK, runBlock_cons]
  simp only [T, X86_64.exec, runStep_some]
  rw [runBlock_cons, exec_table _ hi hj (by simp only [State.setReg, ↓reduceIte])
    (by simp only [State.setReg, reduceCtorEq, ↓reduceIte]; exact hrsi)]
  simp only [vb, runStep_some, runBlock_cons, X86_64.exec, VOp.exec, VBinOp.sse, isa, State.lane,
    State.store128, RegUpd.xmm_setV, RegUpd.ymmHi_setV_256, RegUpd.gpr_setV, RegUpd.mem_setV,
    RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    RegUpd.xmm_setReg, RegUpd.ymmHi_setReg, hne, hx, hy, ↓reduceIte, Nat.succ_ne_self]
  rw [ea _ (by simp only [State.setReg]; exact hrcx) (by simp only [State.setReg]; exact hrsi)]
  simp only [hin, ↓reduceIte, runStep_some, runBlock_cons, X86_64.exec, VOp.exec, State.lane, State.store128, e1,
    isa, RegUpd.xmm_setV, RegUpd.ymmHi_setV_256, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV,
    RegUpd.wr_setV, Nat.succ_ne_self]
  rw [ea' _ (by simp only [State.setReg]; exact hrcx)]
  simp only [hin', ↓reduceIte, runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => by simp only [RegUpd.gpr_setReg, hr, ↓reduceIte],
    fun r hr => by simp only [RegUpd.xmm_setV, RegUpd.ymmHi_setV_128, RegUpd.ymmHi_setV_256, RegUpd.xmm_setReg,
      RegUpd.ymmHi_setReg, hr, ↓reduceIte, and_self], trivial, trivial⟩
  simp only [paddd_eq, quad, kw, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

/-! ## The groups -/

/-- The registers the loops keep: they use `rsi` as their index. -/
def pubB : List Reg := [.rdi, .rbp, .rcx, .rsp]

theorem pubB_sub {r : Reg} (h : r ∈ pubB) : r ∈ pubRegs := by
  simp only [pubB, pubRegs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem pubB_ne {r : Reg} (h : r ∈ pubB) : r ≠ .r15 ∧ r ≠ .rsi ∧ r ≠ .rdx := by
  simp only [pubB, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- What holds after the sums of `n` groups were stored (the last four of the first block's are left) and `n'` groups' steps of
the schedule done, relative to the state `sB` at the start of the loop. -/
structure Sched (M₀ M₁ : Block) (scr : Addr) (sB : State) (n n' : Nat) (s : State) : Prop where
  pub : ∀ r ∈ pubB, s.gpr r = sB.gpr r
  rd : s.rd = sB.rd
  wr : s.wr = sB.wr
  masks : Masks s
  frame : Frame [kRegion scr] sB.mem s.mem
  kmem : ∀ k < n, KMem s.mem scr M₁ k
  rmem : ∀ k < n, n ≤ k + 4 → RMem s.mem scr M₀ k
  msgs : ∀ k, n' ≤ k → k < n' + 4 → s.xmm (msg k) = quad M₁ k ∧ s.ymmHi (msg k) = quad M₀ k

theorem Sched.of_eq {M₀ M₁ : Block} {scr : Addr} {sB : State} {n n' : Nat} {s s' : State}
    (h : Sched M₀ M₁ scr sB n n' s) (hg : ∀ r ∈ pubB, s'.gpr r = s.gpr r) (hm : s'.mem = s.mem)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hx : s'.xmm = s.xmm) (hy : s'.ymmHi = s.ymmHi) :
    Sched M₀ M₁ scr sB n n' s' := by
  refine ⟨fun r hr => (hg r hr).trans (h.pub r hr), hrd.trans h.rd, hwr.trans h.wr, ?_, hm ▸ h.frame,
    fun k hk => hm ▸ h.kmem k hk, fun k hk hk' => hm ▸ h.rmem k hk hk', fun k h₁ h₂ => hx ▸ hy ▸ h.msgs k h₁ h₂⟩
  rw [Masks, hx, hy]; exact h.masks

theorem Sched.keeps {M₀ M₁ : Block} {scr : Addr} {sB : State} {n n' : Nat} {s s' : State}
    (h : Sched M₀ M₁ scr sB n n' s) (hk : Keeps s s') : Sched M₀ M₁ scr sB n n' s' :=
  h.of_eq (fun r hr => hk.2.2.2.1 r (pubB_sub hr)) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2

/-- The registers `schedule` writes. -/
theorem sched_other (n : Nat) (r : XReg) (h : r = mBA ∨ r = mDC ∨ r = mBswap ∨ r = tmp) :
    r ≠ msg n ∧ r ≠ t0 ∧ r ≠ t1 ∧ r ≠ t2 ∧ r ≠ t3 := by
  obtain key : ∀ c < 4, ∀ r ∈ [mBA, mDC, mBswap, tmp],
      r ≠ msg c ∧ r ≠ t0 ∧ r ≠ t1 ∧ r ≠ t2 ∧ r ≠ t3 := by decide
  rw [show msg n = msg (n % 4) by simp only [msg, Nat.mod_mod]]
  exact key _ (Nat.mod_lt _ (by decide)) r (by
    rcases h with rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, true_or, or_true])

theorem msg_ne (n k : Nat) (h₁ : n < k) (h₂ : k ≤ n + 3) : msg k ≠ msg n ∧ msg k ≠ t0 ∧ msg k ≠ t1 ∧
    msg k ≠ t2 ∧ msg k ≠ t3 := by
  obtain key : ∀ c < 4, ∀ d < 4, 0 < d →
      msg (c + d) ≠ msg c ∧ msg (c + d) ≠ t0 ∧ msg (c + d) ≠ t1 ∧ msg (c + d) ≠ t2 ∧ msg (c + d) ≠ t3 := by
    decide
  rw [show msg k = msg (n % 4 + (k - n)) by simp only [msg]; rw [show (n % 4 + (k - n)) % 4 = k % 4 by omega_arith],
    show msg n = msg (n % 4) by simp only [msg, Nat.mod_mod]]
  exact key _ (Nat.mod_lt _ (by decide)) _ (by omega_arith) (by omega_arith)

theorem msg_mod4 (j n : Nat) : msg (4 * j + n) = msg n := by
  simp only [msg]; rw [show (4 * j + n) % 4 = n % 4 by omega_arith]

/-- The masks are not among what `addK` and the schedule write. -/
theorem masks_of {s s' : State} (h : Masks s)
    (hx : ∀ r, r = mBA ∨ r = mDC ∨ r = mBswap → s'.xmm r = s.xmm r ∧ s'.ymmHi r = s.ymmHi r) : Masks s' := by
  rw [Masks, (hx mBA (by simp)).1, (hx mBA (by simp)).2, (hx mDC (by simp)).1, (hx mDC (by simp)).2,
    (hx mBswap (by simp)).1, (hx mBswap (by simp)).2]
  exact h

theorem addK_step {M₀ M₁ : Block} {scr : Addr} {sB : State} (hrcx : sB.gpr .rcx = scr)
    (hR : (⟨scr, 560⟩ : Region) ∈ sB.wr) {i j n' : Nat} (hi : i < 8) (hj : j < 4) {s : State}
    (h : Sched M₀ M₁ scr sB (4 * j + i) n' s) (hn : n' ≤ 4 * j + i) (hn' : 4 * j + i < n' + 4)
    (hrsi : s.gpr .rsi = BitVec.ofNat 64 (64 * j)) :
    WP isa (.block (addK i)) s fun s' =>
      Sched M₀ M₁ scr sB (4 * j + i + 1) n' s' ∧ (∀ r, r ≠ .r15 → s'.gpr r = s.gpr r) := by
  obtain hm := h.msgs (4 * j + i) hn hn'
  rw [msg_mod4] at hm
  refine WP.mono (addK_ok hi hj s ((h.pub .rcx (by decide)).trans hrcx) hrsi hm.1 hm.2
    (by rw [h.wr]; exact in_scr hR (by omega_arith)) (by rw [h.wr]; exact in_scr hR (by omega_arith)))
    fun s' ⟨em, hg, hx, hrd, hwr⟩ => ?_
  refine ⟨⟨fun r hr => (hg r (pubB_ne hr).1).trans (h.pub r hr), hrd.trans h.rd, hwr.trans h.wr,
    masks_of h.masks fun r hr => hx r (by rcases hr with rfl | rfl | rfl <;> decide), ?_, ?_, ?_, ?_⟩, hg⟩
  · rw [em]
    exact (h.frame.writeW (List.mem_singleton_self _) _
      (Offset.contains_base scr (by omega_arith) (by omega_arith))).writeW (List.mem_singleton_self _) _
      (Offset.contains_base scr (by omega_arith) (by omega_arith))
  · intro k hk
    rw [em]
    refine kmem_write _ (by omega_arith) (by omega_arith) ?_
    by_cases hkn : k = 4 * j + i
    · subst hkn; exact Mem.readW_writeW_self s.mem _ 16 _ (by omega_arith)
    · exact kmem_write _ (by omega_arith) (by omega_arith) (h.kmem k (by omega_arith))
  · intro k hk hk'
    rw [em]
    by_cases hkn : k = 4 * j + i
    · subst hkn; exact Mem.readW_writeW_self _ _ 16 _ (by omega_arith)
    · exact rmem_write _ (by omega_arith) (by omega_arith)
        (rmem_write _ (.inl (by omega_arith)) (by omega_arith) (h.rmem k (by omega_arith) (by omega_arith)))
  · intro k h₁ h₂
    rw [(hx _ (msg_t0 k)).1, (hx _ (msg_t0 k)).2]; exact h.msgs k h₁ h₂

theorem sched_step {M₀ M₁ : Block} {scr : Addr} {sB : State} {m i j : Nat} {s : State}
    (h : Sched M₀ M₁ scr sB m (4 * j + i) s) :
    WP isa (.block (schedule (i + 4))) s fun s' =>
      Sched M₀ M₁ scr sB m (4 * j + i + 1) s' ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem := by
  obtain m : ∀ q < 4, s.xmm (msg (i + 4 + q)) = quad M₁ (4 * j + i + q) ∧
      s.ymmHi (msg (i + 4 + q)) = quad M₀ (4 * j + i + q) := fun q hq => by
    rw [show i + 4 + q = i + q + 4 by omega_arith, msg_add4, ← msg_mod4 j, ← Nat.add_assoc]
    exact h.msgs (4 * j + i + q) (by omega_arith) (by omega_arith)
  obtain ⟨ma, ma'⟩ := m 0 (by omega_arith)
  obtain ⟨mb, mb'⟩ := m 1 (by omega_arith)
  obtain ⟨mc, mc'⟩ := m 2 (by omega_arith)
  obtain ⟨md, md'⟩ := m 3 (by omega_arith)
  obtain ⟨k1, k2, k3, k4, _, _⟩ := h.masks
  simp only [Nat.add_zero] at ma ma'
  refine WP.mono (schedule_ok (i + 4) s _ _ _ _ _ _ _ _ ma mb mc md ma' mb' mc' md' k1 k2 k3 k4)
    fun s' ⟨ex, ey, hx, hg, hm, hrd, hwr⟩ => ⟨?_, hg, hm⟩
  rw [xupd_quad] at ex ey
  obtain hmsg : msg (i + 4) = msg (4 * j + i + 4) := by rw [Nat.add_assoc, msg_mod4]
  rw [hmsg] at ex ey hx
  refine ⟨fun r hr => by rw [hg]; exact h.pub r hr, hrd.trans h.rd, hwr.trans h.wr,
    masks_of h.masks fun r hr => ?_, hm ▸ h.frame, fun k hk => hm ▸ h.kmem k hk,
    fun k hk hk' => hm ▸ h.rmem k hk hk', ?_⟩
  · have o := sched_other (4 * j + i + 4) r (by rcases hr with h | h | h <;> simp [h])
    exact hx r o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2
  · intro k h₁ h₂
    by_cases hkn : k = 4 * j + i + 4
    · subst hkn; exact ⟨ex, ey⟩
    · have o := msg_ne (4 * j + i + 4) (k + 4) (by omega_arith) (by omega_arith)
      rw [msg_add4] at o
      rw [(hx _ o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2).1, (hx _ o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2).2]
      exact h.msgs k (by omega_arith) (by omega_arith)

/-- After `n` groups of iteration `j`. -/
def GInv (H : HashValue) (M₀ M₁ : Block) (scr : Addr) (sB : State) (j n : Nat) (s : State) : Prop :=
  Vars (4 * n) s (Spec.Sha256.rounds H M₀ (16 * j + 4 * n)) ∧ Sched M₀ M₁ scr sB (4 * j + (n + 4)) (4 * j + n) s ∧
    s.gpr .rsi = BitVec.ofNat 64 (64 * j)

theorem groups_ok (H : HashValue) (M₀ M₁ : Block) (scr : Addr) (sB : State) (hrcx : sB.gpr .rcx = scr)
    (hR : (⟨scr, 560⟩ : Region) ∈ sB.wr) {j : Nat} (hj : j < 4) {s₀ : State} (h₀ : GInv H M₀ M₁ scr sB j 0 s₀) :
    ∀ n ≤ 4, WP isa (groups n) s₀ (GInv H M₀ M₁ scr sB j n) := by
  intro n hn
  induction n with
  | zero => exact WP.block_nil h₀
  | succ n ih =>
    refine WP.seq (WP.mono (ih (by omega_arith)) fun s ⟨hv, hs, hI⟩ => ?_)
    rw [group, WP.block_append_iff]
    refine VG.Interleave.WP.weave (group_indeps (by omega_arith)) trivial ?_
    refine WP.mono (sched_step hs) fun s₂ ⟨hs₂, hg₂, hm₂⟩ => ?_
    obtain hv₂ : Vars (4 * n) s₂ (Spec.Sha256.rounds H M₀ (16 * j + 4 * n)) :=
      hv.of_gpr fun r _ _ => by rw [hg₂]
    refine WP.mono (rounds4_ok (16 * j) n H M₀ s₂ hv₂ fun q hq => ?_) fun s₃ ⟨hv₃, hk₃⟩ => ?_
    · refine wok_at ((hs₂.pub .rcx (by decide)).trans hrcx) (hs₂.wr ▸ hR) (by omega_arith) ?_
      have := read_first hq (hs₂.rmem (4 * j + n) (by omega_arith) (by omega_arith))
      rw [show (4 * j + n) % 4 = n by omega_arith, show 4 * (4 * j + n) + q = 16 * j + 4 * n + q by omega_arith] at this
      exact this
    · obtain hI₃ : s₃.gpr .rsi = BitVec.ofNat 64 (64 * j) := by
        rw [hk₃.2.2.2.1 .rsi (by decide), hg₂]; exact hI
      refine WP.mono (addK_step hrcx hR (by omega_arith) hj (hs₂.keeps hk₃) (by omega_arith) (by omega_arith) hI₃)
        fun s₄ ⟨hs₄, hg₄⟩ => ⟨hv₃.of_gpr fun r h _ => hg₄ r h, ?_, (hg₄ _ (by decide)).trans hI₃⟩
      exact hs₄

/-! ## The loops -/

theorem step_ok (a : BitVec 32) (s : State) :
    WP isa (.block (step a)) s fun s' =>
      eval .ne s' = some (!(s.gpr .rsi + a.signExtend 64 - BitVec.signExtend 64 (256 : BitVec 32) == 0)) ∧
      s'.gpr .rsi = s.gpr .rsi + a.signExtend 64 ∧ (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi := by
  apply WP.of_runBlock
  simp only [step, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, isa,
    State.setReg, arithFlags, State.setFlags, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [eval], trivial, fun r h => by simp [h], trivial, trivial, trivial, trivial, trivial⟩

theorem and_ok (s : State) {j : Nat} (hj : j < 4) (h : s.gpr .rsi = BitVec.ofNat 64 (64 * j)) :
    WP isa (.block [.alu .and .rsi (.imm 192)]) s fun s' =>
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi := by
  have e : ∀ j < 4, BitVec.ofNat 64 (64 * j) &&& BitVec.signExtend 64 (192 : BitVec 32) =
      BitVec.ofNat 64 (64 * j) := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, isa,
    State.setReg, arithFlags, State.setFlags, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨funext fun r => ?_, trivial, trivial, trivial, trivial, trivial⟩
  by_cases hr : r = .rsi
  · subst hr; simp only [↓reduceIte, h, e j hj]
  · simp only [hr, ↓reduceIte]

/-- The sums of the first four groups, before the loop. -/
theorem sums_ok {M₀ M₁ : Block} {scr : Addr} {sB : State} (hrcx : sB.gpr .rcx = scr)
    (hR : (⟨scr, 560⟩ : Region) ∈ sB.wr) (h : Sched M₀ M₁ scr sB 0 0 sB)
    (hrsi : sB.gpr .rsi = BitVec.ofNat 64 (64 * 0)) :
    WP isa (.block (.alu .and .rsi (.imm 192) :: addK 0 ++ addK 1 ++ addK 2 ++ addK 3)) sB fun s' =>
      Sched M₀ M₁ scr sB 4 0 s' ∧ (∀ r, r ≠ .r15 → s'.gpr r = sB.gpr r) := by
  rw [List.cons_append, List.cons_append, List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (and_ok sB (j := 0) (by decide) hrsi) fun s₀ ⟨hg, hm, hrd, hwr, hx, hy⟩ => ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (addK_step (i := 0) (j := 0) hrcx hR (by decide) (by decide)
    (h.of_eq (fun r _ => by rw [hg]) hm hrd hwr hx hy) (by decide) (by decide) (by rw [hg]; exact hrsi))
    fun s₁ ⟨h₁, g₁'⟩ => ?_
  have g₁ : ∀ r, r ≠ .r15 → s₁.gpr r = sB.gpr r := fun r hr => (g₁' r hr).trans (by rw [hg])
  refine WP.mono (addK_step (i := 1) (j := 0) hrcx hR (by decide) (by decide) h₁ (by decide) (by decide)
    ((g₁ _ (by decide)).trans hrsi)) fun s₂ ⟨h₂, g₂⟩ => ?_
  have g₂' : ∀ r, r ≠ .r15 → s₂.gpr r = sB.gpr r := fun r hr => (g₂ r hr).trans (g₁ r hr)
  refine WP.mono (addK_step (i := 2) (j := 0) hrcx hR (by decide) (by decide) h₂ (by decide) (by decide)
    ((g₂' _ (by decide)).trans hrsi)) fun s₃ ⟨h₃, g₃⟩ => ?_
  have g₃' : ∀ r, r ≠ .r15 → s₃.gpr r = sB.gpr r := fun r hr => (g₃ r hr).trans (g₂' r hr)
  exact WP.mono (addK_step (i := 3) (j := 0) hrcx hR (by decide) (by decide) h₃ (by decide) (by decide)
    ((g₃' _ (by decide)).trans hrsi)) fun s₄ ⟨h₄, g₄⟩ => ⟨h₄, fun r hr => (g₄ r hr).trans (g₃' r hr)⟩

theorem idx64 : ∀ j < 4, BitVec.ofNat 64 (64 * j) + BitVec.signExtend 64 (64 : BitVec 32) =
      BitVec.ofNat 64 (64 * (j + 1)) ∧
    (BitVec.ofNat 64 (64 * (j + 1)) - BitVec.signExtend 64 (256 : BitVec 32) == 0) = (j + 1 == 4) := by
  decide

theorem idx32 : ∀ j < 8, BitVec.ofNat 64 (32 * j) + BitVec.signExtend 64 (32 : BitVec 32) =
      BitVec.ofNat 64 (32 * (j + 1)) ∧
    (BitVec.ofNat 64 (32 * (j + 1)) - BitVec.signExtend 64 (256 : BitVec 32) == 0) = (j + 1 == 8) := by
  decide

/-- The first block's loop: its rounds, and the sums of the second block kept. -/
theorem loop1_ok (H : HashValue) (M₀ M₁ : Block) (scr : Addr) (sB : State) (hrcx : sB.gpr .rcx = scr)
    (hR : (⟨scr, 560⟩ : Region) ∈ sB.wr) {s₀ : State} (h₀ : GInv H M₀ M₁ scr sB 0 0 s₀) :
    WP isa (.loop (.seq (.block [.alu .and .rsi (.imm 192)]) (.seq (groups 4) (.block (step 64)))) .ne) s₀
      (GInv H M₀ M₁ scr sB 4 0) := by
  let Inv : Nat → State → Prop := fun m s => ∃ j, m = 4 - j ∧ j < 4 ∧ GInv H M₀ M₁ scr sB j 0 s
  obtain hstep : ∀ m s, Inv m s →
      WP isa (.seq (.block [.alu .and .rsi (.imm 192)]) (.seq (groups 4) (.block (step 64)))) s (fun s' =>
      (eval .ne s' = some false ∧ GInv H M₀ M₁ scr sB 4 0 s') ∨
      (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
    rintro m s ⟨j, rfl, hj, hv, hs, hI⟩
    refine WP.seq (WP.mono (and_ok s hj hI) fun s₁ ⟨hg, hm, hrd, hwr, hx, hy⟩ => ?_)
    refine WP.seq (WP.mono (groups_ok H M₀ M₁ scr sB hrcx hR hj
      ⟨hv.of_gpr fun r _ _ => by rw [hg], hs.of_eq (fun r _ => by rw [hg]) hm hrd hwr hx hy, by rw [hg]; exact hI⟩
      4 (Nat.le_refl _)) fun s₂ ⟨hv₂, hs₂, hI₂⟩ => ?_)
    refine WP.mono (step_ok 64 s₂) fun s₃ ⟨he, hrsi, hg₃, hm₃, hrd₃, hwr₃, hx₃, hy₃⟩ => ?_
    rw [hI₂, (idx64 j hj).1] at he hrsi
    rw [(idx64 j hj).2] at he
    obtain hG : GInv H M₀ M₁ scr sB (j + 1) 0 s₃ :=
      ⟨(vars16.mp hv₂).of_gpr fun r _ h => hg₃ r h,
        hs₂.of_eq (fun r hr => hg₃ r (pubB_ne hr).2.1) hm₃ hrd₃ hwr₃ hx₃ hy₃, hrsi⟩
    by_cases hlast : j + 1 = 4
    · refine .inl ⟨by rw [he, hlast]; rfl, ?_⟩
      rw [← hlast]; exact hG
    · exact .inr ⟨by rw [he, beq_eq_false_iff_ne.mpr hlast]; rfl, 4 - (j + 1), by omega_arith, j + 1, rfl,
        by omega_arith, hG⟩
  exact WP.loop (M := isa) Inv hstep 4 s₀ ⟨0, rfl, by decide, h₀⟩

/-- What the second block's loop keeps of the state `sC` it starts from. -/
def Same (sC s : State) : Prop :=
  s.mem = sC.mem ∧ s.rd = sC.rd ∧ s.wr = sC.wr ∧ (∀ r ∈ pubB, s.gpr r = sC.gpr r) ∧ s.xmm = sC.xmm ∧
    s.ymmHi = sC.ymmHi

/-- The second block's loop: its rounds. -/
theorem loop2_ok (H : HashValue) (M : Block) (scr : Addr) (sC : State) (hrcx : sC.gpr .rcx = scr)
    (hR : (⟨scr, 560⟩ : Region) ∈ sC.wr) (hk : ∀ k < 16, KMem sC.mem scr M k) (hv : Vars 0 sC H)
    (hI : sC.gpr .rsi = BitVec.ofNat 64 (32 * 0)) :
    WP isa (.loop (.seq (rounds2 8) (.block (step 32))) .ne) sC fun s =>
      Vars 0 s (Spec.Sha256.rounds H M 64) ∧ Same sC s := by
  let Inv : Nat → State → Prop := fun m s => ∃ j, m = 8 - j ∧ j < 8 ∧
    Vars 0 s (Spec.Sha256.rounds H M (8 * j)) ∧ s.gpr .rsi = BitVec.ofNat 64 (32 * j) ∧ Same sC s
  obtain hstep : ∀ m s, Inv m s → WP isa (.seq (rounds2 8) (.block (step 32))) s (fun s' =>
      (eval .ne s' = some false ∧ Vars 0 s' (Spec.Sha256.rounds H M 64) ∧ Same sC s') ∨
      (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
    rintro m s ⟨j, rfl, hj, hv₀, hI₀, hm, hrd, hwr, hg, hx, hy⟩
    refine WP.seq (WP.mono (rounds2_ok (8 * j) H M s hv₀ (fun t ht => ?_) 8 (Nat.le_refl _))
      fun s₁ ⟨hv₁, hm₁, hrd₁, hwr₁, hg₁, hx₁, hy₁⟩ => ?_)
    · refine wok_idx ((hg .rcx (by decide)).trans hrcx) hI₀ (hwr ▸ hR) (by omega_arith) ?_
      rw [show 32 * j + 4 * t = 16 * (2 * j + t / 4) + 4 * (t % 4) by omega_arith,
        show 8 * j + t = 4 * (2 * j + t / 4) + t % 4 by omega_arith, hm]
      exact read_second (Nat.mod_lt _ (by decide)) (hk _ (by omega_arith))
    refine WP.mono (step_ok 32 s₁) fun s₂ ⟨he, hrsi, hg₂, hm₂, hrd₂, hwr₂, hx₂, hy₂⟩ => ?_
    rw [hg₁ .rsi (by decide), hI₀, (idx32 j hj).1] at he hrsi
    rw [(idx32 j hj).2] at he
    obtain hS : Same sC s₂ := ⟨hm₂.trans (hm₁.trans hm), hrd₂.trans (hrd₁.trans hrd), hwr₂.trans (hwr₁.trans hwr),
      fun r hr => (hg₂ r (pubB_ne hr).2.1).trans ((hg₁ r (pubB_sub hr)).trans (hg r hr)),
      hx₂.trans (hx₁.trans hx), hy₂.trans (hy₁.trans hy)⟩
    obtain hv₂ : Vars 0 s₂ (Spec.Sha256.rounds H M (8 * (j + 1))) :=
      (vars8_0.mp hv₁).of_gpr fun r _ h => hg₂ r h
    by_cases hlast : j + 1 = 8
    · refine .inl ⟨by rw [he, hlast]; rfl, ?_, hS⟩
      rw [hlast] at hv₂; exact hv₂
    · exact .inr ⟨by rw [he, beq_eq_false_iff_ne.mpr hlast]; rfl, 8 - (j + 1), by omega_arith, j + 1, rfl,
        by omega_arith, hv₂, hrsi, hS⟩
  exact WP.loop (M := isa) Inv hstep 8 sC ⟨0, rfl, by decide, hv, hI, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩

end VG.Proof.Sha256.X86_64.Avx2

/-!
# SHA-256 compression function on x86-64 with AVX2 and BMI

`compress_verified` proves `Impl.Sha256.X86_64.Avx2.compress` against the same
contract as the scalar `vg_sha256_compress`, reusing its precondition (`Pre`)
and block lemmas.
-/

namespace VG.Proof.Sha256.X86_64.Avx2

open VG VG.X86_64 VG.Impl.Sha256.X86_64.Avx2
open VG.Spec.Sha256 (HashValue Word Block K W stateAt blockAt compressBlocks compress)
open VG.Proof.Sha256.X86_64.ShaNi (quad load_quad)
open VG.Proof.Sha256.X86_64 (PreN pre_of st bp nb scr stR blR scrR retR H₀ blkAddr blk blk_word
  compressBlocks_succ contains_offset contains_offset' sub_offset toNat_ofNat_lt ofInt_natCast stateAt_get stateAt_eq
  readW_writeW_word writeState stateAt_writeState frame_writeState)

/-! ## The prologue -/

/-- The callee-saved registers are saved in the scratch space. -/
abbrev Saved (s₀ : State) (m : Mem) : Prop := Spill.Saved m (scr s₀) s₀.gpr saved

theorem saved_bound : ∀ p ∈ saved, 512 ≤ p.2 ∧ p.2 + 8 ≤ 560 := by decide

/-- Where the number of blocks left is kept. -/
abbrev leftA (s₀ : State) : Addr := Spill.slot (scr s₀) 520

theorem ea_left {s : State} {s₀ : State} (h : s.gpr .rcx = scr s₀) : s.ea left = leftA s₀ := by
  rw [left, ea_at, ofInt_natCast, h]

theorem out_left {s₀ : State} (hp : PreN 560 s₀) {s : State} (hwr : s.wr = s₀.wr) :
    InRegions s.wr (leftA s₀) 8 :=
  ⟨scrR s₀, by simp [hwr, hp.wr], Offset.contains_base _ (by decide) (by decide)⟩

theorem in_left {s₀ : State} (hp : PreN 560 s₀) {s : State} (hwr : s.wr = s₀.wr) :
    InRegions (s.rd ++ s.wr) (leftA s₀) 8 := by
  obtain ⟨r, hr, hc⟩ := out_left hp hwr
  exact ⟨r, List.mem_append_right _ hr, hc⟩

/-- The memory after the prologue. -/
abbrev saveMem (s₀ : State) : Mem :=
  (Spill.saveMem s₀.mem (scr s₀) s₀.gpr saved).writeW (leftA s₀) (s₀.gpr .rdx)

set_option simprocs false in
theorem prologue_ok {s₀ : State} (hp : PreN 560 s₀) :
    WP isa (.block (save ++ const mBswap bswapMask ++ const mBA maskBA ++ const mDC maskDC ++
      ([.store left .rdx, .alu .test .rdx (.reg .rdx)] : List Instr))) s₀ fun s₁ =>
      (∀ r, r ≠ .rax → s₁.gpr r = s₀.gpr r) ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr ∧ s₁.mem = saveMem s₀ ∧
      s₁.zf = some (s₀.gpr .rdx &&& s₀.gpr .rdx == 0) ∧ Masks s₁ := by
  simp only [List.append_assoc]
  refine Spill.save_then .rcx saved (fun p hp' => ?_) ?_
  · have := saved_bound p hp'
    exact ⟨scrR s₀, by simp [hp.wr], Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  apply WP.of_runBlock
  have ha : ∀ s : State, s.gpr .rcx = scr s₀ → s.ea left = leftA s₀ := fun _ h => ea_left h
  have ho := out_left hp (s := s₀) rfl
  simp only [const, List.cons_append, List.nil_append]
  simp (config := {decide := true}) only [runBlock_cons, runStep_some,
    runBlock_nil, exec, execAlu, readSrc, isa, VOp.exec, State.setV, State.lane,
    State.setReg, arithFlags, State.setFlags, ha, State.store64, ho, ite_true, ite_false,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨fun r hr => by simp [hr], trivial, trivial, trivial, trivial, ?_⟩
  simp (config := {decide := true}) only [Masks, mBA, mDC, mBswap, ite_true, ite_false, VBinOp.sse,
    movq_const, and_self]

/-! ## Loading the blocks -/

theorem load_ok {i : Nat} (hi : i < 4) (s : State) {p₀ p₁ : Addr} {M₀ M₁ : Block}
    (hrsi : s.gpr .rsi = p₀) (hr15 : s.gpr .r15 = p₁)
    (hin₀ : InRegions (s.rd ++ s.wr) (p₀ + BitVec.ofInt 64 ((16 * i : Nat) : Int)) 16)
    (hin₁ : InRegions (s.rd ++ s.wr) (p₁ + BitVec.ofInt 64 ((16 * i : Nat) : Int)) 16)
    (hm : s.xmm mBswap = bswapMask) (hm' : s.ymmHi mBswap = bswapMask)
    (hb₀ : ∀ t : Nat, t < 16 → bswap32 (s.mem.readW (p₀ + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W M₀ t)
    (hb₁ : ∀ t : Nat, t < 16 → bswap32 (s.mem.readW (p₁ + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W M₁ t) :
    WP isa (.block (load i)) s fun s' =>
      s'.xmm (msg i) = quad M₁ i ∧ s'.ymmHi (msg i) = quad M₀ i ∧
      (∀ r, r ≠ msg i → r ≠ tmp → s'.xmm r = s.xmm r ∧ s'.ymmHi r = s.ymmHi r) ∧
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain hd := msg_nodup i
  obtain hd' := VG.nodup_reverse hd
  obtain q₀ := load_quad M₀ s.mem p₀ hi hb₀
  obtain q₁ := load_quad M₁ s.mem p₁ hi hb₁
  have e : bswapMask = Impl.Sha256.X86_64.ShaNi.bswapMask := rfl
  rw [← e] at q₀ q₁
  apply WP.of_runBlock
  simp only [load, vb]
  generalize msg i = x at *
  simp only [T, t0, t1, t2, t3, mBA, mDC, mBswap, tmp, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hd hd' hm hm' ⊢
  simp (config := {decide := true}) only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec,
    isa, State.setV, State.lane, State.load128, ea_at, hrsi, hr15, hin₀,
    hin₁, ite_true, ite_false, hd, hd', hm, hm', VBinOp.sse, q₀, q₁, Option.map_some,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial, fun r h1 h2 => by simp [h1, h2], trivial⟩

/-! ## The hash value -/

/-- The working variables `v` are in the registers of round 0. -/
def Vars8 (s : State) (v : HashValue) : Prop :=
  s.gpr .rax = v[0].setWidth 64 ∧ s.gpr .rbx = v[1].setWidth 64 ∧
  s.gpr .rdx = v[2].setWidth 64 ∧ s.gpr .r8 = v[3].setWidth 64 ∧
  s.gpr .r9 = v[4].setWidth 64 ∧ s.gpr .r10 = v[5].setWidth 64 ∧
  s.gpr .r11 = v[6].setWidth 64 ∧ s.gpr .r12 = v[7].setWidth 64

theorem Vars.vars8 {s : State} {v : HashValue} (h : Vars 0 s v) : Vars8 s v := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem loadState_eq : loadState = [
    .mov32 .rax (.mem (at_ .rdi (4 * 0))), .mov32 .rbx (.mem (at_ .rdi (4 * 1))),
    .mov32 .rdx (.mem (at_ .rdi (4 * 2))), .mov32 .r8 (.mem (at_ .rdi (4 * 3))),
    .mov32 .r9 (.mem (at_ .rdi (4 * 4))), .mov32 .r10 (.mem (at_ .rdi (4 * 5))),
    .mov32 .r11 (.mem (at_ .rdi (4 * 6))), .mov32 .r12 (.mem (at_ .rdi (4 * 7)))] := by
  decide

theorem addState_eq : addState = [
    .alu32 .add .rax (.mem (at_ .rdi (4 * 0))), .alu32 .add .rbx (.mem (at_ .rdi (4 * 1))),
    .alu32 .add .rdx (.mem (at_ .rdi (4 * 2))), .alu32 .add .r8 (.mem (at_ .rdi (4 * 3))),
    .alu32 .add .r9 (.mem (at_ .rdi (4 * 4))), .alu32 .add .r10 (.mem (at_ .rdi (4 * 5))),
    .alu32 .add .r11 (.mem (at_ .rdi (4 * 6))), .alu32 .add .r12 (.mem (at_ .rdi (4 * 7))),
    .store32 (at_ .rdi (4 * 0)) .rax, .store32 (at_ .rdi (4 * 1)) .rbx,
    .store32 (at_ .rdi (4 * 2)) .rdx, .store32 (at_ .rdi (4 * 3)) .r8,
    .store32 (at_ .rdi (4 * 4)) .r9, .store32 (at_ .rdi (4 * 5)) .r10,
    .store32 (at_ .rdi (4 * 6)) .r11, .store32 (at_ .rdi (4 * 7)) .r12] := by
  decide

theorem initCarry_eq : initCarry = [.mov32 .r13 (.reg .rbx), .alu32 .xor .r13 (.reg .rdx)] := rfl

set_option simprocs false in
theorem loadState_ok {s₀ : State} (hp : PreN 560 s₀) {s : State} (hrdi : s.gpr .rdi = st s₀)
    (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    WP isa (.block loadState) s fun s₁ => Vars8 s₁ (stateAt s.mem (st s₀)) ∧ Keeps s s₁ := by
  obtain hin : ∀ k : Nat, k < 8 →
      InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  apply WP.of_runBlock
  rw [loadState_eq]
  obtain h0 := hin 0 (by decide); have h1 := hin 1 (by decide); have h2 := hin 2 (by decide)
  obtain h3 := hin 3 (by decide); have h4 := hin 4 (by decide); have h5 := hin 5 (by decide)
  obtain h6 := hin 6 (by decide); have h7 := hin 7 (by decide)
  simp (config := {decide := true}) only [Vars8, Keeps, runBlock_cons, runStep_some,
    runBlock_nil, exec, readSrc32, isa, ea_at,
    State.load32, State.setReg32, State.setReg, hrdi, h0, h1, h2, h3, h4, h5, h6, h7, ite_true, ite_false,
    Option.map_some, Option.some.injEq, exists_eq_left']
  simp only [stateAt_get _ _ (show 0 < 8 by decide), stateAt_get _ _ (show 1 < 8 by decide),
    stateAt_get _ _ (show 2 < 8 by decide), stateAt_get _ _ (show 3 < 8 by decide),
    stateAt_get _ _ (show 4 < 8 by decide), stateAt_get _ _ (show 5 < 8 by decide),
    stateAt_get _ _ (show 6 < 8 by decide), stateAt_get _ _ (show 7 < 8 by decide)]
  simp (config := {decide := true}) [pubRegs]

theorem vars0 (s : State) (v : HashValue) : Vars 0 s v ↔
    s.gpr .rax = v[0].setWidth 64 ∧ s.gpr .rbx = v[1].setWidth 64 ∧
    s.gpr .rdx = v[2].setWidth 64 ∧ s.gpr .r8 = v[3].setWidth 64 ∧
    s.gpr .r9 = v[4].setWidth 64 ∧ s.gpr .r10 = v[5].setWidth 64 ∧
    s.gpr .r11 = v[6].setWidth 64 ∧ s.gpr .r12 = v[7].setWidth 64 ∧
    s.gpr .r13 = (v[1] ^^^ v[2]).setWidth 64 := Iff.rfl

theorem initCarry_ok {s : State} {v : HashValue} (hv : Vars8 s v) :
    WP isa (.block initCarry) s fun s₁ => Vars 0 s₁ v ∧ Keeps s s₁ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
  apply WP.of_runBlock
  rw [initCarry_eq]
  simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLeDiff, and_self, vars0, Keeps, runBlock_cons, runStep_some,
    runBlock_nil, exec, execAlu32, readSrc32, isa, State.setReg32, State.setReg, arithFlags, State.setFlags,
    h0, h1, h2, h3, h4, h5, h6, h7, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial, trivial, trivial, fun r hr => by
    simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl, trivial⟩

set_option simprocs false in
theorem addState_ok {s₀ : State} (hp : PreN 560 s₀) {s : State} (V H : HashValue) (hv : Vars8 s V)
    (hrdi : s.gpr .rdi = st s₀) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr)
    (hH : ∀ k : Nat, (hk : k < 8) →
      s.mem.readW (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 = H[k]) :
    WP isa (.block addState) s fun s' =>
      s'.mem = writeState s.mem (st s₀) (Vector.zipWith (· + ·) V H) ∧
      Vars8 s' (Vector.zipWith (· + ·) V H) ∧
      (∀ r ∈ pubRegs, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧
      s'.ymmHi = s.ymmHi := by
  obtain hin : ∀ k : Nat, k < 8 →
      InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  obtain hout : ∀ k : Nat, k < 8 →
      InRegions s.wr (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hwr]; exact fun k hk => hp.out_state hk
  obtain i0 := hin 0 (by decide); have i1 := hin 1 (by decide); have i2 := hin 2 (by decide)
  obtain i3 := hin 3 (by decide); have i4 := hin 4 (by decide); have i5 := hin 5 (by decide)
  obtain i6 := hin 6 (by decide); have i7 := hin 7 (by decide)
  obtain o0 := hout 0 (by decide); have o1 := hout 1 (by decide); have o2 := hout 2 (by decide)
  obtain o3 := hout 3 (by decide); have o4 := hout 4 (by decide); have o5 := hout 5 (by decide)
  obtain o6 := hout 6 (by decide); have o7 := hout 7 (by decide)
  obtain m0 := hH 0 (by decide); have m1 := hH 1 (by decide); have m2 := hH 2 (by decide)
  obtain m3 := hH 3 (by decide); have m4 := hH 4 (by decide); have m5 := hH 5 (by decide)
  obtain m6 := hH 6 (by decide); have m7 := hH 7 (by decide)
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hv
  apply WP.of_runBlock
  rw [addState_eq]
  simp (config := {decide := true}) only [runBlock_cons, runStep_some,
    runBlock_nil, exec, execAlu32, readSrc32,
    isa, ea_at, State.load32, State.store32, State.setReg32, State.setReg, arithFlags,
    State.setFlags, hrdi, i0, i1, i2, i3, i4, i5, i6, i7, o0, o1, o2, o3, o4, o5, o6, o7,
    m0, m1, m2, m3, m4, m5, m6, m7, v0, v1, v2, v3, v4, v5, v6, v7, ite_true, ite_false,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, fun r hr => ?_, trivial⟩
  · simp only [writeState, Vector.getElem_zipWith]
  · simp (config := {decide := true}) only [Vars8, Vector.getElem_zipWith, ite_true, ite_false, and_self]
  · simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- After loading words `0 … 4n-1` of both blocks, from the state `sL`. -/
structure LdInv (M₀ M₁ : Block) (sL : State) (n : Nat) (s : State) : Prop where
  gpr : s.gpr = sL.gpr
  rd : s.rd = sL.rd
  wr : s.wr = sL.wr
  mem : s.mem = sL.mem
  masks : Masks s
  msgs : ∀ k < n, s.xmm (msg k) = quad M₁ k ∧ s.ymmHi (msg k) = quad M₀ k

theorem load_step {M₀ M₁ : Block} {p₀ p₁ : Addr} {sL : State}
    (hrsi : sL.gpr .rsi = p₀) (hr15 : sL.gpr .r15 = p₁)
    (hin : ∀ n : Nat, n < 4 → InRegions (sL.rd ++ sL.wr) (p₀ + BitVec.ofInt 64 ((16 * n : Nat) : Int)) 16 ∧
      InRegions (sL.rd ++ sL.wr) (p₁ + BitVec.ofInt 64 ((16 * n : Nat) : Int)) 16)
    (hb₀ : ∀ t : Nat, t < 16 → bswap32 (sL.mem.readW (p₀ + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W M₀ t)
    (hb₁ : ∀ t : Nat, t < 16 → bswap32 (sL.mem.readW (p₁ + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W M₁ t)
    {n : Nat} (hn : n < 4) {s : State} (h : LdInv M₀ M₁ sL n s) :
    WP isa (.block (load n)) s (LdInv M₀ M₁ sL (n + 1)) := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h.masks
  refine WP.mono (load_ok (p₀ := p₀) (p₁ := p₁) (M₀ := M₀) (M₁ := M₁) hn s (by rw [h.gpr]; exact hrsi)
    (by rw [h.gpr]; exact hr15) (by rw [h.rd, h.wr]; exact (hin n hn).1) (by rw [h.rd, h.wr]; exact (hin n hn).2)
    k5 k6 (by rw [h.mem]; exact hb₀) (by rw [h.mem]; exact hb₁))
    fun s' ⟨ex, ey, hx, hg, hm, hrd, hwr⟩ => ⟨hg.trans h.gpr, hrd.trans h.rd, hwr.trans h.wr, hm.trans h.mem,
      masks_of h.masks fun r hr => hx r (sched_other n r (by rcases hr with h | h | h <;> simp [h])).1
        (by rcases hr with rfl | rfl | rfl <;> decide), ?_⟩
  intro k hk
  by_cases hkn : k = n
  · subst hkn; exact ⟨ex, ey⟩
  · have o₁ := (msg_ne k n (by omega_arith) (by omega_arith)).1
    obtain o₂ := (sched_other k tmp (by simp)).1
    rw [(hx _ (Ne.symm o₁) (Ne.symm o₂)).1, (hx _ (Ne.symm o₁) (Ne.symm o₂)).2]
    exact h.msgs k (by omega_arith)

/-! ## Counting the blocks -/

theorem e1 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
theorem e2 : BitVec.signExtend 64 (2 : BitVec 32) = 2 := by decide
theorem e64 : BitVec.signExtend 64 (64 : BitVec 32) = 64 := by decide
theorem e128 : BitVec.signExtend 64 (128 : BitVec 32) = 128 := by decide

theorem pub_ne15 {r : Reg} (hr : r ∈ pubRegs) : r ≠ .r15 := by
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

theorem pub_neDx {r : Reg} (hr : r ∈ pubRegs) : r ≠ .rdx := by
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

theorem setup_ok (s : State) :
    WP isa (.block [.mov T (.reg .rsi), .alu .cmp .rdx (.imm 1)]) s fun s' =>
      eval .e s' = some (s.gpr .rdx - 1 == 0) ∧ s'.gpr .r15 = s.gpr .rsi ∧
      (∀ r, r ≠ .r15 → s'.gpr r = s.gpr r) ∧ Keeps s s' := by
  apply WP.of_runBlock
  simp only [T, Keeps, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    readSrc, isa, State.setReg, arithFlags, State.setFlags, e1, reduceCtorEq, ↓reduceIte,
    Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [eval], trivial, fun r h1 => by simp [h1], trivial, trivial, trivial,
    fun r hr => by simp [pub_ne15 hr], trivial, trivial⟩

theorem next_ok (s : State) :
    WP isa (.block [.alu .add T (.imm 64)]) s fun s' =>
      s'.gpr .r15 = s.gpr .r15 + 64 ∧ (∀ r, r ≠ .r15 → s'.gpr r = s.gpr r) ∧ Keeps s s' := by
  apply WP.of_runBlock
  simp only [↓reduceIte, Nat.reducePow, and_self, T, Keeps, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    readSrc, isa, State.setReg, arithFlags, State.setFlags, e64, Option.bind_some,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun r hr => by simp [hr], trivial, trivial, trivial, fun r hr => by simp [pub_ne15 hr], trivial⟩

/-- Where the blocks' address is kept. -/
abbrev spA (scr : Addr) : Addr := Spill.slot scr 504

theorem enter_ok (s : State) (h : InRegions s.wr (spA (s.gpr .rcx)) 8) :
    WP isa (.block enter) s fun s' =>
      s'.gpr .rsi = BitVec.ofNat 64 0 ∧ (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem.writeW (spA (s.gpr .rcx)) (s.gpr .rsi) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi := by
  apply WP.of_runBlock
  simp only [enter, spill, at_, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, execAlu32, isa,
    State.store64, Spill.ea_slot, h, ↓reduceIte, State.setReg, State.setReg32, arithFlags, State.setFlags,
    BitVec.xor_self, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨by simp, fun r h1 => by simp [h1], trivial, trivial, trivial, trivial, trivial⟩

theorem out_spill {s₀ : State} (hp : PreN 560 s₀) {s : State} (hwr : s.wr = s₀.wr) :
    InRegions s.wr (spA (scr s₀)) 8 :=
  ⟨scrR s₀, by simp [hwr, hp.wr], Offset.contains_base _ (by decide) (by decide)⟩

theorem in_spill {s₀ : State} (hp : PreN 560 s₀) {s : State} (hwr : s.wr = s₀.wr) :
    InRegions (s.rd ++ s.wr) (spA (scr s₀)) 8 := by
  obtain ⟨r, hr, hc⟩ := out_spill hp hwr
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem ea_spill {s : State} {s₀ : State} (h : s.gpr .rcx = scr s₀) : s.ea spill = spA (scr s₀) := by
  rw [spill, ea_at, ofInt_natCast, h]

/-- The blocks' address is loaded back. -/
theorem reload_ok {s₀ : State} (hp : PreN 560 s₀) {s : State} (hrcx : s.gpr .rcx = scr s₀)
    (hwr : s.wr = s₀.wr) {a : BitVec 64} (ha : s.mem.readW (spA (scr s₀)) 64 = a) :
    WP isa (.block [.mov .rsi (.mem spill)]) s fun s' =>
      s'.gpr .rsi = a ∧ (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi := by
  have hi := in_spill hp hwr
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, isa, State.load64, State.setReg,
    ea_spill hrcx, hi, ha, ↓reduceIte, Option.map_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun r hr => by simp [hr], trivial, trivial, trivial, trivial, trivial⟩

theorem cmp_ok {s₀ : State} (hp : PreN 560 s₀) {s : State} (hrcx : s.gpr .rcx = scr s₀)
    (hwr : s.wr = s₀.wr) {c : BitVec 64} (hc : s.mem.readW (leftA s₀) 64 = c) :
    WP isa (.block [.mov T (.mem left), .alu .cmp T (.imm 1)]) s fun s' =>
      eval .e s' = some (c - 1 == 0) ∧ (∀ r, r ≠ .r15 → s'.gpr r = s.gpr r) ∧ Keeps s s' := by
  have hi := in_left hp hwr
  have ha : s.ea left = leftA s₀ := ea_left hrcx
  apply WP.of_runBlock
  simp only [T, Keeps, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    readSrc, isa, State.load64, State.setReg, arithFlags, State.setFlags, e1, ha, hi, hc, ↓reduceIte,
    Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [eval], fun r hr => by simp [hr], trivial, trivial, trivial,
    fun r hr => by simp [pub_ne15 hr], trivial, trivial⟩

theorem adv_ok {s₀ : State} (hp : PreN 560 s₀) {s : State} (hrcx : s.gpr .rcx = scr s₀)
    (hwr : s.wr = s₀.wr) {c : BitVec 64} (hc : s.mem.readW (leftA s₀) 64 = c) (a b : BitVec 32) :
    WP isa (.block (advance a b)) s fun s' =>
      eval .ne s' = some (!(c - b.signExtend 64 == 0)) ∧
      s'.gpr .rsi = s.gpr .rsi + a.signExtend 64 ∧ s'.gpr .rdx = c - b.signExtend 64 ∧
      (∀ r, r ≠ .rsi → r ≠ .rdx → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem.writeW (leftA s₀) (c - b.signExtend 64) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi := by
  have hi := in_left hp hwr
  have ho := out_left hp hwr
  have ha : ∀ s : State, s.gpr .rcx = scr s₀ → s.ea left = leftA s₀ := fun _ h => ea_left h
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, advance, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    readSrc, isa, State.load64, State.store64, State.setReg, arithFlags, State.setFlags, ha, hrcx, hi, ho, hc,
    Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [eval], trivial, trivial, fun r h1 h2 => by simp [h1, h2], trivial, trivial, trivial, trivial, trivial⟩

/-! ## Regions -/

/-- The part of the scratch space that the blocks' code writes: the sums, and
where it keeps `rsi`. -/
abbrev wRegion (scr : Addr) : Region := ⟨scr, 512⟩

theorem frame_k {p : Addr} {m m' : Mem} (h : Frame [kRegion p] m m') : Frame [wRegion p] m m' :=
  h.sub fun r hr => ⟨wRegion p, List.mem_singleton_self _, by
    rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega_arith)⟩

theorem frame_spill {p : Addr} {m m' : Mem} (h : Frame [wRegion p] m m') (v : BitVec 64) :
    Frame [wRegion p] m (m'.writeW (spA p) v) :=
  h.writeW (List.mem_singleton_self _) _ (Offset.contains_base p (by decide) (by decide))

theorem wsub (p : Addr) : Region.Sub (wRegion p) ⟨p, 560⟩ := Region.sub_prefix (by omega_arith)

theorem saved_frame {s₀ : State} (hp : PreN 560 s₀) {m m' : Mem} (h : Saved s₀ m)
    (hf : Frame [wRegion (scr s₀)] m m' ∨ Frame [stR s₀] m m') : Saved s₀ m' := by
  rcases hf with hf | hf <;> refine Spill.Saved.frame h hf fun p hp' r hr => ?_ <;>
    rw [List.mem_singleton.mp hr] <;> have := saved_bound p hp'
  · exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)
  · exact Region.Disjoint.sub_left hp.st_scr.symm (Offset.sub_base _ (by omega_arith))

theorem left_frame {s₀ : State} (hp : PreN 560 s₀) {m m' : Mem}
    (hf : Frame [wRegion (scr s₀)] m m' ∨ Frame [stR s₀] m m') :
    m'.readW (leftA s₀) 64 = m.readW (leftA s₀) 64 := by
  rcases hf with hf | hf <;> refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide) <;>
    rw [List.mem_singleton.mp hr]
  · exact Offset.disjoint_base _ (by decide) (by decide)
  · exact Region.Disjoint.sub_left hp.st_scr.symm (Offset.sub_base _ (by decide))

theorem spill_frame_st {s₀ : State} (hp : PreN 560 s₀) {m m' : Mem} (hf : Frame [stR s₀] m m') :
    m'.readW (spA (scr s₀)) 64 = m.readW (spA (scr s₀)) 64 :=
  hf.readW (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact Region.Disjoint.sub_left hp.st_scr.symm (Offset.sub_base _ (by decide))) (by decide)

theorem spill_frame_k {p : Addr} {m m' : Mem} (hf : Frame [kRegion p] m m') :
    m'.readW (spA p) 64 = m.readW (spA p) 64 :=
  hf.readW (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base _ (by decide) (by decide)) (by decide)

theorem kmem_frame_st {s₀ : State} (hp : PreN 560 s₀) {m m' : Mem} {M : Block} {k : Nat} (hk : k < 16)
    (h : KMem m (scr s₀) M k) (hf : Frame [stR s₀] m m') : KMem m' (scr s₀) M k :=
  (hf.readW (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact Region.Disjoint.sub_left hp.st_scr.symm (Offset.sub_base _ (by omega_arith))) (by decide)).trans h

theorem state_frame_w {s₀ : State} (hp : PreN 560 s₀) {m m' : Mem} (hf : Frame [wRegion (scr s₀)] m m') :
    stateAt m' (st s₀) = stateAt m (st s₀) := by
  apply stateAt_eq
  intro k hk
  rw [hf.readW (contains_offset' (off := 4 * k) (len := 32) (by omega_arith) (by omega_arith))
    (by simpa using Region.Disjoint.sub_right hp.st_scr (wsub _)) (by decide), ← stateAt_get _ _ hk]

/-! ## The loop invariant -/

/-- What holds between blocks, after `i` of them. -/
structure Common (s₀ : State) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = st s₀
  rcx : s.gpr .rcx = scr s₀
  rsp : s.gpr .rsp = s₀.gpr .rsp
  rbp : s.gpr .rbp = s₀.gpr .rbp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [stR s₀, scrR s₀] s₀.mem s.mem
  state : stateAt s.mem (st s₀) = compressBlocks (H₀ s₀) s₀.mem (bp s₀) i
  saved : Saved s₀ s.mem
  masks : Masks s

/-- The loop invariant, at the start of block `i`. -/
structure LInv (s₀ : State) (i : Nat) (s : State) : Prop extends Common s₀ i s where
  rsi : s.gpr .rsi = blkAddr s₀ i
  rdx : s.gpr .rdx = BitVec.ofNat 64 (nb s₀ - i)
  left : s.mem.readW (leftA s₀) 64 = BitVec.ofNat 64 (nb s₀ - i)

/-- The block in lane 0: the next one if there is one, else block `i` again. -/
abbrev nxt (s₀ : State) (i : Nat) : Nat := if nb s₀ - i = 1 then i else i + 1

/-- After the first block of an iteration. -/
structure Mid (s₀ : State) (i : Nat) (s : State) : Prop extends Common s₀ (i + 1) s where
  rsi : s.gpr .rsi = blkAddr s₀ i
  left : s.mem.readW (leftA s₀) 64 = BitVec.ofNat 64 (nb s₀ - i)
  vars : Vars8 s (compressBlocks (H₀ s₀) s₀.mem (bp s₀) (i + 1))
  kmem : ∀ k < 16, KMem s.mem (scr s₀) (blk s₀ (nxt s₀ i)) k
  e : eval .e s = some (nb s₀ - i == 1)

theorem sub_one_eq {s₀ : State} (hp : PreN 560 s₀) {i : Nat} (hi : i < nb s₀) :
    (BitVec.ofNat 64 (nb s₀ - i) - 1 == 0) = (nb s₀ - i == 1) := by
  have := hp.nb_lt
  obtain hn : nb s₀ - i < 2 ^ 64 := by omega_arith
  obtain h1 : 1 ≤ nb s₀ - i := by omega_arith
  generalize nb s₀ - i = n at *
  by_cases h : n = 1
  · subst h; decide
  · have h' : BitVec.ofNat 64 n - 1 ≠ 0 := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Offset.ofNat_sub_ofNat h1]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)] at this
      exact h (by have h2 : n - 1 = 0 := this; omega_arith)
    rw [beq_eq_false_iff_ne.mpr h', beq_eq_false_iff_ne.mpr h]

theorem blk_read {s₀ : State} (hp : PreN 560 s₀) {i : Nat} (hi : i < nb s₀) {m m' : Mem}
    (hf : Frame [stR s₀, scrR s₀] s₀.mem m) (hf' : Frame [wRegion (scr s₀)] m m') :
    ∀ t : Nat, t < 16 → bswap32 (m'.readW (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) =
      W (blk s₀ i) t := by
  intro t ht
  rw [hf'.readW (hp.blk_contains hi ht) (by simpa using Region.Disjoint.sub_right hp.blk_scr (wsub _)) (by decide),
    hf.readW (hp.blk_contains hi ht) (by simpa using ⟨hp.blk_st, hp.blk_scr⟩) (by decide)]
  exact blk_word i t ht

theorem sub_w {s₀ : State} {m m' : Mem} (h : Frame [wRegion (scr s₀)] m m') : Frame [stR s₀, scrR s₀] m m' :=
  h.sub fun r hr => ⟨scrR s₀, by simp, by rw [List.mem_singleton.mp hr]; exact wsub _⟩

theorem sub_st {s₀ : State} {m m' : Mem} (h : Frame [stR s₀] m m') : Frame [stR s₀, scrR s₀] m m' :=
  h.sub fun r hr => ⟨stR s₀, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩

/-- The first block of an iteration. -/
theorem first_ok {s₀ : State} (hp : PreN 560 s₀) {i : Nat} (hi : i < nb s₀) {s : State} (hL : LInv s₀ i s) :
    WP isa first s (Mid s₀ i) := by
  have := hp.nb_lt
  obtain hscr : (⟨scr s₀, 560⟩ : Region) ∈ s₀.wr := by simp [hp.wr]
  obtain hj : nxt s₀ i < nb s₀ := by simp only [nxt]; split <;> omega_arith
  obtain hb := sub_one_eq hp hi
  refine WP.seq (WP.mono (setup_ok s) fun s₁ ⟨he₁, h15₁, hg₁, hk₁⟩ => ?_)
  rw [hL.rdx] at he₁
  refine WP.seq (WP.mono (Q := fun (s₂ : State) => s₂.gpr .r15 = blkAddr s₀ (nxt s₀ i) ∧ Keeps s s₂) ?_
    fun s₂ ⟨h15₂, hk₂⟩ => ?_)
  · refine WP.ite _ he₁ (fun h => ?_) (fun h => ?_)
    · rw [hb, beq_iff_eq] at h
      refine WP.block_nil ⟨?_, hk₁⟩
      simp only [nxt, h, ↓reduceIte, h15₁, hL.rsi]
    · refine WP.mono (next_ok s₁) fun s₂ ⟨e15, eg, ek⟩ => ⟨?_, hk₁.trans ek⟩
      rw [hb, beq_eq_false_iff_ne] at h
      rw [e15, h15₁, hL.rsi]
      simp only [nxt, h, ↓reduceIte, blkAddr]
      rw [BitVec.add_assoc, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add,
      show 64 * (i + 1) = 64 * i + 64 by omega_arith]
  obtain ⟨hm₂, hrd₂, hwr₂, pub₂, hx₂, hy₂⟩ := hk₂
  obtain hrsi₂ : s₂.gpr .rsi = blkAddr s₀ i := (pub₂ .rsi (by decide)).trans hL.rsi
  obtain hf₂ : Frame [stR s₀, scrR s₀] s₀.mem s₂.mem := hm₂ ▸ hL.frame
  obtain hin : ∀ n : Nat, n < 4 →
      InRegions (s₂.rd ++ s₂.wr) (blkAddr s₀ i + BitVec.ofInt 64 ((16 * n : Nat) : Int)) 16 ∧
      InRegions (s₂.rd ++ s₂.wr) (blkAddr s₀ (nxt s₀ i) + BitVec.ofInt 64 ((16 * n : Nat) : Int)) 16 :=
    fun n hn => by rw [hrd₂, hwr₂, hL.rd, hL.wr]; exact ⟨ShaNi.PreN.in_blk16 hp hi hn, ShaNi.PreN.in_blk16 hp hj hn⟩
  obtain step := fun {n : Nat} (hn : n < 4) {x : State} (h : LdInv (blk s₀ i) (blk s₀ (nxt s₀ i)) s₂ n x) =>
    load_step hrsi₂ h15₂ hin (blk_read hp hi hf₂ (Frame.refl _ _)) (blk_read hp hj hf₂ (Frame.refl _ _)) hn h
  obtain h₀ : LdInv (blk s₀ i) (blk s₀ (nxt s₀ i)) s₂ 0 s₂ :=
    ⟨rfl, rfl, rfl, rfl, by rw [Masks, hx₂, hy₂]; exact hL.masks, fun _ h => absurd h (by omega_arith)⟩
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff,
    WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (step (by omega_arith) h₀) fun x₁ h₁ => ?_
  refine WP.mono (step (by omega_arith) h₁) fun x₂ h₂ => ?_
  refine WP.mono (step (by omega_arith) h₂) fun x₃ h₃ => ?_
  refine WP.mono (step (by omega_arith) h₃) fun s₃ ld => ?_
  obtain hg₃ : ∀ r ∈ pubRegs, s₃.gpr r = s.gpr r := fun r hr => by rw [ld.gpr, pub₂ r hr]
  obtain hrd₃ : s₃.rd = s₀.rd := by rw [ld.rd, hrd₂, hL.rd]
  obtain hwr₃ : s₃.wr = s₀.wr := by rw [ld.wr, hwr₂, hL.wr]
  obtain hm₃ : s₃.mem = s.mem := ld.mem.trans hm₂
  refine WP.mono (loadState_ok hp ((hg₃ .rdi (by decide)).trans hL.rdi) hrd₃ hwr₃) fun s₄ ⟨hv₄, hk₄⟩ => ?_
  refine WP.mono (initCarry_ok hv₄) fun s₅ ⟨hv₅, hk₅⟩ => ?_
  obtain ⟨hm₅, hrd₅, hwr₅, pub₅, hx₅, hy₅⟩ := hk₄.trans hk₅
  obtain hrcx₅ : s₅.gpr .rcx = scr s₀ := by rw [pub₅ .rcx (by decide), hg₃ .rcx (by decide)]; exact hL.rcx
  rw [hm₃, hL.state] at hv₅
  refine WP.mono (enter_ok s₅ (by rw [hrcx₅]; exact out_spill hp (hwr₅.trans hwr₃)))
    fun sB ⟨hrsiB, hgB, hmB, hrdB, hwrB, hxB, hyB⟩ => ?_
  rw [hrcx₅, pub₅ .rsi (by decide), hg₃ .rsi (by decide), hL.rsi, hm₅, hm₃] at hmB
  obtain hrcxB : sB.gpr .rcx = scr s₀ := (hgB _ (by decide)).trans hrcx₅
  obtain hwrB' : sB.wr = s₀.wr := by rw [hwrB, hwr₅, hwr₃]
  obtain hS : Sched (blk s₀ i) (blk s₀ (nxt s₀ i)) (scr s₀) sB 0 0 sB :=
    ⟨fun _ _ => rfl, rfl, rfl, by rw [Masks, hxB, hyB, hx₅, hy₅]; exact ld.masks,
      Frame.refl _ _, fun k hk => absurd hk (by omega_arith), fun k hk => absurd hk (by omega_arith),
      fun k _ hk => by rw [hxB, hyB, hx₅, hy₅]; exact ld.msgs k (by omega_arith)⟩
  refine WP.mono (sums_ok hrcxB (hwrB' ▸ hscr) hS hrsiB) fun sC ⟨hSC, hgC⟩ => ?_
  obtain hG : GInv (compressBlocks (H₀ s₀) s₀.mem (bp s₀) i) (blk s₀ i) (blk s₀ (nxt s₀ i)) (scr s₀) sB 0 0 sC :=
    ⟨hv₅.of_gpr fun r h h' => (hgC r h).trans (hgB r h'), hSC, (hgC _ (by decide)).trans hrsiB⟩
  refine WP.seq (WP.mono (loop1_ok _ _ _ _ sB hrcxB (hwrB' ▸ hscr) hG) fun s₆ ⟨hv₆, hS₆, _⟩ => ?_)
  obtain hfB : Frame [wRegion (scr s₀)] s.mem sB.mem := by rw [hmB]; exact frame_spill (Frame.refl _ _) _
  obtain hf₆ : Frame [wRegion (scr s₀)] s.mem s₆.mem := hfB.trans (frame_k hS₆.frame)
  obtain pub₆ : ∀ r ∈ pubB, s₆.gpr r = s.gpr r := fun r hr => by
    rw [hS₆.pub r hr, hgB r (pubB_ne hr).2.1, pub₅ r (pubB_sub hr), hg₃ r (pubB_sub hr)]
  obtain hrd₆ : s₆.rd = s₀.rd := by rw [hS₆.rd, hrdB, hrd₅, hrd₃]
  obtain hwr₆ : s₆.wr = s₀.wr := by rw [hS₆.wr, hwrB']
  obtain hH₆ : ∀ k : Nat, (hk : k < 8) → s₆.mem.readW (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 =
      (compressBlocks (H₀ s₀) s₀.mem (bp s₀) i)[k] :=
    fun k hk => by rw [← hL.state, ← stateAt_get _ _ hk, state_frame_w hp hf₆]
  rw [WP.block_append_iff]
  refine WP.mono (addState_ok hp _ _ (Vars.vars8 hv₆) ((pub₆ .rdi (by decide)).trans hL.rdi) hrd₆ hwr₆
    hH₆) fun s₇ ⟨hm₇, hv₇, pub₇, hrd₇, hwr₇, hx₇, hy₇⟩ => ?_
  obtain hfw : Frame [stR s₀] s₆.mem s₇.mem := by
    rw [hm₇]; exact frame_writeState (Frame.refl _ _) _
  obtain hl₇ : s₇.mem.readW (leftA s₀) 64 = BitVec.ofNat 64 (nb s₀ - i) := by
    rw [left_frame hp (.inr hfw), left_frame hp (.inl hf₆), hL.left]
  obtain ha₇ : s₇.mem.readW (spA (scr s₀)) 64 = blkAddr s₀ i := by
    rw [spill_frame_st hp hfw, spill_frame_k hS₆.frame, hmB]; exact Mem.readW_writeW_self64 _ _ _
  obtain pub₇' : ∀ r ∈ pubB, s₇.gpr r = s.gpr r := fun r hr => (pub₇ r (pubB_sub hr)).trans (pub₆ r hr)
  obtain hrcx₇ : s₇.gpr .rcx = scr s₀ := (pub₇' .rcx (by decide)).trans hL.rcx
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (reload_ok hp hrcx₇ (hwr₇.trans hwr₆) ha₇) fun s₈ ⟨hrsi₈, hg₈, hm₈, hrd₈, hwr₈, hx₈, hy₈⟩ => ?_
  refine WP.mono (cmp_ok hp ((hg₈ _ (by decide)).trans hrcx₇) (hwr₈.trans (hwr₇.trans hwr₆))
    (c := BitVec.ofNat 64 (nb s₀ - i)) (by rw [hm₈]; exact hl₇)) fun s₉ ⟨he₉, hg₉, hk₉⟩ => ?_
  obtain ⟨hm₉, hrd₉, hwr₉, pub₉, hx₉, hy₉⟩ := hk₉
  obtain pub : ∀ r ∈ pubB, s₉.gpr r = s.gpr r := fun r hr => by
    rw [hg₉ r (pubB_ne hr).1, hg₈ r (pubB_ne hr).2.1, pub₇' r hr]
  obtain hm₉' : s₉.mem = s₇.mem := hm₉.trans hm₈
  obtain hc : Vector.zipWith (· + ·) (Spec.Sha256.rounds (compressBlocks (H₀ s₀) s₀.mem (bp s₀) i) (blk s₀ i) (16 * 4 + 4 * 0))
      (compressBlocks (H₀ s₀) s₀.mem (bp s₀) i) = compressBlocks (H₀ s₀) s₀.mem (bp s₀) (i + 1) := by
    rw [compressBlocks_succ]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pub .rdi (by decide)]; exact hL.rdi
  · rw [pub .rcx (by decide)]; exact hL.rcx
  · rw [pub .rsp (by decide)]; exact hL.rsp
  · rw [pub .rbp (by decide)]; exact hL.rbp
  · rw [hrd₉, hrd₈, hrd₇]; exact hrd₆
  · rw [hwr₉, hwr₈, hwr₇]; exact hwr₆
  · rw [hm₉']; exact hL.frame.trans ((sub_w hf₆).trans (sub_st hfw))
  · rw [hm₉', hm₇, stateAt_writeState]; exact hc
  · rw [hm₉']; exact saved_frame hp (saved_frame hp hL.saved (.inl hf₆)) (.inr hfw)
  · rw [Masks, hx₉, hy₉, hx₈, hy₈, hx₇, hy₇]; exact hS₆.masks
  · rw [pub₉ .rsi (by decide)]; exact hrsi₈
  · rw [hm₉']; exact hl₇
  · simp only [Vars8, hg₉, hg₈, ne_eq, reduceCtorEq, not_false_eq_true]; rw [← hc]; exact hv₇
  · intro k hk
    rw [hm₉']
    exact kmem_frame_st hp hk (hS₆.kmem k (by omega_arith)) hfw
  · rw [he₉, hb]

/-! ## The end of an iteration -/

/-- Before block `k`, or after the last one: ZF says which. -/
def Next (s₀ : State) (k : Nat) (s : State) : Prop :=
  LInv s₀ k s ∧ eval .ne s = some (!(BitVec.ofNat 64 (nb s₀ - k) == 0))

theorem adv_common {s₀ : State} (hp : PreN 560 s₀) {i d : Nat} {s : State} (h : Common s₀ (i + d) s)
    (hd : i + d ≤ nb s₀) (hrsi : s.gpr .rsi = blkAddr s₀ i)
    (hl : s.mem.readW (leftA s₀) 64 = BitVec.ofNat 64 (nb s₀ - i)) {a b : BitVec 32}
    (ha : a.signExtend 64 = BitVec.ofNat 64 (64 * d)) (hb : b.signExtend 64 = BitVec.ofNat 64 d) :
    WP isa (.block (advance a b)) s (Next s₀ (i + d)) := by
  have hc : BitVec.ofNat 64 (nb s₀ - i) - b.signExtend 64 = BitVec.ofNat 64 (nb s₀ - (i + d)) := by
    rw [hb, Offset.ofNat_sub_ofNat (by omega_arith), Nat.sub_sub]
  refine WP.mono (adv_ok hp h.rcx h.wr hl a b) fun s' ⟨he, hrsi', hrdx, hg, hm, hrd, hwr, hx, hy⟩ => ?_
  rw [hc] at he hrdx hm
  have hf : Frame [⟨leftA s₀, 8⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨⟨⟨by rw [hg _ (by decide) (by decide)]; exact h.rdi, by rw [hg _ (by decide) (by decide)]; exact h.rcx,
    by rw [hg _ (by decide) (by decide)]; exact h.rsp, by rw [hg _ (by decide) (by decide)]; exact h.rbp,
    hrd.trans h.rd, hwr.trans h.wr, ?_, ?_, ?_, ?_⟩, ?_, hrdx, ?_⟩, he⟩
  · exact h.frame.trans (hf.sub fun r hr => ⟨scrR s₀, by simp, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by decide)⟩)
  · refine (stateAt_eq fun k hk => ?_).trans h.state
    rw [hf.readW (contains_offset' (by omega_arith) (by omega_arith)) (r := stR s₀)
      (by simpa using Region.Disjoint.sub_right hp.st_scr (Offset.sub_base _ (by decide)))
      (by decide), stateAt_get _ _ hk]
  · rw [hm]; exact Spill.Saved.writeW h.saved _ (by decide) (by decide) (by decide)
  · rw [Masks, hx, hy]; exact h.masks
  · rw [hrsi', hrsi, ha]; simp only [blkAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  · rw [hm]; exact Mem.readW_writeW_self64 _ _ _

/-- The loop exits after the last block, or goes on with block `k`. -/
theorem exit_or_next {s₀ : State} (hp : PreN 560 s₀) {i : Nat} {s : State}
    (h : ∃ k, i < k ∧ k ≤ nb s₀ ∧ Next s₀ k s) :
    (eval .ne s = some false ∧ Common s₀ (nb s₀) s) ∨
      (eval .ne s = some true ∧ ∃ i', i < i' ∧ i' < nb s₀ ∧ LInv s₀ i' s) := by
  obtain ⟨k, hk, hk', hc, he⟩ := h
  by_cases hlast : k = nb s₀
  · left
    subst hlast
    refine ⟨by rw [he]; simp, hc.toCommon⟩
  · right
    have := hp.nb_lt
    obtain h0 : BitVec.ofNat 64 (nb s₀ - k) ≠ 0 := by
      intro h
      obtain h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)] at h'
      simp at h'
      omega_arith
    exact ⟨by rw [he]; simpa using h0, k, hk, by omega_arith, hc⟩

theorem lone_ok {s₀ : State} (hp : PreN 560 s₀) {i : Nat} (hi : i < nb s₀) {s : State} (hM : Mid s₀ i s) :
    WP isa (.block (advance 64 1)) s (Next s₀ (i + 1)) :=
  adv_common hp hM.toCommon hi hM.rsi hM.left (by decide) (by decide)

theorem second_ok {s₀ : State} (hp : PreN 560 s₀) {i : Nat} (hi : i + 2 ≤ nb s₀) {s : State} (hM : Mid s₀ i s) :
    WP isa second s (Next s₀ (i + 2)) := by
  obtain hw := hM.kmem
  rw [show nxt s₀ i = i + 1 by simp only [nxt, show nb s₀ - i ≠ 1 by omega_arith, ↓reduceIte]] at hw
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (initCarry_ok hM.vars) fun s₁ ⟨hv₁, hm₁, hrd₁, hwr₁, pub₁, hx₁, hy₁⟩ => ?_
  obtain hrcx₁ : s₁.gpr .rcx = scr s₀ := (pub₁ .rcx (by decide)).trans hM.rcx
  refine WP.mono (enter_ok s₁ (by rw [hrcx₁]; exact out_spill hp (hwr₁.trans hM.wr)))
    fun s₂ ⟨hrsi₂, hg₂, hm₂, hrd₂, hwr₂, hx₂, hy₂⟩ => ?_
  rw [hrcx₁, pub₁ .rsi (by decide), hM.rsi, hm₁] at hm₂
  obtain hrcx₂ : s₂.gpr .rcx = scr s₀ := (hg₂ _ (by decide)).trans hrcx₁
  refine WP.seq (WP.mono (loop2_ok _ (blk s₀ (i + 1)) (scr s₀) s₂ hrcx₂ (by rw [hwr₂, hwr₁, hM.wr, hp.wr]; simp)
    (fun k hk => by rw [hm₂]; exact kmem_write _ (by omega_arith) (by decide) (hw k hk))
    (hv₁.of_gpr fun r _ h => hg₂ r h) hrsi₂) fun s₃ ⟨hv₃, hm₃, hrd₃, hwr₃, hg₃, hx₃, hy₃⟩ => ?_)
  obtain hf₃ : Frame [wRegion (scr s₀)] s.mem s₃.mem := by
    rw [hm₃, hm₂]; exact frame_spill (Frame.refl _ _) _
  obtain pub₃ : ∀ r ∈ pubB, s₃.gpr r = s.gpr r := fun r hr => by
    rw [hg₃ r hr, hg₂ r (pubB_ne hr).2.1, pub₁ r (pubB_sub hr)]
  obtain hrd₃' : s₃.rd = s₀.rd := by rw [hrd₃, hrd₂, hrd₁]; exact hM.rd
  obtain hwr₃' : s₃.wr = s₀.wr := by rw [hwr₃, hwr₂, hwr₁]; exact hM.wr
  obtain hH : ∀ k : Nat, (hk : k < 8) → s₃.mem.readW (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 =
      (compressBlocks (H₀ s₀) s₀.mem (bp s₀) (i + 1))[k] :=
    fun k hk => by rw [← hM.state, ← stateAt_get _ _ hk, state_frame_w hp hf₃]
  rw [WP.block_append_iff]
  refine WP.mono (addState_ok hp _ _ (Vars.vars8 hv₃) ((pub₃ .rdi (by decide)).trans hM.rdi) hrd₃' hwr₃' hH)
    fun s₄ ⟨hm₄, _, pub₄, hrd₄, hwr₄, hx₄, hy₄⟩ => ?_
  obtain hfw : Frame [stR s₀] s₃.mem s₄.mem := by
    rw [hm₄]; exact frame_writeState (Frame.refl _ _) _
  obtain ha₄ : s₄.mem.readW (spA (scr s₀)) 64 = blkAddr s₀ i := by
    rw [spill_frame_st hp hfw, hm₃, hm₂]; exact Mem.readW_writeW_self64 _ _ _
  obtain hrcx₄ : s₄.gpr .rcx = scr s₀ := by
    rw [pub₄ .rcx (by decide), pub₃ .rcx (by decide)]; exact hM.rcx
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (reload_ok hp hrcx₄ (hwr₄.trans hwr₃') ha₄) fun s₅ ⟨hrsi₅, hg₅, hm₅, hrd₅, hwr₅, hx₅, hy₅⟩ => ?_
  obtain pub₅ : ∀ r ∈ pubB, s₅.gpr r = s.gpr r := fun r hr => by
    rw [hg₅ r (pubB_ne hr).2.1, pub₄ r (pubB_sub hr), pub₃ r hr]
  refine adv_common (d := 2) hp ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hi hrsi₅ ?_ (by decide) (by decide)
  · rw [pub₅ .rdi (by decide)]; exact hM.rdi
  · rw [pub₅ .rcx (by decide)]; exact hM.rcx
  · rw [pub₅ .rsp (by decide)]; exact hM.rsp
  · rw [pub₅ .rbp (by decide)]; exact hM.rbp
  · rw [hrd₅, hrd₄, hrd₃']
  · rw [hwr₅, hwr₄, hwr₃']
  · rw [hm₅]; exact hM.frame.trans ((sub_w hf₃).trans (sub_st hfw))
  · rw [hm₅, hm₄, stateAt_writeState, show i + 2 = i + 1 + 1 by omega_arith, compressBlocks_succ _ _ _ (i + 1)]; rfl
  · rw [hm₅]; exact saved_frame hp (saved_frame hp hM.saved (.inl hf₃)) (.inr hfw)
  · rw [Masks, hx₅, hy₅, hx₄, hy₄, hx₃, hy₃, hx₂, hy₂, hx₁, hy₁]; exact hM.masks
  · rw [hm₅, left_frame hp (.inr hfw), left_frame hp (.inl hf₃), hM.left]

theorem body_ok {s₀ : State} (hp : PreN 560 s₀) {i : Nat} (hi : i < nb s₀) {s : State} (hL : LInv s₀ i s) :
    WP isa body s fun s' => ∃ k, i < k ∧ k ≤ nb s₀ ∧ Next s₀ k s' := by
  refine WP.seq (WP.mono (first_ok hp hi hL) fun s₁ hM => WP.ite _ hM.e (fun h => ?_) (fun h => ?_))
  · exact WP.mono (lone_ok hp hi hM) fun _ h => ⟨i + 1, by omega_arith, hi, h⟩
  · rw [beq_eq_false_iff_ne] at h
    exact WP.mono (second_ok hp (by omega_arith) hM) fun _ h => ⟨i + 2, by omega_arith, by omega_arith, h⟩

/-! ## The prologue and the epilogue -/

theorem saveMem_saved {s₀ : State} : Saved s₀ (saveMem s₀) :=
  (Spill.saveMem_saved _ _ _ _ (by decide)).writeW _ (by decide) (by decide) (by decide)

theorem saveMem_frame {s₀ : State} : Frame [scrR s₀] s₀.mem (saveMem s₀) :=
  (Spill.saveMem_frame_base _ _ _ _ (fun p hp => by have := saved_bound p hp; omega_arith)
    (by decide)).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))

theorem common_zero {s₀ : State} (hp : PreN 560 s₀) {s₁ : State} (hg : ∀ r, r ≠ .rax → s₁.gpr r = s₀.gpr r)
    (hrd : s₁.rd = s₀.rd) (hwr : s₁.wr = s₀.wr) (hm : s₁.mem = saveMem s₀) (hk : Masks s₁) :
    Common s₀ 0 s₁ := by
  refine ⟨hg _ (by decide), hg _ (by decide), hg _ (by decide), hg _ (by decide), hrd, hwr, ?_, ?_,
    by rw [hm]; exact saveMem_saved, hk⟩
  · rw [hm]; exact saveMem_frame.sub fun r hr => ⟨r, by simp at hr; simp [hr], fun _ h => h⟩
  · rw [hm]
    apply stateAt_eq
    intro k hk
    rw [saveMem_frame.readW (contains_offset' (off := 4 * k) (len := 32) (by omega_arith) (by omega_arith))
      (by simpa using hp.st_scr) (by decide), ← stateAt_get _ _ hk]
    rfl

theorem restore_ok {s₀ : State} (hp : PreN 560 s₀) {s : State} (hc : Common s₀ (nb s₀) s) :
    WP isa (.block (restore ++ ([.vop .vzeroupper] : List Instr))) s fun s' =>
      gprPreserved s₀ s' ∧ Proof.Sha256.compressX86_64.post s₀ s' := by
  obtain hret : s.mem.readW (s₀.gpr .rsp) 64 = s₀.mem.readW (s₀.gpr .rsp) 64 :=
    hc.frame.readW (Region.contains_self _ _) (by simpa using ⟨hp.ret_st, hp.ret_scr⟩) (by decide)
  refine Spill.restore_then .rcx saved s₀.gpr (by decide) (fun p hp' => ?_)
    (by rw [hc.rcx]; exact hc.saved) ?_
  · have := saved_bound p hp'
    rw [hc.rcx, hc.rd, hc.wr]
    exact ⟨scrR s₀, by simp [hp.wr], Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  obtain hm := (Spill.restoreState_mem s₀.gpr s saved).1
  obtain hg := Spill.restoreState_calleeSaved_fp (l := saved) (by decide) hc.rsp hc.rbp
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq,
    exists_eq_left']
  exact ⟨⟨hg, by rw [hm]; exact hret⟩, by show stateAt _ _ = _; rw [hm]; exact hc.state⟩

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : PreN 560 s₀) :
    WP isa compress s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sha256.compressX86_64.post s₀ s' := by
  refine WP.seq (WP.mono (prologue_ok hp) fun s₁ ⟨hg, hrd, hwr, hm, hzf, hk⟩ => ?_)
  refine WP.seq (WP.mono (Q := Common s₀ (nb s₀)) ?_ fun s₂ hc => restore_ok hp hc)
  obtain hc₀ := common_zero hp hg hrd hwr hm hk
  refine WP.ite (s₀.gpr .rdx &&& s₀.gpr .rdx == 0) (by simp [eval, hzf]) (fun h => ?_) (fun h => ?_)
  · have h0 : nb s₀ = 0 := by simp at h; simp [nb, h]
    exact WP.block_nil (M := isa) (h0 ▸ hc₀)
  · have hpos : 0 < nb s₀ := by
      simp only [BitVec.and_self, beq_eq_false_iff_ne, ne_eq] at h
      exact Nat.pos_of_ne_zero fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    let Inv : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i < nb s₀ ∧ LInv s₀ i s
    obtain hstep : ∀ m s, Inv m s → WP isa body s (fun s' =>
        (eval .ne s' = some false ∧ Common s₀ (nb s₀) s') ∨
        (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
      rintro m s ⟨i, rfl, hi, hL⟩
      refine WP.mono (body_ok hp hi hL) fun s' h => ?_
      rcases exit_or_next hp h with ⟨he, hc⟩ | ⟨he, i', hii, hi', hL'⟩
      · exact .inl ⟨he, hc⟩
      · exact .inr ⟨he, nb s₀ - i', by omega_arith, i', rfl, hi', hL'⟩
    obtain hL₀ : LInv s₀ 0 s₁ :=
      { hc₀ with
        rsi := by rw [hg _ (by decide)]; simp [blkAddr]
        rdx := by rw [hg _ (by decide)]; simp [nb]
        left := by rw [hm]; exact (Mem.readW_writeW_self64 _ _ _).trans (by simp [nb]) }
    exact WP.loop (M := isa) Inv hstep (nb s₀) s₁ ⟨0, rfl, hpos, hL₀⟩

/-! ## Constant time

The taint analysis checks the prologue, `first`, `second`, `advance` and the
epilogue, each from the pointers and the block count being public. It cannot
check an iteration in one go: it forgets that the slots of the scratch space
hold public values once there are stores through the index, whose offsets it
does not bound. So the proof composes the checks (`RelCT`): what each part
needs public agrees in both runs, because each run's correctness says what it
is, which the public data determines. -/

/-- The public data: the pointers and the block count. -/
def PubC (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx

abbrev τA : X86_64.Taint.T := X86_64.Taint.mdStart 32 560
abbrev τM : X86_64.Taint.T := X86_64.Taint.ofRegs [.rdi, .rsi, .rcx]

theorem agreeA {σ₁ σ₂ a b : State} (h₁ : PreN 560 σ₁) (h₂ : PreN 560 σ₂) (hp : PubC σ₁ σ₂)
    (a1 : a.gpr .rdi = st σ₁) (a2 : a.gpr .rcx = scr σ₁) (a3 : a.wr = σ₁.wr)
    (b1 : b.gpr .rdi = st σ₂) (b2 : b.gpr .rcx = scr σ₂) (b3 : b.wr = σ₂.wr)
    (hrsi : a.gpr .rsi = b.gpr .rsi) (hrdx : a.gpr .rdx = b.gpr .rdx) : taint.Agree τA a b :=
  X86_64.Taint.agree_mdStart (by decide) (by decide) (by rw [a3, a1, a2]; exact h₁.wr)
    (by rw [a1, a2]; exact h₁.st_scr) (by rw [b3, b1, b2]; exact h₂.wr) (by rw [b1, b2]; exact h₂.st_scr)
    (by rw [a1, b1]; exact hp.1) hrsi hrdx (by rw [a2, b2]; exact hp.2.2.2)

theorem agreeL {σ₁ σ₂ a b : State} (h₁ : PreN 560 σ₁) (h₂ : PreN 560 σ₂) (hp : PubC σ₁ σ₂) (hnb : nb σ₂ = nb σ₁)
    {i : Nat} (l₁ : LInv σ₁ i a) (l₂ : LInv σ₂ i b) : taint.Agree τA a b :=
  agreeA h₁ h₂ hp l₁.rdi l₁.rcx l₁.wr l₂.rdi l₂.rcx l₂.wr
    (by rw [l₁.rsi, l₂.rsi]; simp only [blkAddr, bp, hp.2.1]) (by rw [l₁.rdx, l₂.rdx, hnb])

theorem agreeM {σ₁ σ₂ a b : State} (hp : PubC σ₁ σ₂) {i : Nat} (l₁ : Mid σ₁ i a) (l₂ : Mid σ₂ i b) :
    taint.Agree τM a b :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [l₁.rdi, l₂.rdi]; exact hp.1
    · rw [l₁.rsi, l₂.rsi]; simp only [blkAddr, bp, hp.2.1]
    · rw [l₁.rcx, l₂.rcx]; exact hp.2.2.2

theorem rel_nil {P : State → State → Prop} : RelCT isa P (.block []) fun s₁ s₂ => P s₁ s₂ := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hP e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e₁ e₂
  obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
  exact ⟨rfl, hP⟩

theorem first_rel {P : State → State → Prop} (hp : ∀ a b, P a b → taint.Agree τA a b) :
    RelCT isa P first fun _ _ => True :=
  RelCT.taint (A := taint) τA hp (by taint_decide)

theorem lone_rel {P : State → State → Prop} (hp : ∀ a b, P a b → taint.Agree τM a b) :
    RelCT isa P (.block (advance 64 1)) fun _ _ => True :=
  RelCT.taint (A := taint) τM hp (by taint_decide)

theorem second_rel {P : State → State → Prop} (hp : ∀ a b, P a b → taint.Agree τM a b) :
    RelCT isa P second fun _ _ => True :=
  RelCT.taint (A := taint) τM hp (by taint_decide)

/-- An iteration, from block `i` in both runs. -/
theorem body_rel {σ₁ σ₂ : State} (h₁ : PreN 560 σ₁) (h₂ : PreN 560 σ₂) (hp : PubC σ₁ σ₂) (hnb : nb σ₂ = nb σ₁)
    {i : Nat} (hi : i < nb σ₁) :
    RelCT isa (fun a b => LInv σ₁ i a ∧ LInv σ₂ i b) body fun a b =>
      ∃ k, i < k ∧ k ≤ nb σ₁ ∧ Next σ₁ k a ∧ Next σ₂ k b := by
  have hi₂ : i < nb σ₂ := by rw [hnb]; exact hi
  refine RelCT.seq (R := fun a b => Mid σ₁ i a ∧ Mid σ₂ i b) ?_ (RelCT.ite (fun a b ⟨m₁, m₂⟩ => by
      show eval .e a = eval .e b
      rw [m₁.e, m₂.e, hnb]) ?_ ?_)
  · exact ((first_rel fun a b h => agreeL h₁ h₂ hp hnb h.1 h.2).wp (F₁ := Mid σ₁ i) (F₂ := Mid σ₂ i)
      fun a b h => ⟨first_ok h₁ hi h.1, first_ok h₂ hi₂ h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2
  · exact ((lone_rel fun a b h => agreeM hp h.1.1 h.1.2).wp (F₁ := Next σ₁ (i + 1)) (F₂ := Next σ₂ (i + 1))
      fun a b h => ⟨lone_ok h₁ hi h.1.1, lone_ok h₂ hi₂ h.1.2⟩).mono (fun _ _ h => h)
      fun _ _ h => ⟨i + 1, by omega_arith, hi, h.2⟩
  · by_cases hn : i + 2 ≤ nb σ₁
    · exact ((second_rel fun a b h => agreeM hp h.1.1 h.1.2).wp (F₁ := Next σ₁ (i + 2)) (F₂ := Next σ₂ (i + 2))
        fun a b h => ⟨second_ok h₁ hn h.1.1, second_ok h₂ (by rw [hnb]; exact hn) h.1.2⟩).mono (fun _ _ h => h)
        fun _ _ h => ⟨i + 2, by omega_arith, hn, h.2⟩
    · refine RelCT.of_false fun a b h => ?_
      have he : eval .e a = some false := h.2
      rw [h.1.1.e, Option.some.injEq, beq_eq_false_iff_ne] at he
      omega_arith

/-- What the prologue leaves (`prologue_ok`). -/
def ProPost (s₀ s₁ : State) : Prop :=
  (∀ r, r ≠ .rax → s₁.gpr r = s₀.gpr r) ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr ∧ s₁.mem = saveMem s₀ ∧
    s₁.zf = some (s₀.gpr .rdx &&& s₀.gpr .rdx == 0) ∧ Masks s₁

theorem ProPost.linv {s₀ s₁ : State} (hp : PreN 560 s₀) (h : ProPost s₀ s₁) : LInv s₀ 0 s₁ :=
  { common_zero hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2 with
    rsi := by rw [h.1 _ (by decide)]; simp [blkAddr]
    rdx := by rw [h.1 _ (by decide)]; simp [nb]
    left := by rw [h.2.2.2.1]; exact (Mem.readW_writeW_self64 _ _ _).trans (by simp [nb]) }

theorem compress_rel {σ₁ σ₂ : State} (h₁ : PreN 560 σ₁) (h₂ : PreN 560 σ₂) (hp : PubC σ₁ σ₂) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) Impl.Sha256.X86_64.Avx2.compress fun _ _ => True := by
  have hnb : nb σ₂ = nb σ₁ := by simp only [nb, hp.2.2.1]
  refine RelCT.seq (R := fun a b => ProPost σ₁ a ∧ ProPost σ₂ b) ?_
    (RelCT.seq (R := fun a b => Common σ₁ (nb σ₁) a ∧ Common σ₂ (nb σ₂) b) (RelCT.ite (fun a b ⟨p₁, p₂⟩ => by
      show eval .e a = eval .e b
      simp only [eval, p₁.2.2.2.2.1, p₂.2.2.2.2.1, hp.2.2.1]) ?_ ?_) ?_)
  · refine ((RelCT.taint (A := taint) (P := fun a b => a = σ₁ ∧ b = σ₂) τA (fun a b ⟨ha, hb⟩ => ?_)
      (by taint_decide)).wp (F₁ := ProPost σ₁) (F₂ := ProPost σ₂) fun a b ⟨ha, hb⟩ => ?_).mono
      (fun _ _ h => h) fun _ _ h => h.2
    · subst ha hb; exact agreeA h₁ h₂ hp rfl rfl rfl rfl rfl rfl hp.2.1 hp.2.2.1
    · subst ha hb; exact ⟨prologue_ok h₁, prologue_ok h₂⟩
  · refine rel_nil.mono (fun _ _ h => h) fun a b ⟨⟨p₁, p₂⟩, he⟩ => ?_
    have he' : eval .e a = some true := he
    simp only [eval, p₁.2.2.2.2.1, BitVec.and_self, Option.some.injEq, beq_iff_eq] at he'
    have h0 : nb σ₁ = 0 := by simp [nb, he']
    rw [hnb, h0]; exact ⟨(p₁.linv h₁).toCommon, (p₂.linv h₂).toCommon⟩
  · let I : Nat → State → State → Prop := fun n a b => ∃ i, n = nb σ₁ - i ∧ i < nb σ₁ ∧ LInv σ₁ i a ∧ LInv σ₂ i b
    have hstep : ∀ n, RelCT isa (I n) body fun a b => isa.eval .ne a = isa.eval .ne b ∧
        (isa.eval .ne a = some false → Common σ₁ (nb σ₁) a ∧ Common σ₂ (nb σ₂) b) ∧
        (isa.eval .ne a = some true → ∃ m < n, I m a b) := by
      intro n
      refine RelCT.exists_ fun i => ?_
      by_cases hi : i < nb σ₁
      swap
      · exact RelCT.of_false fun _ _ h => hi h.2.1
      by_cases hn : n = nb σ₁ - i
      swap
      · exact RelCT.of_false fun _ _ h => hn h.1
      refine (body_rel h₁ h₂ hp hnb hi).mono (fun _ _ h => h.2.2) fun a b ⟨k, hk, hk', n₁, n₂⟩ => ?_
      have heq : eval .ne a = eval .ne b := by rw [n₁.2, n₂.2, hnb]
      refine ⟨heq, fun hf => ?_, fun ht => ?_⟩
      · have hf₁ : eval .ne a = some false := hf
        rcases exit_or_next h₁ ⟨k, hk, hk', n₁⟩ with ⟨_, c₁⟩ | ⟨t, _⟩
        · rcases exit_or_next h₂ ⟨k, hk, by rw [hnb]; exact hk', n₂⟩ with ⟨_, c₂⟩ | ⟨t, _⟩
          · exact ⟨c₁, c₂⟩
          · exact absurd (hf₁.symm.trans (heq.trans t)) (by simp)
        · exact absurd (hf₁.symm.trans t) (by simp)
      · have hkn : k ≠ nb σ₁ := fun e => by
          have ht' : eval .ne a = some true := ht
          rw [n₁.2, e] at ht'; simp at ht'
        exact ⟨nb σ₁ - k, by omega_arith, k, rfl, by omega_arith, n₁.1, n₂.1⟩
    refine (RelCT.loop I hstep (nb σ₁)).mono (fun a b ⟨⟨p₁, p₂⟩, he⟩ => ?_) fun _ _ h => h
    have he' : eval .e a = some false := he
    simp only [eval, p₁.2.2.2.2.1, BitVec.and_self, Option.some.injEq, beq_eq_false_iff_ne, ne_eq] at he'
    exact ⟨0, rfl, Nat.pos_of_ne_zero fun h' => he' (BitVec.eq_of_toNat_eq (by simpa using h')),
      p₁.linv h₁, p₂.linv h₂⟩
  · exact RelCT.taint (A := taint) (X86_64.Taint.ofRegs [.rcx]) (fun a b ⟨c₁, c₂⟩ =>
      X86_64.Taint.agree_ofRegs fun r hr => by
        rw [List.mem_singleton.mp hr, c₁.rcx, c₂.rcx]; exact hp.2.2.2) (by taint_decide)

theorem compress_verified :
    Verified X86_64.target Impl.Sha256.X86_64.Avx2.compress Proof.Sha256.compressX86_64 := by
  refine ⟨fun s hs => ?_, ?_, (Proof.Sha256.X86_64.compress_verified).2.2⟩
  · obtain ⟨t, s', he, h⟩ := correct (pre_of s hs)
    exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he h.1, h.2⟩
  · exact fun σ₁ σ₂ _ _ _ _ h₁ h₂ hp e₁ e₂ =>
      (compress_rel (pre_of σ₁ h₁) (pre_of σ₂ h₂) hp _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.Sha256.X86_64.Avx2
