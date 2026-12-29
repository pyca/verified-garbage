module

-- separate module: key generation's cleanup, which the registration file and sign's cleanup import

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.AArch64.KeyGenCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Impl
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Fn
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
public import VerifiedGarbage.Proof.Framework.AArch64.SideFill
public import VerifiedGarbage.Proof.Framework.AArch64.RecordedFill
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.AArch64.XmssCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on AArch64: key generation without secret residue

Key generation's direct calls have at most 48 bytes of frames. The
shared SHAKE entry and its cleanup are proved in `Shared.lean`.
What the cleanup needs of the code (frames at most 48 bytes
deep, no write of PSTATE.DIT, no indirect call) is evaluated by the kernel once, of the code
with `thash4`'s and `wotsLeaves4`'s calls holes (`stubOf`), whatever the names
of the functions (`keyGen_fill`), and `T` gives it of its own code
(`t4_side`, `wots_side`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.KeyGen

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.AArch64 (scrubAll Clear)

/-- The functions key generation over `T` calls, for the parameter set named `set`. -/
abbrev fnsOf {φ : Family} {n : Nat} (p : Params) (T : Thash4Impl φ n) (set : String) : Impl.SlhDsa.AArch64.Shake.Fns :=
  Impl.SlhDsa.AArch64.Shake.Fns.ofVariant p T.sha3 T.apple T.sfx set

/-- The functions `f`, with `thash4`'s calls holes of the first kind and
`wotsLeaves4`'s of the second (`Code.fill2`), and nothing before the trees. -/
def stubOf (f : Impl.SlhDsa.AArch64.Shake.Fns) : Impl.SlhDsa.AArch64.Shake.Fns :=
  { f with t4 := .block [], t1 := .block [], prep := .block [], wots := .seq (.block []) (.block []) }

/-- What the cleanup, and the frame records, of the functions that call `c` need of it. -/
structure CalleeSide (c : Prog isa) : Prop where
  side : sideAll (fun i => !i.writesDit) c = true
  depth : c.aarch64Depth ≤ 3
  plain : Impl.Frame.AArch64.plain c .rust true = true

/-- The functions `f` with nothing before the trees. -/
abbrev noPrep (f : Impl.SlhDsa.AArch64.Shake.Fns) : Impl.SlhDsa.AArch64.Shake.Fns := { f with prep := .block [] }

theorem keyGen_fill (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.SlhDsa.AArch64.Shake.keyGen p (noPrep f) =
      Code.fill2 (.call f.t4name f.t4) (.call f.wotsName f.wots) (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f)) := by
  kernel_rfl

theorem seq_sideAll (q : Instr → Bool) (a b c : Prog isa) :
    sideAll q (.seq a (.seq b c)) = (sideAll q (.seq a (.seq (.block []) c)) && sideAll q b) := by
  show (sideAll q a && (sideAll q b && sideAll q c)) = ((sideAll q a && (sideAll q (.block []) && sideAll q c)) && sideAll q b)
  rw [show sideAll q (.block [] : Prog isa) = true from rfl]
  cases sideAll q b <;> simp

theorem seq_depth (a b c : Prog isa) :
    (Code.seq a (.seq b c)).aarch64Depth ≤ max (Code.seq a (.seq (.block []) c)).aarch64Depth b.aarch64Depth := by
  show max a.aarch64Depth (max b.aarch64Depth c.aarch64Depth) ≤
    max (max a.aarch64Depth (max (Code.aarch64Depth (.block [] : Prog isa)) c.aarch64Depth)) b.aarch64Depth
  rw [show Code.aarch64Depth (.block [] : Prog isa) = 0 from rfl]
  omega

/-- Key generation's `sideAll` is that of the code without `prep`, and `prep`'s. -/
theorem keyGen_sideAll (q : Instr → Bool) (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    sideAll q (Impl.SlhDsa.AArch64.Shake.keyGen p f) =
      (sideAll q (Impl.SlhDsa.AArch64.Shake.keyGen p (noPrep f)) && sideAll q f.prep) := by
  exact seq_sideAll q _ _ _

theorem keyGen_depth (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    (Impl.SlhDsa.AArch64.Shake.keyGen p f).aarch64Depth ≤
      max (Impl.SlhDsa.AArch64.Shake.keyGen p (noPrep f)).aarch64Depth f.prep.aarch64Depth := by
  exact seq_depth _ _ _

theorem xmss_fill (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.SlhDsa.AArch64.Shake.xmssCode p f =
      Code.fill2 (.call f.t4name f.t4) (.call f.wotsName f.wots) (Impl.SlhDsa.AArch64.Shake.xmssCode p (stubOf f)) := by
  kernel_rfl

theorem noFrames_fillCalls {n : String} {b e : Prog isa} (hb : b.noFrames = true) (he : e.noFrames = true) :
    (Code.fillCalls n b e).noFrames = true := by
  induction e with
  | block is => exact he
  | seq x y ihx ihy =>
    simp only [Code.fillCalls, Code.noFrames, Bool.and_eq_true] at he ⊢
    exact ⟨ihx he.1, ihy he.2⟩
  | ite cd t e iht ihe =>
    simp only [Code.fillCalls, Code.noFrames, Bool.and_eq_true] at he ⊢
    exact ⟨iht he.1, ihe he.2⟩
  | loop x cd ih => simp only [Code.fillCalls, Code.noFrames] at he ⊢; exact ih he
  | call m body ih =>
    cases body with
    | block is =>
      cases is with
      | nil => exact hb
      | cons i is => exact he
    | _ => simp only [Code.fillCalls, Code.noFrames] at he ⊢; exact ih he
  | frame i x j ih => simp only [Code.noFrames, Bool.false_eq_true] at he
  | icall i m x y => simp only [Code.fillCalls]; exact he

/-- What the kernel evaluates of key generation, for each parameter set:
with `thash4` and `wotsLeaves4` holes of depth 3, its frames are theirs, and it
writes no PSTATE.DIT. -/
theorem stub_ok {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f)) = true ∧
      Nat.ble (Code.aarch64Depth2 3 3 (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f))) 3 = true ∧
      Nat.ble (Code.aarch64Depth2 3 3 (Impl.SlhDsa.AArch64.Shake.xmssCode p (stubOf f))) 3 = true := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem t4_side {p : Params} (hs : p.family = .shake) (T : Thash4Impl p.family p.n) (set : String) :
    CalleeSide (fnsOf p T set).t4 := by
  have e : (fnsOf p T set).t4 = T.code := (T.code_eq hs).symm
  rw [e]
  exact ⟨T.side, T.depth, T.plain⟩

theorem wots_fill (L : Impl.SlhDsa.AArch64.Layout) (name : String) (t4 : Prog isa) :
    Impl.SlhDsa.AArch64.Wots.wotsLeaves4 L name t4 =
      Code.fillCalls name t4 (Impl.SlhDsa.AArch64.Wots.wotsLeaves4 L name (.block [])) := by
  kernel_rfl

/-- `wotsLeaves4` with a call of `thash4` for each step, as `thash4`. -/
theorem wots_sideOf {p : Params} (hp : Set7 p) (name : String) {t4 : Prog isa} (h : CalleeSide t4) :
    CalleeSide (Impl.SlhDsa.AArch64.Wots.wotsLeaves4 ⟨p.n, p.len⟩ name t4) := by
  have hs : sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Wots.wotsLeaves4 ⟨p.n, p.len⟩ name (.block [])) = true ∧
      (Impl.SlhDsa.AArch64.Wots.wotsLeaves4 ⟨p.n, p.len⟩ name (.block [])).aarch64Depth = 0 ∧
      Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Wots.wotsLeaves4 ⟨p.n, p.len⟩ name (.block [])) .rust true = true := by
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  have hd := Code.aarch64Depth_fillCalls_le name t4 (Impl.SlhDsa.AArch64.Wots.wotsLeaves4 ⟨p.n, p.len⟩ name (.block []))
  rw [hs.2.1] at hd
  rw [wots_fill]
  exact ⟨sideAll_fillCalls h.side hs.1, Nat.le_trans hd (by have := h.depth; omega),
    plain_fillCalls (plain_call_of h.plain) hs.2.2⟩

theorem wots_side {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    CalleeSide (fnsOf p T set).wots :=
  wots_sideOf (.inl hp) _ (t4_side hp.shake T set)

/-- `sideAll` and the depth of code whose two callees are holes in `e`. -/
theorem CalleeSide.fill2 {a b c e : Prog isa} {n m : String} {d : Nat} (ha : CalleeSide a) (hb : CalleeSide b)
    (hc : c = Code.fill2 (.call n a) (.call m b) e) (he : sideAll (fun i => !i.writesDit) e = true)
    (hd : Nat.ble (Code.aarch64Depth2 3 3 e) d = true) :
    sideAll (fun i => !i.writesDit) c = true ∧ c.aarch64Depth ≤ d :=
  side_depth_of_fill2 (da := 3) (db := 3) hc (by simpa only [sideAll] using ha.side)
    (by simpa only [Code.aarch64Depth] using ha.depth) (by simpa only [sideAll] using hb.side)
    (by simpa only [Code.aarch64Depth] using hb.depth) he (Nat.le_of_ble_eq_true hd)

/-- `xmssTree` over callees with frames at most 32 bytes deep has frames
at most 32 bytes deep. -/
theorem xmss_depthF {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns) (ht : CalleeSide f.t4)
    (hw : CalleeSide f.wots) : (Impl.SlhDsa.AArch64.Shake.xmssCode p f).aarch64Depth ≤ 3 := by
  rw [xmss_fill]
  exact Nat.le_trans (Code.aarch64Depth_fill2_le (da := 3) (db := 3) (by simpa only [Code.aarch64Depth] using ht.depth)
    (by simpa only [Code.aarch64Depth] using hw.depth) _) (Nat.le_of_ble_eq_true (stub_ok hp f).2.2)

/-- `xmssTree` over `T` has frames at most 32 bytes deep, its permutation's. -/
theorem xmss_depth {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set)).aarch64Depth ≤ 3 :=
  xmss_depthF (.inl hp) _ (t4_side hp.shake T set) (wots_side hp T set)

theorem keyGen_sideF {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns)
    (ht : CalleeSide f.t4) (hw : CalleeSide f.wots)
    (hpr : sideAll (fun i => !i.writesDit) f.prep = true ∧ f.prep.aarch64Depth ≤ 3) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.keyGen p f) = true ∧
      (Impl.SlhDsa.AArch64.Shake.keyGen p f).aarch64Depth ≤ 3 := by
  have h := stub_ok hp f
  have hd := keyGen_depth p f
  have hf := ht.fill2 hw (keyGen_fill p f) h.1 h.2.1
  rw [keyGen_sideAll, hf.1, hpr.1]
  exact ⟨rfl, Nat.le_trans hd (Nat.max_le.mpr ⟨hf.2, hpr.2⟩)⟩

theorem keyGen_side {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.keyGen p (fnsOf p T set)) = true ∧
      (Impl.SlhDsa.AArch64.Shake.keyGen p (fnsOf p T set)).aarch64Depth ≤ 3 :=
  keyGen_sideF (.inl hp) _ (t4_side hp.shake T set) (wots_side hp T set) ⟨rfl, Nat.zero_le _⟩

theorem seq_plain {a b c : Prog isa} (h : Impl.Frame.AArch64.plain (.seq a (.seq (.block []) c)) .rust true = true)
    (hb : Impl.Frame.AArch64.plain b .rust true = true) :
    Impl.Frame.AArch64.plain (.seq a (.seq b c)) .rust true = true := by
  have h' := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨h'.1, Bool.and_eq_true_iff.mpr ⟨hb, (Bool.and_eq_true_iff.mp h'.2).2⟩⟩

/-- What a frame record needs of key generation with its callees holes, for each parameter set. -/
theorem stub_plain {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f)) .rust true = true := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> kernel_rfl

theorem keyGen_plainF {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns)
    (ht : CalleeSide f.t4) (hw : CalleeSide f.wots) (hpr : Impl.Frame.AArch64.plain f.prep .rust true = true) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Shake.keyGen p f) .rust true = true := by
  have h := plain_fill2 (plain_call_of (n := f.t4name) ht.plain) (plain_call_of (n := f.wotsName) hw.plain) (stub_plain hp f)
  rw [← keyGen_fill] at h
  exact seq_plain h hpr

theorem keyGen_plain {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Shake.keyGen p (fnsOf p T set)) .rust true = true :=
  keyGen_plainF (.inl hp) _ (t4_side hp.shake T set) (wots_side hp T set) rfl

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi, hn]

theorem keyGenOk (p : Params) :
    ScrubAllOk (keyGenContract p AArch64.abi 48) 48 ((keyGenSig p).retBits AArch64.abi.ptrBits) :=
  scrubAllOk_regs (sig := keyGenSig p) (Nat.le_of_ble_eq_true rfl) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [seeds, sk, pk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

/-- `xmssTree` over `T`, as key generation and signing call it. -/
theorem xmssV {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set)) (xmssContract p) := by
  have e : Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set) =
      Impl.SlhDsa.AArch64.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp (fnsOf p T set).t4name
        (fnsOf p T set).wotsName (fnsOf p T set).levelsName T.code
        (Wots4.WotsImpl.gen hp.sz T (fnsOf p T set).t4name).code := by
    show _ = Impl.SlhDsa.AArch64.Xmss.xmssTree _ _ _ _ _ _ (Impl.SlhDsa.AArch64.Wots.wotsLeaves4 _ _ T.code)
    rw [T.code_eq hp.shake]; rfl
  rw [e]
  exact Xmss.xmss_verified hp.sz hp.hps T _ _ _ _

end VG.Proof.SlhDsa.AArch64.KeyGen
