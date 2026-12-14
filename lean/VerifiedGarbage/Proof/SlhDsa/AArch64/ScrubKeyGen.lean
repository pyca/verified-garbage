module

-- separate module: key generation's cleanup, which the registration file and sign's cleanup import

public import VerifiedGarbage.Proof.SlhDsa.AArch64.KeyGenCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Impl
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Fn
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
public import VerifiedGarbage.Proof.Framework.AArch64.SideFill
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.SlhDsa.AArch64.XmssCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on AArch64: key generation without secret residue

Key generation as emitted (`Impl.SlhDsa.AArch64.Fn.keyGen`), over any
implementation `T` of `thash4`: its code with every register the calling
convention does not preserve cleared and the 32 bytes below its stack
pointer, which `thash4`'s permutation uses, zeroed (`scrubAll 32 0
Clear.all`). What the cleanup needs of the code (frames at most 32 bytes
deep, no write of PSTATE.DIT, no indirect call) is evaluated by the kernel once, of the code
with `thash4`'s calls holes (`stubOf`), whatever the names of the functions
(`keyGen_fill`), and `T` gives it of its own code (`Thash4Impl.side`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.KeyGen

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.Scrub.AArch64 (scrubAll Clear)

/-- The functions key generation over `T` calls, for the parameter set named `set`. -/
abbrev fnsOf {φ : Family} {n : Nat} (p : Params) (T : Thash4Impl φ n) (set : String) : Impl.SlhDsa.AArch64.Shake.Fns :=
  Impl.SlhDsa.AArch64.Shake.Fns.ofVariant p T.sha3 T.sfx set

/-- The functions `f`, with `thash4`'s and `thash1`'s code holes and nothing before the trees. -/
def stubOf (f : Impl.SlhDsa.AArch64.Shake.Fns) : Impl.SlhDsa.AArch64.Shake.Fns :=
  { f with t4 := .block [], t1 := .block [], prep := .block [] }

/-- The functions `f` with nothing before the trees. -/
abbrev noPrep (f : Impl.SlhDsa.AArch64.Shake.Fns) : Impl.SlhDsa.AArch64.Shake.Fns := { f with prep := .block [] }

theorem keyGen_fill (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    Impl.SlhDsa.AArch64.Shake.keyGen p (noPrep f) =
      Code.fillCalls f.t4name f.t4 (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f)) := by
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
      Code.fillCalls f.t4name f.t4 (Impl.SlhDsa.AArch64.Shake.xmssCode p (stubOf f)) := by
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
with `thash4` a hole, it has no frames and writes no PSTATE.DIT. -/
theorem stub_ok {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f)) = true ∧
      (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f)).aarch64Depth = 0 ∧
      (Impl.SlhDsa.AArch64.Shake.xmssCode p (stubOf f)).aarch64Depth = 0 := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem t4_side {p : Params} (hs : p.family = .shake) (T : Thash4Impl p.family p.n) (set : String) :
    sideAll (fun i => !i.writesDit) (fnsOf p T set).t4 = true ∧ (fnsOf p T set).t4.aarch64Depth ≤ 2 := by
  have e : (fnsOf p T set).t4 = T.code := (T.code_eq hs).symm
  rw [e]
  exact ⟨T.side, T.depth⟩

/-- `xmssTree` over a `thash4` with frames at most 32 bytes deep has frames
at most 32 bytes deep. -/
theorem xmss_depthF {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns) (ht : f.t4.aarch64Depth ≤ 2) :
    (Impl.SlhDsa.AArch64.Shake.xmssCode p f).aarch64Depth ≤ 2 := by
  rw [xmss_fill]
  have := Code.aarch64Depth_fillCalls_le f.t4name f.t4 (Impl.SlhDsa.AArch64.Shake.xmssCode p (stubOf f))
  have h := (stub_ok hp f).2.2
  omega

/-- `xmssTree` over `T` has frames at most 32 bytes deep, its permutation's. -/
theorem xmss_depth {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set)).aarch64Depth ≤ 2 :=
  xmss_depthF (.inl hp) _ (t4_side hp.shake T set).2

theorem keyGen_sideF {p : Params} (hp : Set7 p) (f : Impl.SlhDsa.AArch64.Shake.Fns)
    (ht : sideAll (fun i => !i.writesDit) f.t4 = true ∧ f.t4.aarch64Depth ≤ 2)
    (hpr : sideAll (fun i => !i.writesDit) f.prep = true ∧ f.prep.aarch64Depth ≤ 2) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.keyGen p f) = true ∧
      (Impl.SlhDsa.AArch64.Shake.keyGen p f).aarch64Depth ≤ 2 := by
  have h := stub_ok hp f
  have hd := keyGen_depth p f
  rw [keyGen_sideAll, keyGen_fill, hpr.1, Bool.and_true]
  rw [keyGen_fill] at hd
  refine ⟨sideAll_fillCalls ht.1 h.1, ?_⟩
  have := Code.aarch64Depth_fillCalls_le f.t4name f.t4 (Impl.SlhDsa.AArch64.Shake.keyGen p (stubOf f))
  rw [h.2.1] at this
  have := hpr.2
  omega

theorem keyGen_side {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Shake.keyGen p (fnsOf p T set)) = true ∧
      (Impl.SlhDsa.AArch64.Shake.keyGen p (fnsOf p T set)).aarch64Depth ≤ 2 :=
  keyGen_sideF (.inl hp) _ (t4_side hp.shake T set) ⟨rfl, Nat.zero_le _⟩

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
    ScrubAllOk (keyGenContract p AArch64.abi 32) 32 ((keyGenSig p).retBits AArch64.abi.ptrBits) :=
  scrubAllOk_regs (sig := keyGenSig p) (Nat.le_of_ble_eq_true rfl) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seeds, sk, pk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

/-- `vg_slhdsa_shake_*_keygen` as emitted, over any implementation `T` of
`thash4` and an `xmssTree` over it verified against its contract, meets its
contract in constant time and returns without secret residue. -/
theorem keyGen_scrubbed {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (module name set : String)
    (hx : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set)) (xmssContract p)) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.keyGen p (fnsOf p T set))
      ((keyGenApi p module name).contract AArch64.abi 32) 0 := by
  have hv := keyGen_verified (.inl hp) hx (xmss_depth hp T set) (TreeBase.prepOk_shake hp.shake) prepCT_shake
  have hs := keyGen_side hp T set
  exact verifiedScrubbedClearAll hv (keyGenOk p) ⟨by decide, by decide, by decide⟩ (by omega) hs.1 (by decide)

theorem keyGen_spSafe (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) :
    (Impl.SlhDsa.AArch64.Fn.keyGen p f).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_forall (fun _ => rfl) _

/-- `xmssTree` over `T`, as key generation and signing call it. -/
theorem xmssV {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set)) (xmssContract p) := by
  have e : Impl.SlhDsa.AArch64.Shake.xmssCode p (fnsOf p T set) =
      Impl.SlhDsa.AArch64.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp (fnsOf p T set).t4name
        (fnsOf p T set).wotsName (fnsOf p T set).levelsName T.code := by
    rw [T.code_eq hp.shake]; rfl
  rw [e]
  exact Xmss.xmss_verified hp.sz hp.hps T _ _ _

/-! The parameter sets, as their registrations name them. -/

theorem keyGen128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.keyGen shake_128s (fnsOf shake_128s T "128s"))
      (keyGenShake_128sApi.contract AArch64.abi 32) 0 :=
  keyGen_scrubbed (.inl rfl) T _ _ "128s" (xmssV (.inl rfl) T "128s")

theorem keyGen128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.AArch64.Fn.keyGen shake_128s (fnsOf shake_128s T "128s")).all (fun i => !isa.writesSp i) = true :=
  keyGen_spSafe _ _

theorem keyGen128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.keyGen shake_128f (fnsOf shake_128f T "128f"))
      (keyGenShake_128fApi.contract AArch64.abi 32) 0 :=
  keyGen_scrubbed (.inr (.inl rfl)) T _ _ "128f" (xmssV (.inr (.inl rfl)) T "128f")

theorem keyGen128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.AArch64.Fn.keyGen shake_128f (fnsOf shake_128f T "128f")).all (fun i => !isa.writesSp i) = true :=
  keyGen_spSafe _ _

theorem keyGen256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.keyGen shake_256s (fnsOf shake_256s T "256s"))
      (keyGenShake_256sApi.contract AArch64.abi 32) 0 :=
  keyGen_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ "256s" (xmssV (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s")

theorem keyGen256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.AArch64.Fn.keyGen shake_256s (fnsOf shake_256s T "256s")).all (fun i => !isa.writesSp i) = true :=
  keyGen_spSafe _ _

end VG.Proof.SlhDsa.AArch64.KeyGen
