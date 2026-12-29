module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Sha3.AArch64.EntryS
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedSat
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Impl.MlDsa.AArch64.PkTr
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.MlDsa.AArch64.PkTr
import VerifiedGarbage.Proof.Sha3.AArch64.Scrub
import VerifiedGarbage.Proof.Sha3.AArch64.Link
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Proof.MlDsa.Sign.Kept
import VerifiedGarbage.Proof.Framework.PublicOut
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AArch64.GoEntry
import VerifiedGarbage.Proof.Framework.AArch64.GoFill
import VerifiedGarbage.Proof.Sha3.AArch64.GoEntryS
public import VerifiedGarbage.Impl.MlDsa.AArch64.Fn
public import VerifiedGarbage.Impl.MlDsa.AArch64.Deterministic
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Deterministic
import VerifiedGarbage.Proof.Framework.AArch64.SideFill
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.OptimizedVerified
public import VerifiedGarbage.Impl.MlDsa.AArch64.Message
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Prepare
public import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Message
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedVerified
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.SignEntryTiming
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.CallWipeConsts
import VerifiedGarbage.Proof.Zeroize.AArch64Wide
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-DSA on AArch64, without secret residue

The postconditions of key generation, of `pk_tr` and of signing a message
(with a key or a prepared key) read the memory on return only within their
outputs, and those of verifying a message not at all (`Scrub.ScrubAllOk`,
as x86-64's `Proof/MlDsa/X86_64/Scrub.lean` proves them): each
implementation, generic over the Keccak-f[1600] implementation it calls,
returns with every register the calling convention does not preserve cleared
and its whole stack zeroed (`Impl.MlDsa.AArch64.Fn`), or as a function of Go's
(`goEntry`), each of whose functions zeroes its own data. `pk_tr` as emitted is
`Impl.MlDsa.AArch64.Fn.pkTr`, whose registers are its own with those its
permutation states it writes. `Fn` below has the theorems, which the
registrations bind.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Scrub
open VG.Impl.Frame.AArch64 (Frames)
open VG.Impl.MlDsa (KeyForm KeyKind)

open VG.AArch64 VG.AArch64.Scrub VG.Spec.MlDsa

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
  omega_using [hn, hi]

variable (p : Params)

theorem pkTrOk {W N : Nat} (hW : 0 < W) (hN : W ≤ N) :
    ScrubAllOk (pkTrContract p abi N) W ((pkTrSig p).retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := pkTrSig p) (Nat.le_of_ble_eq_true rfl) hW hN fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h


theorem mem_of {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    p ∈ [mlDsa44, mlDsa65, mlDsa87] := by
  rcases hp with rfl | rfl | rfl <;> simp

/-! ## `pk_tr`, with any implementation of the permutation

What the cleanup needs of `pk_tr`'s code is proved of its own instructions
once, with a permutation that does nothing in its place
(`Proof.Sha3.AArch64.Scrub.stub`), of the sponge's functions it calls in
`Proof.Sha3.AArch64.Scrub`, and of each implementation of the permutation
where it is defined (`Permutation.scrub`). -/

open VG.Proof.Sha3.AArch64.Scrub (stub absorbWith_side padWith_side squeezeWith_side)

private theorem pkTr_all {q : Instr → Bool} (c : Impl.Sha3.AArch64.Callee) (p : Params)
    (h0 : sideAll q (Impl.MlDsa.AArch64.PkTr.pkTrWith stub p) = true)
    (ha : sideAll q (Impl.Sha3.AArch64.Stream.absorbWith c) = true)
    (hp : sideAll q (Impl.Sha3.AArch64.Stream.padWith c) = true)
    (hs : sideAll q (Impl.Sha3.AArch64.Stream.squeezeWith c) = true) :
    sideAll q (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) = true := by
  simp only [Impl.MlDsa.AArch64.PkTr.pkTrWith, Impl.MlDsa.AArch64.KeyGen.shake256With,
    Impl.MlKem.AArch64.hashWith, Impl.MlKem.AArch64.hashFromWith, Impl.MlKem.AArch64.absorbsWith, Impl.MlKem.AArch64.squeezesWith, Impl.Sha3.AArch64.callAs,
    sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, ha, hp, hs, and_self]

/-- `pk_tr`'s own instructions write only the registers `Impl/` states
(`Impl.MlDsa.AArch64.Fn.pkTrOwn`), for any parameter set. -/
private theorem pkTr_own (p : Params) :
    calleeSide (Impl.MlDsa.AArch64.PkTr.pkTrWith stub p) Impl.MlDsa.AArch64.Fn.pkTrOwn = true := by
  kernel_rfl

theorem pkTr_side (v : Proof.Sha3.AArch64.Permutation) (p : Params) :
    scrubSide (Impl.Frame.AArch64.framed (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p)) 80 0
        (Impl.MlDsa.AArch64.Fn.pkTrOwn.union v.callee.clear) [] = true ∧
      scrubSide (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p) 64 0
        (Impl.MlDsa.AArch64.Fn.pkTrOwn.union v.callee.clear) [] = true := by
  have hs := pkTr_all v.callee p (sideAll_union_left (a := Impl.MlDsa.AArch64.Fn.pkTrOwn) (b := v.callee.clear) (pkTr_own p))
    (absorbWith_side v (by decide)) (padWith_side v (by decide)) (squeezeWith_side v (by decide))
  have h : (Impl.MlDsa.AArch64.PkTr.pkTrWith v.callee p).aarch64Depth ≤ 4 := by
    simp only [Impl.MlDsa.AArch64.PkTr.pkTrWith, Impl.MlDsa.AArch64.KeyGen.shake256With,
      Impl.MlKem.AArch64.hashWith, Impl.MlKem.AArch64.hashFromWith, Impl.MlKem.AArch64.absorbsWith, Impl.MlKem.AArch64.squeezesWith, Impl.Sha3.AArch64.callAs,
      Code.aarch64Depth]
    have := v.absorb_depth; have := v.pad_depth; have := v.squeeze_depth
    omega
  exact ⟨scrubSide_union (by decide) (by rw [depth_framed]; omega_using [h]) (by decide) ((sideAll_framed _).trans hs) (by decide),
    scrubSide_union (by decide) (by omega_using [h]) (by decide) hs (by decide)⟩

end VG.Proof.MlDsa.AArch64.Scrub

/-! ## The functions

Each function as emitted (`Impl.MlDsa.AArch64.Fn`), with its frame record and
its cleanup or, for Go (`go`), with the frames Go's assembler writes, meets
its contract in constant time and returns without secret residue. -/

namespace VG.Proof.MlDsa.AArch64.Fn
open VG.Impl.Frame.AArch64 (Frames)
open VG.Impl.MlDsa (KeyForm KeyKind)

open VG.AArch64 VG.AArch64.Scrub VG.Spec.MlDsa
open VG.Impl.Frame.AArch64 (framed framedData goable goBody goEntry goOk dataOf slotI)
open VG.Impl.Scrub.AArch64 (scrubAll scrubTail clearCode Clear)

private theorem inames_of_side {c : Prog isa} {W : Nat} {cl : Clear} (hW : 0 < W) (hs : scrubSide c W 0 cl [] = true) :
    ∀ m ∈ inames c, False := fun m hm => by
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW, ↓reduceIte, Bool.and_eq_true] at hs
  exact absurd (of_decide_eq_true (List.all_eq_true.mp hs.1.1.1.1.2 m hm)) (by simp [tableFns])

/-- A function that calls nothing by address and takes no table of constants, in its frame record. -/
private theorem leafR {sig : Sig} {K : Nat → Contract isa} {n W : Nat} {c : Prog isa} {cl : Clear}
    (hl : LocalContract abi sig K) (hk : (sig.words abi.ptrBits).length ≤ 8) (hv : Verified target c (K n))
    (hok : ∀ W N, 0 < W → W ≤ N → ScrubAllOk (K N) W 0) (hW : n + 16 = W)
    (hs : scrubSide (framed c) W 0 cl [] = true) (hsat : ∃ s, (K W).pre s) :
    VerifiedScrubbed target (scrubAll W 0 cl (framed c)) (K W) 0 := by
  subst hW
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  have h0 : 0 < n + 16 := Nat.add_pos_right n (by decide)
  have hW : 0 < n + 16 ∧ n + 16 < 4096 ∧ (n + 16) % 16 = 0 := by
    simp only [scrubSide, Nat.pos_iff_ne_zero.mp h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact ⟨h0, hs.1.1.1.1.1.1.1, hs.1.1.1.1.1.1.2⟩
  have h := VG.Verified.framedL .abi hl hv hk hsat
  have hok' := hok (n + 16) (n + 16) h0 (Nat.le_refl _)
  exact ⟨Verified.scrubAllOfV h hok' hs,
    noResidue_scrubAll hwf hkp h hW hok'.room (depth_of_side hs) hdit (fun _ _ _ m hm => (inames_of_side h0 hs m hm).elim) hrb,
    (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAll hwf hdit hok'.room (depth_of_side hs)⟩

/-- `leafR`, with Go's frames. -/
private theorem leafG {sig : Sig} {K : Nat → Contract isa} {n M : Nat} {c : Prog isa} {cl : Clear}
    (hl : LocalContract abi sig K) (hk : (sig.words abi.ptrBits).length ≤ 8) (hv : Verified target c (K n))
    (hok : ∀ W N, 0 < W → W ≤ N → ScrubAllOk (K N) W 0) (hn : 0 < n) (hs : scrubSide c n 0 cl [] = true)
    (hg : goable c = true) (hM : n + 16 ≤ M) (hN : 16 * c.aarch64Depth + (if dataOf c = 0 then 32 else 48) ≤ M)
    (hsat : ∃ s, (K M).pre s) : VerifiedScrubbed target (goEntry 0 cl c) (K M) 0 := by
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  exact goVerified .abi (fun hl hN hs => RecAbi.abi.ghostOk hl hN hs) hl hv.lr hwf hkp hrb (hok n n hn (Nat.le_refl _)) hdit
    (depth_of_side hs) (fun _ _ _ m hm => (inames_of_side hn hs m hm).elim) hk hg hN hM hsat

private theorem pkTr_local (p : Params) : LocalContract abi (pkTrSig p) fun n => pkTrContract p abi n := by
  entry_local [pkTrSig]

/-! ### The code, with any implementation of the permutation

Each function's code is the code built with the permutation's body empty and
a hole in the place of its backend's function for whole blocks, if it has one,
with those holes filled (`Code.fill2`): an equation the kernel checks with the implementation a
variable. What the cleanup and Go's frames need of the code (`BodyOk`) is
evaluated of that closed code, once for each parameter set and each kind
of paired sampler (`Callee.pairedSha3`), and holds for every implementation. -/

/-- What is needed of code that calls nothing by address: no instruction writes PSTATE.DIT, its frames
take at most `16 * d` bytes and hold `n` bytes of data, and `toGo` knows them. -/
private structure BodyOk (d n : Nat) (c : Prog isa) : Prop where
  side : sideAll (fun i => !i.writesDit) c = true
  depth : c.aarch64Depth ≤ d
  data : dataOf c = n
  go : goOk n c = true

/-- The same of the functions of a backend. -/
private structure CallsOk (c : Impl.Sha3.AArch64.Callee) : Prop where
  side : sideAll (fun i => !i.writesDit) c.code = true
  depth : c.code.aarch64Depth ≤ 3
  go : goOk 0 (.call c.name c.code) = true
  sideB : ∀ n code, c.blocks = some (n, code) → sideAll (fun i => !i.writesDit) code = true
  depthB : ∀ n code, c.blocks = some (n, code) → code.aarch64Depth ≤ 3
  goB : ∀ n code, c.blocks = some (n, code) → goOk 0 (.call n code) = true

private theorem callsOk (v : Proof.Sha3.AArch64.Permutation) : CallsOk v.callee :=
  ⟨sideAll_noDit_of_calleeSide v.scrub, v.depth, v.goOk,
    fun n code h => sideAll_noDit_of_calleeSide (v.blocksScrub n code h), v.blocksDepth, v.blocksGoOk⟩

/-- The backend with the holes, of either kind of paired sampler, without a function for whole
blocks (`holed`) and with one (`holedB`). -/
private abbrev holed (sfx : String) (cl : Clear) (ps : Bool) (ts : Bool := false) : Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, none, sfx, ts⟩

@[inherit_doc holed]
private abbrev holedB (sfx : String) (cl : Clear) (ps : Bool) (ts : Bool := false) : Impl.Sha3.AArch64.Callee :=
  ⟨"", .block [], sfx, cl, ps, some ("", .seq (.block []) (.block [])), sfx, ts⟩

/-- `BodyOk`, of the closed code `e`. -/
private noncomputable def sdB (e : Prog isa) (d n : Nat) : Bool :=
  (sideAll (fun i => !i.writesDit) e && Nat.ble (Code.aarch64Depth2 3 3 e) d) && (Nat.beq (dataOf e) n && goOk n e)

private theorem bodyOk_of {c e : Prog isa} {d n : Nat} {nm : String} {code b : Prog isa} (hc : c = Code.fill2 (.call nm code) b e)
    (h : sdB e d n = true) (hs : sideAll (fun i => !i.writesDit) code = true) (hd : code.aarch64Depth ≤ 3)
    (hg : goOk 0 (.call nm code) = true) (hsb : sideAll (fun i => !i.writesDit) b = true) (hdb : b.aarch64Depth ≤ 3)
    (hgb : goOk 0 b = true) (hbb : dataOf b = 0) : BodyOk d n c := by
  simp only [sdB, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  obtain ⟨g₁, g₂⟩ := side_depth_of_fill2 (a := .call nm code) hc hs hd hsb hdb h₁ (Nat.le_of_ble_eq_true h₂)
  subst hc
  exact ⟨g₁, g₂, (dataOf_fill2 rfl hbb e).trans (Nat.eq_of_beq_eq_true h₃), goOk_fill2 hg hgb rfl hbb e n h₄⟩

/-- `BodyOk` of the code `F` builds with the backend `c`, from the code it builds with holes. -/
private theorem bodyOk_fill {F : Impl.Sha3.AArch64.Callee → Prog isa} {d n : Nat} {nm : String} {code : Prog isa}
    {sfx : String} {cl : Clear} {ps : Bool} {ao : Option (String × Prog isa)} {fs : String} {ts ts' : Bool}
    (hc : CallsOk ⟨nm, code, sfx, cl, ps, ao, fs, ts⟩)
    (h₁ : F ⟨nm, code, sfx, cl, ps, none, fs, ts⟩ = Code.fill2 (.call nm code) (.block []) (F (holed sfx cl ps ts')))
    (h₂ : ∀ bn bc, F ⟨nm, code, sfx, cl, ps, some (bn, bc), fs, ts⟩ =
      Code.fill2 (.call nm code) (.call bn bc) (F (holedB sfx cl ps ts')))
    (h : sdB (F (holed sfx cl ps ts')) d n = true ∧ sdB (F (holedB sfx cl ps ts')) d n = true) :
    BodyOk d n (F ⟨nm, code, sfx, cl, ps, ao, fs, ts⟩) := by
  rcases ao with _ | ⟨bn, bc⟩
  · exact bodyOk_of h₁ h.1 hc.side hc.depth hc.go rfl (Nat.zero_le _) rfl rfl
  · exact bodyOk_of (h₂ bn bc) h.2 hc.side hc.depth hc.go (hc.sideB bn bc rfl) (hc.depthB bn bc rfl) (hc.goB bn bc rfl) rfl

private noncomputable def sdP (c : Impl.Sha3.AArch64.Callee) (p : Params) : Bool :=
  sdB (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) 5 0 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 7 32 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) 7 32 && (
  sdB (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) 5 0 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.prepare (Impl.MlDsa.AArch64.KeyGen.primsWith c) p .verifying) 5 0 &&
  sdB (Impl.MlDsa.AArch64.PreparedKey.prepare (Impl.MlDsa.AArch64.KeyGen.primsWith c) p .signing) 5 0))))

private noncomputable def sdC (c : Impl.Sha3.AArch64.Callee) : Bool :=
  (sdP c mlDsa44 && (sdP c mlDsa65 && sdP c mlDsa87)) &&
  (sdB (Impl.MlDsa.AArch64.Message.muHash c (.slotOff Impl.MlDsa.AArch64.Message.fKey 64)) 5 0 &&
   sdB (Impl.MlDsa.AArch64.Message.muHash c (.slot Impl.MlDsa.AArch64.Message.fRnd)) 5 0)

kernel_fn sdC

/-- Signing with three states at a time (`Callee.threeStates`), which no other function has. -/
private noncomputable def sdT (c : Impl.Sha3.AArch64.Callee) : Bool :=
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa44) 7 32 && (
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa65) 7 32 &&
  sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) mlDsa87) 7 32)

kernel_fn sdT

/-- The code of every function, in one evaluation: the functions, the parameter sets and the kinds
of backend share most of it, which the kernel generates once. -/
private theorem sd_all (sfx : String) (cl : Clear) :
    (((sdC (holed sfx cl false) && sdC (holed sfx cl true)) &&
      (sdC (holedB sfx cl false) && sdC (holedB sfx cl true))) &&
      (sdT (holed sfx cl true true) && sdT (holedB sfx cl true true))) = true := by
  kernel_rw
  kernel_rfl

private theorem sdC_ok (sfx : String) (cl : Clear) (ps : Bool) :
    sdC (holed sfx cl ps) = true ∧ sdC (holedB sfx cl ps) = true := by
  have h := sd_all sfx cl
  simp only [Bool.and_eq_true] at h
  cases ps
  · exact ⟨h.1.1.1, h.1.2.1⟩
  · exact ⟨h.1.1.2, h.1.2.2⟩

private theorem sdT_params {c : Impl.Sha3.AArch64.Callee} (h : sdT c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 7 32 = true := by
  simp only [sdT, Bool.and_eq_true] at h
  rcases hp with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

private theorem sdC_params {c : Impl.Sha3.AArch64.Callee} (h : sdC c = true) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) 5 0 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) 7 32 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) 7 32 = true ∧
    sdB (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) 5 0 = true ∧
    ∀ k, sdB (Impl.MlDsa.AArch64.PreparedKey.prepare (Impl.MlDsa.AArch64.KeyGen.primsWith c) p k) 5 0 = true := by
  simp only [sdC, sdP, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  rcases hp with rfl | rfl | rfl
  exacts [⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun k => by cases k; exacts [h1.2.2.2.2.1, h1.2.2.2.2.2]⟩,
    ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, fun k => by cases k; exacts [h2.2.2.2.2.1, h2.2.2.2.2.2]⟩,
    ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, fun k => by cases k; exacts [h3.2.2.2.2.1, h3.2.2.2.2.2]⟩]

/-- The same of signing, of either kind. -/
private theorem sdS_ok (sfx : String) (cl : Clear) (ps ts : Bool) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain (holed sfx cl ps (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holed sfx cl ps (ps && ts))) p) 7 32 = true ∧
    sdB (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain (holedB sfx cl ps (ps && ts))
      (Impl.MlDsa.AArch64.Fn.signPrims (holedB sfx cl ps (ps && ts))) p) 7 32 = true := by
  have h := sdC_ok sfx cl ps
  have hT := sd_all sfx cl
  simp only [Bool.and_eq_true] at hT
  cases ps
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  cases ts
  · exact ⟨(sdC_params h.1 hp).2.1, (sdC_params h.2 hp).2.1⟩
  · exact ⟨sdT_params hT.2.1 hp, sdT_params hT.2.2 hp⟩

private theorem keyGen_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 5 0 (Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.KeyGen.Optimized.keyGenWith c p) (ts' := false) hc ?_ (fun _ _ => ?_)
    ⟨(sdC_params h.1 hp).1, (sdC_params h.2 hp).1⟩ <;>
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl

private theorem signWC_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 7 32 (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain c (Impl.MlDsa.AArch64.Fn.signPrims c) p)
    (ts' := ps && ts) hc ?_ (fun _ _ => ?_) (sdS_ok sfx cl ps ts hp) <;>
    rcases hp with rfl | rfl | rfl <;> cases ps <;> cases ts <;> kernel_rfl

private theorem verifyWC_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 7 32 (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p)
    (ts' := false) hc ?_ (fun _ _ => ?_) ⟨(sdC_params h.1 hp).2.2.1, (sdC_params h.2 hp).2.2.1⟩ <;>
    rcases hp with rfl | rfl | rfl <;> cases ps <;> kernel_rfl

private theorem prepare_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (k : KeyKind) : BodyOk 5 0 (Impl.MlDsa.AArch64.PreparedKey.prepare (Impl.MlDsa.AArch64.KeyGen.primsWith c) p k) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.PreparedKey.prepare (Impl.MlDsa.AArch64.KeyGen.primsWith c) p k)
    (ts' := false) hc ?_ (fun _ _ => ?_) ⟨(sdC_params h.1 hp).2.2.2.2 k, (sdC_params h.2 hp).2.2.2.2 k⟩ <;>
    rcases hp with rfl | rfl | rfl <;> cases k <;> cases ps <;> kernel_rfl

private theorem pkTr_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    BodyOk 5 0 (Impl.MlDsa.AArch64.PkTr.pkTrWith c p) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.PkTr.pkTrWith c p)
    (ts' := false) hc ?_ (fun _ _ => ?_) ⟨(sdC_params h.1 hp).2.2.2.1, (sdC_params h.2 hp).2.2.2.1⟩ <;>
    rcases hp with rfl | rfl | rfl <;> kernel_rfl

private theorem muHash_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {tr : Impl.MlDsa.AArch64.Message.Arg}
    (htr : tr = .slotOff Impl.MlDsa.AArch64.Message.fKey 64 ∨ tr = .slot Impl.MlDsa.AArch64.Message.fRnd) :
    BodyOk 5 0 (Impl.MlDsa.AArch64.Message.muHash c tr) := by
  rcases c with ⟨n, code, sfx, cl, ps, ao, fs, ts⟩
  have h := sdC_ok sfx cl ps
  simp only [sdC, Bool.and_eq_true] at h
  refine bodyOk_fill (F := fun c => Impl.MlDsa.AArch64.Message.muHash c tr) (ts' := false) hc ?_ (fun _ _ => ?_) ?_
  · rcases htr with rfl | rfl <;> kernel_rfl
  · rcases htr with rfl | rfl <;> kernel_rfl
  · rcases htr with rfl | rfl
    exacts [⟨h.1.2.1, h.2.2.1⟩, ⟨h.1.2.2, h.2.2.2⟩]

theorem pkTr (v : Proof.Sha3.AArch64.Permutation) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee p fr) (pkTrContract p abi (if fr = .go then 128 else 80)) 0 := by
  have hs := Scrub.pkTr_side v p
  have hb := pkTr_ok (callsOk v) hp
  have hv := Proof.MlDsa.AArch64.PkTr.pkTr_verified v _ hp
  have hd := depth_of_side hs.2
  cases fr
  · exact leafR (K := fun n => pkTrContract p abi n) (pkTr_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.pkTrOk p h h') rfl hs.1 ⟨_, Proof.MlDsa.AArch64.PkTr.pkTrSat_pre hp (by decide)⟩
  · exact leafG (M := 128) (K := fun n => pkTrContract p abi n) (pkTr_local p) (Nat.le_of_ble_eq_true rfl) hv
      (fun _ _ h h' => Scrub.pkTrOk p h h') (by decide) hs.2 (by rw [goable, hb.data, hb.go]; rfl) (by decide)
      (by rw [ite_eq_left hb.data]; omega_using [hd]) ⟨_, Proof.MlDsa.AArch64.PkTr.pkTrSat_pre hp (by decide)⟩

theorem pkTr44 (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa44 fr) (pkTrContract mlDsa44 abi (if fr = .go then 128 else 80)) 0 :=
  pkTr v (.inl rfl) fr

theorem pkTr65 (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa65 fr) (pkTrContract mlDsa65 abi (if fr = .go then 128 else 80)) 0 :=
  pkTr v (.inr (.inl rfl)) fr

theorem pkTr87 (v : Proof.Sha3.AArch64.Permutation) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.pkTr v.callee mlDsa87 fr) (pkTrContract mlDsa87 abi (if fr = .go then 128 else 80)) 0 :=
  pkTr v (.inr (.inr rfl)) fr

/-! ### Code that calls functions by their addresses

What the cleanup, Go's frames and `Verified.via` need of code that may call functions indirectly, which `sideAll`
does not admit, is stated as it is: no instruction writes PSTATE.DIT, each indirect call is of one function
(`Code.okI`), and the functions it calls indirectly are those it holds the addresses of. -/

section Indirect
open VG.Proof.Sha3.AArch64 (Via)

private theorem via_all {q : Instr → Bool} (hl : ∀ off, q (.ldrSp .x16 off) = true) (hb : q (.blr .x16) = true)
    {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c') (h : c.all q = true) :
    c'.all q = true := by
  induction hv with
  | refl => exact h
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop _ ih | call _ ih => exact ih h
  | frame _ _ ih =>
    simp only [Code.all, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih h.1.2⟩, h.2⟩
  | byAddr _ =>
    simp only [Impl.Sha3.AArch64.callS, Code.all, List.all_cons, List.all_nil, hl, hb, Bool.true_and,
      Bool.and_true]
    exact h

private theorem via_okI {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c')
    (h : Proof.Sha3.AArch64.Code.okI c = true) : Proof.Sha3.AArch64.Code.okI c' = true := by
  induction hv with
  | refl => exact h
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    simp only [Proof.Sha3.AArch64.Code.okI, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop _ ih | call _ ih | frame _ _ ih => exact ih h
  | byAddr _ =>
    simp only [Impl.Sha3.AArch64.callS, Proof.Sha3.AArch64.Code.okI, Bool.true_and, Bool.and_true]
    exact h

/-- `Via.inames`, for code that already calls functions of `S` indirectly. -/
private theorem via_inames {S : List String} {d : Nat} {c c' : Prog isa} (hv : Via S d c c')
    (h : ∀ m ∈ inames c, m ∈ S) : ∀ m ∈ inames c', m ∈ S := by
  induction hv with
  | refl => exact h
  | seq _ _ iha ihb | ite _ _ iha ihb =>
    intro m hm
    simp only [inames, List.mem_append] at hm
    exact hm.elim (iha (fun x hx => h x (List.mem_append_left _ hx)) m)
      (ihb (fun x hx => h x (List.mem_append_right _ hx)) m)
  | loop _ ih | call _ ih | frame _ _ ih => exact ih h
  | @byAddr _ n b k hk =>
    intro m hm
    simp only [Impl.Sha3.AArch64.callS, inames, List.nil_append, List.append_nil, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact List.mem_of_getElem? hk
    · exact h m hm

/-- The instructions of `entryS` around its body touch no PSTATE.DIT. -/
private theorem entryS_all {q : Instr → Bool} (hq : ∀ i, i.touchesDit = false → q i = true)
    {S : List String} {n : String} {b : Prog isa} (h : b.all q = true) :
    (Impl.Sha3.AArch64.entryS S [] n b).all q = true := by
  simp only [Impl.Sha3.AArch64.entryS, Impl.Sha3.AArch64.enterS, Impl.Sha3.AArch64.leaveDS,
    Impl.Sha3.AArch64.saveRegs, Impl.Sha3.AArch64.restoreRegs, Code.all, List.all_cons, List.all_append,
    List.all_nil, Proof.Sha3.AArch64.putAddrs_all (p := q) (fun _ => hq _ rfl) (fun _ => hq _ rfl),
    h, hq (.alloc _) rfl, hq (.free _) rfl, hq (.strSp .x30 _) rfl, hq (.ldrSp .x30 _) rfl, Bool.and_true]

open VG.Impl.Sha3.AArch64 (viaSAt entryS frameDS)

/-- What the cleanup and the functions that call it need of the code `c`: no instruction writes PSTATE.DIT, each
indirect call is of one function, one of `S`, and its frames take at most `16 * d` bytes. -/
private structure CodeOk (S : List String) (d : Nat) (c : Prog isa) : Prop where
  noDit : recAll (fun i => !i.writesDit) c = true
  okI : Proof.Sha3.AArch64.Code.okI c = true
  names : ∀ m ∈ inames c, m ∈ S
  depth : c.aarch64Depth ≤ d

private theorem CodeOk.of_side {S : List String} {d : Nat} {c : Prog isa}
    (h : sideAll (fun i => !i.writesDit) c = true) (hd : c.aarch64Depth ≤ d) : CodeOk S d c :=
  ⟨recAll_of_sideAll h, Proof.Sha3.AArch64.okI_of_sideAll h,
    fun m hm => by rw [inames_of_noIcall (noIcall_of_sideAll h)] at hm; exact (nomatch hm), hd⟩

private theorem CodeOk.framed {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) :
    CodeOk S (d + 1) (framed c) :=
  ⟨(recAll_framed _).trans h.noDit, by
      simp only [Impl.Frame.AArch64.framed, Proof.Sha3.AArch64.Code.okI, Bool.true_and]; exact h.okI,
    h.names, by rw [depth_framed]; exact Nat.add_le_add_right h.depth 1⟩

private theorem CodeOk.framedData {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) (fr : Frames) :
    CodeOk S (d + if fr = .go then 2 else 1) (framedData fr c) := by
  cases fr
  · exact h.framed
  · exact h.framed.framed

private theorem CodeOk.framedIf {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) (data : Bool) :
    CodeOk S (d + if data then 2 else 1)
      (if data then Impl.Frame.AArch64.framed (Impl.Frame.AArch64.framed c) else Impl.Frame.AArch64.framed c) := by
  cases data
  · exact h.framed
  · exact h.framed.framed

private theorem CodeOk.mono {S S' : List String} {d d' : Nat} {c : Prog isa} (h : CodeOk S d c)
    (hS : ∀ m ∈ S, m ∈ S') (hd : d ≤ d') : CodeOk S' d' c :=
  ⟨h.noDit, h.okI, fun m hm => hS m (h.names m hm), Nat.le_trans h.depth hd⟩

/-- `c`'s entry, which calls the functions of `S` by their addresses, in a frame of `16 * F` bytes. -/
private theorem CodeOk.entryS {S : List String} {d F : Nat} {c : Prog isa} (h : CodeOk S d c) {name : String}
    (hF : frameDS S.length 0 = 16 * F) : CodeOk S (d + F) (entryS S [] name (viaSAt S 0 c)) := by
  refine ⟨Proof.Sha3.AArch64.recAll_entryS (Proof.Sha3.AArch64.via_viaSAt _ _ _) h.noDit, ?_, fun m hm => ?_, ?_⟩
  · simp only [Impl.Sha3.AArch64.entryS, Proof.Sha3.AArch64.Code.okI,
      via_okI (Proof.Sha3.AArch64.via_viaSAt _ _ _) h.okI, Bool.and_self]
  · simp only [Impl.Sha3.AArch64.entryS, inames, List.append_nil, List.nil_append] at hm
    exact via_inames (Proof.Sha3.AArch64.via_viaSAt _ _ _) h.names m hm
  · simp only [Impl.Sha3.AArch64.entryS, Code.aarch64Depth, Instr.frameUnits, List.length_nil, hF,
      (Proof.Sha3.AArch64.via_viaSAt _ _ _).depth]
    have := h.depth
    omega_using [this]

private theorem okI_clearCode (b : Bool) : Proof.Sha3.AArch64.Code.okI (clearCode b Clear.all) = true :=
  Proof.Sha3.AArch64.okI_of_sideAll (sideAll_clearCode (p := fun i => !i.touchesDit) (.inr clearAll_wf) rfl rfl
    (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl)

private theorem noDit_clearCode (b : Bool) : (clearCode b Clear.all).all (fun i => !i.touchesDit) = true :=
  all_of_recAll (recAll_of_sideAll (sideAll_clearCode (.inr clearAll_wf) rfl rfl
    (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl))
    (depth_clearCode ..)

/-- A function's code with its cleanup, for the functions that call it: Rust's, and Go's, with the frame records
its base code has. -/
private theorem CodeOk.callee {S : List String} {d W : Nat} {c : Prog isa} (h : CodeOk S d c) (fr : Frames) (data : Bool)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : fr = .rust → 16 * (d + 1) ≤ W) :
    CodeOk S (if fr = .go then d + (if data then 2 else 1) else W / 16) (Impl.MlDsa.AArch64.Fn.callee fr W c data) := by
  cases fr
  · have h' := h.framed
    refine ⟨recAll_scrubAll clearAll_wf h'.noDit, ?_, fun m hm => h.names m (inames_scrubAll (cl := Clear.all) (c := Impl.Frame.AArch64.framed c) (W := W) (rb := 32) ▸ hm),
      (Nat.le_div_iff_mul_le (by decide)).mpr (by
        have := depth_scrubAll (cl := Clear.all) (rb := 32) (c := Impl.Frame.AArch64.framed c) (W := W)
          (Nat.le_trans (Nat.mul_le_mul_left 16 h'.depth) (hd rfl))
        exact Nat.mul_comm .. ▸ this)⟩
    have ht : Proof.Sha3.AArch64.Code.okI (scrubTail W) = true := by unfold scrubTail; split <;> rfl
    show Proof.Sha3.AArch64.Code.okI (scrubAll W 32 Clear.all (Impl.Frame.AArch64.framed c)) = true
    rw [scrubAll_eq hW]
    simp only [Impl.Scrub.AArch64.withRet, Proof.Sha3.AArch64.Code.okI, okI_clearCode, h'.okI, ht, Bool.and_self]
  · refine CodeOk.framedIf (d := d) ⟨?_, ?_, fun m hm => h.names m (by rwa [inames_goBody] at hm), ?_⟩ data
    · have hl : recAll (fun i => !i.writesDit) (clearCode false Clear.all) = true :=
        recAll_of_sideAll (sideAll_clearCode (.inr clearAll_wf) rfl rfl
          (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl)
      simp only [goBody, Impl.Scrub.AArch64.withRet, recAll, h.noDit, hl, Bool.true_and]
      decide
    · simp only [goBody, Impl.Scrub.AArch64.withRet, Proof.Sha3.AArch64.Code.okI, okI_clearCode, h.okI, Bool.and_self]
    · simp only [goBody, Impl.Scrub.AArch64.withRet, Code.aarch64Depth, depth_clearCode, Nat.max_zero]
      exact h.depth

/-- No instruction of a function touches PSTATE.DIT, if those of its code but for the cleanup and the frame do not. -/
private theorem callee_nd {W : Nat} {c : Prog isa} (h : c.all (fun i => !i.touchesDit) = true) (fr : Frames) (data : Bool)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hT : (scrubTail W).all (fun i => !i.touchesDit) = true) :
    (Impl.MlDsa.AArch64.Fn.callee fr W c data).all (fun i => !i.touchesDit) = true := by
  cases fr
  · show (scrubAll W 32 Clear.all (framed c)).all (fun i => !i.touchesDit) = true
    rw [scrubAll_eq hW]
    show ((((framed c).all (fun i => !i.touchesDit) && (clearCode false Clear.all).all (fun i => !i.touchesDit)) &&
      (Impl.Scrub.AArch64.retFix 32).all (fun i => !i.touchesDit)) && (scrubTail W).all (fun i => !i.touchesDit)) = true
    rw [Proof.Sha3.AArch64.noDit_framed, h, noDit_clearCode, hT]
    rfl
  · show (if data then framed (framed (goBody 32 Clear.all c)) else framed (goBody 32 Clear.all c)).all
      (fun i => !i.touchesDit) = true
    rw [show (if data then framed (framed (goBody 32 Clear.all c)) else framed (goBody 32 Clear.all c)) =
      framedData (if data then .go else .rust) (goBody 32 Clear.all c) by cases data <;> rfl,
      Proof.Sha3.AArch64.noDit_framedData]
    show ((c.all (fun i => !i.touchesDit) && (clearCode false Clear.all).all (fun i => !i.touchesDit)) &&
      (Impl.Scrub.AArch64.retFix 32).all (fun i => !i.touchesDit)) = true
    rw [h, noDit_clearCode]
    rfl

/-- Go's function can be called by code that is given Go's frames. -/
private theorem goFnOk_callee {W : Nat} {c : Prog isa} (h : goable c = true) (data : Bool)
    (hdt : data = false → dataOf c = 0) : goFnOk (Impl.MlDsa.AArch64.Fn.callee .go W c data) = true := by
  simp only [goable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hg := goOk_goBody (rb := 32) (cl := Clear.all) clearAll_wf h.2
  cases data
  · rw [hdt rfl] at hg
    exact goFnOk_one ((dataOf_goBody ..).trans (hdt rfl)) hg
  · exact goFnOk_two (by rw [dataOf_goBody]; exact h.1.1) (by rw [dataOf_goBody]; exact h.1.2) (by rw [dataOf_goBody]; exact hg)

/-- The function on `μ` that the signing functions call (`Fn.body`): Rust's in a frame record alone. -/
private theorem CodeOk.body {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) (fr : Frames)
    (hd : fr = .rust → 16 * (d + 1) ≤ 144) : CodeOk S (d + 1) (Impl.MlDsa.AArch64.Fn.body fr c) := by
  cases fr
  · exact h.framed
  · exact (h.callee .go false (W := 144) (by decide) nofun).mono (fun _ h => h) (Nat.le_refl _)

private theorem body_nd {c : Prog isa} (h : c.all (fun i => !i.touchesDit) = true) (fr : Frames) :
    (Impl.MlDsa.AArch64.Fn.body fr c).all (fun i => !i.touchesDit) = true := by
  cases fr
  · show (framed c).all (fun i => !i.touchesDit) = true
    rw [Proof.Sha3.AArch64.noDit_framed, h]
  · exact callee_nd (W := 144) h .go false (by decide) (by decide)

private theorem goFnOk_body {c : Prog isa} (h : goable c = true) (hdt : dataOf c = 0) :
    goFnOk (Impl.MlDsa.AArch64.Fn.body .go c) = true :=
  goFnOk_callee (W := 144) h false fun _ => hdt

/-- A signing function's code with its wipe (`Fn.wiped`): its body, then `vg_zeroize`, in a frame of 32 bytes. -/
private theorem CodeOk.wiped {S : List String} {d : Nat} {b : Prog isa} (h : CodeOk S d b) {r : Reg}
    (hr : recAll (fun i => !i.writesDit) (.block (Impl.CallWipe.AArch64.saveArg r)) = true) (n : Nat) (name : String) :
    CodeOk S (d + 2) (Impl.MlDsa.AArch64.Fn.wiped r n name b) := by
  have zd : Impl.Zeroize.AArch64.zeroizeWide.aarch64Depth = 0 := Proof.Sha3.AArch64.fdepth_of_noFrames (by decide)
  refine ⟨?_, ?_, fun m hm => h.names m ?_, ?_⟩
  · have z : recAll (fun i => !i.writesDit) Impl.Zeroize.AArch64.zeroizeWide = true :=
      recAll_of_sideAll (by lit_decide)
    have a : recAll (fun i => !i.writesDit) (.block (Impl.CallWipe.AArch64.zeroArgs n)) = true := by
      unfold Impl.CallWipe.AArch64.zeroArgs; split <;> rfl
    have t : recAll (fun i => !i.writesDit) (.block Impl.CallWipe.AArch64.restore) = true := rfl
    show (true && (recAll _ (.block _) && (recAll _ b && (recAll _ (.block _) &&
      (recAll _ Impl.Zeroize.AArch64.zeroizeWide && recAll _ (.block _))))) && true) = true
    rw [hr, z, a, t, h.noDit]; rfl
  · have z : Proof.Sha3.AArch64.Code.okI Impl.Zeroize.AArch64.zeroizeWide = true :=
      Proof.Sha3.AArch64.okI_of_sideAll (p := fun i => !i.writesDit) (by lit_decide)
    simp only [Impl.MlDsa.AArch64.Fn.wiped, Impl.CallWipe.AArch64.callWipe, Proof.Sha3.AArch64.Code.okI, h.okI, z,
      Bool.and_self]
  · have z : inames Impl.Zeroize.AArch64.zeroizeWide = [] := inames_of_noIcall (by decide)
    simpa only [Impl.MlDsa.AArch64.Fn.wiped, Impl.CallWipe.AArch64.callWipe, inames, z, List.nil_append,
      List.append_nil] using hm
  · have := h.depth
    show max 0 (max b.aarch64Depth (max 0 (max Impl.Zeroize.AArch64.zeroizeWide.aarch64Depth 0))) + 2 ≤ _
    rw [zd, Nat.zero_max, Nat.max_self, Nat.max_zero]
    omega_using [this]

/-- Go's frames can be given to a signing function's code with its wipe, if its body can be called from Go's code. -/
private theorem goable_wiped {b : Prog isa} {r : Reg} (hr' : r.isFp = false) (hb : goFnOk b = true)
    (n : Nat) (name : String) : goable (Impl.MlDsa.AArch64.Fn.wiped r n name b) = true := by
  have b' : goOk 0 (.call name b) = true := by rw [goOk_call, hb]; rfl
  have z : goOk 0 (.call "vg_zeroize" Impl.Zeroize.AArch64.zeroizeWide) = true := by lit_decide
  have a : (Impl.CallWipe.AArch64.saveArg r).all slotI = true := by
    simp only [Impl.CallWipe.AArch64.saveArg, List.all_cons, slotI, hr']; rfl
  have za : (Impl.CallWipe.AArch64.zeroArgs n).all slotI = true := by
    unfold Impl.CallWipe.AArch64.zeroArgs; split <;> rfl
  have hd : dataOf (Impl.MlDsa.AArch64.Fn.wiped r n name b) = 32 := rfl
  rw [goable, hd]
  simp only [Impl.MlDsa.AArch64.Fn.wiped, Impl.CallWipe.AArch64.callWipe, goOk, Nat.sub_self, b', z, a, za]
  rfl

/-- Go's frames can be given to code with Go's two frame records, if they can be given to the code. -/
private theorem goFnOk_framedData {c : Prog isa} (h : goable c = true) : goFnOk (framedData .go c) = true := by
  simp only [goable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact goFnOk_two h.1.1 h.1.2 h.2

/-! ### The contracts -/

/-- What the cleanup and the frames need of a contract, `K n` with `n` bytes of stack, of code that calls the
functions of `S` by their addresses. -/
private structure KOk (A : Abi isa) (S : List String) (K : Nat → Contract isa) (rb : Nat := 32) : Prop where
  frame : FrameAbi A
  recs : RecAbi A
  loc : ∃ sig, LocalContract A sig K ∧ (sig.words A.ptrBits).length ≤ 8
  scrub : ∀ n W, 0 < W → W ≤ n → ScrubAllOk (K n) W rb
  ret : rb = 0 ∨ rb = 32
  syms : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ m ∈ S, s₁.syms m = s₂.syms m

section
variable {A : Abi isa} {S : List String} {K : Nat → Contract isa} {rb : Nat}

private theorem KOk.pubSyms (h : KOk A S K rb) {n : Nat} {s₁ s₂ : State} (hp : (K n).pub s₁ s₂) :
    ∀ m ∈ S, s₁.syms m = s₂.syms m := by
  obtain ⟨sig, ⟨pre, post, wa, leak, hK, -⟩, -⟩ := h.loc
  rw [hK] at hp
  exact h.syms _ _ (contract_pub hp)

private theorem KOk.sat (h : KOk A S K rb) {n N : Nat} (hn : n ≤ N) (hs : ∃ s, (K N).pre s) : ∃ s, (K n).pre s := by
  obtain ⟨sig, ⟨pre, post, wa, leak, hK, -⟩, hk⟩ := h.loc
  rw [hK] at hs ⊢
  exact h.frame.stackMono hk hn hs

private theorem KOk.mono (h : KOk A S K rb) {n N : Nat} (hn : n ≤ N) {c : Prog isa} (hv : Verified target c (K n))
    (hs : ∃ s, (K N).pre s) : Verified target c (K N) := by
  obtain ⟨sig, ⟨pre, post, wa, leak, hK, -⟩, hk⟩ := h.loc
  rw [hK] at hs hv ⊢
  exact ⟨fun s hs => hv.1 s (h.frame.preMono hk hn hs), fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    hv.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (h.frame.preMono hk hn p₁) (h.frame.preMono hk hn p₂) hp e₁ e₂, hs⟩

private theorem KOk.framed (h : KOk A S K rb) {n : Nat} {c : Prog isa} (hv : VerifiedLr c (K n))
    (hs : ∃ s, (K (n + 16)).pre s) : Verified target (framed c) (K (n + 16)) :=
  let ⟨_, hl, hk⟩ := h.loc
  hv.framedL h.frame hl hk hs

/-- **A function as emitted**, Rust's or Go's, from the contract its code meets. -/
private theorem emittedV (fr : Frames) (h : KOk A S K rb) {n W R M d : Nat} {c : Prog isa} (hv : VerifiedLr c (K n))
    (hc : CodeOk S d c) (hg : fr = .go → goable c = true) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hd : fr = .rust → 16 * (d + 1) ≤ W) (hWR : W ≤ R) (hnR : n + 16 = R) (hdn : fr = .go → 0 < n ∧ 16 * d ≤ n)
    (hM : n + 16 ≤ M) (hdM : fr = .go → dataOf c = 0 ∧ 16 * d + 32 ≤ M ∨ 16 * d + 48 ≤ M)
    (hs : ∃ s, (K (if fr = .go then M else R)).pre s) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.emitted fr W c rb) (K (if fr = .go then M else R)) rb := by
  have hrb : rb = 0 ∨ rb = 32 ∨ rb = 64 := h.ret.elim .inl fun h => .inr (.inl h)
  subst hnR
  cases fr
  · have h' := hc.framed
    have hv' := h.framed hv hs
    have hok := h.scrub (n + 16) W hW.1 hWR
    have hdc := Nat.le_trans (Nat.mul_le_mul_left 16 h'.depth) (hd rfl)
    exact ⟨Verified.scrubAll clearAll_wf hv' hW hrb hok,
      noResidue_scrubAll clearAll_wf (clearAll_keeps _) hv' hW hok.room hdc h'.noDit
        (fun s₁ s₂ hp m hm => h.pubSyms hp m (h'.names m hm)) hrb,
      (fun ty _ he => by rcases h.ret with rfl | rfl <;> cases ty <;> cases he),
      fpSafe_scrubAll clearAll_wf h'.noDit hok.room hdc⟩
  · simp only [↓reduceIte] at hs ⊢
    obtain ⟨sig, hl, hk⟩ := h.loc
    obtain ⟨h0, hdn⟩ := hdn rfl
    have hdc := Nat.mul_le_mul_left 16 hc.depth
    refine goVerified h.frame (fun hl hN hs => h.recs.ghostOk hl hN hs) hl hv clearAll_wf (clearAll_keeps _) hrb
      (h.scrub n n h0 (Nat.le_refl _)) hc.noDit (Nat.le_trans hdc hdn) ?_ hk (hg rfl) ?_ hM hs
    · intro s₁ s₂ hp m hm
      exact h.syms s₁ s₂ hp m (hc.names m hm)
    · rcases hdM rfl with ⟨h₀, h₁⟩ | h₁
      · rw [ite_eq_left h₀]; omega_using [hdc, h₁]
      · split <;> omega_using [hdc, h₁]

/-- **A function in the code of one that calls it**, with a contract that is Rust's and Go's. -/
private theorem calleeV (fr : Frames) (data : Bool) (h : KOk A S K) {n W N d : Nat} {c : Prog isa} (hv : VerifiedLr c (K n))
    (hc : CodeOk S d c) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hd : fr = .rust → 16 * (d + 1) ≤ W) (hWR : W ≤ n + 16) (h0 : 0 < n) (hN : n + (if data then 32 else 16) = N)
    (hs : ∃ s, (K N).pre s) :
    Verified target (Impl.MlDsa.AArch64.Fn.callee fr W c data) (K N) := by
  have hn : n + 16 ≤ N := by rw [← hN]; split <;> omega_using []
  have hs' := h.sat hn hs
  cases fr
  · exact h.mono hn (emittedV .rust h (M := n + 16) hv hc (nofun) hW hd hWR rfl (nofun) (Nat.le_refl _) (nofun) hs').verified hs
  · have hok : ScrubAllOk (K n) 0 32 :=
      have hok := h.scrub n n h0 (Nat.le_refl _)
      ⟨fun s hs => (hok.room s hs).mono (Nat.zero_le _),
        fun s u u' hs hq hm hr => hok.post s u u' hs hq (fun a _ => hm a (Nat.not_lt_zero _)) hr, hok.pub⟩
    have h₁ := h.framed (VerifiedLr.scrubAllG0 (b := false) (rb := 32) clearAll_wf hv (by decide) hok) hs'
    subst hN
    cases data
    · exact h₁
    · exact h.framed h₁.lr hs

/-- **The function on `μ` that the signing functions call** (`Fn.body`), with a contract that is Rust's and
Go's. -/
private theorem bodyV (fr : Frames) (h : KOk A S K) {n d : Nat} {c : Prog isa} (hv : VerifiedLr c (K n))
    (hc : CodeOk S d c) (hd : fr = .rust → 16 * (d + 1) ≤ 144) (hWR : 144 ≤ n + 16) (h0 : 0 < n)
    (hs : ∃ s, (K (n + 16)).pre s) :
    Verified target (Impl.MlDsa.AArch64.Fn.body fr c) (K (n + 16)) := by
  cases fr
  · exact h.framed hv hs
  · exact calleeV .go false h hv hc (by decide) nofun hWR h0 rfl hs

end

end Indirect

open VG.Proof.MlDsa.AArch64.PreparedKey (rawSignK rawVerifyK messageSignK messageVerifyK)

/-! ### The contracts read the memory only within the functions' buffers -/

/-- What a function's precondition, postcondition and leakage read of the memory, for `Proof.Sha3.AArch64.Verified.entryS`
and `LocalContract`. -/
private structure Bufs (A : Abi isa) (sg : Sig) (pre : Curry (sg.words A.ptrBits) (Mem → Prop)) (post : sg.Post A.ptrBits)
    (leak : Option (Curry (sg.words A.ptrBits) (Mem → List Nat))) (rb : Nat := 32) : Prop where
  args : (sg.words A.ptrBits).length ≤ 8
  lists : Sig.noLists sg.params = true
  ret : sg.retBits A.ptrBits = rb
  rets : rb = 0 ∨ rb = 32
  onPre : ∀ vs m₁ m₂, vs.length = (sg.words A.ptrBits).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words A.ptrBits) pre vs m₁ → Curry.apply (sg.words A.ptrBits) pre vs m₂
  onPost : ∀ vs m₁ m₂ m' x, vs.length = (sg.words A.ptrBits).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words A.ptrBits) post vs m₁ m' x → Curry.apply (sg.words A.ptrBits) post vs m₂ m' x
  onExit : ∀ vs m m₁ m₂ x, vs.length = (sg.words A.ptrBits).length →
    (∀ b ∈ Sig.bufs sg.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sg.words A.ptrBits) post vs m m₁ x → Curry.apply (sg.words A.ptrBits) post vs m m₂ x
  onLeak : Sig.LeakLocal A.ptrBits sg leak

/-- The contract `K A n`, with the tables of constants `C`, if any, and any functions called by their addresses, is one that
reads the memory only within the function's buffers. -/
private def BufsK (C : List (String × List (BitVec 64))) (K : Abi isa → Nat → Contract isa) (rb : Nat := 32) : Prop :=
  ∃ sg pre post wa leak, Bufs (abi.withConsts C) sg pre post leak rb ∧
    (∀ n, K (abi.withConsts C) n = sg.contract (abi.withConsts C) pre post wa n leak) ∧
    ∀ f fs n, K ((abi.withConsts C).withFns (f :: fs)) n =
      sg.contract ((abi.withConsts C).withFns (f :: fs)) pre post wa n leak

/-- The memories agree on a function's buffers. -/
local macro "bufs_at " h:ident "[" s:ident "]" : tactic => `(tactic|
  simp only [$s:ident, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Elem.size, Nat.mul_one] at $h:ident)

/-- The postconditions, of the bytes they read. -/
private def KeyGenPost (p : Params) (seed pk sk : List Byte) (r : BitVec 32) : Prop :=
  Outcome (fun b => keyGenInternal p b seed) r (pk, sk)

@[inherit_doc KeyGenPost]
private def SignMuPost (p : Params) (sk mu rnd sg : List Byte) (r : BitVec 32) : Prop :=
  Outcome (fun b => signMu p b sk mu rnd) r sg

@[inherit_doc KeyGenPost]
private def VerifyMuPost (p : Params) (pk mu sg : List Byte) (r : BitVec 32) : Prop :=
  let v := fun b => verifyMu p b pk mu sg
  (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true)

@[inherit_doc KeyGenPost]
private def SignPost (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

@[inherit_doc KeyGenPost]
private def SignDetPost (p : Params) (sk msg ctx sg sg' : List Byte) (r : BitVec 32) : Prop :=
  SignPost p sk msg ctx deterministicRnd sg sg' r

@[inherit_doc KeyGenPost]
private def VerifyPost (p : Params) (pk msg ctx sg : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2
  | some M' =>
    let v := fun b => verifyInternal p b pk M' sg
    (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true)

private theorem bufs_keyGen {p : Params} :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => keyGenContract p A n := by
  · refine ⟨keyGenSig p, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [seed, pk, sk, sc], _ =>
        bufs_at hb [keyGenSig]
        have h' : KeyGenPost p (Spec.Sha3.bytesAt m₁ seed 32) (Spec.Sha3.bytesAt m' pk p.pkLen)
          (Spec.Sha3.bytesAt m' sk p.skLen) x := h
        rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.1] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [seed, pk, sk, sc], _ =>
        bufs_at hb [keyGenSig]
        have h' : KeyGenPost p (Spec.Sha3.bytesAt m seed 32) (Spec.Sha3.bytesAt m₁ pk p.pkLen)
          (Spec.Sha3.bytesAt m₁ sk p.skLen) x := h
        rw [← Scrub.bytesAt_of (Nat.le_refl _) hb.2.1, ← Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [seed, pk, sk, sc], _ =>
        bufs_at hb [keyGenSig]
        exact (congrArg (keyGenLeak p) (Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.1)).symm

/-- The contract of preparing a key, with what the flag is. -/
private def prepareK (p : Params) (k : KeyKind) (A : Abi isa) (W : Nat) : Contract isa :=
  match k with
  | .verifying => Prepare.publicContract p A W
  | .signing => Prepare.secretContract p A W

private theorem bufs_prepare {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) :
    BufsK [] (fun A n => prepareK p k A n) 0 := by
  have hl : Prepare.keyB p k < 2 ^ 64 := by rcases hp with rfl | rfl | rfl <;> cases k <;> decide
  have out {key : List Byte} {m₁ m₂ : Mem} {a : Addr}
      (hb : ∀ b, Region.Contains ⟨a, Prepare.keyB p k⟩ b 1 → m₁ b = m₂ b) (h : Prepare.Prepared p k key m₁ a) :
      Prepare.Prepared p k key m₂ a :=
    h.congr fun i hi => (hb _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hl]))).symm
  cases k
  · refine ⟨preparePublicKeyMatrixSig p, Curry.const (fun _ => True) _,
      fun x prep _ m m' _ => Prepare.Prepared p .verifying (Spec.Sha3.bytesAt m x p.pkLen) m' prep, true,
      some fun x _ _ m => leakBytes (Spec.Sha3.bytesAt m x p.pkLen), ?_, fun _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inl rfl, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [pk, prep, sc], _ =>
        bufs_at hb [preparePublicKeyMatrixSig]
        show Prepare.Prepared p .verifying (Spec.Sha3.bytesAt m₂ pk p.pkLen) _ _
        rw [Scrub.bytesAt_of (Nat.le_refl _) hb.1]
        exact h
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [pk, prep, sc], _ =>
        bufs_at hb [preparePublicKeyMatrixSig]
        exact out hb.2.1 h
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [pk, prep, sc], _ =>
        bufs_at hb [preparePublicKeyMatrixSig]
        exact (congrArg leakBytes (Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1)).symm
  · refine ⟨prepareSecretKeyMatrixSig p, Curry.const (fun _ => True) _,
      fun x prep _ m m' _ => Prepare.Prepared p .signing (Spec.Sha3.bytesAt m x p.skLen) m' prep, true,
      some fun x _ _ m => leakBytes (skDecode p (Spec.Sha3.bytesAt m x p.skLen)).1, ?_, fun _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inl rfl, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, prep, sc], _ =>
        bufs_at hb [prepareSecretKeyMatrixSig]
        show Prepare.Prepared p .signing (Spec.Sha3.bytesAt m₂ sk p.skLen) _ _
        rw [Scrub.bytesAt_of (Nat.le_refl _) hb.1]
        exact h
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, prep, sc], _ =>
        bufs_at hb [prepareSecretKeyMatrixSig]
        exact out hb.2.1 h
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, prep, sc], _ =>
        bufs_at hb [prepareSecretKeyMatrixSig]
        exact (congrArg (fun l => leakBytes (skDecode p l).1) (Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1)).symm

private theorem bufs_verify {p : Params} (key : KeyForm) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => rawVerifyK p key A n := by
  cases key
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => verifyContract p A n
    refine ⟨verifySig p, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [verifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        have h' : VerifyMuPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match_len vs, hlen with
      | [_, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [verifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ mu 64) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ mu 64) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3]
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => matrixVerifyContract p A n
    refine ⟨matrixVerifySig p, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [matrixVerifySig]
        exact PublicHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [matrixVerifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (len_le_size p p.pkLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        have h' : VerifyMuPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match_len vs, hlen with
      | [_, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [pk, mu, sig, sc], _ =>
        bufs_at hb [matrixVerifySig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (len_le_size p p.pkLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.1
        refine matrixLeak_congr (p := p) (len := p.pkLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ mu 64) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ mu 64) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3]

/-- The deterministic functions' contract, with a key or a prepared key. -/
def messageDetK (p : Params) (key : KeyForm) (A : Abi isa) (W : Nat) : Contract isa :=
  match key with
  | .encoded => signMessageDeterministicContract p A W
  | .matrix => matrixSignMessageDeterministicContract p A W

/-- `rawSignK`, with `scratch` zeroed on return. -/
def rawSignW (p : Params) (key : KeyForm) (A : Abi isa) (W : Nat) : Contract isa :=
  match key with
  | .encoded => Proof.MlDsa.Sign.signContractK p (fun _ _ => List.replicate (8 * scratchWords p) 0) A W
  | .matrix => Proof.MlDsa.Sign.matrixSignContractK p (fun _ _ _ => List.replicate (8 * matrixScratchWords p) 0) A W

/-- `messageSignK`, with `scratch` zeroed on return. -/
def messageSignW (p : Params) (key : KeyForm) (A : Abi isa) (W : Nat) : Contract isa :=
  match key with
  | .encoded => Proof.MlDsa.Sign.signMessageContractK p (fun _ _ => List.replicate (8 * messageScratchWords p) 0) A W
  | .matrix =>
    Proof.MlDsa.Sign.matrixSignMessageContractK p (fun _ _ _ => List.replicate (8 * matrixMessageScratchWords p) 0) A W

/-- `messageDetK`, with `scratch` zeroed on return. -/
def messageDetW (p : Params) (key : KeyForm) (A : Abi isa) (W : Nat) : Contract isa :=
  match key with
  | .encoded => Proof.MlDsa.Sign.signMessageDetContractK p (fun _ _ => List.replicate (8 * messageScratchWords p) 0) A W
  | .matrix =>
    Proof.MlDsa.Sign.matrixSignMessageDetContractK p (fun _ _ _ => List.replicate (8 * matrixMessageScratchWords p) 0) A W

/-- A function's contract `K` and the same with `scratch`, its array at argument `i`, zeroed on return (`K'`):
their buffers (`Bufs`), the array, `K`'s postcondition reading the memory on return only within the buffers apart from
it, and `K'`'s following from `K`'s and the first `n` bytes of the array being zero. -/
private def BufsW (C : List (String × List (BitVec 64))) (K K' : Abi isa → Nat → Contract isa) (i n : Nat) : Prop :=
  ∃ (sg : Sig) (pre : Curry (sg.words (abi.withConsts C).ptrBits) (Mem → Prop)) (post post' : sg.Post (abi.withConsts C).ptrBits) (wa : Bool)
    (leak : Option (Curry (sg.words (abi.withConsts C).ptrBits) (Mem → List Nat))), Bufs (abi.withConsts C) sg pre post leak ∧ Bufs (abi.withConsts C) sg pre post' leak ∧
    (∀ n, K (abi.withConsts C) n = sg.contract (abi.withConsts C) pre post wa n leak) ∧
    (∀ f fs n, K ((abi.withConsts C).withFns (f :: fs)) n =
      sg.contract ((abi.withConsts C).withFns (f :: fs)) pre post wa n leak) ∧
    (∀ n, K' (abi.withConsts C) n = sg.contract (abi.withConsts C) pre post' wa n leak) ∧
    (∀ f fs n, K' ((abi.withConsts C).withFns (f :: fs)) n =
      sg.contract ((abi.withConsts C).withFns (f :: fs)) pre post' wa n leak) ∧
    ∃ ps₁ ps₂ nm k, sg.params = ps₁ ++ (nm, .array true .u64 k) :: ps₂ ∧
      i = (ps₁.flatMap fun p => p.2.words 64).length ∧ n ≤ k * 8 ∧
      (∀ vs (m m₁ m₂ : Mem) x, vs.length = (sg.words (abi.withConsts C).ptrBits).length →
        (Sig.bufs sg.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
        (∀ b ∈ Sig.bufs sg.params vs, b.1.Disjoint ⟨vs.getD i 0, k * 8⟩ →
          ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
        Curry.apply (sg.words (abi.withConsts C).ptrBits) post vs m m₁ x →
          Curry.apply (sg.words (abi.withConsts C).ptrBits) post vs m m₂ x) ∧
      (∀ vs (m m' : Mem) x, vs.length = (sg.words (abi.withConsts C).ptrBits).length →
        Curry.apply (sg.words (abi.withConsts C).ptrBits) post vs m m' x →
        Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
          Curry.apply (sg.words (abi.withConsts C).ptrBits) post' vs m m' x)

/-- The last two of a list are related. -/
private theorem pw_last2 {α : Type} {R : α → α → Prop} {l : List α} {a b : α} (h : List.Pairwise R (l ++ [a, b])) :
    R a b :=
  (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 b (List.mem_singleton_self b)

private theorem bufs_signBoth {p : Params} (key : KeyForm) :
    BufsW Proof.MlDsa.AArch64.Sign.signRootConsts (fun A n => rawSignK p key A n) (fun A n => rawSignW p key A n) 4
      (Impl.MlDsa.AArch64.Fn.signScratch p key) := by
  cases key
  · show BufsW Proof.MlDsa.AArch64.Sign.signRootConsts (fun A n => signContract p A n) (fun A n => Proof.MlDsa.Sign.signContractK p (fun _ _ => List.replicate (8 * scratchWords p) 0) A n) 4 (8 * scratchWords p)
    refine ⟨signSig p, _, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩,
      ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, (signSig p).params.dropLast, [], _, _, rfl, rfl, Nat.le_of_eq (Nat.mul_comm _ _), ?_, ?_⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) = signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3]
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x ∧ Spec.Zeroize.left m' sc (8 * scratchWords p) = List.replicate (8 * scratchWords p) 0 := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x ∧ Spec.Zeroize.left m₁ sc (8 * scratchWords p) = List.replicate (8 * scratchWords p) 0 := h
        have e : Spec.Zeroize.left m₁ sc (8 * scratchWords p) = Spec.Zeroize.left m₂ sc (8 * scratchWords p) := by
          unfold Spec.Zeroize.left
          exact congrArg (List.map fun b : Byte => b.toNat) (Scrub.bytesAt_of (n := 8 * scratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2).symm
        rw [e] at h'
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) = signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3]
    · intro vs m m₁ m₂ x hlen hpw hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [signSig]
        simp only [signSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))] at h'
        exact h'
    · intro vs m m' x hlen h hz
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        have hz' : Spec.Zeroize.bytesAt m' sc (8 * scratchWords p) = Spec.Zeroize.zeros (8 * scratchWords p) := hz
        refine ⟨h, ?_⟩
        show Spec.Zeroize.left m' sc (8 * scratchWords p) = List.replicate (8 * scratchWords p) 0
        rw [Spec.Zeroize.left, hz', Spec.Zeroize.zeros, List.map_replicate]
        rfl
  · show BufsW Proof.MlDsa.AArch64.Sign.signRootConsts (fun A n => matrixSignContract p A n) (fun A n => Proof.MlDsa.Sign.matrixSignContractK p (fun _ _ _ => List.replicate (8 * matrixScratchWords p) 0) A n) 4 (8 * matrixScratchWords p)
    refine ⟨matrixSignSig p, _, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩,
      ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, (matrixSignSig p).params.dropLast, [], _, _, rfl, rfl, Nat.le_of_eq (Nat.mul_comm _ _), ?_, ?_⟩
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        refine matrixLeak_congr (p := p) (len := p.skLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) = signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3]
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        have h' : SignMuPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m' sig p.sigLen) x ∧ Spec.Zeroize.left m' sc (8 * matrixScratchWords p) = List.replicate (8 * matrixScratchWords p) 0 := h
        rw [← e1, ← e2, ← e3] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x ∧ Spec.Zeroize.left m₁ sc (8 * matrixScratchWords p) = List.replicate (8 * matrixScratchWords p) 0 := h
        have e : Spec.Zeroize.left m₁ sc (8 * matrixScratchWords p) = Spec.Zeroize.left m₂ sc (8 * matrixScratchWords p) := by
          unfold Spec.Zeroize.left
          exact congrArg (List.map fun b : Byte => b.toNat) (Scrub.bytesAt_of (n := 8 * matrixScratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2).symm
        rw [e] at h'
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.1
        refine matrixLeak_congr (p := p) (len := p.skLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show signLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ mu 64) (Spec.Sha3.bytesAt m₁ rnd 32) = signLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ mu 64) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3]
    · intro vs m m₁ m₂ x hlen hpw hb h
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignSig]
        simp only [matrixSignSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
        have h' : SignMuPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))] at h'
        exact h'
    · intro vs m m' x hlen h hz
      match_len vs, hlen with
      | [sk, mu, rnd, sig, sc], _ =>
        have hz' : Spec.Zeroize.bytesAt m' sc (8 * matrixScratchWords p) = Spec.Zeroize.zeros (8 * matrixScratchWords p) := hz
        refine ⟨h, ?_⟩
        show Spec.Zeroize.left m' sc (8 * matrixScratchWords p) = List.replicate (8 * matrixScratchWords p) 0
        rw [Spec.Zeroize.left, hz', Spec.Zeroize.zeros, List.map_replicate]
        rfl

private theorem bufs_sign {p : Params} (key : KeyForm) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => rawSignK p key A n :=
  let ⟨sg, pre, post, _, wa, leak, hb, _, h₁, h₂, _⟩ := bufs_signBoth key
  ⟨sg, pre, post, wa, leak, hb, h₁, h₂⟩

private theorem bufs_signW {p : Params} (key : KeyForm) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => rawSignW p key A n :=
  let ⟨sg, pre, _, post', wa, leak, _, hb, _, _, h₁, h₂, _⟩ := bufs_signBoth key
  ⟨sg, pre, post', wa, leak, hb, h₁, h₂⟩

private theorem bufs_signMessageBoth {p : Params} (key : KeyForm) :
    BufsW Proof.MlDsa.AArch64.Sign.signRootConsts (fun A n => messageSignK p key A n) (fun A n => messageSignW p key A n) 7
      (Impl.MlDsa.AArch64.Fn.messageScratch p key) := by
  cases key
  · show BufsW Proof.MlDsa.AArch64.Sign.signRootConsts (fun A n => signMessageContract p A n) (fun A n => Proof.MlDsa.Sign.signMessageContractK p (fun _ _ => List.replicate (8 * messageScratchWords p) 0) A n) 7 (8 * messageScratchWords p)
    refine ⟨signMessageSig p, _, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩,
      ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, (signMessageSig p).params.dropLast, [], _, _, rfl, rfl, Nat.le_of_eq (Nat.mul_comm _ _), ?_, ?_⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4, ← e5] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3, e4]
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x ∧ Spec.Zeroize.left m' sc (8 * messageScratchWords p) = List.replicate (8 * messageScratchWords p) 0 := h
        rw [← e1, ← e2, ← e3, ← e4, ← e5] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x ∧ Spec.Zeroize.left m₁ sc (8 * messageScratchWords p) = List.replicate (8 * messageScratchWords p) 0 := h
        have e : Spec.Zeroize.left m₁ sc (8 * messageScratchWords p) = Spec.Zeroize.left m₂ sc (8 * messageScratchWords p) := by
          unfold Spec.Zeroize.left
          exact congrArg (List.map fun b : Byte => b.toNat) (Scrub.bytesAt_of (n := 8 * messageScratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2.2).symm
        rw [e] at h'
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3, e4]
    · intro vs m m₁ m₂ x hlen hpw hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [signMessageSig]
        simp only [signMessageSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) (hb.2.2.2.2.1 (pw_last2 (l := [_, _, _, _]) hpw rfl))] at h'
        exact h'
    · intro vs m m' x hlen h hz
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        have hz' : Spec.Zeroize.bytesAt m' sc (8 * messageScratchWords p) = Spec.Zeroize.zeros (8 * messageScratchWords p) := hz
        refine ⟨h, ?_⟩
        show Spec.Zeroize.left m' sc (8 * messageScratchWords p) = List.replicate (8 * messageScratchWords p) 0
        rw [Spec.Zeroize.left, hz', Spec.Zeroize.zeros, List.map_replicate]
        rfl
  · show BufsW Proof.MlDsa.AArch64.Sign.signRootConsts (fun A n => matrixSignMessageContract p A n) (fun A n => Proof.MlDsa.Sign.matrixSignMessageContractK p (fun _ _ _ => List.replicate (8 * matrixMessageScratchWords p) 0) A n) 7 (8 * matrixMessageScratchWords p)
    refine ⟨matrixSignMessageSig p, _, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩,
      ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, (matrixSignMessageSig p).params.dropLast, [], _, _, rfl, rfl, Nat.le_of_eq (Nat.mul_comm _ _), ?_, ?_⟩
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4, ← e5] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        refine matrixLeak_congr (p := p) (len := p.skLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3, e4]
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        have e5 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
        have h' : SignPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x ∧ Spec.Zeroize.left m' sc (8 * matrixMessageScratchWords p) = List.replicate (8 * matrixMessageScratchWords p) 0 := h
        rw [← e1, ← e2, ← e3, ← e4, ← e5] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x ∧ Spec.Zeroize.left m₁ sc (8 * matrixMessageScratchWords p) = List.replicate (8 * matrixMessageScratchWords p) 0 := h
        have e : Spec.Zeroize.left m₁ sc (8 * matrixMessageScratchWords p) = Spec.Zeroize.left m₂ sc (8 * matrixMessageScratchWords p) := by
          unfold Spec.Zeroize.left
          exact congrArg (List.map fun b : Byte => b.toNat) (Scrub.bytesAt_of (n := 8 * matrixMessageScratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2.2).symm
        rw [e] at h'
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := 32) (Nat.le_refl _) hb.2.2.2.1
        refine matrixLeak_congr (p := p) (len := p.skLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ rnd 32) = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₂ rnd 32)
        rw [e1, e2, e3, e4]
    · intro vs m m₁ m₂ x hlen hpw hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        bufs_at hb [matrixSignMessageSig]
        simp only [matrixSignMessageSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m rnd 32) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) (hb.2.2.2.2.1 (pw_last2 (l := [_, _, _, _]) hpw rfl))] at h'
        exact h'
    · intro vs m m' x hlen h hz
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        have hz' : Spec.Zeroize.bytesAt m' sc (8 * matrixMessageScratchWords p) = Spec.Zeroize.zeros (8 * matrixMessageScratchWords p) := hz
        refine ⟨h, ?_⟩
        show Spec.Zeroize.left m' sc (8 * matrixMessageScratchWords p) = List.replicate (8 * matrixMessageScratchWords p) 0
        rw [Spec.Zeroize.left, hz', Spec.Zeroize.zeros, List.map_replicate]
        rfl

private theorem bufs_signMessage {p : Params} (key : KeyForm) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => messageSignK p key A n :=
  let ⟨sg, pre, post, _, wa, leak, hb, _, h₁, h₂, _⟩ := bufs_signMessageBoth key
  ⟨sg, pre, post, wa, leak, hb, h₁, h₂⟩

private theorem bufs_signMessageW {p : Params} (key : KeyForm) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => messageSignW p key A n :=
  let ⟨sg, pre, _, post', wa, leak, _, hb, _, _, h₁, h₂, _⟩ := bufs_signMessageBoth key
  ⟨sg, pre, post', wa, leak, hb, h₁, h₂⟩

private theorem bufs_signMessageDetBoth {p : Params} (key : KeyForm) :
    BufsW (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts) (fun A n => messageDetK p key A n) (fun A n => messageDetW p key A n) 6
      (Impl.MlDsa.AArch64.Fn.messageScratch p key) := by
  cases key
  · show BufsW (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts) (fun A n => signMessageDeterministicContract p A n) (fun A n => Proof.MlDsa.Sign.signMessageDetContractK p (fun _ _ => List.replicate (8 * messageScratchWords p) 0) A n) 6 (8 * messageScratchWords p)
    refine ⟨signMessageDeterministicSig p, _, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩,
      ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, (signMessageDeterministicSig p).params.dropLast, [], _, _, rfl, rfl, Nat.le_of_eq (Nat.mul_comm _ _), ?_, ?_⟩
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : SignDetPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [e1, e2, e3]
    · exact fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : SignDetPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x ∧ Spec.Zeroize.left m' sc (8 * messageScratchWords p) = List.replicate (8 * messageScratchWords p) 0 := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x ∧ Spec.Zeroize.left m₁ sc (8 * messageScratchWords p) = List.replicate (8 * messageScratchWords p) 0 := h
        have e : Spec.Zeroize.left m₁ sc (8 * messageScratchWords p) = Spec.Zeroize.left m₂ sc (8 * messageScratchWords p) := by
          unfold Spec.Zeroize.left
          exact congrArg (List.map fun b : Byte => b.toNat) (Scrub.bytesAt_of (n := 8 * messageScratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2).symm
        rw [e] at h'
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [e1, e2, e3]
    · intro vs m m₁ m₂ x hlen hpw hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [signMessageDeterministicSig]
        simp only [signMessageDeterministicSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))] at h'
        exact h'
    · intro vs m m' x hlen h hz
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        have hz' : Spec.Zeroize.bytesAt m' sc (8 * messageScratchWords p) = Spec.Zeroize.zeros (8 * messageScratchWords p) := hz
        refine ⟨h, ?_⟩
        show Spec.Zeroize.left m' sc (8 * messageScratchWords p) = List.replicate (8 * messageScratchWords p) 0
        rw [Spec.Zeroize.left, hz', Spec.Zeroize.zeros, List.map_replicate]
        rfl
  · show BufsW (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts) (fun A n => matrixSignMessageDeterministicContract p A n) (fun A n => Proof.MlDsa.Sign.matrixSignMessageDetContractK p (fun _ _ _ => List.replicate (8 * matrixMessageScratchWords p) 0) A n) 6 (8 * matrixMessageScratchWords p)
    refine ⟨matrixSignMessageDeterministicSig p, _, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩,
      ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, (matrixSignMessageDeterministicSig p).params.dropLast, [], _, _, rfl, rfl, Nat.le_of_eq (Nat.mul_comm _ _), ?_, ?_⟩
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : SignDetPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        refine matrixLeak_congr (p := p) (len := p.skLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [e1, e2, e3]
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        exact SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : SignDetPost p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) (Spec.Sha3.bytesAt m' sig p.sigLen) x ∧ Spec.Zeroize.left m' sc (8 * matrixMessageScratchWords p) = List.replicate (8 * matrixMessageScratchWords p) 0 := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x ∧ Spec.Zeroize.left m₁ sc (8 * matrixMessageScratchWords p) = List.replicate (8 * matrixMessageScratchWords p) 0 := h
        have e : Spec.Zeroize.left m₁ sc (8 * matrixMessageScratchWords p) = Spec.Zeroize.left m₂ sc (8 * matrixMessageScratchWords p) := by
          unfold Spec.Zeroize.left
          exact congrArg (List.map fun b : Byte => b.toNat) (Scrub.bytesAt_of (n := 8 * matrixMessageScratchWords p) (Nat.le_of_eq (Nat.mul_comm _ _)) hb.2.2.2.2).symm
        rw [e] at h'
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
        exact h'
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        have e1 := Scrub.bytesAt_of (n := p.skLen) (len_le_size p p.skLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        refine matrixLeak_congr (p := p) (len := p.skLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd = signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [e1, e2, e3]
    · intro vs m m₁ m₂ x hlen hpw hb h
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        bufs_at hb [matrixSignMessageDeterministicSig]
        simp only [matrixSignMessageDeterministicSig, Sig.bufs, Elem.size, Nat.mul_one] at hpw
        have h' : SignDetPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) (hb.2.2.2.1 (pw_last2 (l := [_, _, _]) hpw rfl))] at h'
        exact h'
    · intro vs m m' x hlen h hz
      match_len vs, hlen with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        have hz' : Spec.Zeroize.bytesAt m' sc (8 * matrixMessageScratchWords p) = Spec.Zeroize.zeros (8 * matrixMessageScratchWords p) := hz
        refine ⟨h, ?_⟩
        show Spec.Zeroize.left m' sc (8 * matrixMessageScratchWords p) = List.replicate (8 * matrixMessageScratchWords p) 0
        rw [Spec.Zeroize.left, hz', Spec.Zeroize.zeros, List.map_replicate]
        rfl

private theorem bufs_signMessageDet {p : Params} (key : KeyForm) :
    BufsK (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts) fun A n => messageDetK p key A n :=
  let ⟨sg, pre, post, _, wa, leak, hb, _, h₁, h₂, _⟩ := bufs_signMessageDetBoth key
  ⟨sg, pre, post, wa, leak, hb, h₁, h₂⟩

private theorem bufs_signMessageDetW {p : Params} (key : KeyForm) :
    BufsK (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts) fun A n => messageDetW p key A n :=
  let ⟨sg, pre, _, post', wa, leak, _, hb, _, _, h₁, h₂, _⟩ := bufs_signMessageDetBoth key
  ⟨sg, pre, post', wa, leak, hb, h₁, h₂⟩

private theorem bufs_verifyMessage {p : Params} (key : KeyForm) :
    BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => messageVerifyK p key A n := by
  cases key
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => verifyMessageCachedContract p A n
    refine ⟨verifyMessageCachedSig p, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [verifyMessageCachedSig]
        have h' : (Spec.Sha3.bytesAt m₁ tr 64) = VG.Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
        rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1] at h'
        exact h'
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [verifyMessageCachedSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : VerifyPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match_len vs, hlen with
      | [_, _, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [verifyMessageCachedSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3, e4]
  · show BufsK Proof.MlDsa.AArch64.Sign.signRootConsts fun A n => matrixVerifyMessageContract p A n
    refine ⟨matrixVerifyMessageSig p, _, _, _, _, ⟨Nat.le_of_ble_eq_true rfl, rfl, rfl, .inr rfl, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro vs m₁ m₂ hlen hb h
      match_len vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [matrixVerifyMessageSig]
        have h' : MatrixPublicKey p m₁ pk ∧ (Spec.Sha3.bytesAt m₁ tr 64) = VG.Spec.MlDsa.pkTr (Spec.Sha3.bytesAt m₁ pk p.pkLen) := h
        rw [← Scrub.bytesAt_of (n := 64) (Nat.le_refl _) hb.2.2.2.2.2, ← Scrub.bytesAt_of (n := p.pkLen) (len_le_size p p.pkLen .matrix) hb.1] at h'
        exact ⟨PublicHolds.congr (k := .matrix) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) h.1, h'.2⟩
    · intro vs m₁ m₂ m' x hlen hb h
      match_len vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [matrixVerifyMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (len_le_size p p.pkLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        have h' : VerifyPost p (Spec.Sha3.bytesAt m₁ pk p.pkLen) (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m₁ sig p.sigLen) x := h
        rw [← e1, ← e2, ← e3, ← e4] at h'
        exact h'
    · intro vs m m₁ m₂ x hlen _ h
      match_len vs, hlen with
      | [_, _, _, _, _, _, _, _], _ => exact h
    · intro vs m₁ m₂ hlen hb
      match_len vs, hlen with
      | [pk, msg, ml, ctx, cl, sig, sc, tr], _ =>
        bufs_at hb [matrixVerifyMessageSig]
        have e1 := Scrub.bytesAt_of (n := p.pkLen) (len_le_size p p.pkLen .matrix) hb.1
        have e2 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) (Nat.le_refl _) hb.2.1
        have e3 := Scrub.bytesAt_of (n := ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Nat.le_refl _) hb.2.2.1
        have e4 := Scrub.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
        refine matrixLeak_congr (p := p) (len := p.pkLen) (Scrub.bytesAt_of (Nat.le_refl _) hb.1) ?_
        show leakBytes ((Spec.Sha3.bytesAt m₁ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₁ sig p.sigLen)) = leakBytes ((Spec.Sha3.bytesAt m₂ pk p.pkLen) ++ (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat) ++ (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) ++ (Spec.Sha3.bytesAt m₂ sig p.sigLen))
        rw [e1, e2, e3, e4]

/-! ### An entry that calls functions by their addresses -/

section Entry
open VG.Impl.Sha3.AArch64 (viaSAt entryS frameDS)

variable {C : List (String × List (BitVec 64))} {K : Abi isa → Nat → Contract isa} {rb : Nat}

private theorem BufsK.ok (h : BufsK C K rb) (S : List String) :
    KOk ((abi.withConsts C).withFns S) S (K ((abi.withConsts C).withFns S)) rb := by
  obtain ⟨sg, pre, post, wa, leak, hb, h₁, h₂⟩ := h
  have hF : FrameAbi (abi.withConsts C) := .withConsts .abi _
  have hR : RecAbi (abi.withConsts C) := .withConsts .abi _
  have hs : ∀ n W, 0 < W → W ≤ n → ScrubAllOk (sg.contract (abi.withConsts C) pre post wa n leak) W rb :=
    fun n W hW hn => by
      rw [← hb.ret]
      cases C with
      | nil => exact scrubAllOk_regs hb.args hW hn hb.onExit
      | cons c₀ cs => exact scrubAllOk_consts hb.args hW hn hb.onExit
  cases S with
  | nil =>
    refine ⟨hF, hR, ⟨sg, ?_, hb.args⟩, fun n W hW hn => (h₁ n).symm ▸ hs n W hW hn, hb.rets, fun _ _ _ m hm => nomatch hm⟩
    have := LocalContract.of_bufs (A := abi.withConsts C) (wa := wa) hb.onPre hb.onPost
      (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) hb.onLeak
    rwa [← funext h₁] at this
  | cons f fs =>
    refine ⟨hF.withFns _, hR.withFns _, ⟨sg, ?_, hb.args⟩, fun n W hW hn => ?_, hb.rets, fun _ _ hp => hp.2⟩
    · have := LocalContract.of_bufs (A := (abi.withConsts C).withFns (f :: fs)) (wa := wa) hb.onPre hb.onPost
        (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) hb.onLeak
      rwa [← funext (h₂ f fs)] at this
    · have hok := hs n W hW hn
      rw [h₂]
      exact ⟨hok.room, hok.post, fun _ _ hp => hok.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩

/-- With the addresses of more functions public, which the precondition and the postcondition do not see. -/
private theorem BufsK.sat (h : BufsK C K rb) (S : List String) {n : Nat} (hs : ∃ s, (K (abi.withConsts C) n).pre s) :
    ∃ s, (K ((abi.withConsts C).withFns S) n).pre s := by
  obtain ⟨sg, pre, post, wa, leak, hb, h₁, h₂⟩ := h
  cases S with
  | nil => exact hs
  | cons f fs => rw [h₁] at hs; rw [h₂]; exact Proof.Sha3.AArch64.sat_fnsA hs

private theorem BufsK.sub (h : BufsK C K rb) {L S : List String} (hL : ∀ m ∈ L, m ∈ S) {n : Nat} {c : Prog isa}
    (hv : VerifiedLr c (K ((abi.withConsts C).withFns L) n)) : VerifiedLr c (K ((abi.withConsts C).withFns S) n) := by
  obtain ⟨sg, pre, post, wa, leak, hb, h₁, h₂⟩ := h
  cases L with
  | nil =>
    cases S with
    | nil => exact hv
    | cons f fs =>
      have hv : VerifiedLr c (sg.contract (abi.withConsts C) pre post wa n leak) := h₁ n ▸ hv
      rw [h₂]
      exact ⟨hv.1, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp => hv.2.1 s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ (Proof.Sha3.AArch64.pub_fnsA hp).1, hv.2.2⟩
  | cons l ls =>
    cases S with
    | nil => exact nomatch hL l (List.mem_cons_self ..)
    | cons f fs =>
      rw [h₂] at hv ⊢
      exact ⟨hv.1, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp => hv.2.1 s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂
        (Proof.Sha3.AArch64.pub_fnsA_mk (Proof.Sha3.AArch64.pub_fnsA hp).1 fun g hg =>
          (Proof.Sha3.AArch64.pub_fnsA hp).2 g (hL g hg)), hv.2.2⟩

/-- Code verified for runs that agree on the addresses of `S`, which its frame holds, is verified for runs that agree
on what the frame holds. -/
private theorem verified_dS_fns {sig : Sig} {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {st : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa} {f : String} {fs : List String}
    (h : Verified target c (Proof.Sha3.AArch64.Contract.dS (f :: fs) (Proof.Sha3.AArch64.Contract.dL []
      (sig.contract (A.withFns (f :: fs)) pre post wa st leak)))) :
    Verified target c (Proof.Sha3.AArch64.Contract.dS (f :: fs) (Proof.Sha3.AArch64.Contract.dL []
      (sig.contract A pre post wa st leak))) := by
  obtain ⟨hok, hct, hsat⟩ := h
  exact ⟨hok, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ ⟨⟨hb, hl⟩, hsp, hy⟩ =>
    hct s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ ⟨⟨Proof.Sha3.AArch64.pub_fnsA_mk hb hy, hl⟩, hsp, hy⟩, hsat⟩

/-- **A function's code but for its frame record and cleanup**, from the contract its body `c` meets, in the form that
calls functions by name: its entry, whose frame of `16 * F` bytes holds the addresses of the functions of `S`, by
which the body calls them. The body's contract may have the addresses of some of them public (`L`). -/
private theorem entryV (h : BufsK C K rb) {S L : List String} {f name : String} {fs : List String} {c : Prog isa}
    {n F d N : Nat} (hS : S = f :: fs) (hv : VerifiedLr c (K ((abi.withConsts C).withFns L) n))
    (hL : ∀ m ∈ L, m ∈ S) (hc : CodeOk S d c) (hF : frameDS S.length 0 = 16 * F) (hF' : F < 200)
    (hN : n + 16 + 16 * F = N) (hd : 16 * d ≤ n) (hn : n < 4064) (hsat : ∃ s, (K (abi.withConsts C) N).pre s) :
    Verified target (entryS S [] name (viaSAt S 0 (framed c))) (K ((abi.withConsts C).withFns S) N) := by
  have hK := h.ok S
  have hv := h.sub hL hv
  have hv₁ := hK.framed hv (hK.sat (by omega_using [hN]) (h.sat S hsat))
  have hc := hc.framed
  obtain ⟨sg, pre, post, wa, leak, hb, h₁, h₂⟩ := h
  subst hN hS
  rw [h₂] at hv₁ ⊢
  rw [h₁] at hsat
  have hA : FrameAbi (abi.withConsts C) := .withConsts .abi _
  have hF₁ : frameDS (f :: fs).length 0 < 4096 := by rw [hF]; omega_using [hF']
  have hdc : 16 * (Impl.Frame.AArch64.framed c).aarch64Depth ≤ n + 16 := by have := hc.depth; omega_using [this, hd]
  obtain ⟨s, hs⟩ := hsat
  have hs' : (sg.contract (abi.withConsts C) pre post wa (n + 16 + frameDS (f :: fs).length 0) leak).pre s := by
    rw [hF]; exact hs
  have hb₁ : ∃ s, (Proof.Sha3.AArch64.Contract.dS (f :: fs) (Proof.Sha3.AArch64.Contract.dL []
      (sg.contract (abi.withConsts C) pre post wa (n + 16) leak))).pre s := by
    cases C with
    | nil => exact ⟨_, Proof.Sha3.AArch64.f_bodyPre0 (R := []) (S := f :: fs) (stack := n + 16) (by simp) hb.args hb.lists hF₁ (s := s) hb.onPre hs'⟩
    | cons c₀ cs => exact ⟨_, Proof.Sha3.AArch64.f_bodyPreK (R := []) (S := f :: fs) (stack := n + 16) (by simp) hb.args hb.lists hF₁ (s := s) hb.onPre hs'⟩
  have h₂ := Proof.Sha3.AArch64.Verified.via (L := f :: fs) (Proof.Sha3.AArch64.Verified.dL_nil hv₁)
    (Proof.Sha3.AArch64.via_viaSAt _ (f := fun _ m => m) (Impl.Frame.AArch64.framed c) 0) hc.okI
    (by
      have := Proof.Sha3.AArch64.frameDS_ge (f :: fs).length 0
      omega_using [hdc, this, hF₁, hn])
    hb₁
  have hd₁ : 16 * (viaSAt (f :: fs) 0 (Impl.Frame.AArch64.framed c)).aarch64Depth ≤ n + 16 := by
    rw [(Proof.Sha3.AArch64.via_viaSAt _ _ _).depth]; exact hdc
  have h₃ : Verified target (entryS (f :: fs) [] name (viaSAt (f :: fs) 0 (Impl.Frame.AArch64.framed c)))
      (sg.contract ((abi.withConsts C).withFns (f :: fs)) pre post wa (n + 16 + frameDS (f :: fs).length 0) leak) := by
    cases C with
    | nil =>
      exact Proof.Sha3.AArch64.Verified.entry0 (name := name) (R := []) (stack := n + 16) (S := f :: fs) rfl (by simp)
        (verified_dS_fns h₂) hb.args hb.lists hF₁ hd₁ hb.onPre hb.onPost
        (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) (Proof.Sha3.AArch64.sat_fnsA ⟨_, hs'⟩) hb.onLeak
    | cons c₀ cs =>
      exact Proof.Sha3.AArch64.Verified.entryS (name := name) (R := []) (stack := n + 16) (S := f :: fs) rfl (by simp)
        (verified_dS_fns h₂) hb.args hb.lists hF₁ hd₁ hb.onPre hb.onPost
        (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) (Proof.Sha3.AArch64.sat_fnsA ⟨_, hs'⟩) hb.onLeak
  rwa [hF] at h₃

/-- Go's frames can be given to the entry of code they can be given to. -/
private theorem goable_entryS {S : List String} {c : Prog isa} {name : String} {F : Nat}
    (hF : frameDS S.length 0 = 16 * F) (hF' : F ≤ 10)
    (h₀ : dataOf c = 0) (hg : goOk 0 c = true) (hd : c.aarch64Depth ≤ 100) :
    goable (entryS S [] name (viaSAt S 0 (framed c))) = true := by
  have hS : S.length ≤ 20 := by
    have := Proof.Sha3.AArch64.frameDS_ge S.length 0
    omega_using [this, hF, hF']
  exact Proof.Sha3.AArch64.goOk_entryS hS (show goFnOk (framed (viaSAt S 16 c)) = true from
    goFnOk_one ((Proof.Sha3.AArch64.dataOf_viaSAt c 16).trans h₀)
      (Proof.Sha3.AArch64.goOk_viaSAt c 0 16 hg (by omega_using [hd, hS])))

/-! ### The signing functions' wipe -/

private theorem zeroize_depth : 16 * Impl.Zeroize.AArch64.zeroizeWide.aarch64Depth ≤ 0 := by
  rw [Proof.Sha3.AArch64.fdepth_of_noFrames (by decide)]

/-- **A signing function's code with its wipe** (`Fn.wiped`), from the contract its code `c` meets, under a calling
convention for which `callWipe` gives `post'` (`hcw`): its code, with its frame records, then `callWipe`. -/
private theorem wipedCore {A : Abi isa} {sg : Sig} {pre : Curry (sg.words A.ptrBits) (Mem → Prop)}
    {post post' : sg.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sg.words A.ptrBits) (Mem → List Nat))}
    {S : List String} (hF : FrameAbi A) (hR : RecAbi A)
    (hl : LocalContract A sg fun n => sg.contract A pre post wa n leak) (hk : (sg.words A.ptrBits).length ≤ 8)
    (fr : Frames) {r : Reg} {n N d : Nat} {name : String} {c : Prog isa}
    (hv : VerifiedLr c (sg.contract A pre post wa N leak)) (hc : CodeOk S d c) (hd : 16 * d ≤ N)
    (hcw : ∀ B (b : Prog isa), 16 * b.aarch64Depth ≤ B → Verified target b (sg.contract A pre post wa B leak) →
      (∃ s, (sg.contract A pre post' wa (B + 32) leak).pre s) →
      Verified target (Impl.CallWipe.AArch64.callWipe r n name b "vg_zeroize" Impl.Zeroize.AArch64.zeroizeWide)
        (sg.contract A pre post' wa (B + 32) leak))
    (hsat : ∃ s, (sg.contract A pre post' wa (N + if fr = .go then 64 else 48) leak).pre s) :
    Verified target (Impl.MlDsa.AArch64.Fn.wiped r n name (Impl.Frame.AArch64.framedData fr c))
      (sg.contract A pre post' wa (N + if fr = .go then 64 else 48) leak) := by
  have hsatN : ∀ M ≤ N + (if fr = .go then 64 else 48),
      ∃ s, (sg.contract A pre post wa M leak).pre s :=
    fun M hM => hR.stackMono (post := post) hM hsat
  have h₁ := hv.framedL hF hl hk (hsatN _ (by split <;> omega_using []))
  have hd₁ := hc.framed.depth
  cases fr
  · exact hcw (N + 16) _ (by show 16 * (framed c).aarch64Depth ≤ _; omega_using [hd₁, hd]) h₁ hsat
  · have h₂ := h₁.lr.framedL hF hl hk (hsatN _ (by simp only [↓reduceIte]; omega_using []))
    have := hc.framed.framed.depth
    exact hcw (N + 16 + 16) _ (by show 16 * (framed (framed c)).aarch64Depth ≤ _; omega_using [this, hd]) h₂ hsat

/-- `wipedCore`, with the hypotheses of `callWipe` (`Verified.callWipeC'`): `post'` follows from `post` and the
first `n` bytes of the array at argument `i` (`scratch`) being zero, and `post` reads the memory on return only within
the buffers apart from it. -/
private theorem wipedV {sg : Sig} {pre : Curry (sg.words abi.ptrBits) (Mem → Prop)} {post post' : sg.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sg.words abi.ptrBits) (Mem → List Nat))} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} (hb : Bufs (abi.withConsts (c₀ :: cs)) sg pre post leak rb)
    (fr : Frames) {ps₁ ps₂ : List (String × Param)} {nm : String} {k n i N d : Nat} {name : String} {c : Prog isa}
    (hv : VerifiedLr c (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa N leak))
    (hc : CodeOk [] d c) (hd : 16 * d ≤ N)
    (hps : sg.params = ps₁ ++ (nm, .array true .u64 k) :: ps₂) (hi : i = (ps₁.flatMap fun p => p.2.words 64).length)
    (hn : n ≤ k * 8) (hn32 : n < 2 ^ 32)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sg.words abi.ptrBits).length →
      (Sig.bufs sg.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sg.params vs, b.1.Disjoint ⟨vs.getD i 0, k * 8⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sg.words abi.ptrBits) post vs m m₂ x)
    (hwiped : ∀ vs m m' x, vs.length = (sg.words abi.ptrBits).length →
      Curry.apply (sg.words abi.ptrBits) post vs m m' x →
      Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
        Curry.apply (sg.words abi.ptrBits) post' vs m m' x)
    (hsat : ∃ s, (sg.contract (abi.withConsts (c₀ :: cs)) pre post' wa (N + if fr = .go then 64 else 48) leak).pre s) :
    Verified target (Impl.MlDsa.AArch64.Fn.wiped (VG.AArch64.argRegs.getD i .x0) n name (Impl.Frame.AArch64.framedData fr c))
      (sg.contract (abi.withConsts (c₀ :: cs)) pre post' wa (N + if fr = .go then 64 else 48) leak) := by
  subst hi
  have hl := LocalContract.of_bufs (A := abi.withConsts (c₀ :: cs)) (wa := wa) hb.onPre hb.onPost
    (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) hb.onLeak
  exact wipedCore (FrameAbi.withConsts .abi _) (RecAbi.withConsts .abi _) hl hb.args fr hv hc hd
    (fun B b hBd hvB hs => Verified.callWipeC' hvB Proof.Zeroize.AArch64.wideVerified hb.args hb.lists hps rfl hn hn32
      hBd Proof.Zeroize.AArch64.wide_noDit zeroize_depth (Nat.zero_le _) hb.onPre hb.onPost hpostOut hwiped hs hb.onLeak)
    hsat

/-- A body that meets its contract (`post`), with its wipe (`Verified.callWipeC'`), under the hypotheses of `wipedV`. -/
private theorem wipedB {sg : Sig} {pre : Curry (sg.words abi.ptrBits) (Mem → Prop)} {post post' : sg.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sg.words abi.ptrBits) (Mem → List Nat))} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} (hb : Bufs (abi.withConsts (c₀ :: cs)) sg pre post leak rb)
    {ps₁ ps₂ : List (String × Param)} {nm : String} {k n i B : Nat} {name : String} {b : Prog isa}
    (hv : Verified target b (sg.contract (abi.withConsts (c₀ :: cs)) pre post wa B leak))
    (hBd : 16 * b.aarch64Depth ≤ B)
    (hps : sg.params = ps₁ ++ (nm, .array true .u64 k) :: ps₂) (hi : i = (ps₁.flatMap fun p => p.2.words 64).length)
    (hn : n ≤ k * 8) (hn32 : n < 2 ^ 32)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sg.words abi.ptrBits).length →
      (Sig.bufs sg.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sg.params vs, b.1.Disjoint ⟨vs.getD i 0, k * 8⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sg.words abi.ptrBits) post vs m m₂ x)
    (hwiped : ∀ vs m m' x, vs.length = (sg.words abi.ptrBits).length →
      Curry.apply (sg.words abi.ptrBits) post vs m m' x →
      Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
        Curry.apply (sg.words abi.ptrBits) post' vs m m' x)
    (hsat : ∃ s, (sg.contract (abi.withConsts (c₀ :: cs)) pre post' wa (B + 32) leak).pre s) :
    Verified target (Impl.MlDsa.AArch64.Fn.wiped (VG.AArch64.argRegs.getD i .x0) n name b)
      (sg.contract (abi.withConsts (c₀ :: cs)) pre post' wa (B + 32) leak) := by
  subst hi
  exact Verified.callWipeC' hv Proof.Zeroize.AArch64.wideVerified hb.args hb.lists hps rfl hn hn32
    hBd Proof.Zeroize.AArch64.wide_noDit zeroize_depth (Nat.zero_le _) hb.onPre hb.onPost hpostOut hwiped hsat hb.onLeak

/-- `wipedV`, for code that calls the functions `f :: fs` by their addresses (`Verified.callWipeFns`). -/
private theorem wipedVF {sg : Sig} {pre : Curry (sg.words abi.ptrBits) (Mem → Prop)} {post post' : sg.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sg.words abi.ptrBits) (Mem → List Nat))} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} {f : String} {fs : List String} (hb : Bufs (abi.withConsts (c₀ :: cs)) sg pre post leak rb)
    (fr : Frames) {ps₁ ps₂ : List (String × Param)} {nm : String} {k n i N d : Nat} {name : String} {c : Prog isa}
    (hv : VerifiedLr c (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post wa N leak))
    (hc : CodeOk (f :: fs) d c) (hd : 16 * d ≤ N)
    (hps : sg.params = ps₁ ++ (nm, .array true .u64 k) :: ps₂) (hi : i = (ps₁.flatMap fun p => p.2.words 64).length)
    (hn : n ≤ k * 8) (hn32 : n < 2 ^ 32)
    (hpostOut : ∀ vs m m₁ m₂ x, vs.length = (sg.words abi.ptrBits).length →
      (Sig.bufs sg.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sg.params vs, b.1.Disjoint ⟨vs.getD i 0, k * 8⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sg.words abi.ptrBits) post vs m m₁ x →
        Curry.apply (sg.words abi.ptrBits) post vs m m₂ x)
    (hwiped : ∀ vs m m' x, vs.length = (sg.words abi.ptrBits).length →
      Curry.apply (sg.words abi.ptrBits) post vs m m' x →
      Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
        Curry.apply (sg.words abi.ptrBits) post' vs m m' x)
    (hsat : ∃ s, (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post' wa (N + if fr = .go then 64 else 48) leak).pre s) :
    Verified target (Impl.MlDsa.AArch64.Fn.wiped (VG.AArch64.argRegs.getD i .x0) n name (Impl.Frame.AArch64.framedData fr c))
      (sg.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) pre post' wa (N + if fr = .go then 64 else 48) leak) := by
  subst hi
  have hl := LocalContract.of_bufs (A := (abi.withConsts (c₀ :: cs)).withFns (f :: fs)) (wa := wa) hb.onPre hb.onPost
    (fun vs m m₁ m₂ x hl _ => hb.onExit vs m m₁ m₂ x hl) hb.onLeak
  exact wipedCore ((FrameAbi.withConsts .abi _).withFns _) ((RecAbi.withConsts .abi _).withFns _) hl hb.args fr hv hc hd
    (fun B b hBd hvB hs => Proof.Sha3.AArch64.Verified.callWipeFns hvB Proof.Zeroize.AArch64.wideVerified hb.args
      hb.lists hps rfl hn hn32 hBd Proof.Zeroize.AArch64.wide_noDit zeroize_depth (Nat.zero_le _) hb.onPre hb.onPost
      hpostOut hwiped hs hb.onLeak)
    hsat

end Entry

/-! ### Key generation, signing and verification, with any implementation of the permutation

The entries (`Sign.entry`, `Verify.entry`) only call the function that works with the cached key, and the functions
that take a message only hash it (`Message.muHash`) and call another: so what holds of them follows from the
shape of their code. -/

private theorem withCache_ok {c : Prog isa} (h : BodyOk 7 32 c) (fr : Frames) :
    CodeOk [] (if fr = .go then 9 else 8) (framedData fr c) ∧ (fr = .go → goFnOk (framedData fr c) = true) := by
  have hc := (CodeOk.of_side (S := []) h.side h.depth).framedData fr
  refine ⟨hc.mono (fun _ h => h) (by cases fr <;> decide), fun hg => ?_⟩
  subst hg
  exact goFnOk_two (by rw [h.data]) (by rw [h.data]; decide) (by rw [h.data]; exact h.go)

/-- `is`, then a call of `f`. -/
private theorem call_ok {S : List String} {d : Nat} {is : List Instr} {n : String} {f : Prog isa} {fr : Frames}
    (hi : is.all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true)
    (h : CodeOk S d f ∧ (fr = .go → goFnOk f = true)) :
    CodeOk S d (.seq (.block is) (.call n f)) ∧ dataOf (.seq (.block is) (.call n f) : Prog isa) = 0 ∧
      (fr = .go → goOk 0 (.seq (.block is) (.call n f)) = true) := by
  have h₁ : is.all (fun i => !i.writesDit) = true := by
    rw [List.all_eq_true] at hi ⊢; exact fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).1
  have h₂ : is.all Impl.Frame.AArch64.slotI = true := by
    rw [List.all_eq_true] at hi ⊢; exact fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).2
  refine ⟨⟨?_, ?_, h.1.names, ?_⟩, rfl, fun hg => ?_⟩
  · have h₀ : recAll (fun i => !i.writesDit) (.block is : Prog isa) = true := recAll_of_all h₁
    simp only [recAll, h.1.noDit, Bool.and_true] at h₀ ⊢; exact h₀
  · simp only [Proof.Sha3.AArch64.Code.okI, h.1.okI, Bool.and_self]
  · simp only [Code.aarch64Depth, Nat.zero_max]; exact h.1.depth
  · show (is.all Impl.Frame.AArch64.slotI && goOk 0 (.call n f) && (_ || _)) = true
    rw [h₂, goOk_call, h.2 hg]
    rfl

/-- `is`, then a call of `f`, with a matrix key only if it has rows. -/
private theorem callRows_ok {S : List String} {d : Nat} {r : Reg} {is : List Instr} {n : String} {f : Prog isa} {fr : Frames}
    (hr : r = .x5 ∨ r = .x6) (hi : is.all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true)
    (h : CodeOk S d f ∧ (fr = .go → goFnOk f = true)) (key : KeyForm) :
    CodeOk S d (.seq (.block is) (Impl.MlDsa.AArch64.PreparedKey.callRows r n f key)) ∧
      dataOf (.seq (.block is) (Impl.MlDsa.AArch64.PreparedKey.callRows r n f key) : Prog isa) = 0 ∧
      (fr = .go → goOk 0 (.seq (.block is) (Impl.MlDsa.AArch64.PreparedKey.callRows r n f key)) = true) := by
  cases key
  · exact call_ok hi h
  have h₁ : is.all (fun i => !i.writesDit) = true := by
    rw [List.all_eq_true] at hi ⊢; exact fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).1
  have h₂ : is.all Impl.Frame.AArch64.slotI = true := by
    rw [List.all_eq_true] at hi ⊢; exact fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, fun hg => ?_⟩
  · have h₀ : recAll (fun i => !i.writesDit) (.block is : Prog isa) = true := recAll_of_all h₁
    simp only [Impl.MlDsa.AArch64.PreparedKey.callRows, recAll, h.1.noDit, Bool.true_and] at h₀ ⊢
    rw [h₀]; rfl
  · simp only [Impl.MlDsa.AArch64.PreparedKey.callRows, Proof.Sha3.AArch64.Code.okI, h.1.okI, Bool.and_self]
  · simpa only [Impl.MlDsa.AArch64.PreparedKey.callRows, inames, List.nil_append, List.append_nil] using h.1.names
  · simp only [Impl.MlDsa.AArch64.PreparedKey.callRows, Code.aarch64Depth, Nat.zero_max, Nat.max_zero]
    exact h.1.depth
  · rcases hr with rfl | rfl
    all_goals
      show (is.all Impl.Frame.AArch64.slotI && (goOk 0 (.call n f) && goOk 0 (.block [.movz .x .x0 0 0])) && (_ || _)) = true
      rw [h₂, goOk_call, h.2 hg]
      rfl

private theorem signEntry_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String) (key : KeyForm) :
    CodeOk [] (if fr = .go then 9 else 8) (Impl.MlDsa.AArch64.Fn.signEntry fr c p module key) ∧
      dataOf (Impl.MlDsa.AArch64.Fn.signEntry fr c p module key) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Fn.signEntry fr c p module key) = true) :=
  callRows_ok (by decide) (by rcases hp with rfl | rfl | rfl <;> cases key <;> decide) (withCache_ok (signWC_ok hc hp) fr) key

private theorem verifyBody_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (name : String) (key : KeyForm) :
    CodeOk [] (if fr = .go then 9 else 8) (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p key) ∧
      dataOf (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p key) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr c (Impl.MlDsa.AArch64.KeyGen.primsWith c) p) p key) = true) :=
  callRows_ok (by decide) (by rcases hp with rfl | rfl | rfl <;> cases key <;> decide) (withCache_ok (verifyWC_ok hc hp) fr) key

/-- The functions that take a message: they hash it (`m`), then call `f`. -/
private theorem top_ok {S : List String} {d : Nat} {ent : List Instr} {as : List (Reg × Impl.MlDsa.AArch64.Message.Arg)}
    {n : String} {m f : Prog isa} {fr : Frames} (hm : BodyOk 5 0 m) (hd : 5 ≤ d)
    (h : CodeOk S d f ∧ (fr = .go → goFnOk f = true))
    (hi : (Impl.MlDsa.AArch64.Message.setArgs as).all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true)
    (he : ent.all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true) :
    CodeOk S d (Impl.MlDsa.AArch64.Message.top ent (.seq m (Impl.MlDsa.AArch64.Message.callA n f as))) ∧
      dataOf (Impl.MlDsa.AArch64.Message.top ent (.seq m (Impl.MlDsa.AArch64.Message.callA n f as))) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Message.top ent (.seq m (Impl.MlDsa.AArch64.Message.callA n f as))) = true) := by
  obtain ⟨h₁, h₂, h₃⟩ := call_ok (n := n) hi h
  have split : ∀ is : List Instr, is.all (fun i => !i.writesDit && Impl.Frame.AArch64.slotI i) = true →
      is.all (fun i => !i.writesDit) = true ∧ is.all Impl.Frame.AArch64.slotI = true := fun is hi => by
    rw [List.all_eq_true] at hi
    exact ⟨List.all_eq_true.mpr fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).1,
      List.all_eq_true.mpr fun i hm => ((Bool.and_eq_true _ _).mp (hi i hm)).2⟩
  obtain ⟨e₁, e₂⟩ := split ent he
  have hr : recAll (fun i => !i.writesDit) (.block ent : Prog isa) = true := recAll_of_all e₁
  have hmr := recAll_of_sideAll hm.side
  refine ⟨⟨?_, ?_, fun m' hm' => h₁.names m' ?_, ?_⟩, ?_, fun hg => ?_⟩
  · simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA]
    have := h₁.noDit
    simp only [recAll, Bool.and_eq_true] at hr hmr this ⊢
    simp only [hr, hmr, this, and_true, true_and]
    decide
  · have := h₁.okI
    simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, Proof.Sha3.AArch64.Code.okI,
      Proof.Sha3.AArch64.okI_of_sideAll hm.side, Bool.true_and, Bool.and_true] at this ⊢
    exact this
  · simpa only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, inames,
      inames_of_noIcall (noIcall_of_sideAll hm.side), List.nil_append, List.append_nil] using hm'
  · have := h₁.depth
    simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, Code.aarch64Depth, Nat.max_le,
      Nat.zero_le, true_and, and_true] at this ⊢
    exact ⟨Nat.le_trans hm.depth hd, this⟩
  · simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, dataOf, hm.data, Nat.max_self]
  · have := h₃ hg
    simp only [Impl.MlDsa.AArch64.Message.top, Impl.MlDsa.AArch64.Message.callA, goOk, dataOf, hm.data, hm.go,
      Bool.and_eq_true] at this ⊢
    simp only [e₂, this]
    decide

private theorem signMessage_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String) (key : KeyForm) (n : String) :
    CodeOk [] (if fr = .go then 10 else 9) (Impl.MlDsa.AArch64.Message.signMessage c n
        (Impl.MlDsa.AArch64.Fn.body fr (Impl.MlDsa.AArch64.Fn.signEntry fr c p module key))) ∧
      dataOf (Impl.MlDsa.AArch64.Message.signMessage c n
        (Impl.MlDsa.AArch64.Fn.body fr (Impl.MlDsa.AArch64.Fn.signEntry fr c p module key))) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Message.signMessage c n
        (Impl.MlDsa.AArch64.Fn.body fr (Impl.MlDsa.AArch64.Fn.signEntry fr c p module key))) = true) := by
  obtain ⟨h₁, h₂, h₃⟩ := signEntry_ok hc hp fr module key
  refine top_ok (muHash_ok hc (.inl rfl)) (by cases fr <;> decide)
    ⟨(h₁.body fr (by intro h; subst h; decide)).mono (fun _ h => h) (by cases fr <;> decide),
      fun hg => ?_⟩ (by decide) (by kernel_rfl)
  subst hg
  exact goFnOk_body (by rw [goable, h₂, h₃ rfl]; rfl) h₂

private theorem verifyMessage_ok {c : Impl.Sha3.AArch64.Callee} (hc : CallsOk c) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (n : String) {S : List String} {f : Prog isa}
    (h : CodeOk S (if fr = .go then 14 else 13) f) (hg : fr = .go → goable f = true) :
    CodeOk S (if fr = .go then 16 else 14) (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n
        (Impl.MlDsa.AArch64.Fn.callee fr 224 f true)) ∧
      dataOf (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n
        (Impl.MlDsa.AArch64.Fn.callee fr 224 f true)) = 0 ∧
      (fr = .go → goOk 0 (Impl.MlDsa.AArch64.Optimized.verifyMessageCached c n
        (Impl.MlDsa.AArch64.Fn.callee fr 224 f true)) = true) := by
  refine top_ok (muHash_ok hc (.inr rfl)) (by cases fr <;> decide)
    ⟨(h.callee fr true (W := 224) (by decide) (by intro h; subst h; decide)).mono (fun _ h => h) (by cases fr <;> decide),
      fun hg' => ?_⟩ (by decide) (by rcases hp with rfl | rfl | rfl <;> kernel_rfl)
  subst hg'
  exact goFnOk_callee (hg rfl) _ nofun

open VG.Impl.MlDsa.AArch64.Fn (prepareAddrs keyGenAddrs signName verifyName messageAddrs verifyAddrs verifyMessageAddrs)

section
variable (v : Proof.Sha3.AArch64.Permutation)

/-- `vg_mldsa<n>_keygen` over `v`, as emitted. -/
theorem keyGen {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) {f : String} {fs : List String}
    (ha : keyGenAddrs v.callee = f :: fs)
    (hF : Impl.Sha3.AArch64.frameDS (keyGenAddrs v.callee).length 0 = 16 * 4) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee p fr)
      (keyGenContract p ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (keyGenAddrs v.callee))
        (if fr = .go then 256 else 176)) 32 := by
  have hb := keyGen_ok (callsOk v) hp
  have hB := bufs_keyGen (p := p)
  have hsat := fun N (hN : N ≤ 256) => (hB.ok []).sat hN ⟨_, Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_sat hp (.inr rfl)⟩
  have hc := CodeOk.of_side (S := keyGenAddrs v.callee) hb.side hb.depth
  refine emittedV fr (hB.ok _) (entryV (L := []) hB ha (Proof.MlDsa.AArch64.KeyGen.Optimized.keyGen_verified v hp).lr
      nofun hc hF (by decide) rfl (by decide) (by decide) (hsat _ (by decide))).lr (hc.framed.entryS hF)
    (fun _ => goable_entryS hF (by decide) hb.data hb.go (Nat.le_trans hb.depth (by decide)))
    (by decide) (fun _ => by decide) (by decide) rfl (fun _ => by decide) (by decide) (fun _ => .inr (by decide))
    (hB.sat _ (hsat _ (by cases fr <;> decide)))

/-- The frame of the entry of preparing a key. -/
private theorem prepareAddrs_frame (c : Impl.Sha3.AArch64.Callee) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Impl.Sha3.AArch64.frameDS (prepareAddrs c p).length 0 = 16 * 2 := by
  rcases hp with rfl | rfl | rfl
  · rw [show (prepareAddrs c mlDsa44).length = 2 from rfl]; decide
  · rw [show (prepareAddrs c mlDsa65).length = 1 from rfl]; decide
  · rw [show (prepareAddrs c mlDsa87).length = 2 from rfl]; decide

/-- `Fn.prepare` over `v`, as emitted. -/
private theorem prepareV {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (k : KeyKind)
    (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee p module k fr)
      (prepareK p k (abi.withFns (prepareAddrs v.callee p)) (if fr = .go then 224 else 144)) 0 := by
  have hb := prepare_ok (callsOk v) hp k
  have hB := bufs_prepare hp k
  have hP := Proof.MlDsa.AArch64.PreparedKey.prepOk v
  have hF := prepareAddrs_frame v.callee hp
  have hv : Verified target (Impl.MlDsa.AArch64.PreparedKey.prepare (Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p k)
      (prepareK p k abi 80) := by
    cases k
    · exact Proof.MlDsa.AArch64.PreparedKey.public_verified hP (Scrub.mem_of hp)
    · exact Proof.MlDsa.AArch64.PreparedKey.secret_verified hP (Scrub.mem_of hp)
  have hs : ∃ s, (prepareK p k abi 256).pre s := by
    cases k
    · exact Proof.MlDsa.AArch64.PreparedKey.public_sat p (Scrub.mem_of hp)
    · exact Proof.MlDsa.AArch64.PreparedKey.secret_sat p (Scrub.mem_of hp)
  have hsat := fun N (hN : N ≤ 256) => (hB.ok []).sat hN hs
  have hc := CodeOk.of_side (S := prepareAddrs v.callee p) hb.side hb.depth
  exact emittedV fr (hB.ok _) (entryV (L := []) hB rfl hv.lr
      nofun hc hF (by decide) rfl (by decide) (by decide) (hsat _ (by decide))).lr (hc.framed.entryS hF)
    (fun _ => goable_entryS hF (by decide) hb.data hb.go (Nat.le_trans hb.depth (by decide)))
    (by decide) (fun _ => by decide) (by decide) rfl (fun _ => by decide) (by decide) (fun _ => .inr (by decide))
    (hB.sat _ (hsat _ (by cases fr <;> decide)))

/-- `vg_<module>_prepare_verifying_key_matrix` over `v`, as emitted. -/
theorem preparePublic {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee p module .verifying fr)
      (preparePublicKeyMatrixContract p (abi.withFns (prepareAddrs v.callee p)) (if fr = .go then 224 else 144)) 0 :=
  VerifiedScrubbed.post_mono (show VerifiedScrubbed target _ (Prepare.publicContract p _ _) 0 from prepareV v hp module .verifying fr) id
    fun _ _ _ _ _ _ h => Prepare.Prepared.public h

/-- `vg_<module>_prepare_signing_key_matrix` over `v`, as emitted. -/
theorem prepareSecret {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee p module .signing fr)
      (prepareSecretKeyMatrixContract p (abi.withFns (prepareAddrs v.callee p)) (if fr = .go then 224 else 144)) 0 :=
  VerifiedScrubbed.post_mono (show VerifiedScrubbed target _ (Prepare.secretContract p _ _) 0 from prepareV v hp module .signing fr) id
    fun _ _ _ _ _ _ h => Prepare.Prepared.secret h

/-- The flag of the private matrix key that `Fn.prepare` writes is public. -/
theorem prepareSecret_public {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    (prepareSecretKeyMatrixOut p).Of (abi.withFns (prepareAddrs v.callee p))
      (Impl.MlDsa.AArch64.Fn.prepare v.callee p module .signing fr)
      (prepareSecretKeyMatrixContract p (abi.withFns (prepareAddrs v.callee p)) (if fr = .go then 224 else 144)) :=
  Prepare.secret_public (prepareV v hp module .signing fr).verified

/-- `sign` in the code of the functions that call it. -/
private theorem sign_fn {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (key : KeyForm) : Proof.MlDsa.AArch64.PreparedKey.MessageSignFn p key
      (Impl.MlDsa.AArch64.Fn.body fr (Impl.MlDsa.AArch64.Fn.signEntry fr v.callee p module key)) := by
  obtain ⟨h₁, h₂, h₃⟩ := signEntry_ok (callsOk v) hp fr module key
  have hd : fr = .rust → 16 * ((if fr = .go then 9 else 8) + 1) ≤ 144 := by intro h; subst h; decide
  refine ⟨bodyV fr ((bufs_sign (p := p) key).ok [])
      (Proof.MlDsa.AArch64.PreparedKey.sign_entry_verified v fr hp (s!"vg_{module}_sign_with_cache" ++ v.callee.fnSuffix) key)
      h₁ hd (by decide) (by decide)
      (Proof.MlDsa.AArch64.PreparedKey.raw_sign_sat hp key (by decide)),
    Nat.le_trans (h₁.body fr hd).depth (by cases fr <;> decide),
    body_nd ?_ fr⟩
  have hn := (Proof.MlDsa.AArch64.PreparedKey.sign_withCache_dle v fr hp).nd
  refine (Bool.and_eq_true _ _).mpr ⟨?_, by
    cases key
    · exact hn
    · exact (Bool.and_eq_true _ _).mpr ⟨hn, rfl⟩⟩
  rcases hp with rfl | rfl | rfl <;> cases key <;> decide

/-- `vg_<module>_sign` (or `_sign_prepared`) over `v`, as emitted, with `scratch` zeroed on return: its code
(`Fn.signEntry`), then `vg_zeroize`. -/
theorem signW {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee p module key fr)
      (rawSignW p key (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (if fr = .go then 288 else 208)) 32 := by
  obtain ⟨h₁, h₂, h₃⟩ := signEntry_ok (callsOk v) hp fr module key
  have hcc := h₁.body fr (by intro h; subst h; decide)
  have hver := (sign_fn v hp fr module key).ver
  obtain ⟨sg, pre, post, post', wa, leak, hb, -, hK, -, hK', -, ps₁, ps₂, nm, k, hps, hi, hn, hpo, hwp⟩ :=
    bufs_signBoth (p := p) key
  dsimp only at hK hK'
  rw [hK] at hver
  have hsat : ∀ W ≤ 288, ∃ s, (sg.contract (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) pre post' wa W leak).pre s := fun W hW => by
    obtain ⟨s, hs⟩ := Proof.MlDsa.AArch64.PreparedKey.raw_sign_sat hp key hW
    rw [hK] at hs
    exact ⟨s, hs⟩
  have hw := wipedB hb (name := Impl.MlDsa.AArch64.Fn.signName v.callee module key) hver
    (Nat.le_trans (Nat.mul_le_mul_left 16 hcc.depth) (by cases fr <;> decide)) hps hi hn
    (by rcases hp with rfl | rfl | rfl <;> cases key <;> decide) hpo hwp (hsat _ (by decide))
  replace hw : Verified target (Impl.MlDsa.AArch64.Fn.wiped .x4 (Impl.MlDsa.AArch64.Fn.signScratch p key)
      (Impl.MlDsa.AArch64.Fn.signName v.callee module key)
      (Impl.MlDsa.AArch64.Fn.body fr (Impl.MlDsa.AArch64.Fn.signEntry fr v.callee p module key)))
      (rawSignW p key (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (160 + 32)) := by
    rw [hK']; exact hw
  exact emittedV fr ((bufs_signW (p := p) key).ok []) hw.lr (hcc.wiped rfl _ _)
    (fun hg => by subst hg; exact goable_wiped rfl (goFnOk_body (by rw [goable, h₂, h₃ rfl]; rfl) h₂) _ _)
    (by decide) (by intro h; subst h; decide) (by decide) rfl (by intro h; subst h; decide) (by decide)
    (by intro h; subst h; exact .inr (by decide))
    (by
      show ∃ s, (rawSignW p key (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) _).pre s
      rw [hK']; cases fr <;> exact hsat _ (by decide))

/-- `vg_<module>_sign` (or `_sign_prepared`) over `v`, as emitted. -/
theorem sign {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee p module key fr)
      (rawSignK p key (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (if fr = .go then 288 else 208)) 32 := by
  have h := signW v hp module key fr
  cases key <;> dsimp only [rawSignW, rawSignK] at h ⊢ <;> exact h.post_mono id fun _ _ _ _ _ _ _ _ h => h.1

/-- The frame of verification's entry. -/
private theorem verifyAddrs_frame (c : Impl.Sha3.AArch64.Callee) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Impl.Sha3.AArch64.frameDS (verifyAddrs c p).length 0 = 16 * 4 := by
  rcases hp with rfl | rfl | rfl
  · rw [show (verifyAddrs c mlDsa44).length = 6 from rfl]; decide
  · rw [show (verifyAddrs c mlDsa65).length = 5 from rfl]; decide
  · rw [show (verifyAddrs c mlDsa87).length = 6 from rfl]; decide

/-- `verify`, but for its frame record and cleanup. -/
private theorem verifyEntryV {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (key : KeyForm) :
    Verified target (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module key)
        (rawVerifyK p key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (verifyAddrs v.callee p)) 224) ∧
      CodeOk (verifyAddrs v.callee p) (if fr = .go then 14 else 13) (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module key) ∧
      (fr = .go → goable (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module key) = true) := by
  have hF := verifyAddrs_frame v.callee hp
  obtain ⟨h₁, h₂, h₃⟩ := verifyBody_ok (callsOk v) hp fr s!"vg_{module}_verify_with_cache" key
  have hc := h₁.mono (S' := verifyAddrs v.callee p) nofun (Nat.le_refl _)
  exact ⟨entryV (L := []) (bufs_verify (p := p) key) rfl
      (Proof.MlDsa.AArch64.PreparedKey.verify_entry_verified v fr hp s!"vg_{module}_verify_with_cache" key)
      nofun hc hF (by decide) rfl (by cases fr <;> decide) (by decide)
      (Proof.MlDsa.AArch64.PreparedKey.raw_verify_constants_sat hp key (by decide)),
    (hc.framed.entryS hF).mono (fun _ h => h) (by cases fr <;> decide),
    fun hg => goable_entryS hF (by decide) h₂ (h₃ hg) (Nat.le_trans h₁.depth (by cases fr <;> decide))⟩

/-- `vg_<module>_verify` (or `_verify_prepared`) over `v`, as emitted: it
calls the functions of `verifyAddrs` by their addresses. -/
theorem verify {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee p module key fr)
      (rawVerifyK p key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee p)) (if fr = .go then 320 else 240)) 32 := by
  obtain ⟨hv, hc, hg⟩ := verifyEntryV v hp fr module key
  exact emittedV fr ((bufs_verify (p := p) key).ok _) hv.lr hc hg (by decide) (by intro h; subst h; decide) (by decide) rfl
    (by intro h; subst h; decide) (by decide) (by intro h; subst h; exact .inr (by decide))
    ((bufs_verify (p := p) key).sat _ (Proof.MlDsa.AArch64.PreparedKey.raw_verify_constants_sat hp key (by cases fr <;> decide)))

/-- The frame of the entry of signing a message. -/
private theorem messageAddrs_frame (c : Impl.Sha3.AArch64.Callee) (f : String) :
    Impl.Sha3.AArch64.frameDS (messageAddrs c f).length 0 = 16 * 3 := by
  rw [show (messageAddrs c f).length = 4 from rfl]; decide

/-- `vg_<module>_sign_message` (or `_sign_message_prepared`) over `v`, but for its frame record and cleanup: it calls
its core, which calls `sign`. The deterministic functions run it too (`signMessageDet`). -/
private theorem signMessageEntryV {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (key : KeyForm) :
    Verified target (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module key)
        (messageSignK p key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
          (messageAddrs v.callee (signName v.callee module key))) 224) ∧
      CodeOk (messageAddrs v.callee (signName v.callee module key)) (if fr = .go then 14 else 13)
        (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module key) ∧
      (fr = .go → goable (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module key) = true) := by
  have hF := messageAddrs_frame v.callee (signName v.callee module key)
  obtain ⟨h₁, h₂, h₃⟩ := signMessage_ok (callsOk v) hp fr module key (signName v.callee module key)
  have hc := h₁.mono (S' := messageAddrs v.callee (signName v.callee module key)) nofun (Nat.le_refl _)
  exact ⟨entryV (L := []) (bufs_signMessage (p := p) key) rfl
      (Proof.MlDsa.AArch64.PreparedKey.message_sign_verified v hp (n := signName v.callee module key)
        (sign_fn v hp fr module key)).lr
      nofun hc hF (by decide) rfl (by cases fr <;> decide) (by decide)
      (Proof.MlDsa.AArch64.PreparedKey.message_sign_sat hp key (by decide)),
    (hc.framed.entryS hF).mono (fun _ h => h) (by cases fr <;> decide),
    fun hg => goable_entryS hF (by decide) h₂ (h₃ hg) (Nat.le_trans h₁.depth (by cases fr <;> decide))⟩

/-- `vg_<module>_sign_message` (or `_sign_message_prepared`) over `v`, as emitted, with `scratch` zeroed on
return: its code (`signMessageEntryV`), then `vg_zeroize`. -/
theorem signMessageW {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee p module key fr)
      (messageSignW p key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module key))) (if fr = .go then 400 else 288)) 32 := by
  obtain ⟨hv, hc, hg⟩ := signMessageEntryV v hp fr module key
  obtain ⟨f, fs, hf⟩ : ∃ f fs, messageAddrs v.callee (signName v.callee module key) = f :: fs := ⟨_, _, rfl⟩
  rw [hf] at hv hc ⊢
  obtain ⟨sg, pre, post, post', wa, leak, hb, -, hK0, hK, -, hK', ps₁, ps₂, nm, k, hps, hi, hn, hpo, hwp⟩ :=
    bufs_signMessageBoth (p := p) key
  dsimp only at hK0 hK hK'
  rw [hK] at hv
  have hsat : ∀ W ≤ 400, ∃ s, (sg.contract ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (f :: fs)) pre post' wa W leak).pre s :=
    fun W hW => by
      obtain ⟨s, hs⟩ := Proof.MlDsa.AArch64.PreparedKey.message_sign_sat hp key hW
      rw [hK0] at hs
      exact Proof.Sha3.AArch64.sat_fnsA ⟨s, hs⟩
  have hw := wipedVF hb fr (name := Impl.MlDsa.AArch64.Fn.bodyName v.callee s!"vg_{module}_sign_message" key) hv.lr hc (by cases fr <;> decide) hps hi hn
    (by rcases hp with rfl | rfl | rfl <;> cases key <;> decide) hpo hwp (hsat _ (by cases fr <;> decide))
  replace hw : Verified target (Impl.MlDsa.AArch64.Fn.wiped .x7 (Impl.MlDsa.AArch64.Fn.messageScratch p key) (Impl.MlDsa.AArch64.Fn.bodyName v.callee s!"vg_{module}_sign_message" key) (Impl.Frame.AArch64.framedData fr (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module key)))
      (messageSignW p key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns (f :: fs)) (224 + if fr = .go then 64 else 48)) := by
    rw [hK']; exact hw
  have e : (if fr = .go then 400 else 288) = (if fr = .go then 400 else (224 + (if fr = .go then 64 else 48)) + 16) := by
    cases fr <;> rfl
  rw [e]
  exact emittedV fr ((bufs_signMessageW (p := p) key).ok _) hw.lr ((hc.framedData fr).wiped rfl _ _)
    (fun hg' => by subst hg'; exact goable_wiped rfl (goFnOk_framedData (hg rfl)) _ _) (by decide)
    (by intro h; subst h; decide) (by cases fr <;> decide) rfl (by intro h; subst h; decide) (by cases fr <;> decide)
    (by intro h; subst h; exact .inr (by decide))
    (by rw [hK']; cases fr <;> exact hsat _ (by decide))

/-- `vg_<module>_sign_message` (or `_sign_message_prepared`) over `v`, as emitted. -/
theorem signMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee p module key fr)
      (messageSignK p key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module key))) (if fr = .go then 400 else 288)) 32 := by
  have h := signMessageW v hp module key fr
  cases key <;> dsimp only [messageSignW, messageSignK] at h ⊢ <;> exact h.post_mono id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- The frame of the entry of verifying a message, and all its stack. -/
private theorem verifyMessageAddrs_frame (c : Impl.Sha3.AArch64.Callee) (f : String) {p : Params}
    (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ F, Impl.Sha3.AArch64.frameDS (verifyMessageAddrs c f p).length 0 = 16 * F ∧
      F < 6 ∧ 256 + 16 * F = Impl.MlDsa.AArch64.Fn.verifyMessageStack p := by
  rcases hp with rfl | rfl | rfl
  · exact ⟨5, by rw [show (verifyMessageAddrs c f mlDsa44).length = 7 from rfl]; decide, by decide, by decide⟩
  · exact ⟨4, by rw [show (verifyMessageAddrs c f mlDsa65).length = 6 from rfl]; decide, by decide, by decide⟩
  · exact ⟨5, by rw [show (verifyMessageAddrs c f mlDsa87).length = 7 from rfl]; decide, by decide, by decide⟩

/-- `verify` in the code of the functions that call it. -/
private theorem verify_fn {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (fr : Frames) (module : String)
    (key : KeyForm) : Proof.MlDsa.AArch64.PreparedKey.MessageVerifyFn p key ("vg_mldsa_sample_in_ball" ++ v.callee.suffix)
      (verifyAddrs v.callee p).tail
      (Impl.MlDsa.AArch64.Fn.callee fr 224 (Impl.MlDsa.AArch64.Fn.verifyEntry fr v.callee p module key) true) := by
  obtain ⟨hv, hc, hg⟩ := verifyEntryV v hp fr module key
  have hd : fr = .rust → 16 * ((if fr = .go then 14 else 13) + 1) ≤ 224 := by intro h; subst h; decide
  refine ⟨calleeV fr true ((bufs_verify (p := p) key).ok (verifyAddrs v.callee p)) hv.lr hc (by decide) hd (by decide) (by decide) rfl
      ((bufs_verify (p := p) key).sat _ (Proof.MlDsa.AArch64.PreparedKey.raw_verify_constants_sat hp key (by decide))),
    Nat.le_trans (hc.callee fr true (by decide) hd).depth (by cases fr <;> decide),
    callee_nd (entryS_all (fun _ h => by rw [h]; rfl) (via_all (fun _ => rfl) rfl (Proof.Sha3.AArch64.via_viaSAt _ _ _) ?_))
      fr true (by decide) (by decide)⟩
  rw [Proof.Sha3.AArch64.noDit_framed]
  have hn := (Proof.MlDsa.AArch64.PreparedKey.verify_withCache_dle v fr p).nd
  refine (Bool.and_eq_true _ _).mpr ⟨?_, by
    cases key
    · exact hn
    · exact (Bool.and_eq_true _ _).mpr ⟨hn, rfl⟩⟩
  rcases hp with rfl | rfl | rfl <;> cases key <;> decide

/-- `vg_<module>_verify_message_cached` (or `_verify_message_prepared`) over
`v`, as emitted: it calls `verify`. -/
theorem verifyMessage {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee p module key fr)
      (messageVerifyK p key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee module key) p))
        (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack p + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack p + 32)) 32 := by
  have hsub : ∀ m ∈ verifyAddrs v.callee p,
      m ∈ verifyMessageAddrs v.callee (verifyName v.callee module key) p := by
    intro m hm
    simp only [verifyAddrs, verifyMessageAddrs, messageAddrs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm ⊢
    rcases hm with (rfl | rfl | rfl | rfl | rfl) | hm
    all_goals first | simp only [true_or, or_true] | exact Or.inr hm
  obtain ⟨-, hE, hEg⟩ := verifyEntryV v hp fr module key
  obtain ⟨F, hF, hF', hN⟩ := verifyMessageAddrs_frame v.callee (verifyName v.callee module key) hp
  obtain ⟨h₁, h₂, h₃⟩ := verifyMessage_ok (callsOk v) hp fr (verifyName v.callee module key) hE hEg
  have hc := h₁.mono hsub (Nat.le_refl _)
  have hB := bufs_verifyMessage (p := p) key
  have hsat := fun N (h : N ≤ 464) => Proof.MlDsa.AArch64.PreparedKey.message_verify_sat hp key h
  have hv := entryV (N := 272 + 16 * F) (name := s!"vg_{module}_verify_message_core") hB rfl
    (Proof.MlDsa.AArch64.PreparedKey.message_verify_verified v hp (n := verifyName v.callee module key)
      (verify_fn v hp fr module key)).lr hsub hc hF (by omega_using [hF']) rfl (by cases fr <;> decide) (by decide)
    (hsat _ (by omega_using [hF']))
  refine emittedV fr (hB.ok _) (W := Impl.MlDsa.AArch64.Fn.verifyMessageStack p) hv.lr (hc.framed.entryS hF)
    (fun hg => goable_entryS hF (by omega_using [hF']) h₂ (h₃ hg) (Nat.le_trans h₁.depth (by cases fr <;> decide)))
    ⟨by omega_using [hN], by omega_using [hF', hN], by omega_using [hN]⟩ ?_ (by omega_using []) (by omega_using [hN])
    ?_ (by omega_using [hN]) ?_ (hB.sat _ (hsat _ (by split <;> omega_using [hF', hN])))
  · intro h; subst h; simp only [reduceCtorEq, ↓reduceIte]; omega_using [hN]
  · intro h; subst h; simp only [↓reduceIte]; omega_using []
  · intro h; subst h; simp only [↓reduceIte]; right; omega_using [hN]

end

/-! ### For each parameter set -/

section
variable (v : Proof.Sha3.AArch64.Permutation)

theorem keyGen44 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa44 fr)
      (keyGenContract mlDsa44 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee)) (if fr = .go then 256 else 176)) 32 :=
  keyGen v (.inl rfl) fr rfl (by rw [show (keyGenAddrs v.callee).length = 6 from rfl]; decide)

theorem keyGen65 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa65 fr)
      (keyGenContract mlDsa65 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee)) (if fr = .go then 256 else 176)) 32 :=
  keyGen v (.inr (.inl rfl)) fr rfl (by rw [show (keyGenAddrs v.callee).length = 6 from rfl]; decide)

theorem keyGen87 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.keyGen v.callee mlDsa87 fr)
      (keyGenContract mlDsa87 ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (keyGenAddrs v.callee)) (if fr = .go then 256 else 176)) 32 :=
  keyGen v (.inr (.inr rfl)) fr rfl (by rw [show (keyGenAddrs v.callee).length = 6 from rfl]; decide)

theorem preparePublic44 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa44 "mldsa44" .verifying fr)
      (preparePublicKeyMatrixContract mlDsa44 (abi.withFns (prepareAddrs v.callee mlDsa44)) (if fr = .go then 224 else 144)) 0 :=
  preparePublic v (.inl rfl) "mldsa44" fr

theorem prepareSecret44 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa44 "mldsa44" .signing fr)
      (prepareSecretKeyMatrixContract mlDsa44 (abi.withFns (prepareAddrs v.callee mlDsa44)) (if fr = .go then 224 else 144)) 0 :=
  prepareSecret v (.inl rfl) "mldsa44" fr

theorem prepareSecret44_public (fr : Frames := .rust) :
    prepareSecretKeyMatrix44Api.publicOut.elim True fun o => o.Of (abi.withFns (prepareAddrs v.callee mlDsa44))
      (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa44 "mldsa44" .signing fr)
      (prepareSecretKeyMatrixContract mlDsa44 (abi.withFns (prepareAddrs v.callee mlDsa44)) (if fr = .go then 224 else 144)) :=
  prepareSecret_public v (.inl rfl) "mldsa44" fr

theorem preparePublic65 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa65 "mldsa65" .verifying fr)
      (preparePublicKeyMatrixContract mlDsa65 (abi.withFns (prepareAddrs v.callee mlDsa65)) (if fr = .go then 224 else 144)) 0 :=
  preparePublic v (.inr (.inl rfl)) "mldsa65" fr

theorem prepareSecret65 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa65 "mldsa65" .signing fr)
      (prepareSecretKeyMatrixContract mlDsa65 (abi.withFns (prepareAddrs v.callee mlDsa65)) (if fr = .go then 224 else 144)) 0 :=
  prepareSecret v (.inr (.inl rfl)) "mldsa65" fr

theorem prepareSecret65_public (fr : Frames := .rust) :
    prepareSecretKeyMatrix65Api.publicOut.elim True fun o => o.Of (abi.withFns (prepareAddrs v.callee mlDsa65))
      (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa65 "mldsa65" .signing fr)
      (prepareSecretKeyMatrixContract mlDsa65 (abi.withFns (prepareAddrs v.callee mlDsa65)) (if fr = .go then 224 else 144)) :=
  prepareSecret_public v (.inr (.inl rfl)) "mldsa65" fr

theorem preparePublic87 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa87 "mldsa87" .verifying fr)
      (preparePublicKeyMatrixContract mlDsa87 (abi.withFns (prepareAddrs v.callee mlDsa87)) (if fr = .go then 224 else 144)) 0 :=
  preparePublic v (.inr (.inr rfl)) "mldsa87" fr

theorem prepareSecret87 (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa87 "mldsa87" .signing fr)
      (prepareSecretKeyMatrixContract mlDsa87 (abi.withFns (prepareAddrs v.callee mlDsa87)) (if fr = .go then 224 else 144)) 0 :=
  prepareSecret v (.inr (.inr rfl)) "mldsa87" fr

theorem prepareSecret87_public (fr : Frames := .rust) :
    prepareSecretKeyMatrix87Api.publicOut.elim True fun o => o.Of (abi.withFns (prepareAddrs v.callee mlDsa87))
      (Impl.MlDsa.AArch64.Fn.prepare v.callee mlDsa87 "mldsa87" .signing fr)
      (prepareSecretKeyMatrixContract mlDsa87 (abi.withFns (prepareAddrs v.callee mlDsa87)) (if fr = .go then 224 else 144)) :=
  prepareSecret_public v (.inr (.inr rfl)) "mldsa87" fr

theorem sign44 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa44 "mldsa44" key fr)
      (rawSignK mlDsa44 key (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (if fr = .go then 288 else 208)) 32 :=
  sign v (.inl rfl) "mldsa44" key fr

theorem sign65 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa65 "mldsa65" key fr)
      (rawSignK mlDsa65 key (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (if fr = .go then 288 else 208)) 32 :=
  sign v (.inr (.inl rfl)) "mldsa65" key fr

theorem sign87 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa87 "mldsa87" key fr)
      (rawSignK mlDsa87 key (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (if fr = .go then 288 else 208)) 32 :=
  sign v (.inr (.inr rfl)) "mldsa87" key fr

theorem verify44 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa44 "mldsa44" key fr)
      (rawVerifyK mlDsa44 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee mlDsa44)) (if fr = .go then 320 else 240)) 32 :=
  verify v (.inl rfl) "mldsa44" key fr

theorem verify65 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa65 "mldsa65" key fr)
      (rawVerifyK mlDsa65 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee mlDsa65)) (if fr = .go then 320 else 240)) 32 :=
  verify v (.inr (.inl rfl)) "mldsa65" key fr

theorem verify87 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa87 "mldsa87" key fr)
      (rawVerifyK mlDsa87 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyAddrs v.callee mlDsa87)) (if fr = .go then 320 else 240)) 32 :=
  verify v (.inr (.inr rfl)) "mldsa87" key fr

theorem signMessage44 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa44 "mldsa44" key fr)
      (messageSignK mlDsa44 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa44" key))) (if fr = .go then 400 else 288)) 32 :=
  signMessage v (.inl rfl) "mldsa44" key fr

theorem signMessage65 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa65 "mldsa65" key fr)
      (messageSignK mlDsa65 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa65" key))) (if fr = .go then 400 else 288)) 32 :=
  signMessage v (.inr (.inl rfl)) "mldsa65" key fr

theorem signMessage87 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa87 "mldsa87" key fr)
      (messageSignK mlDsa87 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee "mldsa87" key))) (if fr = .go then 400 else 288)) 32 :=
  signMessage v (.inr (.inr rfl)) "mldsa87" key fr

theorem verifyMessage44 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa44 "mldsa44" key fr)
      (messageVerifyK mlDsa44 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa44" key) mlDsa44)) (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa44 + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa44 + 32)) 32 :=
  verifyMessage v (.inl rfl) "mldsa44" key fr

theorem verifyMessage65 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa65 "mldsa65" key fr)
      (messageVerifyK mlDsa65 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa65" key) mlDsa65)) (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa65 + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa65 + 32)) 32 :=
  verifyMessage v (.inr (.inl rfl)) "mldsa65" key fr

theorem verifyMessage87 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa87 "mldsa87" key fr)
      (messageVerifyK mlDsa87 key ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (verifyMessageAddrs v.callee (verifyName v.callee "mldsa87" key) mlDsa87)) (if fr = .go then Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa87 + 128 else Impl.MlDsa.AArch64.Fn.verifyMessageStack mlDsa87 + 32)) 32 :=
  verifyMessage v (.inr (.inr rfl)) "mldsa87" key fr

/-! ## Deterministic message signing -/

end

open VG.Proof.MlDsa.Det (zeroRnd) in
open VG.Proof.MlDsa.AArch64.Sign VG.Proof.MlDsa.AArch64.Optimized VG.Proof.MlDsa.AArch64.PreparedKey in
/-- The deterministic contract can be met. -/
theorem detMessage_sat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (key : KeyForm) {W : Nat}
    (hW : W ≤ 400) :
    ∃ s, (messageDetK p key (abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)) W).pre s := by
  refine ((bufs_signMessageDet (p := p) key).ok []).sat hW ?_
  have hs := message_sign_sat_state hp key
  rw [signRootConsts_eq] at hs ⊢
  cases key <;> simp only [messageSignK, messageDetK] at hs ⊢
  · exact Proof.MlDsa.AArch64.Det.sat_of_hed (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) hs
      (by decide) (by simp [messageSignSat]) (by rcases hp with rfl | rfl | rfl <;>
        (intro R hR
         simp [messageSignSat, AArch64.constRegs, Abi.constRegions,
           Proof.MlDsa.AArch64.Optimized.TableConstants.staticNttWords_length,
           Proof.MlDsa.AArch64.Optimized.InverseTable.expandedWords_length] at hR ⊢
         rcases hR with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))) (fun _ _ _ => trivial)
  · exact Proof.MlDsa.AArch64.Det.sat_of_hed (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
      (W := matrixMessageScratchWords p) hs (by decide) (by simp [messageSignSat]) (by rcases hp with rfl | rfl | rfl <;>
        (intro R hR
         simp [messageSignSat, AArch64.constRegs, Abi.constRegions,
           Proof.MlDsa.AArch64.Optimized.TableConstants.staticNttWords_length,
           Proof.MlDsa.AArch64.Optimized.InverseTable.expandedWords_length] at hR ⊢
         rcases hR with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)))
      (fun m' hm h => SecretHolds.congr (k := .matrix) (Scrub.bytesAt_of (N := matrixSecretKeyBytes p) (Nat.le_refl _)
        fun a ha => (hm _ (List.mem_cons_self ..) a (by exact ha)).symm) h)

section
variable (v : Proof.Sha3.AArch64.Permutation)

private theorem setup_ok {S : List String} {d : Nat} {c : Prog isa} (h : CodeOk S d c) :
    CodeOk S d (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) c) :=
  ⟨by rw [recAll, h.noDit]; rfl, by rw [Proof.Sha3.AArch64.Code.okI, h.okI]; rfl, h.names, by
    show max 0 c.aarch64Depth ≤ d
    rw [Nat.zero_max]; exact h.depth⟩

private theorem setup_goable {c : Prog isa} (h : goable c = true) :
    goable (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) c) = true := by
  have e : dataOf (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) c : Prog isa) = dataOf c := Nat.zero_max _
  rw [goable, Bool.and_eq_true] at h ⊢
  rw [e]
  refine ⟨h.1, ?_⟩
  show (true && goOk (dataOf c) c && true) = true
  rw [h.2]; rfl

open VG.Proof.MlDsa.Det (zeroRnd ins bytesAt_zero) in
/-- `vg_<module>_sign_message_deterministic` (or `_sign_message_prepared_deterministic`)
over `v`, as emitted: `setup`, then `vg_<module>_sign_message`'s code
(`signMessageEntryV`), which calls the same core. -/
theorem signMessageDetW {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee p module key fr)
      (messageDetW p key ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module key))) (if fr = .go then 400 else 288)) 32 := by
  obtain ⟨he, hc, hg⟩ := signMessageEntryV v hp fr module key
  suffices hv : Verified target (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup)
      (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module key))
      (messageDetK p key ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module key))) 224) by
    have hc := setup_ok hc
    obtain ⟨f, fs, hf⟩ : ∃ f fs, messageAddrs v.callee (signName v.callee module key) = f :: fs := ⟨_, _, rfl⟩
    rw [hf] at hv hc ⊢
    obtain ⟨sg, pre, post, post', wa, leak, hb, -, hK0, hK, -, hK', ps₁, ps₂, nm, k, hps, hi, hn, hpo, hwp⟩ :=
      bufs_signMessageDetBoth (p := p) key
    dsimp only at hK0 hK hK'
    rw [hK] at hv
    have hsat : ∀ W ≤ 400, ∃ s, (sg.contract ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns (f :: fs)) pre post' wa W leak).pre s :=
      fun W hW => by
        obtain ⟨s, hs⟩ := detMessage_sat hp key hW
        rw [hK0] at hs
        exact Proof.Sha3.AArch64.sat_fnsA ⟨s, hs⟩
    have hw := wipedVF hb fr (name := Impl.MlDsa.AArch64.Fn.bodyName v.callee s!"vg_{module}_sign_message_deterministic" key) hv.lr hc (by cases fr <;> decide) hps hi hn
      (by rcases hp with rfl | rfl | rfl <;> cases key <;> decide) hpo hwp (hsat _ (by cases fr <;> decide))
    replace hw : Verified target (Impl.MlDsa.AArch64.Fn.wiped .x6 (Impl.MlDsa.AArch64.Fn.messageScratch p key) (Impl.MlDsa.AArch64.Fn.bodyName v.callee s!"vg_{module}_sign_message_deterministic" key) (Impl.Frame.AArch64.framedData fr (.seq (.block Impl.MlDsa.AArch64.Deterministic.setup) (Impl.MlDsa.AArch64.Fn.signMessageEntry fr v.callee p module key))))
      (messageDetW p key ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns (f :: fs)) (224 + if fr = .go then 64 else 48)) := by
      rw [hK']; exact hw
    have e : (if fr = .go then 400 else 288) = (if fr = .go then 400 else (224 + (if fr = .go then 64 else 48)) + 16) := by
      cases fr <;> rfl
    rw [e]
    exact emittedV fr ((bufs_signMessageDetW (p := p) key).ok _) hw.lr ((hc.framedData fr).wiped rfl _ _)
      (fun hg' => by subst hg'; exact goable_wiped rfl (goFnOk_framedData (setup_goable (hg rfl))) _ _) (by decide)
      (by intro h; subst h; decide) (by cases fr <;> decide) rfl (by intro h; subst h; decide) (by cases fr <;> decide)
      (by intro h; subst h; exact .inr (by decide))
      (by rw [hK']; cases fr <;> exact hsat _ (by decide))
  have hsat := detMessage_sat hp key (W := 224) (by decide)
  rw [Proof.MlDsa.AArch64.Sign.signRootConsts_eq] at he hsat ⊢
  cases key <;> simp only [messageDetK, Proof.MlDsa.AArch64.PreparedKey.messageSignK] at he hsat ⊢
  · exact Proof.MlDsa.AArch64.Det.verifiedF (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) he
      (fun vs z m hl _ _ => by
        match_len vs, hl with
        | [_, _, _, _, _, _, _], _ => trivial)
      (fun vs z m m' r hl hz h => by
        match_len vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
            (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h
          rw [bytesAt_zero hz] at h'
          exact h')
      (fun vs z m hl hz => by
        match_len vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
            signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          rw [bytesAt_zero hz]) hsat

  · exact Proof.MlDsa.AArch64.Det.verifiedF (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
      (W := matrixMessageScratchWords p) he
      (fun vs z m hl _ h => by
        match_len vs, hl with
        | [_, _, _, _, _, _, _], _ => exact h)
      (fun vs z m m' r hl hz h => by
        match_len vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
            (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h
          rw [bytesAt_zero hz] at h'
          exact h')
      (fun vs z m hl hz => by
        match_len vs, hl with
        | [sk, msg, ml, ctx, cl, sg, sc], _ =>
          refine congrArg (matrixKeyLeak p.skLen m sk ++ ·) ?_
          show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
            signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          rw [bytesAt_zero hz]) hsat

open VG.Proof.MlDsa.Det (zeroRnd) in
/-- `vg_<module>_sign_message_deterministic` (or `_sign_message_prepared_deterministic`) over `v`, as emitted. -/
theorem signMessageDet {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String)
    (key : KeyForm) (fr : Frames) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee p module key fr)
      (messageDetK p key ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module key))) (if fr = .go then 400 else 288)) 32 := by
  have h := signMessageDetW v hp module key fr
  cases key <;> dsimp only [messageDetW, messageDetK] at h ⊢ <;> exact h.post_mono id fun _ _ _ _ _ _ _ _ _ _ h => h.1


/-! ### What the signing functions leave in `scratch` is public -/

/-- What `sign`'s function over `v` leaves in `scratch` is public. -/
theorem sign_public {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    (Spec.MlDsa.signScratchOut p).Of (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts)
      (Impl.MlDsa.AArch64.Fn.sign v.callee p module .encoded fr) (Spec.MlDsa.signContract p (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (if fr = .go then 288 else 208)) :=
  Proof.MlDsa.Sign.sign_public (signW v hp module .encoded fr).verified

/-- What `matrixSign`'s function over `v` leaves in `scratch` is public. -/
theorem matrixSign_public {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    (Spec.MlDsa.matrixSignScratchOut p).Of (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts)
      (Impl.MlDsa.AArch64.Fn.sign v.callee p module .matrix fr) (Spec.MlDsa.matrixSignContract p (abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts) (if fr = .go then 288 else 208)) :=
  Proof.MlDsa.Sign.matrixSign_public (signW v hp module .matrix fr).verified

/-- What `signMessage`'s function over `v` leaves in `scratch` is public. -/
theorem signMessage_public {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    (Spec.MlDsa.signMessageScratchOut p).Of ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module .encoded)))
      (Impl.MlDsa.AArch64.Fn.signMessage v.callee p module .encoded fr) (Spec.MlDsa.signMessageContract p ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module .encoded))) (if fr = .go then 400 else 288)) :=
  Proof.MlDsa.Sign.signMessage_public (signMessageW v hp module .encoded fr).verified

/-- What `matrixSignMessage`'s function over `v` leaves in `scratch` is public. -/
theorem matrixSignMessage_public {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    (Spec.MlDsa.matrixSignMessageScratchOut p).Of ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module .matrix)))
      (Impl.MlDsa.AArch64.Fn.signMessage v.callee p module .matrix fr) (Spec.MlDsa.matrixSignMessageContract p ((abi.withConsts Proof.MlDsa.AArch64.Sign.signRootConsts).withFns
        (messageAddrs v.callee (signName v.callee module .matrix))) (if fr = .go then 400 else 288)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public (signMessageW v hp module .matrix fr).verified

open VG.Proof.MlDsa.Det (zeroRnd) in
/-- What `signMessageDet`'s function over `v` leaves in `scratch` is public. -/
theorem signMessageDet_public {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    (Spec.MlDsa.signMessageDeterministicScratchOut p).Of ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module .encoded)))
      (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee p module .encoded fr) (Spec.MlDsa.signMessageDeterministicContract p ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module .encoded))) (if fr = .go then 400 else 288)) :=
  Proof.MlDsa.Sign.signMessageDet_public (signMessageDetW v hp module .encoded fr).verified

open VG.Proof.MlDsa.Det (zeroRnd) in
/-- What `matrixSignMessageDet`'s function over `v` leaves in `scratch` is public. -/
theorem matrixSignMessageDet_public {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (module : String) (fr : Frames) :
    (Spec.MlDsa.matrixSignMessageDeterministicScratchOut p).Of ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module .matrix)))
      (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee p module .matrix fr) (Spec.MlDsa.matrixSignMessageDeterministicContract p ((abi.withConsts (zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee module .matrix))) (if fr = .go then 400 else 288)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public (signMessageDetW v hp module .matrix fr).verified

theorem signMessageDet44 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa44 "mldsa44" key fr)
      (messageDetK mlDsa44 key ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee "mldsa44" key))) (if fr = .go then 400 else 288)) 32 :=
  signMessageDet v (.inl rfl) "mldsa44" key fr

theorem signMessageDet65 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa65 "mldsa65" key fr)
      (messageDetK mlDsa65 key ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee "mldsa65" key))) (if fr = .go then 400 else 288)) 32 :=
  signMessageDet v (.inr (.inl rfl)) "mldsa65" key fr

theorem signMessageDet87 (key : KeyForm) (fr : Frames := .rust) :
    VerifiedScrubbed target (Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa87 "mldsa87" key fr)
      (messageDetK mlDsa87 key ((abi.withConsts (Proof.MlDsa.Det.zeroRnd :: Proof.MlDsa.AArch64.Sign.signRootConsts)).withFns
        (messageAddrs v.callee (signName v.callee "mldsa87" key))) (if fr = .go then 400 else 288)) 32 :=
  signMessageDet v (.inr (.inr rfl)) "mldsa87" key fr

end
end VG.Proof.MlDsa.AArch64.Fn
