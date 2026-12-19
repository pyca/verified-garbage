module

public import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenScrub
public import VerifiedGarbage.Proof.SlhDsa.X86.Sha2Mid
public import VerifiedGarbage.Proof.SlhDsa.X86.Instances
public import VerifiedGarbage.Impl.SlhDsa.X86.FnSha2
public import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenScrub
meta import VerifiedGarbage.Proof.SlhDsa.X86.Sha2Mid
meta import VerifiedGarbage.Proof.SlhDsa.X86.Instances
meta import VerifiedGarbage.Impl.SlhDsa.X86.FnSha2
meta import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHA2) on x86 (32-bit): key generation

`keygen(seeds, sk, pk, scratch)` of SLH-DSA-SHA2-128s
(`Impl.SlhDsa.X86.FnSha2.keyGenBody`) is SHAKE's (`KeyGen.lean`), in the same
setting (`KeyGen.Y`, `KeyGen.KC`, with `KeyGen.kgStk` = 136 bytes of stack),
but for the hash value after `PK.seed`'s block, which `midState`
(`Sha2Mid.lean`) computes between the keys and the lanes' `PK.seed`
(`KeyGen.proA_wp`) and the lanes' addresses (`KeyGen.proB_wp`): the table
SHA2's `thash4` reads (`KeyGen.PT`). `midState` runs in the environment
`env`, whose context is `KC` with `PK.seed` at its place, and whose free
regions are those within what the body may change, apart from `PK.seed`.

For any implementation `T` of SHA2's `thash4` and the compression function
`cCode` of SHA-256 it is built on (`keyGenSha2_scrubbed_of`; for one of
SHA-256's backends, `keyGenSha2_scrubbed`), key generation as emitted
(`Impl.SlhDsa.X86.FnSha2.keyGenSha2`) meets its contract with 136 bytes of
stack in constant time and returns without secret residue: its code is its
code over the stub `stubF`, whose `thash4` and compression function are
empty, with `T`'s and `cCode` where it calls them (`Fill`), so the kernel
evaluates what the cleanup needs of the stub once (`sideKg`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.KeyGenSha2

open VG VG.X86 VG.X86.Wp VG.X86.Scrub
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd LeafPost)
open VG.Proof.MlKem.X86.Top (TPre TPub E1)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa.X86.KeyGen
open VG.Impl.SlhDsa.X86.Shake (seedLanes treeLanes)

/-! ## The environment of `midState` -/

/-- In the body: `KC`, and `PK.seed` at its place. -/
abbrev MC (p : Params) (s₀ s : State) : Prop :=
  KC p s₀ s ∧ bytesAt s.mem (at' (SA s₀) Layout.oPkSeed) p.n = seedOf p s₀ 2

/-- What `midState` may write: regions within what the body may change, apart
from `PK.seed`. -/
abbrev MFree (p : Params) (s₀ : State) (r : Region) : Prop :=
  (∃ r' ∈ WK p s₀, Region.Sub r r') ∧ Region.Disjoint ⟨at' (SA s₀) Layout.oPkSeed, p.n⟩ r

section TPreFacts
variable {p : Params} {s₀ : State} (hp : TPre (Y p) s₀)
include hp

/-- The 48 bytes below the body's `esp`, within the calls' stack. -/
theorem kb_c : Region.Sub (below (E1 s₀) 48) (VG.Proof.MlKem.X86.Top.cR (Y p) s₀) := by
  have := hp.sp; rw [Y_stk] at this
  have := kgStk_ge p
  show Region.Sub _ (below (E1 s₀) (kgStk p - 16))
  exact below_sub (show 48 ≤ kgStk p - 16 by omega) (by rw [VG.Proof.MlKem.X86.Top.E1_nat s₀ hp.E0_big]; omega)

theorem kb_scr : (below (E1 s₀) 48).Disjoint ⟨SA s₀, scratchLen⟩ :=
  (stk_scr hp).sub_left (below1_in hp (by have := kgStk_ge p; omega))

end TPreFacts

/-- A part of `scratch` apart from `PK.seed` is free. -/
theorem scrFree {p : Params} (hk : Ok p) (s₀ : State) {o l : Nat} (h : o + l ≤ scratchLen)
    (hd : o + l ≤ Layout.oPkSeed ∨ Layout.oPkSeed + 32 ≤ o) : MFree p s₀ ⟨at' (SA s₀) o, l⟩ :=
  ⟨⟨_, scrInW, sub_scr _ h⟩, disj_scr _ (by have := hk.n32; rw [eP] at *; omega) (by have := hk.n32; rw [eP, eL]; omega) h⟩

/-- The environment of `midState` in the body of key generation. -/
def env (p : Params) (hk : Ok p) : Sha2Mid.MEnv where
  Pre := TPre (Y p)
  Pub := TPub (Y p) lk
  C := MC p
  Free := MFree p
  S s₀ := arg s₀ 3
  E := E1
  ebx _ h := h.1.ebx
  esp _ h := h.1.esp
  keep _ h e₃ e₄ e₂ e₁ fr hs :=
    ⟨h.1.same e₁ e₂ e₃ e₄ fr fun r hr => (hs r hr).1, by
      rw [Proof.MlKem.bytesAt_frame fr (fun r hr => (hs r hr).2) (by have := hk.n32; omega)]; exact h.2⟩
  scrW hp h := scrW hp h.1.wr
  nS hp := sfit hp
  sp {s₀} hp := by
    have := hp.sp; rw [Y_stk] at this; have := kgStk_ge p; rw [VG.Proof.MlKem.X86.Top.E1_nat s₀ hp.E0_big]; omega
  stkFree hp := ⟨⟨_, VG.Proof.MlKem.X86.Top.TPre.cW, kb_c hp⟩,
    ((kb_scr hp).sub_right (sub_scr _ (by have := hk.n32; rw [eP, eL]; omega))).symm⟩
  stkScr hp := kb_scr hp
  midFree _ := scrFree hk _ (by decide) (by rw [eP]; decide)
  blkFree _ := scrFree hk _ (by decide) (by rw [eP]; have := hk.n32; decide)
  pub hp _ hq := ⟨hq.2.1 3 (lt_n (by decide)), VG.Proof.MlKem.X86.Top.TPub.E1 hq⟩

/-! ## The code -/

section
variable (p : Params) (f : Impl.SlhDsa.X86.Sha2.Fns)

abbrev bA : List Instr := b0 ++ (keysC p ++ seedLanes p)
abbrev bB : List Instr := midC p ++ (treeLanes p .esi ++ endC)

/-- The body of `keygen`. -/
abbrev body : Prog isa :=
  .seq (.block (bA p)) (.seq (Impl.SlhDsa.X86.Sha2.midState p f) (.seq (.block (bB p))
    (.seq (Impl.MlKem.X86.callWith [.ecx, .eax] f.xmssName (Impl.SlhDsa.X86.Shake.xmssCode p f.toFns))
      (.block (tailC p)))))

theorem keyGenBody_eq : Impl.SlhDsa.X86.FnSha2.keyGenBody p f = Impl.MlKem.X86.leaf (body p f) := rfl

end

/-! ## The pieces -/

theorem pA_taint : ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx, .esi])
    (.block (keysC sha2_128s ++ seedLanes sha2_128s)) hc).isSome = true := ⟨_, by taint_decide⟩

theorem pB_taint : ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (bB sha2_128s)) hc).isSome = true :=
  ⟨_, by taint_decide⟩

section Pieces
variable {f : Impl.SlhDsa.X86.Sha2.Fns}

/-- The loads, the keys and the lanes' `PK.seed`. -/
theorem a_piece : Piece (TPre (Y sha2_128s)) (TPub (Y sha2_128s) lk) (fun s₀ s => s = P0 s₀) (PA sha2_128s)
    (.block (bA sha2_128s)) := by
  obtain ⟨hc, ht⟩ := pA_taint
  exact Piece.append p0_piece (pieceSse [.esp, .ebx, .esi] (fun s₀ s hp h => proA_wp Ok.sha2 hp h)
    (fun _ _ _ _ _ _ hq h h' => regs3 hq h.kc h'.kc (i := 0) (by decide) h.esi h'.esi) ht)

/-- What `midState` keeps of `PA`: the keys and the lanes' `PK.seed`. -/
abbrev KK (p : Params) (s₀ s : State) : Prop :=
  Keys p s₀ s.mem ∧ (∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k)) p.n = seedOf p s₀ 2) ∧
    (∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k)) p.n = seedOf p s₀ 2)

theorem kk_keep {s₀ s s' : State} (hp : TPre (Y sha2_128s) s₀) (h : KK sha2_128s s₀ s)
    (fr : Frame ((env sha2_128s Ok.sha2).MF s₀) s.mem s'.mem) : KK sha2_128s s₀ s' := by
  have eS : (env sha2_128s Ok.sha2).sat s₀ = at' (SA s₀) := rfl
  have keep : ∀ {o l : Nat}, 3168 ≤ o → o + l ≤ 12640 →
      bytesAt s'.mem (at' (SA s₀) o) l = bytesAt s.mem (at' (SA s₀) o) l := fun {o l} h₁ h₂ =>
    Proof.MlKem.bytesAt_frame fr (fun r hr => by
      simp only [Sha2Mid.MEnv.MF, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · have : Impl.SlhDsa.X86.Sha2.oMid = 1600 := rfl
        exact disj_scr _ (by rw [this]; omega) (by rw [eL]; omega) (by decide)
      · have : Impl.SlhDsa.X86.Sha2.oBlk = 30560 := rfl
        exact disj_scr _ (by rw [this]; omega) (by rw [eL]; omega) (by decide)
      · exact ((kb_scr hp).sub_right (sub_scr _ (by rw [eL]; omega))).symm) (by omega)
  refine ⟨fun c hc => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [keep (by rw [eK]; omega) (by rw [eK]; show _ + 16 ≤ _; omega)]; exact h.1 c hc
  · rw [keep (by rw [laneA_eq]; omega) (by rw [laneA_eq]; show _ + 16 ≤ _; omega)]; exact h.2.1 k hk
  · rw [keep (by rw [laneB_eq]; omega) (by rw [laneB_eq]; show _ + 16 ≤ _; omega)]; exact h.2.2 k hk

/-- `midState`: the table SHA2's `thash4` reads. -/
theorem mid_piece (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode)
    (hst : stackUse f.cCode = 0) :
    Piece (TPre (Y sha2_128s)) (TPub (Y sha2_128s) lk) (PA sha2_128s) (PT sha2_128s)
      (Impl.SlhDsa.X86.Sha2.midState sha2_128s f) := by
  have h := (env sha2_128s Ok.sha2).midState_piece16 (p := sha2_128s) rfl hv hsp hst (K := KK sha2_128s)
    (fun s₀ s s' hp hk _ fr => kk_keep hp hk fr) (PK := fun s₀ => seedOf sha2_128s s₀ 2)
    (fun s₀ _ => Proof.MlKem.bytesAt_length _ _ _) (fun s₀ s _ hc => hc.2)
  refine h.mono (fun s₀ s _ h => ⟨⟨h.kc, ?_⟩, h.keys, h.seedA, h.seedB⟩) fun s₀ s _ h =>
    ⟨⟨h.1.1, h.2.1.1, h.2.1.2.1, h.2.1.2.2⟩, by rw [famOf_sha2 rfl]; exact h.2.2⟩
  exact h.keys 2 (by decide)

/-- The tree's address in the lanes, and `xmssTree`'s arguments. -/
theorem b_piece : Piece (TPre (Y sha2_128s)) (TPub (Y sha2_128s) lk) (PT sha2_128s) (Pro sha2_128s)
    (.block (bB sha2_128s)) := by
  obtain ⟨hc, ht⟩ := pB_taint
  refine pieceSse [.esp, .ebx] (fun s₀ s hp h => proB_wp Ok.sha2 hp h) (fun _ _ _ _ _ _ hq h h' r hr => ?_) ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact esp_eq hq h.pa.kc h'.pa.kc
  · exact ebx_eq hq h.pa.kc h'.pa.kc

theorem body_piece {stkX : Nat} (hst : stkX ≤ 108)
    (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode) (hs0 : stackUse f.cCode = 0)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns) (xmssContract sha2_128s stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns))
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns) ≤ stkX) :
    Piece (TPre (Y sha2_128s)) (TPub (Y sha2_128s) lk) (fun s₀ s => s = P0 s₀) (Done sha2_128s)
      (body sha2_128s f) :=
  Piece.seq a_piece (Piece.seq (mid_piece hv hsp hs0) (Piece.seq b_piece
    (Piece.seq (call_piece Ok.sha2 (by rw [kgStk_sha2 rfl]; omega) hvX hspX hsuX) (tail_piece (.inr rfl)))))

end Pieces

/-! ## The whole function -/

section Whole
variable {f : Impl.SlhDsa.X86.Sha2.Fns}

theorem body_nosp (hsp : NoSp f.cCode) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns)) :
    NoSp (body sha2_128s f) :=
  NoSp.seq (nosp_list (by kernel_rfl)) (NoSp.seq (Sha2Mid.midState_nosp rfl hsp)
    (NoSp.seq (nosp_list (by kernel_rfl)) (NoSp.seq (NoSp.callWith hspX) (nosp_list (by kernel_rfl)))))

theorem keyGenBody_nosp (hsp : NoSp f.cCode) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns)) :
    NoSp (Impl.SlhDsa.X86.FnSha2.keyGenBody sha2_128s f) := by
  rw [keyGenBody_eq]; exact NoSp.leaf (body_nosp hsp hspX)

/-- Key generation, for any compression function and `xmssTree` verified
with at most 108 bytes of stack, meets `keyGenContract` with 136. -/
theorem keyGenBody_verified {stkX : Nat} (hst : stkX ≤ 108)
    (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode) (hs0 : stackUse f.cCode = 0)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns) (xmssContract sha2_128s stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns))
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns) ≤ stkX) :
    Verified X86.target (Impl.SlhDsa.X86.FnSha2.keyGenBody sha2_128s f) (keyGenContract sha2_128s X86.abi 136) := by
  rw [keyGenBody_eq, show (136 : Nat) = kgStk sha2_128s from rfl]
  have hl := Piece.leaf (WK sha2_128s) (body_nosp hsp hspX)
    (fun _ hp => ⟨hp.E0_big, by have := hp.sp'; rw [Y_n] at this; omega⟩)
    (fun _ hp => hp.hW) (fun _ _ _ _ hq => hq.1)
    ((body_piece hst hv hsp hs0 hvX hspX hsuX).mono (fun _ _ _ h => h) fun _ _ _ h => ⟨h.kc.leafEnd, h⟩)
  refine Piece.verified ((hl.pre_mono (fun _ h => pre_of h) fun _ _ _ _ h => pub_of h).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ hq => ?_) (sat (.inr rfl))
  obtain ⟨habi, -, -, s, hd, hm, -⟩ := hq
  exact ⟨habi, done_post (pre_of h₀) hd hm⟩

/-- `vg_slhdsa_sha2_128s_keygen` as emitted, from the compression function's
and `xmssTree`'s `Verified`. -/
theorem keyGenSha2_scrubbed_of (module name : String) {stkX : Nat} (hst : stkX ≤ 108)
    (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode) (hs0 : stackUse f.cCode = 0)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns) (xmssContract sha2_128s stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns))
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns) ≤ stkX)
    (hs : scrubFSide (Impl.SlhDsa.X86.FnSha2.keyGenBody sha2_128s f) [] 136 = true) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.FnSha2.keyGenSha2 sha2_128s f)
      ((keyGenApi sha2_128s module name).contract X86.abi 136) 0 :=
  verifiedScrubbedAll (api := keyGenApi sha2_128s module name)
    { code := Impl.SlhDsa.X86.FnSha2.keyGenBody sha2_128s f
      verified := keyGenBody_verified hst hv hsp hs0 hvX hspX hsuX
      spSafe := writesSp_of_noSp (keyGenBody_nosp hsp hspX) }
    (by exact keyGenOut sha2_128s _) hs

/-- The code as emitted never writes `esp` itself. -/
theorem keyGenSha2Fn_spSafe (hsp : NoSp f.cCode) (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode sha2_128s f.toFns)) :
    (Impl.SlhDsa.X86.FnSha2.keyGenSha2 sha2_128s f).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (writesSp_of_noSp (keyGenBody_nosp hsp hspX))

end Whole

/-! ## Over any `thash4` and compression function -/

/-- SHA-256's streaming functions in the stub, empty. -/
def stubHash : Impl.Pbkdf2.Stream.X86.Hash := ⟨64, 96, 32, 32, 20, "i", .block [], "u", .block [], "v", .block []⟩

/-- The functions SHA2's top-level functions call, with an empty `thash4`, compression function and streaming
functions, by names of the stub's own. -/
def stubF : Impl.SlhDsa.X86.Sha2.Fns := ⟨KeyGen.stubFns, "c", .block [], stubHash⟩

/-- Key generation over the stub, whose cleanup's side condition the kernel evaluates. -/
def stubKg : Prog isa := Impl.SlhDsa.X86.FnSha2.keyGenBody sha2_128s stubF

theorem sideKg : scrubFSide stubKg [] 100 = true := by lit_decide

/-- The functions of SLH-DSA-SHA2-128s named `set` over the implementation `T`
of `thash4` and SHA-256's backend `b`: its compression function, and its
streaming functions. -/
abbrev fnsOf (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) (set : String) :
    Impl.SlhDsa.X86.Sha2.Fns :=
  Impl.SlhDsa.X86.Sha2.Fns.ofVariant sha2_128s T.sfx T.code T.code1 set b.cmpN b.cmpC
    (Proof.Pbkdf2.Stream.X86.sha256H b.stream)

theorem fnsOf_toFns (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) (set : String) :
    (fnsOf T b set).toFns = InstSha2.fnsOf T set := rfl

/-- What the cleanup needs of key generation's code over `T` and `b`, from the stub's. -/
theorem keyGen_side (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) (set : String) :
    scrubFSide (Impl.SlhDsa.X86.FnSha2.keyGenBody sha2_128s (fnsOf T b set)) [] 136 = true := by
  have hT : calleeSide T.code 36 = true := T.sideMax
  have hc : calleeSide b.cmpC 36 = true := calleeSide_of_eq b.cmpStack b.cmpScrub
  exact scrubFSide_of_fill (n := 36) (m := 100) (a := stubKg) (by unfold stubKg; fill_calls) sideKg

/-- `vg_slhdsa_sha2_128s_keygen` as emitted, over any implementation `T` of
SHA2's `thash4` and SHA-256's backend `b`, meets its contract in constant time
and returns without secret residue. -/
theorem keyGenSha2_scrubbed (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.FnSha2.keyGenSha2 sha2_128s (fnsOf T b "128s"))
      (keyGenSha2_128sApi.contract X86.abi 136) 0 := by
  have := InstSha2.stack_le T
  exact keyGenSha2_scrubbed_of "slhdsa_sha2_128s" "SLH-DSA-SHA2-128s" (stkX := T.stack + 72) (by omega) b.cmp
    b.cmpSp b.cmpStack (InstSha2.xmss_verified T "128s") (InstSha2.xmss_nosp T "128s") (InstSha2.xmss_stackUse T "128s")
    (keyGen_side T b "128s")

theorem keyGenSha2_spSafe (T : Thash4Impl .sha2 16) (b : Proof.Sha256.X86.Variants.Backend) :
    (Impl.SlhDsa.X86.FnSha2.keyGenSha2 sha2_128s (fnsOf T b "128s")).all (fun i => !isa.writesSp i) = true :=
  keyGenSha2Fn_spSafe b.cmpSp (InstSha2.xmss_nosp T "128s")

end VG.Proof.SlhDsa.X86.KeyGenSha2
