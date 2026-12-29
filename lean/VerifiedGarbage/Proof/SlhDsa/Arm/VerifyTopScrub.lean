module

-- separate module: SHAKE verification verified and as emitted, which only its registration files use

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopCT
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopHash
public import VerifiedGarbage.Proof.SlhDsa.Local
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# SLH-DSA (SHAKE) on ARMv7: verification, verified and without secret residue

SHAKE's body (`verifyBody`, the digest by the sponge functions, `hash_ok`,
`Hash.hashM_ct`) meets `BodyPost` (`body_ok`) and leaks the same in two runs
with the same public data (`body_ct`); so `verify` meets `vgK`
(`verify_correct`) in constant time (`verify_ct`), and `verifyContract`
(`vg_implies`, `verify_verified`), for any `forsPk` and `xmssPk` verified
against their contracts, without frames (`VFnsOk`). As emitted
(`Impl.SlhDsa.Arm.Fn.verify`, `scrubAll 32 16` in a frame with a frame record): its frames, the sponge
functions' (8 bytes), use at most the 16 bytes it zeroes, given that
`forsPk` and `xmssPk` use none (`verify_codeOk`), and its postcondition
reads no memory on return (`verify_postOut`): `verify128s_scrubbed`,
`verify128f_scrubbed`, `verify256s_scrubbed`. As AArch64's
(`Proof/SlhDsa/AArch64/ScrubVerify.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm VG.Arm.Steps VG.Arm.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.Arm (at' scratchLen forsPkContract xmssPkContract famOf famOf_shake)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Hash (HashPub hashM_ct)
open VG.Proof.SlhDsa.Arm.Sign (msgA msgL ctxA ctxL scrB SCR STK Only12 PubE)
open VG.Proof.SlhDsa.Arm.TopTaint (Set4)

/-! ## The digest's hash uses no frame but the sponge functions' -/

theorem absorb_codeOk : CodeOk Impl.MlKem.Arm.absorbCall 8 :=
  CodeOk.push (n := 0) (CodeOk.call ⟨by lit_decide, by lit_decide⟩)

theorem pad_codeOk : CodeOk Impl.MlKem.Arm.padCall 8 :=
  (CodeOk.push (n := 0) (CodeOk.call ⟨by lit_decide, by lit_decide⟩)).mono (by decide)

theorem squeeze_codeOk : CodeOk Impl.MlKem.Arm.squeezeCall 8 :=
  CodeOk.push (n := 0) (CodeOk.call ⟨by lit_decide, by lit_decide⟩)

theorem blk8 (is : List Instr) (h : fpOk (.block is) = true := by block_fp) :
    CodeOk (.block is) 8 := (CodeOk.block is h).mono (by decide)

theorem hashM_codeOk (p : Params) (xs : List Impl.SlhDsa.Arm.Shake.Arg) (dst : Impl.SlhDsa.Arm.Shake.Arg)
    (len : Nat) : CodeOk (Impl.SlhDsa.Arm.Shake.hashM' p xs dst len) 8 := by
  have kabs : ∀ src l pos, CodeOk (Impl.SlhDsa.Arm.Shake.kabs src l pos) 8 := fun _ _ _ =>
    CodeOk.seq (blk8 _) absorb_codeOk
  have tail : CodeOk (.seq (Impl.SlhDsa.Arm.Shake.kabs (.scr Layout.oHdr) (.imm 2) (.imm (p.n * xs.length)))
      (.seq (Impl.SlhDsa.Arm.Shake.kabs (.reg .r7) (.reg .r8) .ret)
        (.seq (Impl.SlhDsa.Arm.Shake.kabs (.reg .r5) (.reg .r6) .ret)
          (.seq (Impl.SlhDsa.Arm.Shake.kpad .ret) (Impl.SlhDsa.Arm.Shake.ksqz dst len))))) 8 :=
    CodeOk.seq (kabs _ _ _) (CodeOk.seq (kabs _ _ _) (CodeOk.seq (kabs _ _ _)
      (CodeOk.seq (CodeOk.seq (blk8 _) pad_codeOk) (CodeOk.seq (blk8 _) squeeze_codeOk))))
  have fold : ∀ (l : List (Impl.SlhDsa.Arm.Shake.Arg × Nat)) (c : Prog isa), CodeOk c 8 →
      CodeOk (l.foldr (fun (x, i) c => .seq (Impl.SlhDsa.Arm.Shake.kabs x (.imm p.n) (.imm (p.n * i))) c) c) 8 := by
    intro l
    induction l with
    | nil => intro c h; exact h
    | cons a l ih =>
      intro c h
      obtain ⟨x, i⟩ := a
      exact CodeOk.seq (kabs _ _ _) (ih c h)
  unfold Impl.SlhDsa.Arm.Shake.hashM' Impl.SlhDsa.Arm.Shake.zeroState Impl.Words.Arm.zeroLoop
  exact CodeOk.seq (CodeOk.seq (blk8 _) (CodeOk.seq (blk8 _) (CodeOk.loop (blk8 _)))) (fold _ _ tail)

/-! ## SHAKE's body -/

/-- The digest's hash does not write `r11`. -/
theorem hashD_fp (p : Params) : noFp (Impl.SlhDsa.Arm.Shake.hashM' p
    [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m) = true :=
  noFp_of_fpOk (fpOk_of_calleeOk (hashM_codeOk _ _ _ _).2)

/-- The body of `verify` (SHAKE). -/
theorem body_ok {p : Params} (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true) (hsh : p.family = .shake)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f)
    {σ s : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen) (hs : Only12 σ s) :
    WP isa (Impl.SlhDsa.Arm.Verify.verifyBody p f g) s (BodyPost p σ) :=
  bodyWith_ok hp hd g hF hK hsl hs (hashD_fp p) fun _ c r => WP.mono (hash_ok hp.nv hsh hp.vp.m64 hK hsl c r)
    fun _ ⟨a, b, d⟩ => ⟨a, b, d, by show (famOf p).Mid _ _; rw [famOf_shake hsh]; trivial⟩

/-- `verify` (SHAKE) meets `vgK`. -/
theorem verify_correct {p : Params} (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true)
    (hsh : p.family = .shake) {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f) :
    ∀ s, (vgK p).pre s → ∃ t s', Exec isa (Impl.SlhDsa.Arm.Verify.verify p f g) s t s' ∧
      abiPreserved s s' ∧ (vgK p).post s s' := fun _ h => by
  obtain ⟨t, s', e, hq⟩ := verifyWith_wp hp.vp (fun σ s hK _ h6 hs => body_ok hp hd hsh g hF hK h6 hs) h
  exact ⟨t, s', e, hq.1, hq.2⟩

/-- Two runs of the digest's hash, from states of `Ctx` and `HRegs` of entry
states with the same public data. -/
theorem hash_ct {p : Params} (hp : VS p) {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) :
    RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.Arm.Shake.hashM' p [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m)
      fun _ _ => True := by
  have e3 : scrB σ₂ = scrB σ₁ := hS.pub.a3.symm
  refine hashM_ct p hp.nv.le (S := scrB σ₁) fun a b ⟨⟨ca, ra⟩, ⟨cb, rb⟩⟩ =>
      ⟨hashIn hp.nv hp.vp.m64 hK₁ hS.sl ca ra, by rw [← e3]; exact hashIn hp.nv hp.vp.m64 hK₂ hS.sl₂ cb rb,
        ⟨by rw [ca.sp, cb.sp, hS.pub.sp], by rw [ra.r5, rb.r5, hS.pub.r1], by rw [ra.r6, rb.r6, hS.pub.r2],
          by rw [ra.r7, rb.r7, hS.pub.r3], by rw [ra.r8, rb.r8, hS.pub.a0], fun x hx => ?_,
          by simp only [Hash.argVal, ca.r4, cb.r4, e3]⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · show a.gpr .r10 = b.gpr .r10; rw [ra.r10, rb.r10]; simp only [sigV, hS.pub.a1]
  · simp only [Hash.argVal, ca.r4, cb.r4, e3]
  · simp only [Hash.argVal, ca.r4, cb.r4, e3]

/-- `verify` (SHAKE) is constant time: its timing depends only on its public
data, the pointers, the lengths and the bytes of its inputs. -/
theorem verify_ct {p : Params} (hS4 : Set4 p) (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true)
    (hsh : p.family = .shake) {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f) :
    ConstantTime isa (vgK p).pre (vgK p).pub (Impl.SlhDsa.Arm.Verify.verify p f g) :=
  verifyWith_ct_of hS4 hp.vp fun hK₁ hK₂ hS _ =>
    bodyWith_ct hS4 hp hd g hF hK₁ hK₂ hS (fun _ _ hK hsl c r => WP.mono (hash_ok hp.nv hsh hp.vp.m64 hK hsl c r)
      fun _ ⟨a, b, d⟩ => ⟨a, b, d, by show (famOf p).Mid _ _; rw [famOf_shake hsh]; trivial⟩)
      (hash_ct hp hK₁ hK₂ hS)

/-! ## The contract -/

theorem vleak_inj : ∀ {a b : List Byte}, leakBytes a = leakBytes b → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [leakBytes, List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, vleak_inj h.2]
  | [], _ :: _, h => by simp [leakBytes] at h
  | _ :: _, [], h => by simp [leakBytes] at h

/-- A state of `verifyContract`'s precondition: `pk` at `0x1000`, an empty
message, context string and signature, the stack arguments at `0x80000`
(`sig = 0x4000` and `scratch = 0x100000`, the others 0). -/
def verifySat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r3 => 0x3000 | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := bif Nat.beq a.toNat 0x80005 then 0x40 else bif Nat.beq a.toNat 0x8000E then 0x10 else 0
  rd := [⟨0x1000, p.pkLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x80000, 16⟩]
  wr := [⟨0x100000, Spec.SlhDsa.scratchWords * 8⟩]

theorem vg_implies {p : Params} (hS4 : Set4 p) : (vgK p).Implies (Spec.SlhDsa.verifyContract p Arm.abi 16) := by
  have sat : ∃ s, (Spec.SlhDsa.verifyContract p Arm.abi 16).pre s := by
    rcases hS4 with rfl | rfl | rfl | rfl
    · implies_sat [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, Arm.abi, Arm.argRegs,
          Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
        [verifySat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read] using verifySat shake_128s
    · implies_sat [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, Arm.abi, Arm.argRegs,
          Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
        [verifySat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read] using verifySat shake_128f
    · implies_sat [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, Arm.abi, Arm.argRegs,
          Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
        [verifySat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read] using verifySat shake_256s
    · implies_sat [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, Arm.abi, Arm.argRegs,
          Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
        [verifySat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read] using verifySat sha2_128s
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ?_⟩
  · sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, Arm.abi, argRegs, reduceClassify, Loc.val] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, h⟩
  · sig_post [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, Arm.abi, argRegs, reduceClassify, Loc.val]
    exact h
  · sig_pub [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, Arm.abi, argRegs, reduceClassify, Loc.val] at h
    obtain ⟨hsp, elk, h0, h1, h2, h3, a0, a1, a2, a3⟩ := h
    have e := vleak_inj elk
    obtain ⟨e3, eSig⟩ := List.append_inj e (by simp only [List.length_append, bytesAt_len, h2, a0])
    obtain ⟨e2, eCtx⟩ := List.append_inj e3 (by simp only [List.length_append, bytesAt_len, h2])
    obtain ⟨ePk, eMsg⟩ := List.append_inj e2 (by simp only [bytesAt_len])
    exact ⟨⟨hsp, h0, h1, h2, h3, a0, a1, a2, a3⟩, ePk, eMsg, eCtx, eSig⟩
  · exact sat

/-! ## `Verified` -/

/-- `vg_slhdsa_shake_*_verify` on ARMv7, for a SHAKE parameter set, over any
`forsPk` and `xmssPk` verified against their contracts (and without frames),
meets `verifyContract` in constant time. -/
theorem verify_verified {p : Params} (hS4 : Set4 p) (hsh : p.family = .shake) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f) :
    Verified Arm.target (Impl.SlhDsa.Arm.Verify.verify p f g) (Spec.SlhDsa.verifyContract p Arm.abi 16) :=
  Verified.of_correct (k := vgK p) (fun s h => by
      obtain ⟨t, s', e, ha, hq⟩ := verify_correct (vs_of hS4) (enc_d hS4) hsh g hF s h
      exact ⟨t, s', e, ha, hq⟩)
    (verify_ct hS4 (vs_of hS4) (enc_d hS4) hsh g hF) (vg_implies hS4)

/-! ## Without secret residue -/

/-- The lanes' `PK.seed` and addresses, in loops, use no frame. -/
theorem lanes_codeOkVerify (p : Params) {n : Nat}
    (b : ∀ is (_ : fpOk (.block is) = true := by block_fp), CodeOk (.block is) n) :
    CodeOk (Impl.SlhDsa.Arm.Shake.forsArgs p) n ∧ CodeOk (Impl.SlhDsa.Arm.Shake.layerArgs p) n :=
  have t : CodeOk (Impl.SlhDsa.Arm.Shake.treeLanes p .r6 .r8 .r7) n :=
    CodeOk.seq (b _) (CodeOk.seq (CodeOk.seq (b _) (CodeOk.loop (b _))) (CodeOk.seq (b _) (CodeOk.loop (b _))))
  ⟨CodeOk.seq (CodeOk.seq (b _) (CodeOk.loop (b _))) (CodeOk.seq (b _) (CodeOk.seq t (b _))), CodeOk.seq t (b _)⟩

/-- `subChunks` writes only its register. -/
theorem subChunks_leaves (n : Nat) : (Impl.SlhDsa.Arm.subChunks .r12 n).all Instr.leavesFpK = true :=
  go 16 n 0
where
  go : ∀ fuel v sh, (Impl.SlhDsa.Arm.subChunks.go .r12 v sh fuel).all Instr.leavesFpK = true
  | 0, _, _ => rfl
  | fuel + 1, v, sh => by
    unfold Impl.SlhDsa.Arm.subChunks.go
    exact all_ite rfl (all_ite (go fuel _ _) (all_cons rfl (go fuel _ _)))

/-- `verify`'s frames, the sponge functions', use at most 8 bytes, given that
`forsPk` and `xmssPk` use none; it calls nothing indirectly. -/
theorem verify_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hfc : CodeOk (Impl.SlhDsa.Arm.Verify.forsPk p f) 0) (hxc : CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk p f) 0) :
    CodeOk (Impl.SlhDsa.Arm.Verify.verify p f g) 16 := by
  have layer : CodeOk (Impl.SlhDsa.Arm.Verify.layerBody p f g) 8 :=
    CodeOk.seq (lanes_codeOkVerify p (fun is h => blk8 is h)).2 (CodeOk.seq (CodeOk.call (hxc.mono (by decide))) (blk8 _))
  have body : CodeOk (Impl.SlhDsa.Arm.Verify.verifyBody p f g) 8 :=
    CodeOk.seq (blk8 _) (CodeOk.seq (hashM_codeOk _ _ _ _) (CodeOk.seq (lanes_codeOkVerify p (fun is h => blk8 is h)).1
      (CodeOk.seq (CodeOk.call (hfc.mono (by decide))) (CodeOk.seq (blk8 _) (CodeOk.seq (CodeOk.loop layer)
        (blk8 _))))))
  have sub := subChunks_leaves
  exact (CodeOk.seq (blk8 _) (CodeOk.ite (blk8 _) (CodeOk.seq (blk8 _) (CodeOk.ite (blk8 _) body)))).mono (by decide)

theorem frameOk_16 : FrameOk 16 := by decide

/-- `verifyContract`'s postcondition reads the memory on return nowhere. -/
theorem verify_postOut (p : Params) :
    PostOut (Spec.SlhDsa.verifyContract p Arm.abi 16) ((verifySig p).retBits Arm.abi.ptrBits) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

/-- The parameter set `p`'s verification as emitted, given what its
registration binds of `forsPk` and `xmssPk`. -/
theorem verify_scrubbed {p : Params} (hS4 : Set4 p) (hsh : p.family = .shake) (module name : String)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f)
    (hfc : CodeOk (Impl.SlhDsa.Arm.Verify.forsPk p f) 0) (hxc : CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk p f) 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.verify p f g) ((verifyApi p module name).contract Arm.abi (16 + 24)) 32 :=
  Rec.framedAll (api := verifyApi p module name)
    { code := Impl.SlhDsa.Arm.Verify.verify p f g, verified := verify_verified hS4 hsh g hF }
    (verify_postOut p) (scrubSideF_of (verify_codeOk p f g hfc hxc) frameOk_16 _)
    (Proof.SlhDsa.verify_local p _)
    (by rcases hS4 with rfl | rfl | rfl | rfl <;> arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-! The parameter sets, as their registrations name them: verification as
emitted (`Impl.SlhDsa.Arm.Fn.verify`, `scrubAll 32 16` in a frame with a frame record), over any `forsPk`
and `xmssPk` without frames, verified against their contracts and using no
stack. -/

theorem verify128s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hF : VFnsOk shake_128s f) (hfc : CodeOk (Impl.SlhDsa.Arm.Verify.forsPk shake_128s f) 0)
    (hxc : CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk shake_128s f) 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.verify shake_128s f g) (verifyShake_128sApi.contract Arm.abi (16 + 24)) 32 :=
  verify_scrubbed (.inl rfl) rfl _ _ g hF hfc hxc

theorem verify128f_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hF : VFnsOk shake_128f f) (hfc : CodeOk (Impl.SlhDsa.Arm.Verify.forsPk shake_128f f) 0)
    (hxc : CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk shake_128f f) 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.verify shake_128f f g) (verifyShake_128fApi.contract Arm.abi (16 + 24)) 32 :=
  verify_scrubbed (.inr (.inl rfl)) rfl _ _ g hF hfc hxc

theorem verify256s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hF : VFnsOk shake_256s f) (hfc : CodeOk (Impl.SlhDsa.Arm.Verify.forsPk shake_256s f) 0)
    (hxc : CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk shake_256s f) 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.verify shake_256s f g) (verifyShake_256sApi.contract Arm.abi (16 + 24)) 32 :=
  verify_scrubbed (.inr (.inr (.inl rfl))) rfl _ _ g hF hfc hxc

end VG.Proof.SlhDsa.Arm.VerifyTop
