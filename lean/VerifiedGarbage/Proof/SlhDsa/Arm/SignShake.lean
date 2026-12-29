module

-- separate module: SHAKE signing, which only its registration file and deterministic signing use

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignCT
public import VerifiedGarbage.Proof.SlhDsa.Local
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arm.Absorb
import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsCT
import VerifiedGarbage.Proof.SlhDsa.Arm.SignHash
import VerifiedGarbage.Proof.SlhDsa.Arm.XmssCT
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Sha3.Arm.Absorb

/-!
# SLH-DSA (SHAKE) on ARMv7: signing, verified and without secret residue

`sign` (`Impl.SlhDsa.Arm.Shake.sign`) is `signWith` of `signBodyWith` with
the SHAKE hashes of `R` and the digest (`hashM'`), which keep `Ctx`
(`hashR_ok`, `hashD_ok`) and leak the same in two runs (`Hash.hashM_ct`,
from the pointers and lengths both runs share, `hashPub`): over any
`forsSign` and `xmssTree` verified against their contracts and without
frames, it meets `signContract` in constant time (`sign_verified`).

As emitted (`Impl.SlhDsa.Arm.Fn.sign`, `scrubAll 32 16`), it returns without
secret residue: its frames, those of the sponge functions' calls, are within
the 16 bytes it wipes, and it calls nothing indirectly (`sign_codeOk`, from
the sponge functions' code, evaluated once, and `forsSign`'s and
`xmssTree`'s), and its postcondition reads the memory on return only at
`sig` (`signOut`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm VG.Arm.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Impl.SlhDsa.Arm.Shake (Arg)
open VG.Proof.SlhDsa.Arm (xmssContract forsContract)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Hash (argVal HashPub)
open VG.Proof.SlhDsa.Arm.TopTaint (Set4)

/-! ## The parameter sets -/

/-- The SHAKE parameter sets of ARMv7. -/
abbrev Shake3 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s

theorem Shake3.set4 {p : Params} (h : Shake3 p) : Set4 p := by
  rcases h with h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]

theorem Shake3.shake {p : Params} (h : Shake3 p) : p.family = .shake := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem Shake3.m64 {p : Params} (h : Shake3 p) : p.m ≤ 64 := by
  rcases h with rfl | rfl | rfl <;> decide

/-! ## The two runs of a hash -/

section
variable {p : Params} {σ₁ σ₂ a b : State}

/-- The registers the hashes read agree in two runs. -/
theorem regs_eq (hE : PubE σ₁ σ₂) (c₁ : Ctx p σ₁ a) (c₂ : Ctx p σ₂ b) (r₁ : HRegs σ₁ a) (r₂ : HRegs σ₂ b) :
    ∀ r ∈ [Reg.r4, .r5, .r6, .r7, .r8, .r9, .r10], a.gpr r = b.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [c₁.r4, c₂.r4]; exact hE.a3
  · rw [r₁.r5, r₂.r5]; exact hE.r1
  · rw [r₁.r6, r₂.r6]; exact hE.r2
  · rw [r₁.r7, r₂.r7]; exact hE.r3
  · rw [r₁.r8, r₂.r8]; exact hE.a0
  · rw [r₁.r9, r₂.r9]; exact hE.a1
  · rw [r₁.r10, r₂.r10]; exact hE.a2

/-- The arguments of the hashes: a piece of `scratch`, or `r9` or `r10`. -/
def ArgIn : Arg → Prop
  | .scr _ => True
  | .reg r => r = .r9 ∨ r = .r10
  | _ => False

theorem argVal_pub (hE : PubE σ₁ σ₂) (c₁ : Ctx p σ₁ a) (c₂ : Ctx p σ₂ b) (r₁ : HRegs σ₁ a)
    (r₂ : HRegs σ₂ b) {x : Arg} (hx : ArgIn x) : argVal a x = argVal b x := by
  have e := regs_eq hE c₁ c₂ r₁ r₂
  cases x with
  | scr o => simp only [argVal, e .r4 (by decide)]
  | reg r =>
    rcases hx with rfl | rfl
    · exact e .r9 (by decide)
    · exact e .r10 (by decide)
  | _ => exact hx.elim

theorem hashPub (hE : PubE σ₁ σ₂) (c₁ : Ctx p σ₁ a) (c₂ : Ctx p σ₂ b) (r₁ : HRegs σ₁ a) (r₂ : HRegs σ₂ b)
    {xs : List Arg} {dst : Arg} (hxs : ∀ x ∈ xs, ArgIn x) (hd : ArgIn dst) : HashPub a b xs dst :=
  have e := regs_eq hE c₁ c₂ r₁ r₂
  ⟨by rw [c₁.sp, c₂.sp, hE.sp], e .r5 (by decide), e .r6 (by decide), e .r7 (by decide), e .r8 (by decide),
    fun x hx => argVal_pub hE c₁ c₂ r₁ r₂ (hxs x hx), argVal_pub hE c₁ c₂ r₁ r₂ hd⟩

theorem hashR_ct (hn : NOk p.n) (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) :
    RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.Arm.Shake.hashM' p [.scr Layout.oSkPrf, .reg .r9] (.reg .r10) p.n) fun _ _ => True :=
  Hash.hashM_ct p hn.le (S := scrB σ₁) fun _ _ ⟨⟨c₁, r₁⟩, ⟨c₂, r₂⟩⟩ =>
    ⟨hashInR hn hK₁ c₁ r₁, by rw [show scrB σ₁ = scrB σ₂ from hE.a3]; exact hashInR hn hK₂ c₂ r₂,
      hashPub hE c₁ c₂ r₁ r₂ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · trivial
        · exact .inl rfl) (.inr rfl)⟩

theorem hashD_ct (hn : NOk p.n) (hm : p.m ≤ 64) (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) :
    RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (State.addr (sigB σ₁)) p.n = Rv p σ₁) ∧
        (Ctx p σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (State.addr (sigB σ₂)) p.n = Rv p σ₂))
      (Impl.SlhDsa.Arm.Shake.hashM' p [.reg .r10, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest)
        p.m) fun _ _ => True :=
  Hash.hashM_ct p hn.le (S := scrB σ₁) fun _ _ ⟨⟨c₁, r₁, _⟩, ⟨c₂, r₂, _⟩⟩ =>
    ⟨hashInD hn hm hK₁ c₁ r₁, by rw [show scrB σ₁ = scrB σ₂ from hE.a3]; exact hashInD hn hm hK₂ c₂ r₂,
      hashPub hE c₁ c₂ r₁ r₂ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact .inr rfl
        · trivial
        · trivial) trivial⟩

end

/-! ## `Verified` -/

/-- `vg_slhdsa_shake_*_sign` for a SHAKE parameter set `p`, over any
`forsSign` and `xmssTree` verified against their contracts and without
frames, meets `signContract` in constant time. -/
theorem sign_verified {p : Params} (hS : Shake3 p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true) :
    Verified Arm.target (Impl.SlhDsa.Arm.Shake.sign p f) (Spec.SlhDsa.signContract p Arm.abi 16) := by
  have hn : NOk p.n := (set4_ip hS.set4).vp.n
  exact signBodyWith_verified hS.set4 hx hxn hf hfn
    (fun _ _ hK hc hr => hashR_ok hn hS.shake hK hc hr)
    (fun _ _ hK hc hr hR => WP.mono (hashD_ok hn hS.shake hS.m64 hK hc hr hR) fun _ ⟨a, b, c, d⟩ =>
      ⟨a, b, c, d, by show (famOf p).Mid _ _; rw [famOf_shake hS.shake]; trivial⟩)
    (fun _ _ hK₁ hK₂ hE => hashR_ct hn hK₁ hK₂ hE)
    (fun _ _ hK₁ hK₂ hE => hashD_ct hn hS.m64 hK₁ hK₂ hE)

/-! ## The frames -/

theorem absorb_codeOk : CodeOk Impl.Sha3.Arm.Stream.absorb 0 := by lit_decide

theorem pad_codeOk : CodeOk Impl.Sha3.Arm.Stream.pad 0 := by lit_decide

theorem squeeze_codeOk : CodeOk Impl.Sha3.Arm.Stream.squeeze 0 := by lit_decide

theorem blk_codeOk (is : List Instr) {n : Nat}
    (h : fpOk (.block is) = true := by block_fp) : CodeOk (.block is) n :=
  (CodeOk.block is h).mono (Nat.zero_le _)

theorem kabs_codeOk (src len pos : Arg) : CodeOk (Impl.SlhDsa.Arm.Shake.kabs src len pos) 16 :=
  CodeOk.seq (blk_codeOk _) (CodeOk.mono (CodeOk.push (rs := [.r12, .lr]) (CodeOk.call absorb_codeOk)) (by decide))

theorem kpad_codeOk (pos : Arg) : CodeOk (Impl.SlhDsa.Arm.Shake.kpad pos) 16 :=
  CodeOk.seq (blk_codeOk _) (CodeOk.mono (CodeOk.push (rs := [.lr]) (CodeOk.call pad_codeOk)) (by decide))

theorem ksqz_codeOk (dst : Arg) (len : Nat) : CodeOk (Impl.SlhDsa.Arm.Shake.ksqz dst len) 16 :=
  CodeOk.seq (blk_codeOk _) (CodeOk.mono (CodeOk.push (rs := [.r12, .lr]) (CodeOk.call squeeze_codeOk)) (by decide))

/-- A hash's frames are its calls' of the sponge functions, of 8 bytes. -/
theorem hashM_codeOk (p : Params) (xs : List Arg) (dst : Arg) (len : Nat) :
    CodeOk (Impl.SlhDsa.Arm.Shake.hashM' p xs dst len) 16 := by
  unfold Impl.SlhDsa.Arm.Shake.hashM' Impl.SlhDsa.Arm.Shake.zeroState Impl.Words.Arm.zeroLoop
  refine CodeOk.seq (CodeOk.seq (blk_codeOk _) (CodeOk.seq (blk_codeOk _) (CodeOk.loop (blk_codeOk _)))) ?_
  generalize xs.zipIdx = l
  induction l with
  | nil =>
    exact CodeOk.seq (kabs_codeOk _ _ _) (CodeOk.seq (kabs_codeOk _ _ _)
      (CodeOk.seq (kabs_codeOk _ _ _) (CodeOk.seq (kpad_codeOk _) (ksqz_codeOk _ _))))
  | cons x l ih => exact CodeOk.seq (kabs_codeOk _ _ _) ih

/-- `forsSign`'s frames and indirect calls are `thash4`'s. -/
theorem fors_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    CodeOk (Impl.SlhDsa.Arm.Shake.forsCode p f) 0 := by
  have hcl : ∀ o st len k, CodeOk (Impl.SlhDsa.Arm.thashCall f.t4name f.t4 o st len k) 0 := fun _ _ _ _ =>
    CodeOk.seq (CodeOk.block _) (CodeOk.call h)
  have hl := CodeOk.call (name := f.levelsName) (Levels.levels_codeOk (Impl.SlhDsa.Arm.Shake.layout p) f.t4name h)
  have leaf : CodeOk (Impl.SlhDsa.Arm.Fors.leafBody (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name f.t4) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.seq (hcl _ _ _ _)
      (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.seq (hcl _ _ _ _)
        (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop (CodeOk.block _)) (CodeOk.block _))))))
  have sub : CodeOk (Impl.SlhDsa.Arm.Fors.subtreeBody (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name f.levelsName
      f.t4) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop leaf)
      (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq hl (CodeOk.block _))) (CodeOk.block _)))
  have top : CodeOk (Impl.SlhDsa.Arm.Fors.topHeights (Impl.SlhDsa.Arm.Shake.layout p) p.a f.t4name f.levelsName
      f.t4) 0 := by
    unfold Impl.SlhDsa.Arm.Fors.topHeights
    refine CodeOk.seq ?_ (CodeOk.block _)
    split
    · exact CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _)
        (CodeOk.loop (CodeOk.block _))) (CodeOk.block _))) hl
    · exact CodeOk.block _
  have tree : CodeOk (Impl.SlhDsa.Arm.Fors.treeBody (Impl.SlhDsa.Arm.Shake.layout p) p.a p.k f.t4name
      f.levelsName f.t4) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _)))
      (CodeOk.seq (CodeOk.loop sub) (CodeOk.seq top (CodeOk.block _)))
  exact CodeOk.seq
    (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _)))
    (CodeOk.seq (CodeOk.loop tree)
    (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (hcl _ _ _ _) (CodeOk.block _))) (CodeOk.block _)))

/-- `xmssTree`'s frames and indirect calls are `thash4`'s. -/
theorem xmss_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    CodeOk (Impl.SlhDsa.Arm.Shake.xmssCode p f) 0 :=
  Xmss.xmss_codeOk _ _ _ _ _ h

/-- The lanes' `PK.seed` and addresses, in loops, use no frame. -/
theorem lanes_codeOkSign (p : Params) {n : Nat}
    (b : ∀ is (_ : fpOk (.block is) = true := by block_fp), CodeOk (.block is) n) :
    CodeOk (Impl.SlhDsa.Arm.Shake.forsArgs p) n ∧ CodeOk (Impl.SlhDsa.Arm.Shake.layerArgs p) n :=
  have t : CodeOk (Impl.SlhDsa.Arm.Shake.treeLanes p .r6 .r8 .r7) n :=
    CodeOk.seq (b _) (CodeOk.seq (CodeOk.seq (b _) (CodeOk.loop (b _))) (CodeOk.seq (b _) (CodeOk.loop (b _))))
  ⟨CodeOk.seq (CodeOk.seq (b _) (CodeOk.loop (b _))) (CodeOk.seq (b _) (CodeOk.seq t (b _))), CodeOk.seq t (b _)⟩

/-- `signWith (signBodyWith p f hR hD)`'s frames are its hashes' and its
callees'. -/
theorem signBodyWith_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) {hR hD : Prog isa}
    (hr : CodeOk hR 16) (hd : CodeOk hD 16) (hx : CodeOk (Impl.SlhDsa.Arm.Shake.xmssCode p f) 0)
    (hf : CodeOk (Impl.SlhDsa.Arm.Shake.forsCode p f) 0) :
    CodeOk (Impl.SlhDsa.Arm.Shake.signWith (Impl.SlhDsa.Arm.Shake.signBodyWith p f hR hD)) 16 :=
  CodeOk.seq (blk_codeOk _) (CodeOk.ite (blk_codeOk _)
    (CodeOk.seq (blk_codeOk _) (CodeOk.seq hr (CodeOk.seq hd (CodeOk.seq (lanes_codeOkSign p (fun is h => blk_codeOk is h)).1
      (CodeOk.seq (CodeOk.call (hf.mono (Nat.zero_le _))) (CodeOk.seq (blk_codeOk _)
        (CodeOk.seq (CodeOk.loop (CodeOk.seq (lanes_codeOkSign p (fun is h => blk_codeOk is h)).2 (CodeOk.seq (CodeOk.call (hx.mono (Nat.zero_le _)))
          (blk_codeOk _)))) (blk_codeOk _)))))))))

theorem sign_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    CodeOk (Impl.SlhDsa.Arm.Shake.sign p f) 16 :=
  signBodyWith_codeOk p f (hashM_codeOk _ _ _ _) (hashM_codeOk _ _ _ _) (xmss_codeOk p f h) (fors_codeOk p f h)

theorem frameOk_16 : FrameOk 16 := by decide

/-! ## Without secret residue -/

/-- The bytes at `o` read the memory only within `⟨o, n⟩`. -/
theorem bytesAt_local {m₁ m₂ : Mem} {o : Addr} {n : Nat} (h : ∀ a, Region.Contains ⟨o, n⟩ a 1 → m₁ a = m₂ a) :
    bytesAt m₁ o n = bytesAt m₂ o n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  refine h _ ?_
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega

theorem signOut (p : Params) :
    PostOut (signContract p Arm.abi 16) ((signSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e : bytesAt m₁ (ArgWord.addr.ofRaw sig) p.sigLen = bytesAt m₂ (ArgWord.addr.ofRaw sig) p.sigLen :=
        bytesAt_local hb.2.2.2.2.1
      revert h
      show (match formatMessage _ _ with
        | none => r = 2 ∧ bytesAt m₁ _ p.sigLen = _
        | some M' => r = 1 ∧ bytesAt m₁ _ p.sigLen = _) →
        (match formatMessage _ _ with
        | none => r = 2 ∧ bytesAt m₂ _ p.sigLen = _
        | some M' => r = 1 ∧ bytesAt m₂ _ p.sigLen = _)
      rw [e]
      exact id

/-- `vg_slhdsa_shake_*_sign` as emitted, over any `forsSign` and `xmssTree`
verified against their contracts and without frames, and a `thash4` without
frames or indirect calls, meets its contract in constant time and returns
without secret residue. -/
theorem sign_scrubbed {p : Params} (hS : Shake3 p) (module name : String) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.sign p f) ((signApi p module name).contract Arm.abi (16 + 24)) 32 :=
  Rec.framedAll (api := signApi p module name)
    { code := Impl.SlhDsa.Arm.Shake.sign p f, verified := sign_verified hS hx hxn hf hfn }
    (signOut p) (scrubSideF_of (sign_codeOk p f ht) frameOk_16 _)
    (Proof.SlhDsa.sign_local p _)
    (by rcases hS with rfl | rfl | rfl <;> arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-! The parameter sets, as their registrations name them. -/

theorem sign128s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f) (xmssContract shake_128s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_128s f) (forsContract shake_128s))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode shake_128s f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.sign shake_128s f) (signShake_128sApi.contract Arm.abi (16 + 24)) 32 :=
  sign_scrubbed (.inl rfl) _ _ hx hxn hf hfn ht

theorem sign128f_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f) (xmssContract shake_128f))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_128f f) (forsContract shake_128f))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode shake_128f f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.sign shake_128f f) (signShake_128fApi.contract Arm.abi (16 + 24)) 32 :=
  sign_scrubbed (.inr (.inl rfl)) _ _ hx hxn hf hfn ht

theorem sign256s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f) (xmssContract shake_256s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_256s f) (forsContract shake_256s))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode shake_256s f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.sign shake_256s f) (signShake_256sApi.contract Arm.abi (16 + 24)) 32 :=
  sign_scrubbed (.inr (.inr rfl)) _ _ hx hxn hf hfn ht

end VG.Proof.SlhDsa.Arm.Sign
