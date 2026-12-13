module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.StandaloneAuthStage
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.StandaloneFrame
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.TagReturn
import VerifiedGarbage.Proof.AesGcm.AArch64.Body
import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.StandaloneReturn
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Front
import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Gcm.Ctr
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! ## AesGcm.AArch64.Contiguous.HardwareFinish -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64 VG.Spec.Gcm
open VG.Proof.Gcm VG.Proof.Gcm.AArch64.Pmull
open VG.Impl.Gcm.AArch64.Pmull (Y loadRev)
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone (tagPrep hwReturn)
open VG.Spec.Aes (bytesAt)
variable {wn : Nat} {C St W SP : Addr} {s a b u : State}

private theorem loadLength (e : Env wn C St W SP s) :
    WP isa (.block [.ldr .x .x26 .x19 lenO]) s fun t =>
      t.gpr .x26 = s.mem.readW (W+240#64) 64 ∧ Regs [.x26] s t ∧ t.v = s.v := by
  have h := e.perm.wR (d := 240) (n := 8) (by decide)
  refine WP.of_runBlock ⟨_,by arun [e.x19,h],?_⟩
  refine ⟨?_,⟨by others_tac,rfl,rfl,rfl,rfl⟩,rfl⟩
  simp only [gpr_write,ite_true]; rfl

theorem tagPrep_ok (e : Env wn C St W SP s) :
    WP isa (.block tagPrep) s fun t =>
      Fast.HKey (ctxH s.mem C) t ∧
      t.v Y = ext8 (blockAt s.mem (St+16#64)) (blockAt s.mem (St+16#64)) ∧
      t.gpr .x26 = s.mem.readW (W+240#64) 64 ∧ Regs [.x0,.x5,.x6,.x7,.x26] s t := by
  unfold tagPrep
  rw [WP.block_append_iff,WP.block_append_iff]
  refine (Fast.rawKey_ok e rfl).mono ?_
  intro v ⟨hk,reg⟩
  have ve := e.of_regs reg
  refine (loadRev_ok Y .x20 16 v (by decide) (by decide) (by rw [ve.x20]; exact ve.perm.stR (by decide))).mono ?_
  intro w ⟨y,r⟩
  have we := ve.keep (fun q _ => by rw [r.gpr]) r.sp r.rd r.wr
  refine (loadLength we).mono ?_
  intro z ⟨len,rz,vz⟩
  have kz := hk.of_v (by rw [vz,r.v _ (by decide)]) (by rw [vz,r.v _ (by decide)]) (by rw [vz,r.v _ (by decide)])
  refine ⟨kz,?_,?_,⟨?_,rz.mem.trans (r.mem.trans reg.mem),rz.sp.trans (r.sp.trans reg.sp),
    rz.rd.trans (r.rd.trans reg.rd),rz.wr.trans (r.wr.trans reg.wr)⟩⟩
  · rw [vz,y,ve.x20,reg.mem,rev64b_read]
  · rw [len,r.mem,reg.mem]
  · intro q h
    have small : [Reg.x26] ⊆ [.x0,.x5,.x6,.x7,.x26] := by decide
    have earlier : [Reg.x0,.x5,.x6,.x7] ⊆ [.x0,.x5,.x6,.x7,.x26] := by decide
    rw [rz.others _ (fun x => h (small x)),r.gpr]
    exact reg.others q (fun x => h (earlier x))

theorem hwFinish_ok (law : MulKey) (c : Inner wn W s) (f : FrontOut wn W s a)
    (e : EncOut wn (s.gpr .x1).toNat (stackArg s 0).toNat (s.gpr .x0) (W+16#64) W s.sp
      (s.gpr .x6) (s.gpr .x7) (inc32 (J s)) (aadHash s) a b)
    (au : AuthOut wn W s b u) :
    WP isa hwReturn u fun z => GprAbi s z ∧ result s z := by
  have hp := returnPrep c f e au.frame
  have hb := returnPrep (t := b) c f e (Frame.refl _ _)
  refine WP.seq ((tagPrep_ok au.env).mono ?_)
  rintro w ⟨key,y,len,r⟩
  rw [hp.hash] at key
  rw [au.hash,hb.cipher,←hp.cipher] at y
  have rounds := (r.others .x22 (by decide)).trans ((au.kept .x22 (by decide)).trans (e.x22.trans f.input.x22))
  have tag := (r.others .x28 (by decide)).trans ((au.kept .x28 (by decide)).trans (e.x28.trans f.x28))
  have wr := r.wr.trans (au.wr.trans (e.wr.trans f.wr))
  refine (Tag.return_ok (n := (stackArg s 0).toNat) (al := (s.gpr .x5).toNat) law (au.env.of_regs r)
    key y c.nr rounds (by simpa using len.trans hp.len) (stackArg s 0).isLt
    (by change w.mem.readW (W+224#64) 64 = _; rw [r.mem,hp.alen]; simp) (s.gpr .x5).isLt
    (r.mem ▸ hp.saved) (wr ▸ c.tag) tag c.tagWork).mono ?_
  intro z ⟨out,abi,fr⟩
  rw [r.mem] at out fr
  have ct : ctBytes s z = ctBytes s u := by
    apply bytesAt_frame fr _ (Nat.le_of_lt (stackArg s 0).isLt)
    intro q h; obtain rfl := List.mem_singleton.mp h; exact c.dstTag
  rw [hp.j,hp.key] at out
  refine ⟨abi,?_⟩
  change sealed s z z
  rw [sealed,encryptWith_eq,gctr_eq,←hp.cipher,fullTag_eq,ct,out]
  simp only [aadBytes,ctBytes,length_bytesAt]
  rfl

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

-- separate module: the backend registrations share this end-to-end functional proof, checked independently of the trace proof.

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Spec.Gcm VG.Proof.Gcm
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone (tagDirect)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm.AArch64.Stitch (GatherLaws)
variable {wn : Nat} {W : Addr} {s a b u : State}

theorem finish_ok (v : GcmImpl) (c : Inner wn W s) (f : FrontOut wn W s a)
    (e : EncOut wn (s.gpr .x1).toNat (stackArg s 0).toNat (s.gpr .x0) (W+16#64) W s.sp
      (s.gpr .x6) (s.gpr .x7) (inc32 (J s)) (aadHash s) a b)
    (au : AuthOut wn W s b u) (scratch : v.ctr.scratch≤wn-512) :
    WP isa (.seq (.block finPrep) (.seq (tagDirect v.callees) (.block restore))) u
      fun z => GprAbi s z ∧ result s z := by
  have hp := returnPrep c f e au.frame
  have hb := returnPrep (t := b) c f e (Frame.refl _ _)
  refine WP.seq ((finPrep_ok (al := (s.gpr .x5).toNat) (n := (stackArg s 0).toNat) au.env.x19
    (covers_left au.env.perm.w) (by simpa using hp.alen) (by simpa using hp.len) c.lay.hWn).mono ?_)
  rintro w ⟨al,n,r⟩
  have keep : Kept w.gpr w := fun _ _ => rfl
  have rounds := (r.others .x22 (by decide)).trans ((au.kept .x22 (by decide)).trans (e.x22.trans f.input.x22))
  have tag := c.tagData.of_eq (r.rd.trans (au.rd.trans (e.rd.trans f.rd))) (r.wr.trans (au.wr.trans (e.wr.trans f.wr)))
  refine WP.seq ((tag_ok c.lay v (au.env.of_regs r) keep tag c.nr rounds (r.mem ▸ hp.tag) scratch).mono ?_)
  rintro z ⟨env,_,out,fr⟩
  rw [r.mem] at out fr
  apply finishReturn c hp env fr
  change encryptWith _ _ 16 _ _ _ = (_, _)
  rw [encryptWith_eq,gctr_eq,←hp.cipher,fullTag_eq]
  have y := au.hash
  rw [hb.cipher,←hp.cipher] at y
  change bytesAt z.mem _ 16 = toBytes (ghashFrom (ctxH u.mem _) _ _ ^^^ _) at out
  rw [hp.hash,y,hp.j,hp.key,al,n] at out
  simp only [BitVec.ofNat_toNat] at out
  rw [out]
  simp only [aadBytes,ctBytes,length_bytesAt,BitVec.setWidth_eq]

theorem body_ok (v : GcmImpl) (law : VG.Proof.Gcm.AArch64.Pmull.MulKey) (gh : v.calls.pmull=true → GatherLaws)
    (scratch : v.ctr.scratch≤v.calls.pwWn-512) : BodyOk v := by
  intro s W P c pow
  apply front_then_ok
  refine WP.seq ((front_ok v c).mono fun a f => ?_)
  have key := pow.after f.frame f.input.env.sp f.rd f.wr
  refine WP.seq ((encrypt_ok v c.lay f.input key rfl rfl gh scratch).mono fun b ⟨e,_⟩ => ?_)
  apply WP.assoc
  refine WP.seq ((auth_stage v c f e).mono ?_)
  intro u h
  change WP isa (if v.calls.pmull then VG.Impl.AesGcm.AArch64.Contiguous.Standalone.hwReturn
    else VG.Impl.AesGcm.AArch64.Contiguous.Standalone.softReturn v.callees) u _
  split
  · exact hwFinish_ok law c f e h
  · exact finish_ok v c f e h scratch

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone
