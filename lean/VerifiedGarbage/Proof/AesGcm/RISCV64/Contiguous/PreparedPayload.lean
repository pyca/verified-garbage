module

public import VerifiedGarbage.Proof.AesGcm.RISCV64.Contiguous.PreparedAuth
public import VerifiedGarbage.Proof.AesGcm.RISCV64.Contiguous.PayloadCT
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Impl.AesGcm.RISCV64.Contiguous

/-! # A single authentication pass for either layout and both tag finishing paths -/

public section
namespace VG.Proof.AesGcm.RISCV64.Contiguous
open VG VG.RISCV64 VG.Impl.AesGcm.RISCV64 VG.Impl.AesGcm.RISCV64.Contiguous VG.Impl.Gcm.RISCV64.Prepared
open VG.Proof.Gather.RISCV64 (Eq2 TT rel_seq rel_taint)

private theorem envTaint {V : Reg → BitVec 64} {sp : Addr} {c : Prog isa} (rs : List Reg)
    (pub : ∀ r∈rs,r∈frozen) {hint : VG.Taint.Hint taint.T}
    (check : (taint.check (Taint.ofRegs rs) c hint).isSome=true) : CT (Env V sp) c :=
  CT.taint rs (fun _ _ a b => ⟨a.sp.trans b.sp.symm,fun r hr => (a.fr r (pub r hr)).trans (b.fr r (pub r hr)).symm⟩) check

private theorem tagFinish_ct {V : Reg → BitVec 64} {sp bk : Addr} {tail : Prog isa} {X : State → Prop}
    (Xp : KeepsX V sp X) (L : Lay (V .s2) (V .s1) (V .s0)) (last : CT (fun s => Env V sp s ∧ X s) tail) :
    CT (fun s => AuthEnv V sp bk s ∧ X s)
      (.seq (.block [mov .s4 .s10,mov .s6 .s11]) (.seq (lensWith preparedInvocation 16) tail)) := by
  refine CT.seq (J:=fun s => AuthEnv V sp bk s ∧ X s)
    ((envTaint [.s10,.s11] (by decide) (by taint_decide)).mono fun s v => v.1.1) (fun s ⟨⟨e,q⟩,x⟩ => ?_) ?_
  · refine Steps.wp_mv fun v a => Steps.wp_mv fun u b => WP.block_nil ?_
    have kt : Keeps s u := ⟨b.mem.trans a.mem,b.rd.trans a.rd,b.wr.trans a.wr,b.sp.trans a.sp⟩
    exact ⟨⟨e.keep (fun r hr => (b.other _ (by revert r;decide)).trans (a.other _ (by revert r;decide)))
      kt.sp kt.rd kt.wr,q.kept kt⟩,Xp.kept x kt⟩
  refine CT.seq (J:=fun s => Env V sp s ∧ X s)
    (CT.mono (I:=AuthEnv V sp bk) (preparedCT fun _ _ ⟨e,q⟩ ⟨j,k⟩ => preparedLens_rel (.inr rfl) ⟨V,rfl,rfl,rfl,e⟩
      ⟨V,rfl,rfl,rfl,j⟩ q.temp_nonce k.temp_nonce) fun _ h => h.1)
    (fun s ⟨⟨e,q⟩,x⟩ => WP.mono (WP.with_rdwr (lens_ok_with L (.inr rfl) e rfl q.temp_nonce.action))
      fun _ ⟨h,rd,wr,stack⟩ => ⟨h.1,Xp _ _ x ⟨rd,wr,stack⟩ (h.2.2.2.2.sub t16_j0)⟩) last

private theorem authenticatePrepared {V : Reg → BitVec 64} {sp bk D : Addr} {s t : State} {tail : Prog isa}
    {X : State → Prop} (Xp : KeepsX V sp X)
    (L : Lay (V .s2) (V .s1) (V .s0)) (a : Env V sp s) (b : Env V sp t)
    (ds : DataOk (V .s1) (V .s0) s D (V .s11).toNat) (dt : DataOk (V .s1) (V .s0) t D (V .s11).toNat)
    (ss : s.mem.readW (V .s0+BitVec.ofNat 64 dataO) 64=D) (st : t.mem.readW (V .s0+BitVec.ofNat 64 dataO) 64=D)
    (p : nonceScope V sp bk s) (q : nonceScope V sp bk t) (xs : X s) (xt : X t)
    (last : CT (fun s => AuthEnv V sp bk s ∧ X s) tail) :
    RelCT isa (Eq2 s t) (.seq (.block dataArgs) (.seq (absorbWith preparedInvocation 16)
      (.seq (.block [.logicImm .and .s6 .s11 15]) (.seq (flushWith preparedInvocation 16) tail)))) TT := by
  have args {u : State} (e : Env V sp u) (rd : DataOk (V .s1) (V .s0) u D (V .s11).toNat)
      (slot : u.mem.readW (V .s0+BitVec.ofNat 64 dataO) 64=D) (sc : nonceScope V sp bk u) (x : X u) :
      WP isa (.block dataArgs) u fun v => AuthIn V sp bk D .s11 v ∧ X v := by
    refine WP.mono (dataArgs_ok e L.wal slot) fun v ⟨r4,r5,r6,regs,k⟩ =>
      ⟨⟨⟨_,?_,r4,r5,r6,rd.of_eq k.rd k.wr k.sp,rfl⟩,sc.kept k⟩,Xp.kept x k⟩
    exact e.keep (fun r hr => regs r (by revert r;decide) (by revert r;decide) (by revert r;decide)) k.sp k.rd k.wr
  have fin : CT (fun s => AuthRem V sp bk .s11 s ∧ X s) (.seq (flushWith preparedInvocation 16) tail) :=
    CT.seq ((preparedFlush_ct L).mono fun _ h => h.1) (fun _ h => preparedFlush_wp Xp L h.1 h.2) last
  have auth := preparedAuth_ct (D:=D) Xp L (.inr rfl) fin
  refine rel_seq (rel_taint [.s0] (a.sp.trans b.sp.symm) (fun r hr =>
    by obtain rfl := List.mem_singleton.mp hr;rw [a.s0,b.s0]) (by taint_decide))
    (args a ds ss p xs) (args b dt st q xt) fun u v eu ev =>
      RelCT.mono auth (fun x y ⟨hx,hy⟩ => by subst x y;exact ⟨eu,ev⟩) (fun _ _ _ => trivial)

/-- The round keys bitsliced in the buffer at `V s7`, which no step of the
authentication writes. -/
private abbrev BkAt (V : Reg → BitVec 64) (sp : Addr) (R : Nat) (S D : Addr) (n : Nat) (s : State) : Prop :=
  BkIn (V .s7) (V .s2) (V .s1) (V .s0) sp R s.mem S D n s

private theorem bkAt_keeps {V : Reg → BitVec 64} {sp : Addr} {R : Nat} {S D : Addr} {n : Nat}
    (L : Lay (V .s2) (V .s1) (V .s0)) (hk : StkOk (V .s2) (V .s1) (V .s0) sp) (hR : R = 10 ∨ R = 12 ∨ R = 14) :
    KeepsX V sp (BkAt V sp R S D n) := fun _ _ b k f =>
  b.frame hR f (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact b.st
      · exact b.w.sub_right (Lay.wSub (by decide))
      · exact b.w.sub_right (Lay.wSub (by decide))
      · exact b.sk)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact L.cs
      · exact L.cw'.sub_right (Lay.wSub (by decide))
      · exact L.cw'.sub_right (Lay.wSub (by decide))
      · exact hk.c) k.rd k.wr

/-- The tag's copy and the call of `vg_aes_ctr32_bs` on it, by the callee's contract. -/
private theorem tagCallBs_ct {V : Reg → BitVec 64} {sp : Addr} {R : Nat} {S D : Addr} {n : Nat}
    (L : Lay (V .s2) (V .s1) (V .s0)) (h28 : V .s3 = BitVec.ofNat 64 R) (hR : R = 10 ∨ R = 12 ∨ R = 14) :
    CT (fun s => Env V sp s ∧ BkAt V sp R S D n s) (.seq (.block (tagArgsB true 0)) (ctrCallB true)) := by
  let J : State → Prop := fun s => Env V sp s ∧ s.gpr .a0 = V .s7 ∧ s.gpr .a1 = BitVec.ofNat 64 R ∧
    s.gpr .a2 = V .s1 ∧ s.gpr .a3 = V .s0 + BitVec.ofNat 64 0 ∧ s.gpr .a4 = BitVec.ofNat 64 1 ∧
    s.gpr .a5 = V .s0 + BitVec.ofNat 64 512 ∧ BkAt V sp R S D n s
  refine CT.seq (J:=J) ((envTaint [.s0,.s1,.s3,.s7] (by decide) (by taint_decide)).mono fun _ h => h.1)
    (fun s ⟨he,hb⟩ => ?_) ?_
  · refine WP.mono (tagArgsB_ok (bs:=true) L (o:=0) (.inl rfl) he)
      fun s' ⟨hm,a3,a4,a5,a6,a7,a8,hg,hk⟩ => ⟨he.keep (fun r hr => hg r (by revert r; decide)
        (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r; decide)
        (by revert r; decide) (by revert r; decide)) hk.sp hk.rd hk.wr,a3,by rw [a4,h28],a5,a6,a7,a8,
        hb.tagArgs L (.inl rfl) hR hm hk.rd hk.wr⟩
  · exact ctrBs_rel fun s₁ s₂ ⟨⟨e₁,a3,a4,a5,a6,a7,a8,k₁⟩,⟨e₂,b3,b4,b5,b6,b7,b8,k₂⟩⟩ =>
      ⟨_,_,_,_,_,_,_,ctrTagBs_mk L (.inl rfl) e₁ a3 a4 a5 a6 a7 a8 hR k₁,
        ctrTagBs_mk L (.inl rfl) e₂ b3 b4 b5 b6 b7 b8 hR k₂,e₁.sp.trans e₂.sp.symm⟩

abbrev payloadScope (V : Reg → BitVec 64) (sp bk D : Addr) :=
  HashScope (V .s2+BitVec.ofNat 64 240) bk (sealWrites (V .s1) (V .s0) D sp (V .s11).toNat)

theorem preparedShort_rel {V : Reg → BitVec 64} {sp bk X D : Addr} {R : Nat} {ha hb : Spec.Gcm.Block}
    {a b : List Byte} {s t : State} (L : Lay (V .s2) (V .s1) (V .s0))
    (p : PayloadIn V sp X D R ha a s) (q : PayloadIn V sp X D R hb b t) (small : (V .s11).toNat≤240)
    (ps : payloadScope V sp bk D s) (qs : payloadScope V sp bk D t) :
    RelCT isa (Eq2 s t) (shortPayloadWith preparedInvocation) TT := by
  have run {v : State} {H : Spec.Gcm.Block} {aad : List Byte} (h : PayloadIn V sp X D R H aad v) :=
    maskData_wp h.env L h.src h.dst (n := (V .s11).toNat) (by simpa using h.len) small h.read h.write h.buffers h.roundsReg h.rounds h.keys
  apply RelCT.assoc
  refine rel_seq (maskData_rel L p q small) (run p) (run q)
    fun u v ⟨eu,ku,fu,_,_⟩ ⟨ev,kv,fv,_,_⟩ => authenticatePrepared KeepsX.true L eu ev
      (p.write.ok.of_eq ku.rd ku.wr ku.sp) (q.write.ok.of_eq kv.rd kv.wr kv.sp)
      ((data_slot L p.write fu).trans p.slot) ((data_slot L q.write fv).trans q.slot)
      ((ps.after ku (fu.sub data_sealSub)).narrow j0_sealSub)
      ((qs.after kv (fv.sub data_sealSub)).narrow j0_sealSub) trivial trivial ?_
  exact tagFinish_ct KeepsX.true L ((envTaint [.s0,.s1] (by decide) (by taint_decide)).mono fun _ h => h.1)

theorem preparedLong_rel {V : Reg → BitVec 64} {sp bk X D : Addr} {R : Nat} {ha hb : Spec.Gcm.Block}
    {a b : List Byte} {s t : State} (L : Lay (V .s2) (V .s1) (V .s0))
    (p : PayloadIn V sp X D R ha a s) (q : PayloadIn V sp X D R hb b t)
    (ps : payloadScope V sp bk D s) (qs : payloadScope V sp bk D t) :
    RelCT isa (Eq2 s t) (longPayloadWith preparedInvocation) TT := by
  have ss {v : State} {H : Spec.Gcm.Block} {aad : List Byte} (h : PayloadIn V sp X D R H aad v) :
      CrMB true true (V .s7) (V .s2) (V .s1) (V .s0) sp R X D (V .s11).toNat 0 0 v :=
    ⟨V,_,0,v.mem,rfl,rfl,rfl,rfl,h.start,fun _ => ⟨rfl,h.keys⟩⟩
  have rc : RelCT isa (Eq2 s t) (.seq (cryptWholeB true true) (cryptTailB true true)) TT :=
    RelCT.mono (longCtr_ct L) (fun x y ⟨hx,hy⟩ => by subst x y;exact ⟨ss p,ss q⟩) (fun _ _ _ => trivial)
  apply RelCT.assoc
  refine rel_seq rc (p.crypt L) (q.crypt L) fun u v ⟨ou,ru,wu⟩ ⟨ov,rv,wv⟩ => ?_
  have su := ou.env.sp.trans p.env.sp.symm
  have sv := ov.env.sp.trans q.env.sp.symm
  have Kp := bkAt_keeps (S:=X) (D:=D) (n:=(V .s11).toNat) L p.env.stk' p.rounds
  refine authenticatePrepared Kp L ou.env ov.env (p.write.ok.of_eq ru wu su) (q.write.ok.of_eq rv wv sv)
    ((slot_keep ou.frame (slot_crFrame L p.write (by decide))).trans p.slot)
    ((slot_keep ov.frame (slot_crFrame L q.write (by decide))).trans q.slot)
    ((ps.after ⟨ru,wu,su⟩ (ou.frame.sub crypt_sealSub)).narrow j0_sealSub)
    ((qs.after ⟨rv,wv,sv⟩ (ov.frame.sub crypt_sealSub)).narrow j0_sealSub)
    (p.keys.frame p.rounds ou.frame p.keys.crFrame (ctx_crFrame L p.write) ru wu)
    (q.keys.frame q.rounds ov.frame q.keys.crFrame (ctx_crFrame L q.write) rv wv) ?_
  exact tagFinish_ct Kp L (tagCallBs_ct L p.roundsReg p.rounds)

end VG.Proof.AesGcm.RISCV64.Contiguous
