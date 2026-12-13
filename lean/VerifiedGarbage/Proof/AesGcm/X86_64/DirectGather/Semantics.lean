module

public import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Post
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.DirectFinish
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.TailPre
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.TailCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.SealFin
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.StreamTo


/-! Connect the first fused call and the key schedule to the final pair of fragment tails. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather Gather.DirectTail Short
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.Gcm.X86_64 (revMask)
open VG.Impl.Gcm.X86_64.Pclmul (poly)
open VG.Spec.Gcm (Block ctxH)

abbrev tailArgs (s : State) : TailArgs :=
  ⟨K s, W s, SP s, Src s, sb s 0, (if 1<Cnt s then sb s 1 else 0), Dst s, sl s 0, L s, (AL s).toNat⟩

namespace Layout
variable {M : CtxMode} {s : State} (h : Layout M s)
include h

theorem ext_apart : ∀ r ∈ changed s, (kR M s).Disjoint r := by
  intro r hr
  simp only [changed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [h.k_w, h.k_d, (h.b_k.sub_left (below_sub (by decide) (by decide))).symm]

theorem desc_apart : ∀ r ∈ changed s, (dsR s).Disjoint r := by
  intro r hr
  simp only [changed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [h.ds_w, h.ds_d, (h.b_ds.sub_left (below_sub (by decide) (by decide))).symm]

theorem slice_apart {i : Nat} (hi : i < Cnt s) : ∀ r ∈ changed s, (⟨sb s i, sl s i⟩ : Region).Disjoint r := by
  have m := slice_mem s hi
  obtain ⟨d, _, w⟩ := h.ls _ m
  intro r hr
  simp only [changed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [w, d, ((h.b_ls _ m).sub_left (below_sub (by decide) (by decide))).symm]

theorem arg_apart : ∀ r ∈ changed s, (argR s).Disjoint r := by
  intro r hr
  simp only [changed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [h.w_a.symm, h.d_a.symm, Offset.disjoint_below _ (by decide)]

theorem tail_pre (g : frontGo false s = true) {t : State} {H : Block}
    (e : Env (K s) (W s+16#64) (W s) (SP s) t) (fr : Frame (changed s) s.mem t.mem)
    (rd : t.rd = s.rd) (wr : t.wr = s.wr)
    (data : t.mem.readW (W s+200#64) 64=Dst s) (len : t.mem.readW (W s+192#64) 64=BitVec.ofNat 64 (L s))
    (al : t.mem.readW (W s+184#64) 64=AL s)
    (x0 : t.xmm .xmm0=revMask) (x1 : t.xmm .xmm1=poly) (h1 : IsH1 H (t.xmm .xmm3))
    (h2 : IsH2 H (t.xmm .xmm3) (t.xmm .xmm6)) : TailPre (tailArgs s) H t := by
  obtain ⟨_, cnt, _, bounded⟩ := front_limits (h.front M.ge) g
  have nz : 0 < Cnt s := by omega
  have fl0 : fl s = sl s 0 := by simp [fl_eq, Nat.ne_of_gt nz]
  rw [fl0] at bounded
  have le := (h.front M.ge).le
  rw [fl0] at le
  have rem (pos : 0 < L s - sl s 0) : 1 < Cnt s ∧ sl s 1 = L s - sl s 0 := by
    have gl := h.glen
    rcases cnt with c | c
    · rw [c, gl_succ, gl_zero, Nat.zero_add] at gl; omega
    · rw [c, gl_succ, gl_succ, gl_zero, Nat.zero_add] at gl; omega
  have lc : L s < 2^64 := BitVec.isLt _
  have src0 := slice_mem s nz
  have sw := h.ls _ src0
  have c := h.oneCtx M.ge
  have ds : Covers [dsR s] (t.rd++t.wr) := by rw [rd, wr, h.rd]; exact covers_of_mem (by simp)
  have sc (i : Nat) (hi : i<Cnt s) : Covers [⟨sb s i,sl s i⟩] (t.rd++t.wr) := by
    rw [rd, wr, h.rd]; exact covers_of_mem (by simp [slice_mem s hi])
  have dsub : (tailArgs s).outR.Sub (dR s) := Offset.sub_base _ (by change 16*(sl s 0/16)+(L s-16*(sl s 0/16)) ≤ L s; omega)
  have ssub : (tailArgs s).firstR.Sub ⟨sb s 0,sl s 0⟩ := Offset.sub_base _ (by change 16*(sl s 0/16)+sl s 0%16 ≤ sl s 0; omega)
  have d0 : (dsR s).Contains (Src s) 8 := by
    simpa using Offset.contains_base (Src s) (k := Cnt s*16) (d := 0) (n := 8) (by omega) (by decide)
  have d8 : (dsR s).Contains (Src s+8#64) 8 := Offset.contains_base _ (d := 8) (by omega) (by decide)
  have d16 (hp : 0<L s-sl s 0) : (dsR s).Contains (Src s+16#64) 8 :=
    Offset.contains_base _ (d := 16) (by have := (rem hp).1; omega) (by decide)
  have sub16 (hp : 0<L s-sl s 0) : (tailArgs s).secondSlot.Sub (dsR s) :=
    Offset.sub_base _ (by have := (rem hp).1; change 16+8 ≤ Cnt s*16; omega)
  have sec (hp : 0<L s-sl s 0) : (tailArgs s).second=sb s 1 := by simp [(rem hp).1]
  refine ⟨e,x0,x1,h1,h2,?_,?_,?_,?_,data,len,?_,lc,le,bounded,?_,?_,?_,?_,?_,?_,
    h.d_w.sub_left dsub,sw.2.2.sub_left ssub,(sw.1.sub_left ssub).sub_right dsub,?_,?_,?_,?_⟩
  · exact fr.readW (r := argR s) (Offset.contains (SP s) (by decide : 8 ≤ 8) (by decide : 8 + 8 ≤ 8 + 48) (by decide)) h.arg_apart (by decide)
  · rw [fr.readW d0 h.desc_apart (by decide)]; simp [sb]
  · rw [fr.readW d8 h.desc_apart (by decide)]; simp [sl]
  · intro hp
    rw [sec hp]
    exact fr.readW (d16 hp) h.desc_apart (by decide)
  · simpa only [tailArgs, ofNat_toNat] using al
  · rw [rd,wr]; exact c.args 0 (by decide)
  · exact Split.covers_pre ds (by change 16 ≤ Cnt s*16; omega)
  · intro hp; exact ds _ _ ⟨_,List.mem_singleton_self _,d16 hp⟩
  · exact Split.covers_off' (sc 0 nz) (by change 16*(sl s 0/16)+sl s 0%16 ≤ sl s 0; omega) (by omega)
  · intro hp
    have ⟨hi, eq⟩ := rem hp
    simp only [TailArgs.secondR,hi,ite_true]
    change Covers [⟨sb s 1,L s-sl s 0⟩] _
    rw [←eq]; exact sc 1 hi
  · rw [wr]; exact Split.covers_off' c.data.wr (by change 16*(sl s 0/16)+(L s-16*(sl s 0/16)) ≤ L s; omega) lc
  · intro hp
    have ⟨hi, eq⟩ := rem hp
    simp only [TailArgs.secondR,hi,ite_true]
    change (⟨sb s 1,L s-sl s 0⟩ : Region).Disjoint _
    rw [←eq]; exact (h.ls _ (slice_mem s hi)).2.2
  · intro hp
    have ⟨hi, eq⟩ := rem hp
    simp only [TailArgs.secondR,hi,ite_true]
    change (⟨sb s 1,L s-sl s 0⟩ : Region).Disjoint _
    rw [←eq]; exact (h.ls _ (slice_mem s hi)).1.sub_right dsub
  · exact fun hp => h.ds_w.sub_left (sub16 hp)
  · exact fun hp => (h.ds_d.sub_left (sub16 hp)).sub_right dsub

theorem whole_frame {u m v : State} (nz : Cnt s ≠ 0) (whole : Layout.WholeDone s u m v) :
    Frame (changed s) s.mem v.mem := by
  obtain ⟨mid, out⟩ := whole
  have lim := (h.front M.ge).le
  have q : sl s 0 ≤ L s := by simpa [fl_eq, nz] using lim
  have w : (⟨W s,2560⟩ : Region) ∈ changed s := List.mem_cons_self ..
  have k : below (SP s) 56 ∈ changed s := by simp [changed]
  have hf := firstMem_frame m.mem (W s) (sb s 0) (Dst s) (L s)
  refine (mid.frame.sub ?_).trans ((hf.sub ?_).trans (out.frame.sub ?_))
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_,w,fun _ a => a⟩
    · exact ⟨_,k,below_sub (by decide) (by decide)⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨_,w,fun _ a => a⟩
  · intro r hr
    simp only [Split.callWr,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl) | rfl
    · exact ⟨_,w,fun a x => Split.st_w a (Split.cb_sub a x)⟩
    · exact ⟨_,w,fun a x => Split.st_w a (Split.y_sub a x)⟩
    · exact ⟨dR s,by simp [changed],Region.sub_prefix (by omega)⟩
    · exact ⟨_,w,Split.sc_w⟩
    · exact ⟨_,k,fun _ a => a⟩

theorem whole_slot {u m v : State} (nz : 0 < Cnt s) (whole : Layout.WholeDone s u m v)
    {d : Nat} (lo : 128 ≤ d) (hi : d+8 ≤ 448) :
    v.mem.readW (W s+BitVec.ofNat 64 d) 64 =
      (firstMem m.mem (W s) (sb s 0) (Dst s) (L s)).readW (W s+BitVec.ofNat 64 d) 64 := by
  have c := h.inputs whole.1 nz
  have b := c.sl_le
  exact whole.2.frame.readW (Region.contains_self _ _) (Split.block_slot_disj c.regions (by omega) lo hi) (by decide)

end Layout
namespace Layout
open VG.Spec.Gcm (blockAt)
open VG.Impl.AesGcm.X86_64.Short (finPowP finKsA)
variable {th : Nat} {s : State} (h : Layout (CtxMode.flaggedT th) s)
include h

theorem key_schedule (hf : ShortFacts) (ht : 16 ≤ th) (g : frontGo false s = true) {u m v : State}
    (whole : WholeDone s u m v) :
    WP isa (.seq (.block finPowP) finKsA) v fun t =>
      TailPre (tailArgs s) (ctxH v.mem (K s)) t ∧
      blockAt t.mem (W s+1024#64) = ciphOf v.mem (K s) (s.gpr .rsi).toNat (blockAt v.mem (W s+16#64)) ∧
      blockAt t.mem (W s+1024#64+16#64) = ciphOf v.mem (K s) (s.gpr .rsi).toNat (blockAt v.mem (Split.cbA (W s))) ∧
      Frame [⟨W s+1024#64,64⟩] v.mem t.mem ∧ t.rd=v.rd ∧ t.wr=v.wr := by
  obtain ⟨_, count, _, _⟩ := front_limits (h.front (CtxMode.flaggedT th).ge) g
  have nz : 0<Cnt s := by omega
  have frame := h.whole_frame (Nat.ne_of_gt nz) whole
  have env := whole.2.env
  have rd : v.rd=s.rd := whole.2.rd.trans whole.1.rd
  have wr : v.wr=s.wr := whole.2.wr.trans whole.1.wr
  have ext := h.ext.keep rd wr frame h.ext_apart
  have pp := ext.ok.2.2.1 (Nat.le_trans ht ext.ok.1) 0 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at pp
  have cov (o : Nat) (hle : o+16≤1032) : InRegions (v.rd++v.wr) (K s+BitVec.ofNat 64 o) 16 :=
    in_off ext.cov hle (show 1032<2^64 by decide)
  obtain ⟨_,data,len,rs⟩ := firstMem_slots m.mem (W s) (sb s 0) (Dst s) (L s)
  have r := (h.whole_slot nz whole (d := 176) (by decide) (by decide)).trans (rs.trans whole.1.rounds.1)
  have d := (h.whole_slot nz whole (d := 200) (by decide) (by decide)).trans data
  have l := (h.whole_slot nz whole (d := 192) (by decide) (by decide)).trans len
  have a := h.whole_slot nz whole (d := 184) (by decide) (by decide)
  have sep (i : Nat) (hi : 192≤i) (bound : i≤224) :
      Mem.Sep (W s+184#64) (64/8) (W s+BitVec.ofNat 64 i) (64/8) :=
    Offset.sep _ (.inl (by omega)) (by decide) (by omega)
  simp only [firstMem,Mem.readW_writeW_sep (sep 192 (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (sep 200 (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (sep 224 (by decide) (by decide)) (by decide)] at a
  refine WP.seq (WP.mono (Fast.finPowP_ok hf v env.r13 (cov 272 (by decide)) (cov 256 (by decide)) pp.2 pp.1)
    fun z ⟨x0,x1,h1,h2,o⟩ => ?_)
  have ez := env.keep (fun r hr => o.gpr r (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide)) o.rd o.wr
  refine WP.mono (finKsA_ksOk z ez (o.mem ▸ r) whole.1.rounds.2) fun t ⟨mask,ks,f,regs,tr,tw,x⟩ => ?_
  have et := ez.keep (fun r hr => regs r (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide)) tr tw
  rw [o.mem] at mask ks f
  have ft : Frame (changed s) s.mem t.mem := frame.trans (f.sub (fun r hr => by
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨_,List.mem_cons_self ..,Lay.wSub (by decide)⟩))
  have slot (i : Nat) (hi : i+8≤1024) :
      t.mem.readW (W s+BitVec.ofNat 64 i) 64=v.mem.readW (W s+BitVec.ofNat 64 i) 64 :=
    f.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr
      subst r
      exact Offset.disjoint _ (.inl hi) (by omega) (by decide)) (by decide)
  refine ⟨h.tail_pre g et ft (tr.trans (o.rd.trans rd)) (tw.trans (o.wr.trans wr))
    ((slot 200 (by decide)).trans d) ((slot 192 (by decide)).trans l) ((slot 184 (by decide)).trans (a.trans whole.1.alen))
    ((x _ (by decide) (by decide) (by decide) (by decide)).trans x0)
    ((x _ (by decide) (by decide) (by decide) (by decide)).trans x1) ?_ ?_,mask,ks,f,tr.trans o.rd,tw.trans o.wr⟩
  · rwa [x .xmm3 (by decide) (by decide) (by decide) (by decide)]
  · rwa [x .xmm3 (by decide) (by decide) (by decide) (by decide), x .xmm6 (by decide) (by decide) (by decide) (by decide)]

end Layout
end VG.Proof.AesGcm.X86_64.DirectGather

end

/-! Relate the ciphertext and authentication state across the first slice and the final two tails. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather Gather.DirectTail Short
open VG.Spec.Gcm (Block ctxH ctxCiph j0 inc32 blockAt gctr toBytes ghash ghashFrom blocks padLen zeros ofBytes)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (xorKs lensBlock padded)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

theorem auth_suffix (H : Block) (a c t : List Byte) (hc : c.length % 16 = 0) (ht : t.length ≤ 16) :
    ghashFrom H (ghashFrom H (ghash H (blocks (a ++ zeros (padLen a.length)))) (blocks c))
      ((if t.length = 0 then [] else [ofBytes (t ++ zeros (16 - t.length))]) ++
        [ofBytes (lensBlock a.length (c.length+t.length))]) =
    ghashFrom H (ghash H (blocks (padded a (c++t)))) [ofBytes (lensBlock a.length (c++t).length)] := by
  have hA : (a ++ zeros (padLen a.length)).length % 16 = 0 := by
    rw [List.length_append, Proof.Gcm.length_zeros]; exact Proof.Gcm.length_pad_mod _
  have hAC : (a ++ zeros (padLen a.length) ++ c).length % 16 = 0 := by rw [List.length_append]; omega
  rw [Proof.Gcm.ghashFrom_append]
  rw [List.length_append]
  apply congrArg (fun y => ghashFrom H y [ofBytes (lensBlock a.length (c.length+t.length))])
  rw [← padded_eq]
  by_cases z : t.length=0
  · have e := List.eq_nil_of_length_eq_zero z
    subst t
    simp only [List.length_nil,ite_true,List.append_nil,Proof.Gcm.ghashFrom_nil,Proof.Gcm.padLen_of_mod hAC]
    change _ = ghash H (blocks (a ++ zeros (padLen a.length) ++ c ++ []))
    rw [List.append_nil, Proof.Gcm.blocks_append hA]
    simp only [ghash, Proof.Gcm.ghashFrom_append]
  · have p : padLen (a ++ zeros (padLen a.length) ++ (c++t)).length = 16 - t.length := by
      simp only [padLen, List.length_append, Proof.Gcm.length_zeros] at hA ⊢
      omega
    simp only [z, ↓reduceIte, p]
    have assoc : a ++ zeros (padLen a.length) ++ (c ++ t) ++ zeros (16-t.length) =
        (a ++ zeros (padLen a.length) ++ c) ++ (t ++ zeros (16-t.length)) := by simp only [List.append_assoc]
    rw [assoc, Proof.Gcm.blocks_append hAC, Proof.Gcm.blocks_single (bs := t ++ zeros (16-t.length)) (by rw [List.length_append,Proof.Gcm.length_zeros]; omega),
      Proof.Gcm.blocks_append hA]
    simp only [ghash, Proof.Gcm.ghashFrom_append]

theorem cipher_suffix (a : TailArgs) (ciph : Block → Block) (icb : Block) (m : Mem)
    (le : a.firstLen ≤ a.len) (bound : a.remaining ≤ 16)
    (key : blockAt m (a.work+1040#64) = ciph (Nat.repeat inc32 (a.firstLen/16) icb)) :
    a.cipherBytes m = xorKs ciph icb a.consumed (a.textBytes m) := by
  have len : (a.textBytes m).length=a.remaining := by
    simp only [TailArgs.textBytes, List.length_append, length_bytesAt, TailArgs.remaining,TailArgs.consumed,TailArgs.secondLen]
    omega
  apply Proof.Gcm.zipWith_eq_xorKs (by rw [length_bytesAt,len])
  intro i hi
  rw [len] at hi
  rw [Proof.Gcm.getD_bytesAt' _ _ hi,Proof.Gcm.bytes_toBytes_blockAt m _ (k := i) (by omega),key,Proof.Gcm.ksByte]
  have d : (a.consumed+i)/16=a.firstLen/16 := by change (16*(a.firstLen/16)+i)/16=_; omega
  have r : (a.consumed+i)%16=i := by change (16*(a.firstLen/16)+i)%16=_; omega
  rw [d,r]

theorem first_slots_frame (m : Mem) (W S D : Addr) (n : Nat) :
    Frame [⟨W+192#64,40⟩] m (firstMem m W S D n) := by
  have slot (d : Nat) (lo : 192≤d) (hi : d+8≤232) :
      (⟨W+192#64,40⟩ : Region).Contains (W+BitVec.ofNat 64 d) 8 :=
    Offset.contains W lo hi (by omega)
  exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) S (slot 224 (by decide) (by decide))).writeW
    (List.mem_singleton_self _) D (slot 200 (by decide) (by decide))).writeW (List.mem_singleton_self _)
    (BitVec.ofNat 64 n) (slot 192 (by decide) (by decide))

theorem first_block {m : Mem} {W S D : Addr} {n d : Nat} (hi : d+16≤192) :
    blockAt (firstMem m W S D n) (W+BitVec.ofNat 64 d)=blockAt m (W+BitVec.ofNat 64 d) :=
  blockAt_frame (first_slots_frame m W S D n) (fun r hr => by
    simp only [List.mem_singleton] at hr
    subst r; exact Offset.disjoint W (.inl hi) (by omega) (by decide))

namespace Layout
variable {M : CtxMode} {s : State} (h : Layout M s)
include h

theorem ctx_framed {m : Mem} (fr : Frame (changed s) s.mem m) {R : Nat} (le : R≤14) :
    ctxH m (K s)=ctxH s.mem (K s) ∧ ctxCiph m (K s) R=ctxCiph s.mem (K s) R := by
  have read {p : Addr} {n : Nat} (sub : (⟨p,n⟩ : Region).Sub ⟨K s,256⟩) (bound : n≤256) :
      bytesAt m p n=bytesAt s.mem p n := bytesAt_frame fr (fun r hr =>
        (h.ext_apart r hr).sub_left (fun a hit => Region.sub_prefix M.ge a (sub a hit))) (by omega)
  constructor
  · rw [ctxH_eq,ctxH_eq,blockAt,blockAt,read (Lay.ctxSub (by decide)) (by decide)]
  · simp only [ctxCiph]
    rw [read (Region.sub_prefix (by omega)) (by omega)]

theorem prefix_text {m : Mem} (fr : Frame (changed s) s.mem m) (cnt : Cnt s=1 ∨ Cnt s=2) :
    pt s (Cnt s)=bytesAt m (sb s 0) (tailArgs s).consumed ++ (tailArgs s).textBytes m := by
  have nz : 0<Cnt s := by omega
  have split : (tailArgs s).consumed + sl s 0%16=sl s 0 := by
    change 16*(sl s 0/16)+sl s 0%16=_; omega
  have first := bytesAt_frame fr (h.slice_apart nz) (Nat.le_of_lt (BitVec.isLt _))
  change bytesAt m (sb s 0) (sl s 0)=_ at first
  have b := bytesAt_add m (sb s 0) (tailArgs s).consumed (sl s 0%16)
  rw [split,first] at b
  have z : pt s 0=[] := rfl
  have gl := h.glen
  simp only [TailArgs.textBytes,tailArgs,TailArgs.tail1,TailArgs.secondLen] at b ⊢
  rw [←List.append_assoc,←b]
  rcases cnt with one|two
  · rw [one,pt_succ,z,List.nil_append]
    rw [one,gl_succ,gl_zero,Nat.zero_add] at gl
    simp [←gl,bytesAt]
  · rw [two,pt_succ,pt_succ,z,List.nil_append]
    rw [two,gl_succ,gl_succ,gl_zero,Nat.zero_add] at gl
    have second := bytesAt_frame fr (h.slice_apart (show 1<Cnt s by omega)) (Nat.le_of_lt (BitVec.isLt _))
    change bytesAt m (sb s 1) (sl s 1)=_ at second
    simp only [show (1:Nat)<2 by decide,ite_true]
    rw [show L s-sl s 0=sl s 1 by omega,second]

abbrev qSrc (s : State) := bytesAt s.mem (sb s 0) (tailArgs s).consumed
abbrev qDst (s v : State) := bytesAt v.mem (Dst s) (tailArgs s).consumed
abbrev qIv (s : State) := bytesAt s.mem (Nn s) 12
abbrev qAad (s : State) := bytesAt s.mem (Ad s) (AL s).toNat
abbrev qH (s : State) := ctxH s.mem (K s)
abbrev qCiph (s : State) := ctxCiph s.mem (K s) (s.gpr .rsi).toNat
abbrev qJ (s : State) := j0 (qH s) (qIv s)

theorem whole_summary {u m v : State} (nz : 0<Cnt s) (whole : WholeDone s u m v) :
    qDst s v = xorKs (qCiph s) (inc32 (qJ s)) 0 (qSrc s) ∧
    blockAt v.mem (Split.cbA (W s)) = Nat.repeat inc32 (sl s 0/16) (inc32 (qJ s)) ∧
    blockAt v.mem (Split.yA (W s)) = ghashFrom (qH s)
      (ghash (qH s) (blocks (qAad s ++ zeros (padLen (qAad s).length)))) (blocks (qDst s v)) ∧
    blockAt v.mem (W s+16#64) = qJ s ∧ SavedAt v.mem (W s) s := by
  obtain ⟨mid,out⟩ := whole
  let m' := firstMem m.mem (W s) (sb s 0) (Dst s) (L s)
  have f₀ : Frame (changed s) s.mem m.mem := mid.frame.sub (fun r hr => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨_,List.mem_cons_self ..,fun _ hit => hit⟩
    · exact ⟨below (SP s) 56,by simp [changed],below_sub (by decide) (by decide)⟩)
  have f₁ := first_slots_frame m.mem (W s) (sb s 0) (Dst s) (L s)
  have f : Frame (changed s) s.mem m' := f₀.trans (f₁.sub (fun r hr => by
    simp only [List.mem_singleton] at hr
    subst r; exact ⟨_,List.mem_cons_self ..,Lay.wSub (by decide)⟩))
  have le : (s.gpr .rsi).toNat≤14 := by omega_using [h.rounds]
  obtain ⟨hh,hc⟩ := h.ctx_framed f le
  have cb : blockAt m' (Split.cbA (W s))=inc32 (qJ s) := by
    have b := mid.cb; simp only [add_ofNat_ofNat] at b
    simpa only [Split.cbA,add_ofNat_ofNat] using (first_block (m:=m.mem) (S:=sb s 0) (D:=Dst s) (n:=L s) (d:=64) (by decide)).trans b
  have y : blockAt m' (Split.yA (W s))=ghash (qH s) (blocks (qAad s ++ zeros (padLen (qAad s).length))) := by
    have b := mid.abs.whole_eq (by rw [List.length_append,Proof.Gcm.length_zeros]; exact Proof.Gcm.length_pad_mod _)
    simp only [add_ofNat_ofNat] at b
    simpa only [Split.yA,add_ofNat_ofNat] using (first_block (m:=m.mem) (S:=sb s 0) (D:=Dst s) (n:=L s) (d:=32) (by decide)).trans b
  have cnt : sl s 0≤L s := (h.inputs mid nz).sl_le
  have leBytes : (tailArgs s).consumed≤sl s 0 := Nat.mul_div_le ..
  have src := bytesAt_frame (p:=sb s 0) (n:=(tailArgs s).consumed) f
    (fun r hr => (h.slice_apart nz r hr).sub_left (Region.sub_prefix leBytes)) (by omega_using [leBytes,show sl s 0<2^64 from BitVec.isLt _])
  have c := (Proof.Gcm.ctr_wholeTo (m:=m') (m':=v.mem) (cb:=Split.cbA (W s)) (ks:=W s) (sp:=sb s 0) (dp:=Dst s)
    (ciph:=ctxCiph m' (K s) (s.gpr .rsi).toNat) (icb:=blockAt m' (Split.cbA (W s))) (n:=0) (nb:=sl s 0/16)
    ⟨rfl,fun h => (h rfl).elim⟩ rfl out.blocks out.ctr).1
  have ctr := out.ctr
  change blockAt v.mem _=Nat.repeat inc32 _ (blockAt m' _) at ctr
  have hash := out.y
  change blockAt v.mem _=ghashFrom (ctxH m' _) (blockAt m' _) _ at hash
  rw [hc,cb] at c
  change qDst s v=xorKs (qCiph s) _ 0 (bytesAt m' _ (tailArgs s).consumed) at c
  rw [src] at c
  rw [hh,y,Proof.Gcm.blocksAt_eq] at hash
  rw [cb] at ctr
  have apart {d n : Nat} (range : d+n≤32 ∨ (128≤d ∧ d+n≤192)) :
      ∀ r ∈ Split.callWr (W s) (Dst s) (sl s 0/16) ++ [below (SP s) 56],
      (⟨W s+BitVec.ofNat 64 d,n⟩ : Region).Disjoint r := by
    intro r hr
    have sub : (⟨W s+BitVec.ofNat 64 d,n⟩ : Region).Sub ⟨W s,2560⟩ := Lay.wSub (by omega)
    simp only [Split.callWr,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,add_ofNat_ofNat] at hr
    rcases hr with (rfl|rfl|rfl|rfl)|rfl
    · exact Offset.disjoint _ (by omega) (by omega) (by decide)
    · exact Offset.disjoint _ (by omega) (by omega) (by decide)
    · exact (h.d_w.symm.sub_left sub).sub_right (Region.sub_prefix (by change sl s 0/16*16≤L s; omega))
    · exact Offset.disjoint _ (.inl (by omega)) (by omega) (by decide)
    · exact ((h.b_w.sub_left (below_sub (by decide) (by decide))).symm).sub_left sub
  refine ⟨c,ctr,hash,(blockAt_frame out.frame (apart (d:=16) (n:=16) (.inl (by decide)))).trans
    ((first_block (d:=16) (by decide)).trans mid.j0),?_⟩
  apply SavedAt.frame (mid.saved.frame f₁ (fun r hr => by
    simp only [List.mem_singleton] at hr
    subst r; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide))) out.frame
  exact apart (.inr ⟨by decide,by decide⟩)

end Layout
end VG.Proof.AesGcm.X86_64.DirectGather
