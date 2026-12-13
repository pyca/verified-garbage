module

public import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather
public import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather.Medium
public import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.FinishCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.FinishSpec
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.LeafCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumStart
public import VerifiedGarbage.Proof.AesGcm.AArch64.Env
public import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.Fn
public import VerifiedGarbage.Proof.AesGcm.AArch64.Save
public import VerifiedGarbage.Proof.Gcm.AArch64.Ghash
public import VerifiedGarbage.Proof.Gcm.Clmul.Ops
public import VerifiedGarbage.Proof.Gcm.Compose
public import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.AesCcm.BytesAt
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Run
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortSeal
import VerifiedGarbage.Proof.AesGcm.ScratchGather
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Cmac.Stream
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.Groups
import VerifiedGarbage.Proof.Gcm.Short
import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather.Medium
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase

/-! ## AesGcm.AArch64.DirectGather.MediumFinish -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64.DirectGather VG.Proof.AesGcm.AArch64.Gather
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxH ctxCiph inc32 j0 gctr blockAt blocksAt ghashFrom padLen zeros toBytes)

theorem writeFlag_twice (s : State) (a b : Addr) :
    (s.write .x .x11 a).write .x .x11 b = s.write .x .x11 b := by
  simp [State.write]
  funext r
  by_cases eq : r = .x11 <;> simp [eq]

abbrev groupFlag (s : State) (n : Nat) := (s.gpr .x26 - BitVec.ofNat 64 n) >>> 63

/-- Both the CTR lane count and the initial GHASH group are selected by the
same public-length test. Only x11 changes before entering the selected arm. -/
theorem chooseGroup_ok {s : State} {n : Nat} (cut : n=113 ∨ n=129 ∨ n=161 ∨ n=193)
    {yes no : Prog isa} {Q : State → Prop}
    (yesOk : groupFlag s n ≠ 0 → WP isa yes (s.write .x .x11 (groupFlag s n)) Q)
    (noOk : ¬ groupFlag s n ≠ 0 → WP isa no (s.write .x .x11 (groupFlag s n)) Q) :
    WP isa (Medium.chooseGroup n yes no) s Q := by
  let d := s.gpr .x26 - BitVec.ofNat 64 n
  let u := (s.write .x .x11 d).write .x .x11 (groupFlag s n)
  apply WP.seq
  refine WP.of_runBlock ⟨u,?_,?_⟩
  · rcases cut with rfl|rfl|rfl|rfl <;> arun []
  · by_cases hit : groupFlag s n ≠ 0
    · apply WP.ite _ (show isa.eval (.nonzero .x .x11) u = some true from by
        change some (!(groupFlag s n == (0:Addr))) = _; simpa using hit)
      · intro _; simpa only [u,writeFlag_twice] using yesOk hit
      · intro e; cases e
    · apply WP.ite _ (show isa.eval (.nonzero .x .x11) u = some false from by
        change some (!(groupFlag s n == (0:Addr))) = _; simp; exact Classical.byContradiction hit)
      · intro e; cases e
      · intro _; simpa only [u,writeFlag_twice] using noOk hit

theorem mediumLengths_ok {W : Addr} {al n : Nat} (s : State) (h19 : s.gpr .x19 = W) (hr : Covers [⟨W, 752⟩] s.wr)
    (h24 : s.gpr .x24 = BitVec.ofNat 64 al) (h26 : s.gpr .x26 = BitVec.ofNat 64 n)
    (hal' : al < 2 ^ 64) (hn : n < 2 ^ 64) :
    WP isa (.block Medium.lengths) s fun s' =>
      Spec.Aes.bytesAt s'.mem (W + BitVec.ofNat 64 720) 16 = Proof.Gcm.lensBlock al n ∧
      Frame [⟨W + BitVec.ofNat 64 720, 16⟩] s.mem s'.mem ∧
      Others [.x9, .x10] s s' ∧ s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.v = s.v :=
  Stitch.lengthsAt_ok (offset := 720) s h19 hr h24 h26 hal' hn (by decide) (by decide) (by decide)

open VG.Proof.Gcm.AArch64.Pmull (ext8 ext8_ext8 rev64b_rev64b rev64b_read blockAt_store exec_rev64b exec_ldrq
  exec_eor exec_strq)

/-- Combine the authenticated polynomial with the encrypted initial counter and
write the resulting tag to the output pointer passed on the caller's stack. -/
theorem mediumTag_ok {tagOff : Nat} (off : tagOff = 760 ∨ tagOff = 768) (s : State) (W T : Addr) (g : Spec.Gcm.Block)
    (hw : s.gpr .x19 = W) (hY : s.v .v16 = VRevOp.eval .rev64b (ext8 g g))
    (hmask : InRegions (s.rd ++ s.wr) (W+224#64) 16)
    (hptr : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 tagOff) 8)
    (ht : s.mem.readW (s.sp + BitVec.ofNat 64 tagOff) 64 = T) (hout : InRegions s.wr T 16) :
    WP isa (.block (Medium.tagOut tagOff)) s fun t =>
      Spec.Gcm.blockAt t.mem T = g ^^^ Spec.Gcm.blockAt s.mem (W+224#64) ∧
      Frame [⟨T,16⟩] s.mem t.mem ∧ t.gpr .x19 = W ∧ t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr :=
  writeTag_ok (maskOff := 224) (argOff := tagOff) (by decide) (by rcases off with rfl|rfl <;> decide) (by rcases off with rfl|rfl <;> decide) s W T g hw hY hmask hptr ht hout

open VG.Impl.AesGcm.AArch64 (ptr imm)
open VG.Proof.Gcm.AArch64 (hR dR yR nb)
open VG.Spec.Gcm (blockAt blocksAt ghashFrom)

abbrev Hash16Ok := ∀ (s : State), nb s = 16 →
    Covers ([hR s,Proof.Gcm.AArch64.dR s]++[yR s]) (s.rd++s.wr) → Covers [yR s] s.wr → (yR s).Disjoint (Proof.Gcm.AArch64.dR s) →
    WP isa (.block Medium.hash16) s fun t =>
      let y := ghashFrom (VG.Proof.Gcm.AArch64.H₀ s) (VG.Proof.Gcm.AArch64.Y₀ s)
        (blocksAt s.mem (VG.Proof.Gcm.AArch64.dp s) 16)
      t.v .v16 = VRevOp.eval .rev64b (ext8 y y) ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .x19 = s.gpr .x19

/-- Size-dependent ranges of known zero GHASH input before the first AAD block. -/
structure TrimZeros (s : State) (addr : Addr) : Prop where
  bounded : (s.gpr .x26).toNat ≤ 224
  blocks : ∀ k, k ≤ 14 - ((s.gpr .x26).toNat + 15) / 16 + (if s.gpr .x24 = 0 then 1 else 0) →
    blocksAt s.mem addr k = List.replicate k 0

abbrev Hash16WithOk := ∀ (s : State), nb s = 16 →
    TrimZeros s (VG.Proof.Gcm.AArch64.dp s) → VG.Proof.Gcm.AArch64.Y₀ s = 0 →
    Covers ([hR s,Proof.Gcm.AArch64.dR s,⟨s.gpr .x5,128⟩]++[yR s]) (s.rd++s.wr) → Covers [yR s] s.wr → (yR s).Disjoint (Proof.Gcm.AArch64.dR s) →
    Proof.Gcm.Powers8Repr s.mem (s.gpr .x5) (VG.Proof.Gcm.AArch64.H₀ s) →
    WP isa Medium.hashTrimmed s fun t =>
      let y := ghashFrom (VG.Proof.Gcm.AArch64.H₀ s) (VG.Proof.Gcm.AArch64.Y₀ s)
        (blocksAt s.mem (VG.Proof.Gcm.AArch64.dp s) 16)
      t.v .v16 = VRevOp.eval .rev64b (ext8 y y) ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .x19 = s.gpr .x19

abbrev MediumCoreOk (cached : Bool) : Prop := if cached then Hash16WithOk else Hash16Ok

abbrev hashProgram (cached : Bool) : Prog isa := if cached then Medium.hashTrimmed else .block Medium.hash16

abbrev hashWithArgs (cached : Bool) : Prog isa := .seq (.block Medium.hashArgs) (hashProgram cached)

theorem mediumHashWith_ok {cached : Bool} (hash : MediumCoreOk cached) (s : State) (W K : Addr) (h19 : s.gpr .x19 = W)
    (h21 : s.gpr .x21 = K) (hw : Covers [⟨W,752⟩] s.wr)
    (hk : Covers [⟨K+240#64,16⟩] (s.rd ++ s.wr)) (hy : blockAt s.mem (W+736#64) = 0)
    (powers : cached = true → ShortPowers s W K Medium.work)
    (trim : cached = true → TrimZeros s (W+480#64)) :
    WP isa (hashWithArgs cached) s fun t =>
      let y := ghashFrom (blockAt s.mem (K+240#64)) 0 (blocksAt s.mem (W+480#64) 16)
      t.v .v16 = VRevOp.eval .rev64b (ext8 y y) ∧ t.mem = s.mem ∧ t.gpr .x19 = W ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.seq
  obtain ⟨u,run,k,d,y,n,mem,reg,x5,x24,x26,sp,rd,wr⟩ : ∃ u, runBlock isa Medium.hashArgs s = some u ∧
      u.gpr .x0 = K+240#64 ∧ u.gpr .x2 = W+480#64 ∧ u.gpr .x1 = W+736#64 ∧
      u.gpr .x3 = 16#64 ∧ u.mem = s.mem ∧ u.gpr .x19 = W ∧ u.gpr .x5 = s.gpr .x5 ∧ u.gpr .x24 = s.gpr .x24 ∧ u.gpr .x26 = s.gpr .x26 ∧ u.sp = s.sp ∧ u.rd = s.rd ∧ u.wr = s.wr := by
    refine ⟨_,by arun [Medium.hashArgs,Medium.authO,ptr,imm],?_⟩
    simp [gpr_write,h19,h21,mem_write,sp_write,rd_write,wr_write]
  refine WP.of_runBlock ⟨u,run,?_⟩
  have hn : nb u = 16 := by unfold nb; rw [n]; rfl
  have hr : hR u = ⟨K+240#64,16⟩ := congrArg (fun b => Region.mk b 16) k
  have yr : yR u = ⟨W+736#64,16⟩ := congrArg (fun b => Region.mk b 16) y
  have dr : Proof.Gcm.AArch64.dR u = ⟨W+480#64,256⟩ := by
    change Region.mk _ (16*nb u) = _; rw [hn]; exact congrArg (fun b => Region.mk b 256) d
  have yc : Covers [yR u] u.wr := by rw [yr,wr]; exact covers_off hw (by decide) (by decide)
  have dc : Covers [Proof.Gcm.AArch64.dR u] u.wr := by rw [dr,wr]; exact covers_off hw (by decide) (by decide)
  have hc : Covers [hR u] (u.rd++u.wr) := by rwa [hr,rd,wr]
  have sep : (yR u).Disjoint (Proof.Gcm.AArch64.dR u) := by rw [yr,dr]; exact Offset.disjoint W (.inr (by decide)) (by decide) (by decide)
  have folded : WP isa (hashProgram cached) u fun t =>
      let val := ghashFrom (VG.Proof.Gcm.AArch64.H₀ u) (VG.Proof.Gcm.AArch64.Y₀ u)
        (blocksAt u.mem (VG.Proof.Gcm.AArch64.dp u) 16)
      t.v .v16 = VRevOp.eval .rev64b (ext8 val val) ∧ t.mem = u.mem ∧
      t.sp = u.sp ∧ t.rd = u.rd ∧ t.wr = u.wr ∧ t.gpr .x19 = u.gpr .x19 := by
    cases cached with
    | false => exact hash u hn (Covers.append_left (Covers.cons hc (Covers.right dc)) (Covers.right yc)) yc sep
    | true =>
      have pc : Covers [⟨u.gpr .x5,128⟩] (u.rd++u.wr) := by rw [x5,rd,wr]; exact (powers rfl).read
      have repr : Proof.Gcm.Powers8Repr u.mem (u.gpr .x5) (VG.Proof.Gcm.AArch64.H₀ u) := by
        change Proof.Gcm.Powers8Repr u.mem (u.gpr .x5) (blockAt u.mem (u.gpr .x0))
        rw [mem,x5,k]; exact (powers rfl).repr
      have z : TrimZeros u (VG.Proof.Gcm.AArch64.dp u) := by
        refine ⟨x26 ▸ (trim rfl).bounded,?_⟩
        intro i h; change blocksAt u.mem (u.gpr .x2) i = _
        rw [x24,x26] at h
        rw [mem,d]; exact (trim rfl).blocks i h
      have init : VG.Proof.Gcm.AArch64.Y₀ u = 0 := by
        change blockAt u.mem (u.gpr .x1) = 0
        rw [mem,y,hy]
      exact hash u hn z init (Covers.append_left (Covers.cons hc (Covers.cons (Covers.right dc) pc)) (Covers.right yc)) yc sep repr
  refine folded.mono ?_
  rintro t ⟨val,m,rsp,rr,rw',g⟩
  change t.v .v16 = VRevOp.eval .rev64b (ext8 _ _) at val
  simp only [Proof.Gcm.AArch64.H₀,Proof.Gcm.AArch64.hA,Proof.Gcm.AArch64.Y₀,
    Proof.Gcm.AArch64.yp,Proof.Gcm.AArch64.dp,k,d,y,mem,hy] at val
  exact ⟨val,m.trans mem,g.trans reg,rsp.trans sp,rr.trans rd,rw'.trans wr⟩

structure MediumFinishPreFor (o s : State) (W : Addr) (lead : Nat) (d : ShortOutput) (tagOff : Nat) : Prop where
  x19 : s.gpr .x19 = W
  x21 : s.gpr .x21 = K o
  x24 : s.gpr .x24 = BitVec.ofNat 64 (AL o)
  x26 : s.gpr .x26 = BitVec.ofNat 64 d.len.toNat
  sp : s.sp = W
  saved : SavedAt s.mem W o
  work : Covers [⟨W,752⟩] s.wr
  key : Covers [⟨K o+240#64,16⟩] (s.rd ++ s.wr)
  ptr : InRegions (s.rd ++ s.wr) (W+BitVec.ofNat 64 tagOff) 8
  tag : InRegions s.wr (d.tag) 16
  tagAddr : s.mem.readW (W+BitVec.ofNat 64 tagOff) 64 = d.tag
  keyWork : Region.Disjoint ⟨K o+240#64,16⟩ ⟨W,752⟩
  dstWork : ((⟨d.dst,d.len.toNat⟩ : Region)).Disjoint ⟨W,752⟩
  tagWork : ((⟨d.tag,16⟩ : Region)).Disjoint ⟨W,752⟩
  dstTag : ((⟨d.dst,d.len.toNat⟩ : Region)).Disjoint ((⟨d.tag,16⟩ : Region))
  shortAad : AL o ≤ 16
  hashKey : blockAt s.mem (K o+240#64) = ctxH o.mem (K o)
  mask : blockAt s.mem (W+224#64) = shortCipher o (shortJ0 o)
  ct : (bytesAt s.mem d.dst d.len.toNat) = gctr (shortCipher o) (inc32 (shortJ0 o)) d.plain
  auth : bytesAt s.mem (W+480#64) 240 = zeros (16*lead) ++ shortAadBytes o ++ zeros (16-AL o) ++
    (bytesAt s.mem d.dst d.len.toNat) ++ zeros (padLen d.len.toNat)
  zero : blockAt s.mem (W+736#64) = 0

private theorem zeroBlocks {m : Mem} {p : Addr} {lead k : Nat} {tail : List Byte}
    (data : bytesAt m p 240 = zeros (16*lead) ++ tail)
    (fitsLead : k ≤ lead) (fit : 16*k ≤ 240) :
    blocksAt m p k = List.replicate k 0 := by
  rw [Proof.Gcm.blocksAt_eq, ← bytesAt_take m p fit, data]
  have le : 16*k ≤ (zeros (16*lead)).length := by
    simp only [zeros,List.length_replicate]; omega
  rw [List.take_append_of_le_length le]
  have eq : (zeros (16*lead)).take (16*k) = zeros (16*k) := by
    simp only [zeros,List.take_replicate, Nat.min_eq_left (show 16*k ≤ 16*lead by omega)]
  rw [eq,Proof.Gcm.blocks_zeros]

private theorem transcriptZeros {o s l : State} {W : Addr} {lead tagOff : Nat} {d : ShortOutput}
    (p : MediumFinishPreFor o s W lead d tagOff) (shape : lead = 14-(d.len.toNat+15)/16 ∧ d.len.toNat ≤ 224)
    (aadReg : l.gpr .x24 = s.gpr .x24) (lengthReg : l.gpr .x26 = s.gpr .x26) (lf : Frame [⟨W+720#64,16⟩] s.mem l.mem) :
    TrimZeros l (W+480#64) := by
  have data := p.auth
  simp only [List.append_assoc] at data
  have mem := bytesAt_frame lf (by simpa only [List.mem_singleton, forall_eq] using (Offset.disjoint W (d := 480) (n := 240) (e := 720) (k := 16) (.inl (by decide)) (by decide) (by decide))) (by decide)
  have len : (l.gpr .x26).toNat = d.len.toNat := by rw [lengthReg,p.x26,BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt d.len.isLt
  refine ⟨len ▸ shape.2,?_⟩
  intro k h
  rw [len,← shape.1] at h
  by_cases empty : l.gpr .x24 = 0
  · simp only [empty,ite_true] at h
    have al : AL o = 0 := by
      rw [aadReg,p.x24] at empty
      have hh := congrArg BitVec.toNat empty
      change (o.gpr .x5).toNat = 0
      change (BitVec.ofNat 64 (o.gpr .x5).toNat).toNat = 0 at hh
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using hh
    have none : shortAadBytes o = [] := by simp [shortAadBytes,al,Spec.Aes.bytesAt]
    rw [none,al,Nat.sub_zero,List.nil_append,← List.append_assoc] at data
    have joined : zeros (16*lead) ++ zeros 16 = zeros (16*(lead+1)) := by
      unfold zeros; rw [List.replicate_append_replicate]; congr 1 <;> omega
    rw [joined] at data
    exact zeroBlocks (mem.trans data) h (by omega_using [h,shape])
  · simp only [empty,ite_false,Nat.add_zero] at h
    exact zeroBlocks (mem.trans data) h (by omega_using [h,shape])

abbrev finishProgram (cached : Bool) (tagOff : Nat := 768) : Prog isa :=
  if cached then Medium.finishCached tagOff else .block (Medium.finish tagOff)

private theorem finishIntro {tagOff : Nat} {cached : Bool} {s : State} {Q : State → Prop}
    (h : WP isa (.block Medium.lengths) s fun l => WP isa (hashWithArgs cached) l fun b =>
      WP isa (.block (Medium.tagOut tagOff)) b fun t => WP isa (.block Impl.AesGcm.AArch64.restore) t Q) :
    WP isa (finishProgram cached tagOff) s Q := by
  cases cached with
  | true =>
    apply WP.seq
    apply WP.seq
    apply WP.seq
    refine h.mono fun _ f => f.mono fun _ g => ?_
    have record := (WP.block_append_iff (M:=isa) (l₁:=Medium.tagPrefix tagOff) (l₂:=[Instr.strq .v16 .x10 0])).mp g
    exact record.mono fun _ store => WP.block_append_iff.mpr store
  | false =>
    unfold finishProgram Medium.finish
    rw [ite_eq_right (by decide),WP.block_append_iff,WP.block_append_iff,WP.block_append_iff]
    exact h.mono fun _ f => WP.block_append_iff.mpr (WP.seq_iff.mp f)

/-- The end of the medium body meets the public gather postcondition and
restores the registers saved at entry, keeping the medium frame allocated. -/
theorem mediumFinishWith_ok {cached : Bool} {tagOff : Nat} {d : ShortOutput} (off : tagOff = 760 ∨ tagOff = 768) (hash : MediumCoreOk cached) (o s : State) (W : Addr) (lead : Nat) (p : MediumFinishPreFor o s W lead d tagOff)
    (powers : cached = true → ShortPowers s W (K o) Medium.work)
    (shape : cached = true → lead=14-(d.len.toNat+15)/16 ∧ d.len.toNat ≤ 224) :
    WP isa (finishProgram cached tagOff) s fun t =>
      d.post o t ∧ (∀ r ∈ preserved, t.gpr r = o.gpr r) ∧ t.sp = W ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ Frame [⟨W,752⟩, (⟨d.tag,16⟩ : Region)] s.mem t.mem := by
  apply finishIntro
  refine (mediumLengths_ok s p.x19 p.work p.x24 p.x26 (o.gpr .x5).isLt d.len.isLt).mono ?_
  intro l pl
  obtain ⟨lens, lf, regs, lsp, lrd, lwr, _⟩ := pl
  have lw : Covers [⟨W,752⟩] l.wr := lwr ▸ p.work
  have lh : Covers [⟨K o+240#64,16⟩] (l.rd ++ l.wr) := by rw [lrd,lwr]; exact p.key
  have subL : Region.Sub ⟨W+720#64,16⟩ ⟨W,752⟩ := Offset.sub_base _ (by decide)
  have subY : Region.Sub ⟨W+736#64,16⟩ ⟨W,752⟩ := Offset.sub_base _ (by decide)
  have zero : blockAt l.mem (W+736#64) = 0 := (blockAt_frame lf (by
    simpa only [List.mem_singleton,forall_eq] using Offset.disjoint W (d := 736) (n := 16) (e := 720) (k := 16)
      (.inr (by decide)) (by decide) (by decide))).trans p.zero
  refine (mediumHashWith_ok hash l W (K o) ((regs _ (by decide)).trans p.x19) ((regs _ (by decide)).trans p.x21)
    lw lh zero (fun h => (powers h).frame lf subL (p.keyWork.sub_right subL) (regs _ (by decide)) lrd lwr)
    (fun h => transcriptZeros p (shape h) (regs _ (by decide)) (regs _ (by decide)) lf)).mono ?_
  intro h ⟨hash, hm, hx, hsp, hrd, hwr⟩
  have subWork : Frame [⟨W,752⟩] s.mem h.mem := by
    rw [hm]; exact singletonFrame lf (List.mem_singleton_self _) subL
  have ptrRead : h.mem.readW (W+BitVec.ofNat 64 tagOff) 64 = d.tag := by
    rw [subWork.readW (r := ⟨W+BitVec.ofNat 64 tagOff,8⟩) (Region.contains_self _ _) (by
      simpa only [List.mem_singleton, forall_eq] using Offset.disjoint_base W (d := tagOff) (n := 8)
        (k := 752) (by rcases off with rfl|rfl <;> decide) (by rcases off with rfl|rfl <;> decide)) (by decide), p.tagAddr]
  have hspW := hsp.trans (lsp.trans p.sp)
  have mask0 : InRegions (h.rd ++ h.wr) (W+224#64) 16 := by
    rw [hrd,hwr,lrd,lwr]
    exact in_left (rd := s.rd) (in_off (d := 224) (n := 16) p.work (by decide) (by decide))
  refine (mediumTag_ok off h W (d.tag) _ hx hash mask0 (by rw [hspW,hrd,hwr,lrd,lwr]; exact p.ptr)
    (by rwa [hspW]) (by rw [hwr,lwr]; exact p.tag)).mono ?_
  intro t tt
  obtain ⟨tag, tf, tx, tsp, trd, twr⟩ := tt
  have sfL := p.saved.frame lf (by simpa only [List.mem_singleton, forall_eq] using Offset.disjoint W (d := 128) (n := 88) (e := 720) (k := 16) (.inl (by decide)) (by decide) (by decide))
  have sfH : SavedAt h.mem W o := hm ▸ sfL
  have sf := sfH.frame tf (by simpa only [List.mem_singleton, forall_eq] using p.tagWork.symm.sub_left (Offset.sub_base W (d := 128) (n := 88) (by decide)))
  refine (exit_ok (s₀ := {o with sp := W}) tx (tsp.trans hspW) (Covers.right (by
    rw [twr,hwr,lwr]; exact p.work)) sf (by decide)).mono ?_
  intro z hz
  obtain ⟨abi, zm, _, zrd, zwr⟩ := hz
  have f : Frame [⟨W,752⟩, (⟨d.tag,16⟩ : Region)] s.mem z.mem := by
    rw [zm]
    exact (singletonFrame subWork (List.mem_cons_self ..) (fun _ => id)).trans
      (singletonFrame tf (by simp) (fun _ => id))
  have zct : (bytesAt z.mem d.dst d.len.toNat) = (bytesAt s.mem d.dst d.len.toNat) := bytesAt_frame f (by
    intro r hr; rcases List.mem_cons.mp hr with e | e
    · exact e ▸ p.dstWork
    · exact (List.mem_singleton.mp e) ▸ p.dstTag)
    (Nat.le_of_lt d.len.isLt)
  refine ⟨record_post_of_blocks 16 o z d l.mem (W+480#64) lead ?_ (zct.trans p.ct) ?_ ?_, abi.1, abi.2,
    zrd.trans (trd.trans (hrd.trans lrd)), zwr.trans (twr.trans (hwr.trans lwr)), f⟩
  · simpa only [Proof.Cmac.bytesAt_length] using p.shortAad
  · change _ = _ ++ shortAadBytes o ++ _ ++ (bytesAt z.mem d.dst d.len.toNat) ++ _ ++ _
    rw [zct, Proof.Cmac.bytesAt_length, Proof.Cmac.bytesAt_length,
      show (16*16:Nat) = 240+16 from rfl, Proof.Cmac.Stream.bytesAt_append, Offset.add_add, lens,
      bytesAt_frame lf (by simpa only [List.mem_singleton, forall_eq] using Offset.disjoint W (d := 480) (n := 240) (e := 720) (k := 16) (.inl (by decide)) (by decide) (by decide))
        (by decide), p.auth]
  · have hkey : blockAt l.mem (K o+240#64) = ctxH o.mem (K o) :=
      (blockAt_frame lf (by simpa only [List.mem_singleton, forall_eq] using p.keyWork.sub_right subL)).trans p.hashKey
    have hmask : blockAt h.mem (W+224#64) = shortCipher o (shortJ0 o) := by
      rw [hm,blockAt_frame lf (by simpa only [List.mem_singleton,forall_eq] using Offset.disjoint W (d := 224) (n := 16) (e := 720) (k := 16) (.inl (by decide)) (by decide) (by decide)),p.mask]
    rw [zm, Proof.Cmac.bytesAt_blockAt, tag, hkey, hmask]

open VG.Proof.AesGcm.AArch64 (rel_seq rel_taint Eq2 TT)
private abbrev mediumTagPrefix (tagOff : Nat) := Medium.tagPrefix tagOff

private theorem mediumTagPtr_ok {tagOff : Nat} (off : tagOff = 760 ∨ tagOff = 768) (s : State) (W : Addr) (w : s.gpr .x19 = W)
    (read : InRegions (s.rd ++ s.wr) (W+224#64) 16)
    (ptr : InRegions (s.rd ++ s.wr) (s.sp+BitVec.ofNat 64 tagOff) 8) :
    WP isa (.block (mediumTagPrefix tagOff)) s fun t => t.gpr .x10 = s.mem.readW (s.sp+BitVec.ofNat 64 tagOff) 64 ∧
      t.gpr .x19 = W ∧ t.sp = s.sp := by
  unfold mediumTagPrefix Medium.tagPrefix Medium.keyO
  rw [WP.block_cons_iff]
  refine ⟨_,exec_ldrq (off := 224) (by decide) (by decide) ?_,?_⟩
  · simpa only [gpr_setV,w,BitVec.add_zero,rd_setV,wr_setV] using read
  rw [WP.block_cons_iff]
  refine ⟨_, exec_eor _ _ _ _,?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_,exec_ldrSp (off := tagOff) (by rcases off with rfl|rfl <;> decide) ptr,WP.block_nil ?_⟩
  simp only [gpr_write,ite_true,reduceCtorEq,ite_false,gpr_setV,sp_setV,sp_write,mem_setV,
    BitVec.setWidth_eq,w,and_self]

private abbrev mediumEndPrefix (tagOff : Nat) := Medium.lengths ++ (Medium.hashArgs ++ Medium.hash16) ++ mediumTagPrefix tagOff
private abbrev mediumEndTail := [Instr.strq .v16 .x10 0] ++ Impl.AesGcm.AArch64.restore

private abbrev endPrefixProgram (cached : Bool) (tagOff : Nat) : Prog isa :=
  if cached then Medium.finishPrefix tagOff else .block (mediumEndPrefix tagOff)

private theorem prefixIntro {tagOff : Nat} {cached : Bool} {s : State} {Q : State → Prop}
    (h : WP isa (.block Medium.lengths) s fun l =>
      WP isa (hashWithArgs cached) l fun b => WP isa (.block (mediumTagPrefix tagOff)) b Q) :
    WP isa (endPrefixProgram cached tagOff) s Q := by
  cases cached with
  | true => exact WP.seq (WP.seq h)
  | false =>
    rw [show endPrefixProgram false tagOff = .block (mediumEndPrefix tagOff) from rfl,WP.block_append_iff,WP.block_append_iff]
    exact h.mono fun _ f => WP.block_append_iff.mpr (WP.seq_iff.mp f)

private theorem mediumPrefix_ok {cached : Bool} {d : ShortOutput} {tagOff : Nat} (off : tagOff=760 ∨ tagOff=768) (hash : MediumCoreOk cached) {o s : State} {W : Addr} {i : Nat} (p : MediumFinishPreFor o s W i d tagOff) (powers : cached = true → ShortPowers s W (K o) Medium.work)
    (shape : cached = true → i=14-(d.len.toNat+15)/16 ∧ d.len.toNat ≤ 224) :
    WP isa (endPrefixProgram cached tagOff) s fun t => t.gpr .x10 = d.tag ∧ t.gpr .x19 = W ∧ t.sp = W := by
  apply prefixIntro
  refine (mediumLengths_ok s p.x19 p.work p.x24 p.x26 (o.gpr .x5).isLt d.len.isLt).mono ?_
  intro l pl
  obtain ⟨_, lf, regs, lsp, lrd, lwr, _⟩ := pl
  have lw : Covers [⟨W,752⟩] l.wr := lwr ▸ p.work
  have lh : Covers [⟨K o+240#64,16⟩] (l.rd ++ l.wr) := by rw [lrd,lwr]; exact p.key
  have zero : blockAt l.mem (W+736#64) = 0 := (blockAt_frame lf (by
    simpa only [List.mem_singleton,forall_eq] using Offset.disjoint W (d := 736) (n := 16) (e := 720) (k := 16)
      (.inr (by decide)) (by decide) (by decide))).trans p.zero
  have subL : Region.Sub ⟨W+720#64,16⟩ ⟨W,752⟩ := Offset.sub_base _ (by decide)
  refine (mediumHashWith_ok hash l W (K o) ((regs _ (by decide)).trans p.x19) ((regs _ (by decide)).trans p.x21)
    lw lh zero (fun h => (powers h).frame lf subL (p.keyWork.sub_right subL) (regs _ (by decide)) lrd lwr)
    (fun h => transcriptZeros p (shape h) (regs _ (by decide)) (regs _ (by decide)) lf)).mono ?_
  intro h ⟨_,hm,hx,hsp,hrd,hwr⟩
  have sp := hsp.trans (lsp.trans p.sp)
  refine (mediumTagPtr_ok off h W hx (by rw [hrd,hwr,lrd,lwr]; exact in_left (rd := s.rd) (in_off (d := 224) (n := 16) p.work (by decide) (by decide)))
    (by rw [sp,hrd,hwr,lrd,lwr]; exact p.ptr)).mono ?_
  intro t ⟨tp,tx,ts⟩
  refine ⟨?_,tx,ts.trans sp⟩
  rw [tp,sp,hm,lf.readW (r := ⟨W+BitVec.ofNat 64 tagOff,8⟩) (Region.contains_self _ _) (by
    simpa only [List.mem_singleton,forall_eq] using (Offset.disjoint W (d := tagOff) (n := 8) (e := 720) (k := 16)
      (.inr (by rcases off with rfl|rfl <;> decide)) (by rcases off with rfl|rfl <;> decide) (by decide))) (by decide),p.tagAddr]

theorem mediumFinishWith_rel {cached : Bool} {d e : ShortOutput} {tagOff : Nat} (off : tagOff=760 ∨ tagOff=768) (hash : MediumCoreOk cached) {a b s t : State} {W : Addr} {i j : Nat}
    (p : MediumFinishPreFor a s W i d tagOff) (q : MediumFinishPreFor b t W j e tagOff) (k : K a = K b) (tag : d.tag = e.tag)
    (pc : cached = true → ShortPowers s W (K a) Medium.work) (qc : cached = true → ShortPowers t W (K b) Medium.work)
    (powerEq : cached = true → s.gpr .x5 = t.gpr .x5)
    (shapeA : cached = true → i=14-(d.len.toNat+15)/16 ∧ d.len.toNat ≤ 224) (shapeB : cached = true → j=14-(e.len.toNat+15)/16 ∧ e.len.toNat ≤ 224)
    (sameLen : cached = true → d.len.toNat = e.len.toNat) (sameAad : cached = true → AL a = AL b) :
    RelCT isa (Eq2 s t) (finishProgram cached tagOff) TT := by
  have split : RelCT isa (Eq2 s t) (.seq (endPrefixProgram cached tagOff) (.block mediumEndTail)) TT →
      RelCT isa (Eq2 s t) (finishProgram cached tagOff) TT := by
    cases cached with
    | true => exact id
    | false =>
      intro h
      have eq : Medium.finish tagOff = mediumEndPrefix tagOff ++ mediumEndTail := by
        simp only [Medium.finish,Medium.tagOut,writeTag,mediumEndPrefix,mediumEndTail,
          mediumTagPrefix,Medium.tagPrefix,List.append_assoc,List.cons_append,List.nil_append]
      change RelCT isa (Eq2 s t) (.block (Medium.finish tagOff)) TT
      rw [eq]; exact RelCT.block_split h
  apply split
  have pre : RelCT isa (Eq2 s t) (endPrefixProgram cached tagOff) TT := by
    cases cached with
    | false =>
      exact rel_taint [.x19,.x21] (p.sp.trans q.sp.symm)
        (by agree_tac [p.x19,q.x19,p.x21,q.x21,k]) (by rcases off with rfl|rfl <;> exact ⟨_,by taint_decide⟩)
    | true =>
      have eq5 := powerEq rfl
      have eq26 : s.gpr .x26 = t.gpr .x26 := by rw [p.x26,q.x26,sameLen rfl]
      have eq24 : s.gpr .x24 = t.gpr .x24 := by rw [p.x24,q.x24,sameAad rfl]
      exact rel_taint [.x5,.x19,.x21,.x24,.x26] (p.sp.trans q.sp.symm)
        (by agree_tac [p.x19,q.x19,p.x21,q.x21,k,eq5,eq24,eq26]) (by rcases off with rfl|rfl <;> exact ⟨_,by taint_decide⟩)
  refine rel_seq pre (mediumPrefix_ok off hash p pc shapeA) (mediumPrefix_ok off hash q qc shapeB) ?_
  intro u v ⟨u10,u19,us⟩ ⟨v10,v19,vs⟩
  exact rel_taint [.x10,.x19] (us.trans vs.symm) (by agree_tac [u10,v10,u19,v19,tag]) (by rcases off with rfl|rfl <;> exact ⟨_,by taint_decide⟩)

end VG.Proof.AesGcm.AArch64.DirectGather

end

/-! Entry and exit conditions for the medium gather keystream. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64
open VG.Spec.Gcm (Block blockAt inc32)
open VG.Proof.Gcm (ksByte)

structure MediumKeysPre (W K : Addr) (R blocks : Nat) (s : State) : Prop where
  x19 : s.gpr .x19 = W
  x21 : s.gpr .x21 = K
  x22 : s.gpr .x22 = BitVec.ofNat 64 R
  x25 : s.gpr .x25 = BitVec.ofNat 64 (16*blocks)
  rounds : R=10 ∨ R=12 ∨ R=14
  bound : blocks ≤ 15
  wrap : W.toNat + 752 ≤ 2^64
  work : Covers [⟨W,752⟩] s.wr
  key : Covers [⟨K,240⟩] (s.rd++s.wr)
  apart : (⟨K,240⟩ : Region).Disjoint ⟨W,752⟩
  nonce0 : InRegions (s.rd++s.wr) (s.gpr .x23+BitVec.ofNat 64 0) 8
  nonce8 : InRegions (s.rd++s.wr) (s.gpr .x23+BitVec.ofNat 64 8) 4
  zero : ∀ i < blocks+1, blockAt s.mem (W+224+BitVec.ofNat 64 (16*i)) = 0

abbrev medD (W : Addr) := W+BitVec.ofNat 64 224
abbrev medS (W : Addr) := W+BitVec.ofNat 64 736
abbrev medKept := [Reg.x19,.x21,.x22,.x23,.x24,.x25,.x26]

structure MediumKeysPost (W K : Addr) (R blocks : Nat) (s t : State) : Prop where
  mask : blockAt t.mem (medD W) = ciphOf s.mem K R (Counters.jZero s)
  stream : ∀ k < 16*blocks, t.mem (W+240+BitVec.ofNat 64 k) = ksByte (ciphOf s.mem K R) (inc32 (Counters.jZero s)) k
  frame : Frame [⟨W,16⟩,⟨medD W,256⟩] s.mem t.mem
  kept : ∀ r ∈ medKept, t.gpr r = s.gpr r
  desc : t.gpr .x27 = s.gpr .x6
  count : t.gpr .x28 = s.gpr .x7
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr

end VG.Proof.AesGcm.AArch64.DirectGather

end

/-! Permissions, padded inputs, and memory agreement for the bounded CTR-call leaf. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Mid
open VG VG.AArch64 VG.Proof.AesGcm.AArch64.Gather
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (zeros padLen)
open VG.WriteBytes
open VG.Impl.AesGcm.AArch64.DirectGather

abbrev size : Fin 753 := ⟨Medium.work,by decide⟩
abbrev base (s : State) := s.sp - BitVec.ofNat 64 Medium.work
abbrev scratch (s : State) : Region := ⟨base s,Medium.work⟩
abbrev LocalMem := Compact.LocalMem size
abbrev scratchArg := Compact.scratchArg size

structure Cursors (s t : State) : Prop where
  d : t.gpr .x2 = Dst s
  auth : t.gpr .x3 = base s + BitVec.ofNat 64 (textOff s)
  key : t.gpr .x1 = base s + 240
  ds : t.gpr .x6 = Src s
  n : t.gpr .x7 = s.gpr .x7

abbrev ghBase (s : State) := base s + BitVec.ofNat 64 Medium.authO

structure Header (s t : State) (len : Nat := L s) : Prop extends LocalMem s t where
  sp : t.sp = base s
  saved : SavedAt t.mem (base s) s
  x19 : t.gpr .x19 = base s
  x21 : t.gpr .x21 = K s
  x22 : t.gpr .x22 = s.gpr .x1
  x23 : t.gpr .x23 = Nn s
  x24 : t.gpr .x24 = BitVec.ofNat 64 (AL s)
  x25 : t.gpr .x25 = BitVec.ofNat 64 (16*((len+15)/16))
  x26 : t.gpr .x26 = BitVec.ofNat 64 len
  x6 : t.gpr .x6 = Src s
  x7 : t.gpr .x7 = s.gpr .x7

theorem aadInputAt {len : Nat} (hn : len ≤ 224) :
    (Medium.authO+224-16*((len+15)/16)) = Medium.authO + (224-16*((len+15)/16)) := by
  unfold Medium.authO
  omega

/-- The zeroed input after filling the AAD slot. The following bytes form
the padded ciphertext slot, and the last 16 bytes will hold the lengths. -/
theorem zeroAad_layoutAt {s : State} {m : Mem} {len : Nat} (hn : len ≤ 224) (hal : AL s ≤ 16)
    (hz : bytesAt m (ghBase s) 256 = zeros 256) :
    bytesAt (writeBytes m (base s + BitVec.ofNat 64 ((Medium.authO+224-16*((len+15)/16)))) (aadBytes s)) (ghBase s) 256 =
      zeros (16*(14-((len+15)/16))) ++ aadBytes s ++ zeros (16-AL s) ++ zeros (16*((len+15)/16)) ++ zeros 16 := by
  have bound : ((len+15)/16) ≤ 14 := by omega
  have al : (aadBytes s).length = AL s := Proof.AesCcm.length_bytesAt _ _ _
  rw [aadInputAt hn,← Offset.add_add,show 224-16*((len+15)/16) = 16*(14-((len+15)/16)) by omega]
  simpa only [al] using paddedAad (G := ghBase s) (k := 14) (b := ((len+15)/16))
    (aadBytes s) bound (by rw [al]; exact hal) (by decide) hz

abbrev aadLayout (s : State) (len : Nat := L s) := zeros (16*(14-((len+15)/16))) ++ aadBytes s ++
  zeros (16-AL s) ++ zeros (16*((len+15)/16)) ++ zeros 16

theorem Header.advance {s t u : State} {len : Nat} (h : Header s t len) {d n : Nat}
    (f : Frame [⟨base s + BitVec.ofNat 64 d,n⟩] t.mem u.mem)
    (low : 216 ≤ d) (high : d+n ≤ Medium.work)
    (g : ∀ r, r ∉ loopRegs → u.gpr r = t.gpr r) (sp : u.sp = t.sp)
    (rd : u.rd = t.rd) (wr : u.wr = t.wr) : Header s u len := by
  have subF : Frame [scratch s] t.mem u.mem := f.sub fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,List.mem_singleton_self _,Offset.sub_base _ high⟩
  refine ⟨⟨h.frame.trans subF,rd.trans h.rd,wr.trans h.wr⟩,sp.trans h.sp,h.saved.frame f ?_,
    (g _ (by decide)).trans h.x19,(g _ (by decide)).trans h.x21,(g _ (by decide)).trans h.x22,
    (g _ (by decide)).trans h.x23,(g _ (by decide)).trans h.x24,(g _ (by decide)).trans h.x25,
    (g _ (by decide)).trans h.x26,(g _ (by decide)).trans h.x6,(g _ (by decide)).trans h.x7⟩
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  exact Offset.disjoint _ (.inl low) (by decide) (by change d+n ≤ 752 at high; omega)

theorem fillAad (early : Bool) {s z : State} {len : Nat} (hn : len ≤ 224) (hal : AL s ≤ 16)
    (ba : (scratch s).Disjoint (aR s)) (ar : Covers [aR s] (s.rd ++ s.wr))
    (hz : Header s z len) (z4 : z.gpr .x4 = Ad s)
    (z0 : bytesAt z.mem (ghBase s) 256 = zeros 256) :
    WP isa (Medium.aadWith early) z fun t =>
      Header s t len ∧ bytesAt t.mem (ghBase s) 256 = aadLayout s len ∧
        Frame [⟨base s+BitVec.ofNat 64 (Medium.authO+224-16*((len+15)/16)),AL s⟩] z.mem t.mem := by
  have al : (aadBytes s).length = AL s := Proof.AesCcm.length_bytesAt _ _ _
  have b6 : ((len+15)/16) ≤ 14 := by omega
  have asub : (⟨base s + BitVec.ofNat 64 (Medium.authO+224-16*((len+15)/16)), AL s⟩ : Region).Sub (scratch s) :=
    Offset.sub_base _ (by change 480+224-16*((len+15)/16)+AL s ≤ 752; omega)
  have ad : bytesAt z.mem (z.gpr .x4) (AL s) = aadBytes s := by
    rw [z4]; exact bytesAt_frame hz.frame (by simpa only [List.mem_singleton,forall_eq] using
      ba.symm) (by omega)
  refine (aadWith_ok early b6 z hz.x19 hz.x25 hz.x24 ?_).mono ?_
  · rw [z4]
    exact ⟨by omega,ar.trans hz.toLocalMem.read,
      covers_off hz.scratchWr (by change 480+224-16*((len+15)/16)+AL s ≤ 752; omega) (by decide),
      (ba.sub_left asub).symm⟩
  · intro t ⟨tm,tg,tsp,trd,twr⟩
    rw [ad] at tm
    have f : Frame [⟨base s+BitVec.ofNat 64 (Medium.authO+224-16*((len+15)/16)),AL s⟩] z.mem t.mem := by
      rw [tm]; apply writeBytes_frame
      rw [al]; exact Region.contains_self _ _
    refine ⟨hz.advance f (by change 216 ≤ 480+224-16*((len+15)/16); omega)
      (by change 480+224-16*((len+15)/16)+AL s ≤ 752; omega) tg tsp trd twr,?_,f⟩
    · rw [tm]; exact zeroAad_layoutAt hn hal z0

theorem authFilledFor {s : State} {m m' : Mem} {n : Nat} {D : Addr}
    (apart : (scratch s).Disjoint ⟨D,n⟩)
    (hn : n ≤ 224) (hal : AL s ≤ 16) (ct : List Byte) (hlen : ct.length = n)
    (f : Frame [(⟨D,n⟩ : Region),⟨base s + BitVec.ofNat 64 ((Medium.authO+240-16*((n+15)/16))),n⟩] m m')
    (b : bytesAt m (ghBase s) 256 = aadLayout s n)
    (v : bytesAt m' (base s + BitVec.ofNat 64 ((Medium.authO+240-16*((n+15)/16)))) (n) = ct) :
    bytesAt m' (ghBase s) 240 = zeros (16*(14-((n+15)/16))) ++ aadBytes s ++ zeros (16-AL s) ++ ct ++
      zeros (padLen (n)) := by
  let pre := zeros (16*(14-((n+15)/16))) ++ aadBytes s ++ zeros (16-AL s)
  have ha := Proof.AesCcm.length_bytesAt s.mem (Ad s) (AL s)
  change (aadBytes s).length = AL s at ha
  have hc : ((n+15)/16) ≤ 14 := by omega
  have hp : pre.length = 240-16*((n+15)/16) := by simp [pre,zeros,ha]; omega
  have pad : n + padLen (n) = 16 * ((n+15)/16) := by unfold padLen; omega
  have u := fillSlot (width := 240) (by decide) (m := m) (m' := m') (G := ghBase s) (dst := (⟨D,n⟩ : Region))
    pre (zeros (padLen (n))) ct
  have pos : ghBase s + BitVec.ofNat 64 pre.length = base s + BitVec.ofNat 64 ((Medium.authO+240-16*((n+15)/16))) := by
    rw [hp,ghBase,Offset.add_add]
    congr 2
    unfold Medium.authO; omega
  apply u
  · simpa only [pos,hlen] using f
  · exact apart.sub_left (Offset.sub_base _ (by decide))
  · simp [hp,hlen,zeros]; omega
  · rw [Proof.AesCcm.bytesAt_prefix _ _ (show 240 ≤ 256 by decide),b]
    have eq : aadLayout s n = (pre ++ zeros ct.length ++ zeros (padLen (n))) ++ zeros 16 := by
      change (pre ++ zeros (16*((n+15)/16))) ++ zeros 16 = _
      rw [List.append_assoc pre (zeros ct.length),show zeros ct.length ++ zeros (padLen (n)) = zeros (16*((n+15)/16)) by
        rw [zeros,zeros,zeros,List.replicate_append_replicate,hlen,pad]]
    rw [eq,List.take_left']
    simp [hp,zeros,hlen]; omega
  · simpa only [pos,hlen] using v

end VG.Proof.AesGcm.AArch64.DirectGather.Mid

end

/-! Compose the CTR call and direct fragment encryption inside the bounded gather frame. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Mid
open VG VG.AArch64 VG.Proof.AesGcm.AArch64.Gather VG.Impl.AesGcm.AArch64.DirectGather
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt inc32 zeros)
open VG.AArch64.Scrub

theorem keyCipherAt {o s : State} (rounds : VG.Proof.AesGcm.AArch64.rounds (o.gpr .x1))
    (sk : (scratch o).Disjoint (kR .plain o)) (h : LocalMem o s) :
    ciphOf s.mem (K o) (o.gpr .x1).toNat = shortCipher o := by
  let n := (o.gpr .x1).toNat
  have small : n ≤ 14 := by rcases rounds with e|e|e <;> simp only [n,e] <;> decide
  have sub : (⟨K o,16*(n+1)⟩ : Region).Sub (kR .plain o) := Region.sub_prefix (by change 16*(n+1) ≤ 256; omega)
  unfold ciphOf
  rw [bytesAt_frame h.frame (by simpa only [List.mem_singleton,forall_eq] using
    (sk.symm.sub_left sub)) (by change 16*(n+1) ≤ 2^64; omega)]
  rfl

theorem keyNonceAt {o s : State} {len : Nat} (sn : (scratch o).Disjoint (nR o))
    (iv : NL o = 12) (h : Header o s len) :
    Counters.jZero s = shortJ0 o := by
  unfold Counters.jZero Counters.nonce shortJ0
  rw [h.x23,Proof.Gcm.j0_12 _ (by rw [Proof.Cmac.bytesAt_length,iv]),← iv]
  rw [bytesAt_frame h.frame (by simpa only [List.mem_singleton,forall_eq] using
    sn.symm) (Nat.le_of_lt (o.gpr .x3).isLt)]

end VG.Proof.AesGcm.AArch64.DirectGather.Mid
