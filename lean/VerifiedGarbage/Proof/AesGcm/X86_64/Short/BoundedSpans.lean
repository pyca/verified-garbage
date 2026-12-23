module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Seal
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Crypt
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.KeepReg
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.AesGcm.X86_64.Short
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-! Seal the two public spans of a bounded record using one source/destination kernel. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.Short
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short
open VG.Spec.Aes (bytesAt)

structure SpanPair (s : State) (P Q D G : Addr) (m n : Nat) : Prop where
  first : m ≤ n
  left : s.gpr .rbx = P
  right : s.gpr .r11 = Q
  size : s.gpr .r12 = BitVec.ofNat 64 m
  readLeft : Covers [⟨P, m⟩] (s.rd ++ s.wr)
  leftAlias : P = D ∨ (⟨P, m⟩ : Region).Disjoint ⟨D,n⟩
  leftStage : (⟨P,m⟩ : Region).Disjoint ⟨G,n⟩
  readRight : m < n → Covers [⟨Q,n-m⟩] (s.rd ++ s.wr)
  rightAlias : m < n → Q = D + BitVec.ofNat 64 m ∨ (⟨Q,n-m⟩ : Region).Disjoint ⟨D,n⟩
  rightStage : m < n → (⟨Q,n-m⟩ : Region).Disjoint ⟨G,n⟩

/-- After both spans, the ciphertext is the XOR of the logical plaintext
with one contiguous keystream, even when a span ends inside a block. -/
theorem xb_spans (mem : Mem) (P Q K : Addr) (m n : Nat) (hm : m ≤ n) :
    xb mem P K m ++ xb mem Q (K + BitVec.ofNat 64 m) (n-m) =
      List.zipWith (· ^^^ ·) (bytesAt mem P m ++ bytesAt mem Q (n-m)) (bytesAt mem K n) := by
  rw [show bytesAt mem K n = bytesAt mem K m ++ bytesAt mem (K + BitVec.ofNat 64 m) (n-m) by
    rw [← bytesAt_add, Nat.add_sub_of_le hm]]
  exact (List.zipWith_append (by rw [length_bytesAt, length_bytesAt])).symm

private theorem xorLeft_pre {s t : State} {D K G : Addr} {m n : Nat} (xp : XorPre true s D K G n)
    (le : m ≤ n) (si : t.gpr .rsi = D) (dx : t.gpr .rdx = K) (di : t.gpr .rdi = G)
    (cx : t.gpr .rcx = BitVec.ofNat 64 m) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : XorPre true t D K G m := by
  have sub (a : Addr) := @Region.sub_prefix a m n le
  refine ⟨si, dx, di, cx, Nat.lt_of_le_of_lt le xp.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd,wr]; exact covers_prefix xp.rS le
  · rw [rd,wr]; exact covers_prefix xp.rK le
  · rw [wr]; exact covers_prefix xp.wS le
  · intro hg; rw [wr]; exact covers_prefix (xp.wD hg) le
  · exact (xp.dSK.sub_left (sub D)).sub_right (sub K)
  · exact fun hg => ((xp.dSD hg).sub_left (sub D)).sub_right (sub G)
  · exact fun hg => ((xp.dKD hg).sub_left (sub K)).sub_right (sub G)

private theorem xorRight_pre {s t : State} {D K G : Addr} {m n : Nat} (xp : XorPre true s D K G n)
    (le : m ≤ n) (si : t.gpr .rsi = D + BitVec.ofNat 64 m) (dx : t.gpr .rdx = K + BitVec.ofNat 64 m)
    (di : t.gpr .rdi = G + BitVec.ofNat 64 m) (cx : t.gpr .rcx = BitVec.ofNat 64 (n-m))
    (rd : t.rd = s.rd) (wr : t.wr = s.wr) :
    XorPre true t (D + BitVec.ofNat 64 m) (K + BitVec.ofNat 64 m) (G + BitVec.ofNat 64 m) (n-m) := by
  have bound : m + (n-m) ≤ n := by omega_using [le]
  have low : n < 2^64 := by omega_using [xp.lt]
  have sub (a : Addr) := Offset.sub_base a bound
  refine ⟨si, dx, di, cx, Nat.lt_of_le_of_lt (Nat.sub_le _ _) xp.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd,wr]; exact covers_off xp.rS bound low
  · rw [rd,wr]; exact covers_off xp.rK bound low
  · rw [wr]; exact covers_off xp.wS bound low
  · intro hg; rw [wr]; exact covers_off (xp.wD hg) bound low
  · exact (xp.dSK.sub_left (sub D)).sub_right (sub K)
  · exact fun hg => ((xp.dSD hg).sub_left (sub D)).sub_right (sub G)
  · exact fun hg => ((xp.dKD hg).sub_left (sub K)).sub_right (sub G)

private abbrev Kept (s t : State) := ∀ r ∈ [Reg.r13,.r14,.r15,.rsp], t.gpr r = s.gpr r

set_option linter.unusedSimpArgs false in
theorem boundedText_ok {s : State} {P Q D K G : Addr} {m n : Nat}
    (xp : XorPre true s D K G n) (hs : SpanPair s P Q D G m n) :
    WP isa boundedText s (TextDone s D G
      (List.zipWith (· ^^^ ·) (bytesAt s.mem P m ++ bytesAt s.mem Q (n-m)) (bytesAt s.mem K n))) := by
  have hm := hs.first
  have hn : n < 2^64 := by omega_using [xp.lt]
  have hm64 : m < 2^64 := Nat.lt_of_le_of_lt hm hn
  rw [← xb_spans _ _ _ _ _ _ hm]
  unfold boundedText
  refine WP.seq ?_
  let t := ((s.setReg .rax (s.gpr .rcx)).setReg .rcx (s.gpr .r12)).setReg .r12 (s.gpr .rcx)
  have pre : XorPre true t D K G m := xorLeft_pre xp hm xp.rsi xp.rdx xp.rdi hs.size rfl rfl
  have first := xorText_at_ok true .rbx t pre hs.left (by decide) hs.readLeft
    (hs.leftAlias.imp_right (fun h => h.sub_right (Region.sub_prefix hm)))
    (fun _ => hs.leftStage.sub_right (Region.sub_prefix hm))
  refine WP.of_runBlock ⟨t, by xrun [], WP.seq (WP.mono first ?_)⟩
  rintro u ⟨mu, regs, rd, wr, z⟩
  change u.mem = xw true s.mem D G (xb s.mem P K m) at mu
  have r11 : u.gpr .r12 = BitVec.ofNat 64 n := (regs _ (by decide) (by decide) (by decide) (by decide)).trans xp.rcx
  have bp : u.gpr .rcx = BitVec.ofNat 64 m := (regs _ (by decide) (by decide) (by decide) (by decide)).trans hs.size
  have keep : Kept s u := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> exact regs _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v, run, cnt, ax, zf, unchanged, mv, rv, wv, zv⟩ :
      ∃ v, runBlock isa [.mov .rax (.reg .rcx), .mov .rcx (.reg .r12), .alu .sub .rcx (.reg .rax)] u = some v ∧
        v.gpr .rcx = BitVec.ofNat 64 (n-m) ∧ v.gpr .rax = BitVec.ofNat 64 m ∧ v.zf = some (decide (n=m)) ∧
        (∀ r, r ≠ .rcx → r ≠ .rax → v.gpr r = u.gpr r) ∧ v.mem = u.mem ∧ v.rd = u.rd ∧ v.wr = u.wr ∧ ZKeep [] u v := by
    refine ⟨_, by xrun [] <;> rfl, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
    · simp only [gpr_setReg, ite_true, gpr_arithFlags, reduceCtorEq, ite_false, r11, bp]
      exact ofNat_sub hm hn
    · simp [gpr_setReg, gpr_arithFlags, bp]
    · simp only [zf_arithFlags, gpr_setReg, ite_true, reduceCtorEq, ite_false, r11, bp]
      exact congrArg some (sub_beq hn hm64)
    · intro r hr ha; simp [gpr_setReg, gpr_arithFlags, hr, ha]
  refine WP.seq (WP.of_runBlock ⟨v, run, WP.ite (decide (n=m)) (by simpa [eval] using zf) ?_ ?_⟩)
  · intro he; have eq := of_decide_eq_true he; subst m
    refine WP.block_nil ?_
    refine ⟨?_, ?_, rv.trans rd, wv.trans wr, ?_⟩
    · rw [mv, mu]; simp [xb, bytesAt]
    · intro r hr; rw [unchanged r (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
        (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide), keep r hr]
    · exact (z.trans (zv.mono (by simp)))
  · intro he
    have positive : m < n := Nat.lt_of_le_of_ne hm (Ne.symm (of_decide_eq_false he))
    have usi : u.gpr .rsi = D := (regs _ (by decide) (by decide) (by decide) (by decide)).trans xp.rsi
    have udx : u.gpr .rdx = K := (regs _ (by decide) (by decide) (by decide) (by decide)).trans xp.rdx
    have udi : u.gpr .rdi = G := (regs _ (by decide) (by decide) (by decide) (by decide)).trans xp.rdi
    have ur11 : u.gpr .r11 = Q := (regs _ (by decide) (by decide) (by decide) (by decide)).trans hs.right
    obtain ⟨w, args, si, dx, di, ptr, gr, mw, rw', ww, zw⟩ :
        ∃ w, runBlock isa [.mov .rbx (.reg .r11), .alu .add .rsi (.reg .rax),
            .alu .add .rdx (.reg .rax), .alu .add .rdi (.reg .rax)] v = some w ∧
          w.gpr .rsi = D + BitVec.ofNat 64 m ∧ w.gpr .rdx = K + BitVec.ofNat 64 m ∧
          w.gpr .rdi = G + BitVec.ofNat 64 m ∧ w.gpr .rbx = Q ∧
          (∀ r, r ≠ .rbx → r ≠ .rsi → r ≠ .rdx → r ≠ .rdi → w.gpr r = v.gpr r) ∧
          w.mem = v.mem ∧ w.rd = v.rd ∧ w.wr = v.wr ∧ ZKeep [] v w := by
      refine ⟨_, by xrun [] <;> rfl, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
      · simp [gpr_setReg, unchanged .rsi (by decide) (by decide), ax, usi]
      · simp [gpr_setReg, unchanged .rdx (by decide) (by decide), ax, udx]
      · simp [gpr_setReg, unchanged .rdi (by decide) (by decide), ax, udi]
      · simp [gpr_setReg, unchanged .r11 (by decide) (by decide), ur11]
      · intro r h₁ h₂ h₃ h₄; simp [gpr_setReg, *]
    have rightPre := xorRight_pre xp hm si dx di ((gr _ (by decide) (by decide) (by decide) (by decide)).trans cnt)
      (rw'.trans (rv.trans rd)) (ww.trans (wv.trans wr))
    have over : Q = D + BitVec.ofNat 64 m ∨ (⟨Q,n-m⟩ : Region).Disjoint ⟨D + BitVec.ofNat 64 m,n-m⟩ :=
      (hs.rightAlias positive).imp_right fun h => h.sub_right (Offset.sub_base _ (by omega_using [hm]))
    have right := xorText_at_ok true .rbx w rightPre ptr (by decide)
      (by rw [rw',ww,rv,wv,rd,wr]; exact hs.readRight positive) over
      (fun _ => (hs.rightStage positive).sub_right (Offset.sub_base _ (by omega_using [hm])))
    refine WP.seq (WP.of_runBlock ⟨w,args,WP.mono right ?_⟩)
    rintro x ⟨mx,gx,rx,wx,zx⟩
    have len := length_xb s.mem P K m
    have dstPrefix : (⟨Q,n-m⟩ : Region).Disjoint ⟨D,m⟩ := by
      rcases hs.rightAlias positive with rfl|sep
      · exact Offset.disjoint_base _ (Nat.le_refl _) (by omega_using [hm,hn])
      · exact sep.sub_right (Region.sub_prefix hm)
    have framed : Frame [⟨D,m⟩,⟨G,m⟩] s.mem w.mem := by
      rw [mw,mv,mu]
      simpa only [len] using xw_frame true s.mem D G (xb s.mem P K m)
    have same (z : Addr) (hd : (⟨z,n-m⟩ : Region).Disjoint ⟨D,m⟩)
        (hg : (⟨z,n-m⟩ : Region).Disjoint ⟨G,m⟩) :=
      bytesAt_frame framed (p := z) (n := n-m) (fun r hr => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl <;> with_reducible assumption) (by omega_using [hn])
    have eq : xb w.mem Q (K + BitVec.ofNat 64 m) (n-m) = xb s.mem Q (K + BitVec.ofNat 64 m) (n-m) := by
      unfold xb
      rw [same Q dstPrefix ((hs.rightStage positive).sub_right (Region.sub_prefix hm)),
        same _ ((xp.dSK.symm.sub_left (Offset.sub_base _ (by omega_using [hm]))).sub_right (Region.sub_prefix hm))
          (((xp.dKD rfl).sub_left (Offset.sub_base _ (by omega_using [hm]))).sub_right (Region.sub_prefix hm))]
    refine ⟨?_, ?_, rx.trans (rw'.trans (rv.trans rd)), wx.trans (ww.trans (wv.trans wr)), ?_⟩
    · rw [mx,eq,mw,mv,mu]
      have glue := xw_append true s.mem (S:=D) (D:=G) (n:=n) (xb s.mem P K m)
        (xb s.mem Q (K + BitVec.ofNat 64 m) (n-m)) xp.lt (by simp [length_xb]; omega_using [hm]) xp.dSD
      simpa only [length_xb] using glue
    · intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;>
        rw [gx _ (by decide) (by decide) (by decide) (by decide),
          gr _ (by decide) (by decide) (by decide) (by decide), unchanged _ (by decide) (by decide), keep _ (by simp)]
    · exact (((z.trans (zv.mono (by simp))).trans (zw.mono (by simp))).trans zx)

abbrev spanRegs : List Reg := [.rbx,.r11,.r12,.rsi,.rdx,.rdi,.rcx]

end VG.Proof.AesGcm.X86_64.Short

end

/-! The shared bounded VAES seal authenticates its output after processing the two spans. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.Short
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (gctr ctxH ctxCiph blockAt inc32 Block)

structure SpanLayout (s : State) (P Q D W SP : Addr) (m n : Nat) : Prop where
  first : m ≤ n
  leftRead : Covers [⟨P,m⟩] (s.rd ++ s.wr)
  leftAlias : P = D ∨ (⟨P,m⟩ : Region).Disjoint ⟨D,n⟩
  leftWork : (⟨P,m⟩ : Region).Disjoint ⟨W,2560⟩
  leftStack : (⟨P,m⟩ : Region).Disjoint (below SP 24)
  rightRead : m < n → Covers [⟨Q,n-m⟩] (s.rd ++ s.wr)
  rightAlias : m < n → Q = D + BitVec.ofNat 64 m ∨ (⟨Q,n-m⟩ : Region).Disjoint ⟨D,n⟩
  rightWork : m < n → (⟨Q,n-m⟩ : Region).Disjoint ⟨W,2560⟩
  rightStack : m < n → (⟨Q,n-m⟩ : Region).Disjoint (below SP 24)

abbrev spanBytes (s : State) (P Q : Addr) (m n : Nat) := bytesAt s.mem P m ++ bytesAt s.mem Q (n-m)

theorem spanBytes_length (s : State) (P Q : Addr) {m n : Nat} (hm : m ≤ n) : (spanBytes s P Q m n).length = n := by
  simp [spanBytes,length_bytesAt, Nat.add_sub_of_le hm]

theorem SpanLayout.original {s t : State} {P Q D W SP : Addr} {m n : Nat} (h : SpanLayout s P Q D W SP m n)
    (hn : n < 2^64) (frame : Frame [⟨W,2560⟩,⟨D,n⟩,below SP 24] s.mem t.mem)
    (dataEq : bytesAt t.mem D n = bytesAt s.mem D n) : spanBytes t P Q m n = spanBytes s P Q m n := by
  have both : bytesAt t.mem D m ++ bytesAt t.mem (D + BitVec.ofNat 64 m) (n-m) =
      bytesAt s.mem D m ++ bytesAt s.mem (D + BitVec.ofNat 64 m) (n-m) := by
    rwa [← bytesAt_add, ← bytesAt_add, Nat.add_sub_of_le h.first]
  have headEq : bytesAt t.mem D m = bytesAt s.mem D m := by
    have eq := congrArg (List.take m) both
    simpa [List.take_append, length_bytesAt, List.take_of_length_le (i := m) (l := bytesAt t.mem D m) (by simp [length_bytesAt]),
      List.take_of_length_le (i := m) (l := bytesAt s.mem D m) (by simp [length_bytesAt])] using eq
  have tailEq : bytesAt t.mem (D + BitVec.ofNat 64 m) (n-m) = bytesAt s.mem (D + BitVec.ofNat 64 m) (n-m) := by
    rw [headEq] at both
    exact List.append_cancel_left both
  have fromFrame {r : Addr} {k : Nat} (hk : k ≤ n) (w : (⟨r,k⟩ : Region).Disjoint ⟨W,2560⟩)
      (d : (⟨r,k⟩ : Region).Disjoint ⟨D,n⟩) (sp : (⟨r,k⟩ : Region).Disjoint (below SP 24)) :
      bytesAt t.mem r k = bytesAt s.mem r k := by
    refine bytesAt_frame frame (fun x hx => ?_) (by omega_using [hk,hn])
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> with_reducible assumption
  unfold spanBytes
  congr 1
  · rcases h.leftAlias with rfl|apart
    · exact headEq
    · exact fromFrame h.first h.leftWork apart h.leftStack
  · by_cases eq : m=n
    · simp [eq,bytesAt]
    · have lt := Nat.lt_of_le_of_ne h.first eq
      rcases h.rightAlias lt with rfl|apart
      · exact tailEq
      · exact fromFrame (Nat.sub_le _ _) (h.rightWork lt) apart (h.rightStack lt)

theorem boundedBack {tm : Mem → Mem} {k : Nat} {o s : State} {Ctx W SP Np A D P Q : Addr}
    {nl al n R m : Nat} {J : Block} {tl : BitVec 64}
    (hF : ShortFacts) (hpw : PowFrom powersP ghashP tm o Ctx W SP D n)
    (C : OneCtx o k Ctx W SP Np A D nl al n) (geo : SpanLayout o P Q D W SP m n)
    (hal : al < 512) (hn : n < 512) (small : nb16 al + nb16 n < 32)
    (F : Front tm o Ctx W SP A D R al n J tl (bytesAt o.mem A al) s)
    (left : s.gpr .rbx = P) (right : s.gpr .r11 = Q) (size : s.gpr .r12 = BitVec.ofNat 64 m) :
    WP isa (.seq (.seq (.block textArgs) boundedText) (.seq (sealShort.ghash' ghashP) (.block (tagK 0)))) s
      (SealPostFrom o Ctx W SP D n R al (ctxH o.mem Ctx) J (bytesAt o.mem A al) (spanBytes o P Q m n)) := by
  apply sealBack_parts hF hpw.gh hpw.view C hal hn small boundedText _ (spanBytes_length _ _ _ geo.first) F
  intro t xp mem regs rd wr
  have gs : (⟨textSlot W al n,n⟩ : Region).Sub ⟨W,2560⟩ := by
    unfold textSlot
    apply Lay.wSub
    simp only [grp,nb16] at *
    omega_using [small,hn,hal]
  have span : SpanPair t P Q D (textSlot W al n) m n :=
    ⟨geo.first, (regs _ (by simp)).trans left, (regs _ (by simp)).trans right, (regs _ (by simp)).trans size,
      by rw [rd,wr,F.sm.rd,F.sm.wr]; exact geo.leftRead,
      geo.leftAlias, geo.leftWork.sub_right gs,
      fun lt => by rw [rd,wr,F.sm.rd,F.sm.wr]; exact geo.rightRead lt,
      geo.rightAlias, fun lt => (geo.rightWork lt).sub_right gs⟩
  have hplaintext : spanBytes t P Q m n = spanBytes o P Q m n := by
    change bytesAt t.mem P m ++ bytesAt t.mem Q (n-m) = _
    rw [mem]
    exact geo.original (by omega_using [hn]) F.sm.frame F.dat
  have ks : ∀ b, 16*b < n → blockAt t.mem (W + BitVec.ofNat 64 1040 + BitVec.ofNat 64 (16*b)) =
      ctxCiph o.mem Ctx R (Nat.repeat inc32 (b+1) J) := by
    intro b hb
    rw [mem, show W + BitVec.ofNat 64 1040 + BitVec.ofNat 64 (16 * b) =
        W + BitVec.ofNat 64 1024 + BitVec.ofNat 64 (16 * (b + 1)) by
      rw [add_ofNat_ofNat, add_ofNat_ofNat, show 1040 + 16 * b = 1024 + 16 * (b + 1) by omega_arith]]
    exact F.ks (b+1) (by simp only [nb16]; omega_using [hb])
  have out := boundedText_ok xp span
  change WP isa boundedText t (TextDone t D (textSlot W al n) (List.zipWith (· ^^^ ·)
    (spanBytes t P Q m n) (bytesAt t.mem (W + BitVec.ofNat 64 1040) n))) at out
  rw [hplaintext, zip_keystream_gctr _ (spanBytes_length _ _ _ geo.first) ks] at out
  exact out

private def boundedFront : Prog isa :=
  .seq powersP (.seq (.block zeroG) (.seq copyA keystream))

theorem bounded_ok (hF : ShortFacts) {tm : Mem → Mem} {k : Nat} {o s : State}
    {Ctx W SP Np A D P Q : Addr} {nl al n m : Nat}
    (C : OneCtx o k Ctx W SP Np A D nl al n) (hpw : PowFrom powersP ghashP tm o Ctx W SP D n)
    (E : OneEntry o Ctx W SP A D n s) (geo : SpanLayout o P Q D W SP m n)
    (hNp : o.gpr .rdx = Np) (hnl' : (o.gpr .rcx).toNat = nl) (hal' : (o.gpr .r9).toNat = al)
    (hnl : nl = 12) (hal : al < 512) (hn : n < 512) (small : nb16 al + nb16 n < 32)
    (left : s.gpr .rdi = P) (right : s.gpr .r11 = Q) (size : s.gpr .r10 = BitVec.ofNat 64 m) :
    WP isa bounded.code s (SealPostFrom o Ctx W SP D n (o.gpr .rsi).toNat al (ctxH o.mem Ctx)
      (Spec.Gcm.j0 (ctxH o.mem Ctx) (bytesAt o.mem Np nl)) (bytesAt o.mem A al) (spanBytes o P Q m n)) := by
  subst hnl
  obtain ⟨tr,u,e,S,aad,dataEq⟩ := shortStart_ok C E hNp hnl' rfl hal' hal hn
  let v := (u.setReg .r12 (u.gpr .r10)).setReg .rbx (u.gpr .rdi)
  have kept : ∀ r ∈ [Reg.r13,.r14,.r15,.rsp], v.gpr r = u.gpr r := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> rfl
  have Sv := S.keep (s' := v) C.dE (rs := []) (Frame.refl _ _) (by simp) kept rfl rfl
  have front := front_ok C hpw rfl hal hn small Sv aad dataEq (rest := .block [])
    (fun _ F => WP.block_nil F)
  have p : WP isa boundedFront v (Front tm o Ctx W SP A D (o.gpr .rsi).toNat al n
      (Spec.Gcm.j0 (ctxH o.mem Ctx) (bytesAt o.mem Np 12)) (s.mem.readW (W + BitVec.ofNat 64 224) 64)
      (bytesAt o.mem A al)) := by
    obtain ⟨_,_,fr,F⟩ := front
    cases fr with
    | seq a f => cases f with
      | seq b f => cases f with
        | seq c f => cases f with
          | seq d tailRun => exact ⟨_,_,.seq a (.seq b (.seq c d)), WP.block_nil_iff.mp ⟨_,_,tailRun,F⟩⟩
  obtain ⟨tr',t,e',F⟩ := p
  have rbx : t.gpr .rbx = P := (Exec.gpr_keeps (r := .rbx) (by decide +kernel) e').trans <|
    (Exec.gpr_keeps (r := .rdi) (by decide +kernel) e).trans left
  have r11 : t.gpr .r11 = Q := (Exec.gpr_keeps (r := .r11) (by decide +kernel) e').trans <|
    (Exec.gpr_keeps (r := .r11) (by decide +kernel) e).trans right
  have r12 : t.gpr .r12 = BitVec.ofNat 64 m :=
    (Exec.gpr_keeps (r := .r12) (by decide +kernel) e').trans <|
    (Exec.gpr_keeps (r := .r10) (by decide +kernel) e).trans size
  have back := boundedBack hF hpw C geo hal hn small F rbx r11 r12
  unfold bounded sealShort
  refine WP.seq (WP.block_append_iff.mpr ⟨tr, u, e, WP.of_runBlock ⟨v, ?_, ?_⟩⟩)
  · xrun []
  · obtain ⟨_,_,run,post⟩ := back
    cases e' with
    | seq a f => cases f with
      | seq b f => cases f with
        | seq c d => exact ⟨_,_, .seq a (.seq b (.seq c (.seq d run))),post⟩

end VG.Proof.AesGcm.X86_64.Short

end

/-! The two-span bounded seal branches and addresses memory only from public lengths and pointers. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.Short
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxH Block)
section
variable {k : Nat} {s₀ s : State} {Ctx W SP Np A D P Q : Addr} {nl al n R m : Nat} {J : Block} {tl : BitVec 64}

/-- Registers holding the two plaintext spans after their normalization. -/
abbrev SpanArgs (P Q : Addr) (m : Nat) (s : State) :=
  s.gpr .rbx = P ∧ s.gpr .r11 = Q ∧ s.gpr .r12 = BitVec.ofNat 64 m

theorem boundedText_sj_frame (geo : SpanLayout s₀ P Q D W SP m n) (args : SpanArgs P Q m s) (C : OneCtx s₀ k Ctx W SP Np A D nl al n) (hn5 : n < 512)
    (h32 : nb16 al + nb16 n < 32) (S : SM s₀ Ctx W SP A D R al n J tl s) :
    WP isa (.seq (.block textArgs) boundedText) s fun t => SM s₀ Ctx W SP A D R al n J tl t ∧ ZKeep [.xmm4] s t := by
  have dD := C.dE
  have h32' := h32
  simp only [nb16] at h32'
  have hlead : 4 * grp al n - (nb16 al + nb16 n + 1) < 4 := by simp only [grp, nb16]; omega_arith
  have hmp : 4 * grp al n = (4 * grp al n - (nb16 al + nb16 n + 1)) + nb16 al + nb16 n + 1 := by
    simp only [grp, nb16]; omega_arith
  have hnc : n ≤ 16 * nb16 n := by simp only [nb16]; omega_arith
  have hg8 : grp al n ≤ 8 := by simp only [grp, nb16]; omega_arith
  refine WP.seq ?_
  obtain ⟨s₁, run₁, di₁, si₁, dx₁, cx₁, g₁, m₁, rd₁, wr₁, z₁⟩ := textArgs_ok s S.env.r15 S.env.perm.w
    S.r296 S.r272 S.r200 S.r208 (by omega_arith)
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  have xp : XorPre true s₁ D (W + BitVec.ofNat 64 1040)
      (W + BitVec.ofNat 64 (512 + 16 * (4 * grp al n - (nb16 al + nb16 n + 1) + nb16 al))) n :=
    ⟨si₁, dx₁, di₁, cx₁, by omega_arith, by rw [rd₁, wr₁, S.rd, S.wr]; exact C.data.ok.rd,
      by rw [rd₁, wr₁]; exact covers_left (S.env.perm.wC (by omega_arith)),
      by rw [wr₁, S.wr]; exact C.data.wr, fun _ => by rw [wr₁]; exact S.env.perm.wC (by omega_arith),
      dD.sub_right (Lay.wSub (by omega_arith)), fun _ => dD.sub_right (Lay.wSub (by omega_arith)),
      fun _ => Offset.disjoint W (.inr (by omega_arith)) (by omega_arith) (by omega_arith)⟩
  have gs : (⟨textSlot W al n,n⟩ : Region).Sub ⟨W,2560⟩ := Lay.wSub (by omega_arith)
  have sp : SpanPair s₁ P Q D (textSlot W al n) m n :=
    ⟨geo.first, (g₁ _ (by decide) (by decide) (by decide) (by decide)).trans args.1,
      (g₁ _ (by decide) (by decide) (by decide) (by decide)).trans args.2.1,
      (g₁ _ (by decide) (by decide) (by decide) (by decide)).trans args.2.2,
      by rw [rd₁,wr₁,S.rd,S.wr]; exact geo.leftRead,
      geo.leftAlias, geo.leftWork.sub_right gs,
      fun lt => by rw [rd₁,wr₁,S.rd,S.wr]; exact geo.rightRead lt,
      geo.rightAlias, fun lt => (geo.rightWork lt).sub_right gs⟩
  refine WP.mono (boundedText_ok xp sp) fun s₂ ⟨m₂,g₂,rd₂,wr₂,z₂⟩ => ?_
  have fX : Frame [⟨D,n⟩,⟨textSlot W al n,n⟩] s.mem s₂.mem := by
    rw [m₂,m₁]
    have fr := xw_frame true s.mem D (textSlot W al n) (List.zipWith (· ^^^ ·)
      (spanBytes s P Q m n) (bytesAt s.mem (W + BitVec.ofNat 64 1040) n))
    simpa only [List.length_zipWith,spanBytes_length _ _ _ geo.first,length_bytesAt,Nat.min_self] using fr
  refine ⟨S.keep dD fX (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inr (.inr (.inl fun _ h => h))
      · exact wk_G (by omega_arith))
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        rw [g₂ _ (by simp),
          g₁ _ (by decide) (by decide) (by decide) (by decide)])
    (rd₂.trans rd₁) (wr₂.trans wr₁), fun r hr l hl => by rw [z₂ r hr l hl, z₁]⟩

private theorem boundedText_sj (C : OneCtx s₀ k Ctx W SP Np A D nl al n)
    (geo : SpanLayout s₀ P Q D W SP m n) (args : SpanArgs P Q m s)
    (hn : n < 512) (small : nb16 al + nb16 n < 32) (sj : SJ s₀ Ctx W SP A D R al n J tl s) :
    WP isa (.seq (.block textArgs) boundedText) s (SJ s₀ Ctx W SP A D R al n J tl) :=
  WP.mono (boundedText_sj_frame geo args C hn small sj.sm) fun _ ⟨sm,z⟩ =>
    ⟨sm, fun l hl => (z _ (by decide) l hl).trans (sj.z0 l hl),
      fun l hl => (z _ (by decide) l hl).trans (sj.z1 l hl)⟩

private theorem spanAfterArgs (sm : SM s₀ Ctx W SP A D R al n J tl s) (hs : SpanArgs P Q m s)
    (small : nb16 al + nb16 n < 32) :
    WP isa (.block textArgs) s fun t => SpanArgs P Q m t ∧ t.gpr .rdi = textSlot W al n ∧
      t.gpr .rsi = D ∧ t.gpr .rdx = W + BitVec.ofNat 64 1040 ∧ t.gpr .rcx = BitVec.ofNat 64 n := by
  have hg : 4 * grp al n - (nb16 al + nb16 n + 1) < 4 := by
    simp only [grp,nb16] at small ⊢
    omega_arith
  obtain ⟨t,run,di,si,dx,cx,regs,_⟩ := textArgs_ok s sm.env.r15 sm.env.perm.w sm.r296
    sm.r272 sm.r200 sm.r208 (by omega_using [hg,small])
  exact WP.of_runBlock ⟨t,run,⟨(regs _ (by decide) (by decide) (by decide) (by decide)).trans hs.1,
    (regs _ (by decide) (by decide) (by decide) (by decide)).trans hs.2.1,
    (regs _ (by decide) (by decide) (by decide) (by decide)).trans hs.2.2⟩,di,si,dx,cx⟩

private theorem boundedPayload_rel {o' : State} {J' : Block} {tl' : BitVec 64}
    (C : OneCtx s₀ k Ctx W SP Np A D nl al n) (C' : OneCtx o' k Ctx W SP Np A D nl al n)
    (geo : SpanLayout s₀ P Q D W SP m n) (geo' : SpanLayout o' P Q D W SP m n)
    (hn : n < 512) (small : nb16 al + nb16 n < 32) :
    RelCT isa (fun a b => (SJ s₀ Ctx W SP A D R al n J tl a ∧ SpanArgs P Q m a) ∧
      (SJ o' Ctx W SP A D R al n J' tl' b ∧ SpanArgs P Q m b)) (.seq (.block textArgs) boundedText)
      (fun a b => SJ s₀ Ctx W SP A D R al n J tl a ∧ SJ o' Ctx W SP A D R al n J' tl' b) := by
  refine rel_next (rel_piece spanRegs (fun _ h => h.1.sm.env) (fun _ h => h.1.sm.env)
    (keepsEnv (by decide +kernel)) ⟨_, by taint_decide⟩
    (fun _ h => spanAfterArgs h.1.sm h.2 small) (fun _ h => spanAfterArgs h.1.sm h.2 small)
    (fun _ _ x y r hr => ?_) ⟨_, by taint_decide⟩)
    (fun _ h => boundedText_sj C geo h.2 hn small h.1) (fun _ h => boundedText_sj C' geo' h.2 hn small h.1)
  simp only [spanRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [x.1.1.trans y.1.1.symm, x.1.2.1.trans y.1.2.1.symm, x.1.2.2.trans y.1.2.2.symm,
    x.2.2.1.trans y.2.2.1.symm, x.2.2.2.1.trans y.2.2.2.1.symm, x.2.1.trans y.2.1.symm,
    x.2.2.2.2.trans y.2.2.2.2.symm]

abbrev SpanEntryArgs (P Q : Addr) (m : Nat) (s : State) :=
  s.gpr .rdi = P ∧ s.gpr .r11 = Q ∧ s.gpr .r10 = BitVec.ofNat 64 m

private theorem boundedStart_sj (C : OneCtx s₀ k Ctx W SP Np A D 12 al n)
    (E : OneEntry s₀ Ctx W SP A D n s) (args : SpanEntryArgs P Q m s) (hp : s₀.gpr .rdx = Np)
    (hl : (s₀.gpr .rcx).toNat = 12) (ha : (s₀.gpr .r9).toNat = al)
    (hal : al < 512) (hn : n < 512) :
    WP isa (.block (j012 ++ sizes ++ ([.mov .r12 (.reg .r10), .mov .rbx (.reg .rdi)] : List Instr))) s fun t =>
      ∃ tl, SM s₀ Ctx W SP A D (s₀.gpr .rsi).toNat al n
        (Spec.Gcm.j0 (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np 12)) tl t ∧ SpanArgs P Q m t := by
  obtain ⟨tr,u,e,S,_,_⟩ := shortStart_ok C E hp hl rfl ha hal hn
  let v := (u.setReg .r12 (u.gpr .r10)).setReg .rbx (u.gpr .rdi)
  refine WP.block_append_iff.mpr ⟨tr,u,e,WP.of_runBlock ⟨v,by xrun [],s.mem.readW (W + BitVec.ofNat 64 224) 64,?_,?_,?_,?_⟩⟩
  · exact S.keep (s' := v) C.dE (rs := []) (Frame.refl _ _) (by simp)
      (fun r hr => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl <;> rfl) rfl rfl
  · exact (Exec.gpr_keeps (r := .rdi) (by decide +kernel) e).trans args.1
  · exact (Exec.gpr_keeps (r := .r11) (by decide +kernel) e).trans args.2.1
  · exact (Exec.gpr_keeps (r := .r10) (by decide +kernel) e).trans args.2.2

private theorem keepSpan {c : Prog isa} {a b : State} {tr : List Leak} (e : Exec isa c a tr b)
    (hk : [Reg.rbx, .r11, .r12].all (fun r => KeepReg.keeps r c) = true)
    (h : SpanArgs P Q m a) : SpanArgs P Q m b := by
  have reg (r : Reg) (hr : r ∈ [Reg.rbx,.r11,.r12]) := Exec.gpr_keeps (List.all_eq_true.mp hk r hr) e
  exact ⟨(reg .rbx (by decide)).trans h.1, (reg .r11 (by decide)).trans h.2.1, (reg .r12 (by decide)).trans h.2.2⟩

private theorem withSpans {F G F' G' : State → Prop} {c : Prog isa}
    (h : RelCT isa (fun a b => F a ∧ G b) c (fun a b => F' a ∧ G' b))
    (hk : [Reg.rbx,.r11,.r12].all (fun r => KeepReg.keeps r c) = true) :
    RelCT isa (fun a b => (F a ∧ SpanArgs P Q m a) ∧ (G b ∧ SpanArgs P Q m b)) c
      (fun a b => (F' a ∧ SpanArgs P Q m a) ∧ (G' b ∧ SpanArgs P Q m b)) := by
  intro a b tr tr' x y hxy ex ey
  obtain ⟨eq,hx,hy⟩ := h _ _ _ _ _ _ ⟨hxy.1.1,hxy.2.1⟩ ex ey
  exact ⟨eq,⟨hx,keepSpan ex hk hxy.1.2⟩,hy,keepSpan ey hk hxy.2.2⟩

theorem bounded_rel {o' : State} {tm tm' : Mem → Mem} (hpc : PowCT powersP ghashP)
    (C : OneCtx s₀ k Ctx W SP Np A D nl al n) (C' : OneCtx o' k Ctx W SP Np A D nl al n)
    (hpw : PowFrom powersP ghashP tm s₀ Ctx W SP D n) (hpw' : PowFrom powersP ghashP tm' o' Ctx W SP D n)
    (geo : SpanLayout s₀ P Q D W SP m n) (geo' : SpanLayout o' P Q D W SP m n)
    (hp : s₀.gpr .rdx = Np) (hl : (s₀.gpr .rcx).toNat = nl) (ha : (s₀.gpr .r9).toNat = al)
    (hR : (s₀.gpr .rsi).toNat = R) (hp' : o'.gpr .rdx = Np) (hl' : (o'.gpr .rcx).toNat = nl)
    (ha' : (o'.gpr .r9).toNat = al) (hR' : (o'.gpr .rsi).toNat = R) (hs : IsShort nl al n) :
    RelCT isa (fun a b => (OneEntry s₀ Ctx W SP A D n a ∧ SpanEntryArgs P Q m a) ∧
      (OneEntry o' Ctx W SP A D n b ∧ SpanEntryArgs P Q m b)) bounded.code fun _ _ => True := by
  obtain ⟨h12,hal,hn,small,-⟩ := hs
  subst h12
  have hRr : R = 10 ∨ R = 12 ∨ R = 14 := hR ▸ C.rounds
  let initial := j012 ++ sizes ++ [.mov .r12 (.reg .r10), .mov .rbx (.reg .rdi)]
  have start := rel_next (rel_env_regs [.r12] (F₁ := fun a => OneEntry s₀ Ctx W SP A D n a ∧ SpanEntryArgs P Q m a)
    (F₂ := fun b => OneEntry o' Ctx W SP A D n b ∧ SpanEntryArgs P Q m b) (fun _ h => h.1.env)
    (fun _ h => h.1.env) (fun _ _ a b r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [a.1.r12,b.1.r12,hp,hp'])
    (c := .block initial) (by dsimp only [initial]; exact ⟨_,by taint_decide⟩))
    (fun _ h => boundedStart_sj C h.1 h.2 hp hl ha hal hn)
    (fun _ h => boundedStart_sj C' h.1 h.2 hp' hl' ha' hal hn)
  rw [hR,hR'] at start
  refine RelCT.seq start ((RelCT.exists_ (P := fun (ts : BitVec 64 × BitVec 64) a b =>
    (SM s₀ Ctx W SP A D R al n (Spec.Gcm.j0 (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np 12)) ts.1 a ∧ SpanArgs P Q m a) ∧
    (SM o' Ctx W SP A D R al n (Spec.Gcm.j0 (ctxH o'.mem Ctx) (bytesAt o'.mem Np 12)) ts.2 b ∧ SpanArgs P Q m b)) fun _ => ?_).mono
    (fun _ _ ⟨⟨x,hx⟩,⟨y,hy⟩⟩ => ⟨(x,y),hx,hy⟩) (fun _ _ h => h))
  exact RelCT.seq (withSpans (pw_rel C C' hpc hpw hpw' small) (by decide +kernel))
    (RelCT.seq (withSpans (zeroG_rel C C') (by decide +kernel))
    (RelCT.seq (withSpans (copyA_rel C C' hal small) (by decide +kernel))
    (RelCT.seq (withSpans (keystream_rel C C' hRr small) (by decide +kernel))
    (RelCT.seq (boundedPayload_rel C C' geo geo' hn small)
    (RelCT.seq (RelCT.seq (lens_rel C C' hal hn small) (gh_rel C C' hpc.gh hpw.gh hpw'.gh small)) tagK_rel)))))

end
end VG.Proof.AesGcm.X86_64.Short

end

/-! Outline the common bounded seal without changing either public caller's stack contract. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.Short
open VG VG.X86_64 VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block)

private theorem bounded_inline_ok : (Code.call bounded.name bounded.code).InlineOk = true := by decide +kernel

theorem bounded_call_ok {k : Nat} {o s : State} {Ctx W SP Np A D : Addr} {nl n al R : Nat} {H J : Block}
    {aad input : List Byte} (C : OneCtx o k Ctx W SP Np A D nl al n) (rsp : s.gpr .rsp = SP)
    (clear : Clear (hole SP) s) (run : WP isa bounded.code s (SealPostFrom o Ctx W SP D n R al H J aad input)) :
    WP isa (.call bounded.name bounded.code) s (SealPostFrom o Ctx W SP D n R al H J aad input) := by
  have cs : Clear (hole (s.gpr .rsp)) s := rsp.symm ▸ clear
  refine WP.mono (WP.of_inline bounded_inline_ok cs run) ?_
  rintro _ ⟨b,hv,u,rfl,_,env,rd,wr,saved,frame,dataEq,tag⟩
  rw [rsp]
  have hf : Frame [hole SP] b.mem (b.patch (hole SP) hv u).mem :=
    fun x hx => State.patch_mem (hx _ (List.mem_singleton_self _))
  have sub : (hole SP).Sub (below SP 24) := below_sub (by decide : 8 ≤ 24) (by decide)
  have dW := C.t_w.symm.sub_right sub
  have dD := C.t_d.symm.sub_right sub
  have bytesD := bytesAt_frame hf (p:=D) (n:=n) (fun r hr => List.mem_singleton.mp hr ▸ dD) (Nat.le_of_lt C.data.ok.lt)
  have bytesW := bytesAt_frame hf (p:=W) (n:=16) (fun r hr => List.mem_singleton.mp hr ▸
    dW.sub_left (Region.sub_prefix (by decide))) (by decide)
  refine ⟨env.keep (fun _ _ => rfl) rfl rfl,rd,wr,saved.frame hf (fun r hr =>
    List.mem_singleton.mp hr ▸ dW.sub_left (Lay.wSub (by decide))),frame.trans (hf.sub ?_),bytesD.trans dataEq,?_⟩
  · intro r hr
    exact ⟨_,by simp,List.mem_singleton.mp hr ▸ sub⟩
  · rw [bytesD,bytesW]; exact tag

end VG.Proof.AesGcm.X86_64.Short

end

/-! The bounded helper needs only the key, IV, AAD, source spans, output and private workspace. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.Short
open VG VG.X86_64 VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)

def sourceRegions (P Q : Addr) (m n : Nat) : List Region :=
  ⟨P,m⟩ :: (if m < n then [⟨Q,n-m⟩] else [])

def spanState (s : State) (M : CtxMode) (K N A P Q D W : Addr) (nl al m n : Nat) : State :=
  s.withRegions ([⟨K,M.len⟩, ⟨N,nl⟩, ⟨A,al⟩] ++ sourceRegions P Q m n) [⟨D,n⟩,⟨W,2560⟩]

section
variable {M : CtxMode} {o s : State} {Ctx W SP Np A P Q D : Addr} {nl al n m k : Nat}
local notation "cut" x => spanState x M Ctx Np A P Q D W nl al m n

private theorem cut_perm (o : State) (hge : 256 ≤ M.len) : Perm Ctx (W+16#64) W (cut o) := by
  have w : Covers [⟨W,2560⟩] (cut o).wr := covers_of_mem (by simp [spanState,State.withRegions])
  refine ⟨?_,?_,w⟩
  · apply covers_prefix (k:=M.len) (covers_of_mem ?_) hge
    simp [spanState,State.withRegions]
  · exact covers_off w (d:=16) (by decide) (by decide)

theorem cut_ctx (C : OneCtx o k Ctx W SP Np A D nl al n) (hge : 256 ≤ M.len) :
    OneCtx (cut o) 0 Ctx W SP Np A D nl al n := by
  let o' := cut o
  have nc : Covers [⟨Np,nl⟩] (o'.rd++o'.wr) := covers_of_mem (by simp [o',spanState,State.withRegions])
  have ac : Covers [⟨A,al⟩] (o'.rd++o'.wr) := covers_of_mem (by simp [o',spanState,State.withRegions])
  have dc : Covers [⟨D,n⟩] o'.wr := covers_of_mem (by simp [o',spanState,State.withRegions])
  exact ⟨C.lay,cut_perm o hge,C.ww,fun _ h => by omega,
    C.dA.sub_left (Region.sub_prefix (by simp)),{ C.nonce with rd := nc },{ C.aad with rd := ac },
    ⟨{ C.data.ok with rd := covers_left dc },dc,C.data.ctx⟩,C.rD,C.rW,C.dE,C.dAD.sub_left (Region.sub_prefix (by simp)),
    C.rounds,C.t_c,C.t_w,C.t_d,C.sp24⟩

theorem cut_ext (X : CtxExt M Ctx (W+16#64) W SP D n o) : CtxExt M Ctx (W+16#64) W SP D n (cut o) :=
  { X with cov := covers_of_mem (by simp [spanState,State.withRegions]) }

theorem cut_entry (hge : 256 ≤ M.len) (E : OneEntry o Ctx W SP A D n s) :
    OneEntry (cut o) Ctx W SP A D n (cut s) :=
  { E with env := { E.env with perm := cut_perm s hge }, rd := rfl, wr := rfl }

theorem cut_geo (g : SpanLayout o P Q D W SP m n) : SpanLayout (cut o) P Q D W SP m n :=
  { g with leftRead := covers_of_mem (by simp [spanState,sourceRegions,State.withRegions]),
           rightRead := fun lt => covers_of_mem (by simp [spanState,sourceRegions,State.withRegions,lt]) }

theorem cut_writable (C : OneCtx o k Ctx W SP Np A D nl al n) (E : OneEntry o Ctx W SP A D n s) :
    Covers (cut s).wr s.wr := by
  rw [E.wr]
  exact Covers.pair C.data.wr C.perm.w

theorem cut_readable (C : OneCtx o k Ctx W SP Np A D nl al n)
    (X : CtxExt M Ctx (W+16#64) W SP D n o) (E : OneEntry o Ctx W SP A D n s)
    (g : SpanLayout o P Q D W SP m n) : Covers ((cut s).rd ++ (cut s).wr) (s.rd ++ s.wr) := by
  have rest := cut_writable (M:=M) (P:=P) (Q:=Q) (m:=m) C E
  rw [E.wr] at rest
  rw [E.rd,E.wr]
  apply covers_append _ (covers_left rest)
  refine Covers.cons X.cov (Covers.cons C.nonce.rd (Covers.cons C.aad.rd (Covers.cons g.leftRead ?_)))
  by_cases lt : m < n
  · simpa only [lt,ite_true] using g.rightRead lt
  · simpa only [lt,ite_false] using (covers_nil (ts:=o.rd++o.wr))

theorem cut_clear (C : OneCtx o k Ctx W SP Np A D nl al n) (X : CtxExt M Ctx (W+16#64) W SP D n o)
    (g : SpanLayout o P Q D W SP m n) (s : State) : Clear (hole SP) (cut s) := by
  let H : (hole SP).Sub (below SP 24) := below_sub (by decide : 8 ≤ 24) (by decide)
  intro r hr
  change r ∈ ([⟨Ctx,M.len⟩, ⟨Np,nl⟩, ⟨A,al⟩] ++ sourceRegions P Q m n) ++ [⟨D,n⟩,⟨W,2560⟩] at hr
  simp only [sourceRegions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with ((rfl|rfl|rfl)|(rfl|hq))|(rfl|rfl)
  · exact X.ct.symm.sub_right H
  · exact C.nonce.stk.symm
  · exact C.aad.stk.symm
  · exact g.leftStack.sub_right H
  · split at hq
    next lt => rw [List.mem_singleton.mp hq]; exact (g.rightStack lt).sub_right H
    next => cases hq
  · exact C.t_d.symm.sub_right H
  · exact C.t_w.symm.sub_right H

/-- An execution of the outlined call and the corresponding trace of the inline body. -/
structure CallRun (s : State) (Q : State → Prop) : Prop where
  witness : ∃ tc a ti b, Exec isa (.call bounded.name bounded.code) s tc a ∧ Q a ∧
    Exec isa bounded.code s ti b ∧ Lifts (s.gpr .rsp - 8) (.call bounded.name bounded.code) tc ti

theorem run_cut (hF : ShortFacts) (C : OneCtx o k Ctx W SP Np A D nl al n)
    (X : CtxExt M Ctx (W+16#64) W SP D n o) (pow : PowOk M powersP ghashP)
    (E : OneEntry o Ctx W SP A D n s) (geo : SpanLayout o P Q D W SP m n)
    (hp : o.gpr .rdx = Np) (hl : (o.gpr .rcx).toNat = nl) (ha : (o.gpr .r9).toNat = al)
    (hs : IsShort nl al n) (args : SpanEntryArgs P Q m s) :
    CallRun s (SealPostFrom o Ctx W SP D n (o.gpr .rsi).toNat al (Spec.Gcm.ctxH o.mem Ctx)
      (Spec.Gcm.j0 (Spec.Gcm.ctxH o.mem Ctx) (bytesAt o.mem Np nl)) (bytesAt o.mem A al) (spanBytes o P Q m n)) := by
  have c' := cut_ctx (M:=M) (m:=m) (P:=P) (Q:=Q) C M.ge
  have e' := cut_entry (M:=M) (Np:=Np) (nl:=nl) (al:=al) (m:=m) (P:=P) (Q:=Q) M.ge E
  have run := bounded_ok hF c' (pow (cut_ext (P:=P) (Q:=Q) (m:=m) (Np:=Np) (A:=A) (nl:=nl) (al:=al) X)).choose_spec
    e' (cut_geo (M:=M) (Ctx:=Ctx) (Np:=Np) (nl:=nl) (A:=A) (al:=al) geo) hp hl ha hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 args.1 args.2.1 args.2.2
  have clear := cut_clear C X geo s
  obtain ⟨ti,b,ex,post⟩ := run
  have ck : (Code.call bounded.name bounded.code).InlineOk = true := by decide +kernel
  have ce : Clear (hole ((cut s).gpr .rsp)) (cut s) := E.rsp.symm ▸ clear
  obtain ⟨hv,unknown,tc,ec,_,lift⟩ := Exec.of_inline ck ex ce
  obtain ⟨w,ret,other,post'⟩ := bounded_call_ok (s := cut s) c' E.rsp clear (show WP isa bounded.code (cut s) _ from ⟨ti,b,ex,post⟩)
  obtain ⟨rfl,rfl⟩ := Exec.det ec other
  obtain ⟨env,_,_,saved,fr,ct,tag⟩ := post'
  have reads := cut_readable C X E geo
  have writes := cut_writable (M:=M) (m:=m) (P:=P) (Q:=Q) C E
  have cRun := Exec.widen ec reads writes
  have iRun := Exec.widen ex reads writes
  simp only [spanState,State.withRegions_withRegions] at cRun iRun
  rw [show s.withRegions s.rd s.wr = s from rfl] at cRun iRun
  refine ⟨_,_,_,_,cRun,?_,iRun,lift⟩
  refine ⟨?_,E.rd,E.wr,saved,fr,ct,tag⟩
  exact { env with perm := (C.perm.of_eq E.rd E.wr) }

theorem CallRun.wp {V : State → Prop} (h : CallRun s V) :
    WP isa (.call bounded.name bounded.code) s V := by
  obtain ⟨_,_,_,_,ec,post,_,_⟩ := h.witness
  exact ⟨_,_,ec,post⟩

theorem CallRun.rel {F : State → State → Prop} (runs : ∀ a b, F a b → CallRun a (fun _ => True) ∧ CallRun b (fun _ => True))
    (rsp : ∀ a b, F a b → a.gpr .rsp = b.gpr .rsp)
    (ct : RelCT isa F bounded.code (fun _ _ => True)) : RelCT isa F (.call bounded.name bounded.code) (fun _ _ => True) := by
  intro a b ta tb a' b' h aRun bRun
  obtain ⟨ra,rb⟩ := runs a b h
  obtain ⟨_,_,ia,_,ea,_,xa,la⟩ := ra.witness
  obtain ⟨_,_,ib,_,eb,_,xb,lb⟩ := rb.witness
  obtain ⟨rfl,_⟩ := Exec.det aRun ea
  obtain ⟨rfl,_⟩ := Exec.det bRun eb
  have eq := (ct _ _ _ _ _ _ h xa xb).1
  rw [eq,rsp _ _ h] at la
  exact ⟨la.unique lb,trivial⟩

theorem CallRun.mono {F G : State → Prop} (h : CallRun s F) (imp : ∀ u, F u → G u) : CallRun s G := by
  obtain ⟨_,_,_,_,ec,post,ei,leak⟩ := h.witness
  exact ⟨_,_,_,_,ec,imp _ post,ei,leak⟩

end
end VG.Proof.AesGcm.X86_64.Short
