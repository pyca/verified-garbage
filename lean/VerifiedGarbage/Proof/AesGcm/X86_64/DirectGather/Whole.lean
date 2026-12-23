module

public import VerifiedGarbage.Impl.AesGcm.X86_64.DirectGather
public import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
public import VerifiedGarbage.Proof.AesGcm.X86_64.Crypt
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.CryptOk
import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.CT
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Gcm.StreamTo
import VerifiedGarbage.Proof.Framework.Offset


/-! Encrypt a fragment directly from its source, continuing the shared counter stream. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Spec.Gcm (Block)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (Ctr xorKs)

structure PieceInput (Ctx St W SP : Addr) (R : Nat) (Q D : Addr) (n : Nat) (s : State) : Prop where
  env : Env Ctx St W SP s
  rounds : RoundsAt s.mem W R
  src : DataOk St W SP s Q n
  dst : DataW Ctx St W SP s D n
  apart : (⟨Q,n⟩ : Region).Disjoint ⟨D,n⟩
  rbx : s.gpr .r8 = Q
  r12 : s.gpr .r12 = D
  rbp : s.gpr .rbx = BitVec.ofNat 64 n

/-- What a fragment may write: its text, the counter and keystream, the
scratch space, the return address's word, and the slot that holds its source
across the counter call (`pieceSrcO`). -/
abbrev pieceFrame (St W SP D : Addr) (n : Nat) : List Region :=
  ⟨W + BitVec.ofNat 64 232, 8⟩ :: crFrame St W SP D n

theorem Frame.toPiece {St W SP D : Addr} {n : Nat} {m m' : Mem} (f : Frame (crFrame St W SP D n) m m') :
    Frame (pieceFrame St W SP D n) m m' :=
  f.mono fun _ h => List.mem_cons_of_mem _ h

theorem Frame.ofSlot {St W SP D : Addr} {n : Nat} {m m' : Mem}
    (f : Frame [⟨W + BitVec.ofNat 64 232, 8⟩] m m') : Frame (pieceFrame St W SP D n) m m' :=
  f.mono fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..

theorem ctx_pieceFrame {Ctx St W SP : Addr} (L : Lay Ctx St W SP) {s : State} {D : Addr} {n : Nat}
    (hd : DataW Ctx St W SP s D n) : ∀ r ∈ pieceFrame St W SP D n, (⟨Ctx, 256⟩ : Region).Disjoint r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact L.cw'.sub_right (Lay.wSub (by decide))
  · exact ctx_crFrame L hd r hr

structure PieceOutput (Ctx St W SP : Addr) (R : Nat) (icb : Block) (P : Nat)
    (Q D : Addr) (n : Nat) (s t : State) : Prop where
  env : Env Ctx St W SP t
  rounds : RoundsAt t.mem W R
  ctr : Ctr t.mem (St+48#64) (St+64#64) (ciphOf s.mem Ctx R) icb (P+n)
  out : bytesAt t.mem D n = xorKs (ciphOf s.mem Ctx R) icb P (bytesAt s.mem Q n)
  frame : Frame (pieceFrame St W SP D n) s.mem t.mem

/-- Output of a prefix of one fragment, with both cursors ready for the remaining bytes. -/
structure SpanOutput (Ctx St W SP Q D : Addr) (R n k P : Nat) (icb : Block) (s t : State) : Prop where
  head : PieceOutput Ctx St W SP R icb P Q D k s t
  src : t.gpr .r8 = Q + BitVec.ofNat 64 k
  dst : t.gpr .r12 = D + BitVec.ofNat 64 k
  left : t.gpr .rbx = BitVec.ofNat 64 (n-k)

/-- As `SpanOutput`, with the source of the remaining bytes in the slot at
`pieceSrcO` rather than in `r8`. -/
structure WholeOutput (Ctx St W SP Q D : Addr) (R n k P : Nat) (icb : Block) (s t : State) : Prop where
  head : PieceOutput Ctx St W SP R icb P Q D k s t
  src : t.mem.readW (W + BitVec.ofNat 64 232) 64 = Q + BitVec.ofNat 64 k
  dst : t.gpr .r12 = D + BitVec.ofNat 64 k
  left : t.gpr .rbx = BitVec.ofNat 64 (n-k)

/-- As `PieceInput`, with the source in the slot at `pieceSrcO`. -/
structure TailInput (Ctx St W SP : Addr) (R : Nat) (Q D : Addr) (n : Nat) (s : State) : Prop where
  env : Env Ctx St W SP s
  rounds : RoundsAt s.mem W R
  src : DataOk St W SP s Q n
  dst : DataW Ctx St W SP s D n
  apart : (⟨Q,n⟩ : Region).Disjoint ⟨D,n⟩
  slot : s.mem.readW (W + BitVec.ofNat 64 232) 64 = Q
  r12 : s.gpr .r12 = D
  rbp : s.gpr .rbx = BitVec.ofNat 64 n

variable {Ctx St W SP Q D : Addr} {R n P : Nat} {s : State} {icb : Block}

private theorem TailInput.mid (p : TailInput Ctx St W SP R Q D n s) (align : n=0 ∨ P%16=0) :
    CrMid Ctx St W SP R icb P D n s.mem 0 s := by
  refine ⟨p.env, Nat.zero_le _, by simpa using p.r12, by simpa using p.rbp, p.dst, p.rounds,
    fun h => by simpa using h, fun _ => ?_, rfl, by simpa using align, Frame.refl _ _⟩
  simp [bytesAt, xorKs]

theorem tail_ok (v : GcmImpl) (L : Lay Ctx St W SP) (p : TailInput Ctx St W SP R Q D n s)
    (short : n < 16) (align : n=0 ∨ P%16=0)
    (ctr : Ctr s.mem (St+48#64) (St+64#64) (ciphOf s.mem Ctx R) icb P) :
    WP isa (cryptTailG v.callees true DirectGather.pieceSrcO) s (PieceOutput Ctx St W SP R icb P Q D n s) := by
  have src : TailSrc true DirectGather.pieceSrcO St W SP s s.mem D 0 n Q := by
    simp only [TailSrc, ↓reduceIte, Nat.sub_zero]
    exact ⟨⟨by decide, by decide⟩, p.slot, p.src, Or.inr (by simpa using p.apart), trivial⟩
  refine (cryptTailG_ok v L true _ (p.mid align) (by simpa using short) rfl src).mono fun t h =>
    ⟨h.env, h.rounds, h.ctr ctr, ?_, Frame.toPiece h.frame⟩
  simpa [bytesAt] using h.out ctr

theorem tail_rel (v : GcmImpl) (L : Lay Ctx St W SP) {t : State}
    (p : TailInput Ctx St W SP R Q D n s) (q : TailInput Ctx St W SP R Q D n t)
    (align : n=0 ∨ P%16=0) :
    ∀ tr u, Exec isa (cryptTailG v.callees true DirectGather.pieceSrcO) s tr u →
      ∀ tr' u', Exec isa (cryptTailG v.callees true DirectGather.pieceSrcO) t tr' u' → tr = tr' := by
  intro tr u a tr' u' b
  exact (cryptTailG_rel v L true _ (.inr (.inr rfl)) (Q := Q) (icb₁ := 0) (icb₂ := 0) (P₁ := P) (P₂ := P)
    (R := R) (j := 0) (D := D) (n := n) (m₁ := s.mem) (m₂ := t.mem)
    s t tr tr' u u' ⟨⟨p.mid align, fun _ => ⟨⟨by decide, by decide⟩, p.slot⟩⟩, q.mid align,
      fun _ => ⟨⟨by decide, by decide⟩, q.slot⟩⟩ a b).1

end VG.Proof.AesGcm.X86_64.DirectGather

end

/-! Direct counter-mode call for the full blocks in one gather fragment. -/
@[expose] public section
set_option linter.unusedSimpArgs false
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Impl.AesGcm.X86_64.DirectGather
open VG.Spec.Gcm (Block)
open VG.Proof.Gcm (Ctr)
variable {Ctx St W SP Q D : Addr} {R n : Nat} {s : State}

theorem ctrCallArgs {offset : Nat} (fits : 96 ≤ offset ∧ offset+2048 ≤ 2560) (L : Lay Ctx St W SP) (e : Env Ctx St W SP s)
    (q : DataOk St W SP s Q (16*n)) (d : DataW Ctx St W SP s D (16*n))
    (layout : Q = D ∨ (⟨Q,16*n⟩ : Region).Disjoint ⟨D,16*n⟩) (rounds : R = 10 ∨ R = 12 ∨ R = 14)
    (di : s.gpr .rdi = Ctx) (si : s.gpr .rsi = BitVec.ofNat 64 R)
    (dx : s.gpr .rdx = St+48#64) (cx : s.gpr .rcx = Q) (o : s.gpr .r11 = D)
    (nb : s.gpr .r8 = BitVec.ofNat 64 n) (scr : s.gpr .r9 = W+BitVec.ofNat 64 offset) :
    CtrToCall s Ctx (St+48#64) Q D (W+BitVec.ofNat 64 offset) R n := by
  have ks : Region.Sub ⟨Ctx,240⟩ ⟨Ctx,256⟩ := Region.sub_prefix (by decide)
  have cs : Region.Sub ⟨St+48#64,16⟩ ⟨St,80⟩ := Lay.stSub (by decide)
  have ws : Region.Sub ⟨W+BitVec.ofNat 64 offset,2048⟩ ⟨W,2560⟩ := Lay.wSub fits.2
  refine ⟨di, si, dx, cx, nb, scr, o, rounds, q.wrap, d.ok.wrap, (L.cs.sub_left ks).sub_right cs,
    d.ctx.sub_left ks, (L.cw'.sub_left ks).sub_right ws, (q.st.sub_right cs).symm,
    (d.ok.st.sub_right cs).symm, L.st_w (by decide) (.inr fits), layout,
    q.w.sub_right ws, d.ok.w.sub_right ws, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.rsp]; exact L.kc.sub_right ks
  · rw [e.rsp]; exact L.ks.sub_right cs
  · rw [e.rsp]; exact q.stk
  · rw [e.rsp]; exact d.ok.stk
  · rw [e.rsp]; exact L.kw.sub_right ws
  · refine covers_cons ?_ (covers_cons q.rd (covers_cons (covers_left (e.perm.stC (by decide)))
      (covers_cons (covers_left d.wr) (covers_left (e.perm.wC fits.2)))))
    exact fun a m ⟨_, hr, hc⟩ => by
      simp only [List.mem_singleton] at hr
      subst hr
      exact e.perm.ctx a m ⟨_, List.mem_singleton_self _, by
        simp only [Region.Contains] at hc ⊢; omega⟩
  · exact covers_cons (e.perm.stC (by decide)) (covers_cons d.wr (e.perm.wC fits.2))

abbrev wholeArgs : List Instr :=
  ([.mov .rdi (.reg .r13),load .rsi roundsO] : List Instr) ++ ptr .rdx .r14 48 ++ ptr .r9 .r15 scrO ++
    [.mov .rcx (.reg .r8),.mov .r11 (.reg .r12),.mov .rax (.reg .rbx),.alu .and .rbx (imm 15),
    .alu .sub .rax (.reg .rbx),.alu .add .r8 (.reg .rax),store .r8 pieceSrcO,.alu .add .r12 (.reg .rax),
    .mov .r8 (.reg .rax),.shift .shr .r8 4]

structure ArgsOut (Ctx St W SP Q D : Addr) (R n : Nat) (s t : State) : Prop where
  env : Env Ctx St W SP t
  dst : t.gpr .r12 = D + BitVec.ofNat 64 (16*(n/16))
  left : t.gpr .rbx = BitVec.ofNat 64 (n%16)
  call : CtrToCall t Ctx (St+48#64) Q D (W+512#64) R (n/16)
  mem : t.mem = s.mem.writeW (W + BitVec.ofNat 64 232) (Q + BitVec.ofNat 64 (16*(n/16)))
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem whole_args (L : Lay Ctx St W SP) (p : PieceInput Ctx St W SP R Q D n s) :
    WP isa (.block wholeArgs) s (ArgsOut Ctx St W SP Q D R n s) := by
  have hn := p.src.lt
  have hh := p.env.perm.wR (show 176+8≤2560 by decide)
  have hw := p.env.perm.wW (show 232+8≤2560 by decide)
  have mask := and15 (BitVec.ofNat 64 n)
  rw [toNat_ofNat_of_lt hn] at mask
  change BitVec.ofNat 64 n &&& 15#64 = BitVec.ofNat 64 (n%16) at mask
  have span : BitVec.ofNat 64 n - BitVec.ofNat 64 (n%16) = BitVec.ofNat 64 (16*(n/16)) := by
    rw [ofNat_sub (by omega) hn]; congr 1; omega
  have nb := shr4 (16*(n/16)) (by omega)
  have bound : 16*(n/16) ≤ n := by omega
  have pre : Region.Sub ⟨Q,16*(n/16)⟩ ⟨Q,n⟩ := Region.sub_prefix bound
  have e := p.env
  have h13 := e.r13
  have h14 := e.r14
  have h15 := e.r15
  have rr := p.rounds.1
  have bx := p.rbx
  have bp := p.rbp
  have d := p.r12
  unfold wholeArgs load ptr store pieceSrcO
  apply WP.of_runBlock
  refine ⟨_, by xrun [h15, hh, rr, hw], ?_⟩
  generalize ht : (State.setReg _ .r8 _) = t
  have env' : Env Ctx St W SP t := by
    subst t
    exact e.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [gpr_setReg, gpr_arithFlags, gpr_setFlags]) rfl rfl
  subst t
  refine ⟨env', ?_, ?_, ctrCallArgs (offset:=512) (by decide) L env' ((p.src.take bound).of_eq rfl rfl)
    ((p.dst.take bound).of_eq rfl rfl) (.inr ((p.apart.sub_left pre).sub_right (Region.sub_prefix bound))) p.rounds.2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, rfl, rfl⟩
  all_goals simp [gpr_setReg, gpr_arithFlags, gpr_setFlags, mem_setReg, mem_arithFlags, mem_setFlags,
    bp, bx, d, h13, h14, h15, rr, mask, span, nb]

abbrev wholeTest : List Instr :=
  [.mov .rax (.reg .rbx),.shift .shr .rax 4,.alu .test .rax (.reg .rax)]

structure Tested (Ctx St W SP Q D : Addr) (R n : Nat) (s t : State) : Prop where
  input : PieceInput Ctx St W SP R Q D n t
  zero : t.zf = some (decide (n/16=0))
  mem : t.mem=s.mem
  rd : t.rd=s.rd
  wr : t.wr=s.wr

theorem whole_test (p : PieceInput Ctx St W SP R Q D n s) :
    WP isa (.block wholeTest) s (Tested Ctx St W SP Q D R n s) := by
  have h := p.src.lt
  have bp := p.rbp
  have shift := shr4 n h
  have zero := and_self_beq (a := n/16) (by omega)
  apply WP.of_runBlock
  refine ⟨_, by unfold wholeTest; xrun [bp, shift], ?_⟩
  refine ⟨⟨p.env.keep (fun r hr => ?_) rfl rfl, p.rounds, p.src.of_eq rfl rfl,
    p.dst.of_eq rfl rfl, p.apart, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [gpr_setFlags,gpr_arithFlags,gpr_setReg]
  · simpa [gpr_setFlags,gpr_arithFlags,gpr_setReg] using p.rbx
  · simpa [gpr_setFlags,gpr_arithFlags,gpr_setReg] using p.r12
  · simpa [gpr_setFlags,gpr_arithFlags,gpr_setReg] using p.rbp
  · simp only [zf_arithFlags,zero]

/-- The slot at `pieceSrcO` is apart from the counter call's writes. -/
private theorem slot_apart (L : Lay Ctx St W SP) {k : Nat} (d : DataW Ctx St W SP s D k) :
    ∀ r ∈ [(⟨St+48#64,16⟩ : Region), ⟨D,k⟩, ⟨W+512#64,2048⟩, below SP 8],
      (⟨W + BitVec.ofNat 64 232, 8⟩ : Region).Disjoint r := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (L.st_w (by decide) (.inr ⟨by decide,by decide⟩)).symm
  · exact (d.ok.w.sub_right (Lay.wSub (by decide))).symm
  · exact L.w_w (.inl (by decide)) (by decide) (by decide)
  · exact (L.stk_w (by decide)).symm

theorem whole_ok (v : Proof.Aes.X86_64.Ctr32ToImpl) (L : Lay Ctx St W SP)
    (p : PieceInput Ctx St W SP R Q D n s) {icb : Block} {P : Nat}
    (align : n=0 ∨ P%16=0) (ctr : Ctr s.mem (St+48#64) (St+64#64) (ciphOf s.mem Ctx R) icb P) :
    WP isa (whole ⟨v.callee.name,v.callee.code⟩) s (WholeOutput Ctx St W SP Q D R n (16*(n/16)) P icb s) := by
  refine WP.seq ((whole_test p).mono fun t ht => ?_)
  refine WP.ite (decide (n/16=0)) (show isa.eval .e t = _ from ht.zero) (fun hz => ?_) (fun hz => ?_)
  · have z : n/16=0 := by simpa using hz
    have hw := ht.input.env.perm.wW (show 232+8≤2560 by decide)
    have h15 := ht.input.env.r15
    have bx := ht.input.rbx
    obtain ⟨u, run, hm, hg, hrd, hwr⟩ : ∃ u, runBlock isa [store .r8 pieceSrcO] t = some u ∧
        u.mem = t.mem.writeW (W + BitVec.ofNat 64 232) Q ∧ u.gpr = t.gpr ∧ u.rd = t.rd ∧ u.wr = t.wr := by
      refine ⟨_, by unfold store pieceSrcO; xrun [h15, hw], ?_, ?_, ?_, ?_⟩
      · simp only [bx]
      all_goals rfl
    refine WP.of_runBlock ⟨u, run, ?_⟩
    have fs : Frame [⟨W + BitVec.ofNat 64 232, 8⟩] s.mem u.mem := by
      rw [hm, ht.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) Q (Region.contains_self _ _)
    have apart : ∀ {d k : Nat}, d + k ≤ 80 → ∀ r ∈ [(⟨W + BitVec.ofNat 64 232, 8⟩ : Region)],
        (⟨St + BitVec.ofNat 64 d, k⟩ : Region).Disjoint r := fun h r hr => by
      rw [List.mem_singleton.mp hr]; exact L.st_w h (.inr ⟨by decide, by decide⟩)
    refine ⟨⟨ht.input.env.keep (fun r _ => by rw [hg]) hrd hwr, rounds_frame fs (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)) p.rounds,
      ?_, by simp [z,Spec.Aes.bytesAt,Gcm.xorKs], Frame.ofSlot fs⟩, ?_, ?_, ?_⟩
    · simpa [z] using ctr.congr (blockAt_frame fs (apart (by decide))) (blockAt_frame fs (apart (by decide)))
    · rw [hm, Mem.readW_writeW_self64, z]; simp
    · rw [hg]; simpa [z] using ht.input.r12
    · rw [hg]; simpa [z] using ht.input.rbp
  · have nz : n/16≠0 := by simpa using hz
    have alp := align.resolve_left (by omega)
    refine WP.seq ((whole_args L ht.input).mono fun u a => ?_)
    refine (ctrTo_call v a.call).mono fun t' b => ?_
    have fs : Frame [⟨W + BitVec.ofNat 64 232, 8⟩] s.mem u.mem := by
      rw [a.mem, ht.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have apart : ∀ {d k : Nat}, d + k ≤ 80 → ∀ r ∈ [(⟨W + BitVec.ofNat 64 232, 8⟩ : Region)],
        (⟨St + BitVec.ofNat 64 d, k⟩ : Region).Disjoint r := fun h r hr => by
      rw [List.mem_singleton.mp hr]; exact L.st_w h (.inr ⟨by decide, by decide⟩)
    have cip := ciph_frame fs (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact L.cw'.sub_right (Lay.wSub (by decide))) p.rounds.2
    have ctrU : Ctr u.mem (St+48#64) (St+64#64) (ciphOf u.mem Ctx R) icb P := by
      rw [cip]; exact ctr.congr (blockAt_frame fs (apart (by decide))) (blockAt_frame fs (apart (by decide)))
    have env := a.env.of_saved b.saved b.rd b.wr
    have both := Gcm.ctr_wholeTo ctrU alp b.out b.ctr
    rw [cip] at both
    have bound : 16*(n/16) ≤ n := by omega
    have d := p.dst.take (k:=16*(n/16)) bound
    have q := p.src.take bound
    have srcSame : Spec.Aes.bytesAt u.mem Q (16*(n/16)) = Spec.Aes.bytesAt s.mem Q (16*(n/16)) :=
      bytesAt_frame fs (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact q.w.sub_right (Lay.wSub (by decide))) (by omega_using [q.lt])
    rw [srcSame] at both
    have frame := b.frame
    rw [a.env.rsp] at frame
    have full : Frame (pieceFrame St W SP D (16*(n/16))) s.mem t'.mem := by
      refine (Frame.ofSlot fs).trans (frame.sub fun r hr => ?_)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),Region.sub_prefix (by decide)⟩
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),fun _ h => h⟩
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),fun _ h => h⟩
      · exact ⟨_,by simp,fun _ h => h⟩
    refine ⟨⟨env, rounds_frame full (fun r hr => ?_) p.rounds, both.2, both.1, full⟩, ?_, ?_, ?_⟩
    · simp only [pieceFrame, List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
      · exact (d.ok.w.sub_right (Lay.wSub (by decide))).symm
      · exact (L.st_w (by decide) (.inr ⟨by decide,by decide⟩)).symm
      · exact L.w_w (.inl (by decide)) (by decide) (by decide)
      · exact (L.stk_w (by decide)).symm
    · rw [frame.readW (Region.contains_self _ _) (slot_apart L d) (by decide), a.mem, ht.mem,
        Mem.readW_writeW_self64]
    · rw [b.saved _ (by decide),a.dst]
    · rw [b.saved _ (by decide),a.left]; congr 1; omega

end VG.Proof.AesGcm.X86_64.DirectGather
