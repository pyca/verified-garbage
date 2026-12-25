module
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Entry
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend

import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.X86_64.Round

/-!
# ML-DSA verification on x86-64: calls of the samplers

The calls of `vg_mldsa_rej_ntt_poly8` and `vg_mldsa_rej_ntt_poly7_absorb` (seeds at `SB8`) and
`vg_mldsa_sample_in_ball`: what they need of the layout (`…Chk`), what they do
(`…_ok`: the result in `eax`, and the sampled polynomial, as `Outcome`), and
that two runs whose layout registers and seeds agree leak the same (`…_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The 32-bit result of a function, in `rax`. -/
abbrev res (s : State) : BitVec 32 := (s.gpr .rax).setWidth 32

/-! ## `RejNTTPoly` eight times -/

def rej8Chk (bs wbs : List (Reg × Nat)) (a w : Ptr) : Bool :=
  sepB bs (sc oSB8) 272 a 8192 && sepB bs (sc oSB8) 272 w 9216 && sepB bs a 8192 w 9216 &&
    inB bs (sc oSB8) 272 && inB bs a 8192 && inB bs w 9216 && inB wbs a 8192 && inB wbs w 9216

abbrev rej8Args (a w : Ptr) : List (Reg × Arg) := [(.rdi, .ptr (sc oSB8)), (.rsi, .ptr a), (.rdx, .ptr w)]

theorem rej8_args {bs wbs : List (Reg × Nat)} (L : LayOk bs) {a w : Ptr} (hc : rej8Chk bs wbs a w = true) :
    ∀ x ∈ rej8Args a w, x.2.Ok ∧ x.1 ∈ argRegs := by
  simp only [rej8Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, c4⟩, c5⟩, c6⟩, _⟩, _⟩ := hc
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨ptr_ok L c4, by decide⟩, ⟨ptr_ok L c5, by decide⟩, ⟨ptr_ok L c6, by decide⟩⟩

section
variable {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {a w : Ptr}
  (hc : rej8Chk (rbs ++ wbs) wbs a w = true)
include L hc

theorem rej8_cov : Covers ([⟨pa s (sc oSB8), 272⟩] ++ [⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩]) (s.rd ++ s.wr) ∧
    Covers [⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩] s.wr := by
  simp only [rej8Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, c4⟩, _⟩, _⟩, c7⟩, c8⟩ := hc
  exact ⟨Covers.append_left (L.cR c4) (Covers.right (Covers.cons (L.cW c7) (L.cW c8))), Covers.cons (L.cW c7) (L.cW c8)⟩

theorem rej8_pre {s1 : State} (h1 : Args (rej8Args a w) s s1) :
    (rejNTT8Contract X86_64.abi 24).pre
      (s1.callEntry.withRegions [⟨pa s (sc oSB8), 272⟩] [⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩]) := by
  simp only [rej8Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, _⟩, _⟩ := hc
  have g1 : s1.gpr .rdi = pa s (sc oSB8) := h1.r0
  have g2 : s1.gpr .rsi = pa s a := h1.r1
  have g3 : s1.gpr .rdx = pa s w := h1.r2
  sig_pre [rejNTT8Contract, rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs]
  rw [g1, g2, g3, h1.rsp]
  exact ⟨L.sp24, rfl, rfl, L.disj c1, L.disj c2, L.disj c3, L.ret8 c4, L.ret8 c5, L.ret8 c6, L.stk24 c4,
    L.stk24 c5, L.stk24 c6, L.nwp c4, L.nwp c5, L.nwp c6⟩

end

theorem Lay.wseed4 {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s)
    (h : inB (rbs ++ wbs) (sc oSB8) 272 = true) (v : BitVec 64) {k : Nat} (hk : k < 8) :
    seed4 (s.mem.writeW (s.gpr .rsp - 8) v) (pa s (sc oSB8)) k = seed4 s.mem (pa s (sc oSB8)) k := by
  unfold seed4
  refine Proof.MlKem.bytesAt_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact L.wbytes h v (34 * k + i) (by omega_using [hk, hi])

theorem rej8At_ok {P : Prims} (C : CalleeOk P.rej8 (rejNTT8Contract X86_64.abi 24)) {rbs wbs : List (Reg × Nat)}
    {s : State} (L : Lay rbs wbs s) {a w : Ptr} (hc : rej8Chk (rbs ++ wbs) wbs a w = true) :
    WP isa (rej8At P a w) s fun s' => PPostB s s' [(a, 8192), (w, 9216)] ∧ s'.gpr .r15 = s.gpr .r15 ∧
      (res s' = 1 → ∀ k < 8, Reduced s'.mem (poly4 (pa s a) k)) ∧
      ((res s' = 1 ∧ ∀ k < 8, ∃ b : Bounds, rejNTTPoly b.rejNTT (seed4 s.mem (pa s (sc oSB8)) k) =
          some (polyAt s'.mem (poly4 (pa s a) k))) ∨
        (res s' = 0 ∧ ∃ k < 8, rejNTTPoly minBounds.rejNTT (seed4 s.mem (pa s (sc oSB8)) k) = none)) := by
  refine WP.mono (callAt_ok C.correct C.nosp C.depth (rej8_args L.ok hc)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => rej8_pre L hc h1) (rej8_cov L hc).1 (rej8_cov L hc).2)
    fun s' ⟨hP, s1, h1, s₂, hm, hg, hq⟩ => ⟨hP.b, hP.cs .r15 (by decide), ?_⟩
  simp only [rej8Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, c4⟩, _⟩, _⟩, _⟩, _⟩ := hc
  sig_post [rejNTT8Contract, rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs] at hq
  rw [h1.r0, h1.r1, hm, h1.rsp, h1.1.2, hg _ (by decide)] at hq
  simp only [Arg.val] at hq
  obtain ⟨hr, ho⟩ := hq
  refine ⟨hr, ?_⟩
  rcases ho with ⟨h1', hb⟩ | ⟨h0, k, hk, hn⟩
  · exact .inl ⟨h1', fun k hk => by rw [← L.wseed4 c4 _ hk]; exact hb k hk⟩
  · exact .inr ⟨h0, k, hk, by rw [← L.wseed4 c4 _ hk]; exact hn⟩

theorem rej8At_tr {P : Prims} (C : CalleeOk P.rej8 (rejNTT8Contract X86_64.abi 24))
    (hr : RetPub (rejNTT8Contract X86_64.abi 24) P.rej8) {rbs wbs : List (Reg × Nat)}
    (hS : LayOk (rbs ++ wbs)) {a w : Ptr} (hc : rej8Chk (rbs ++ wbs) wbs a w = true) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Lay rbs wbs x ∧ Lay rbs wbs y ∧ SameB x y ∧
      bytesAt x.mem (pa x (sc oSB8)) 272 = bytesAt y.mem (pa y (sc oSB8)) 272) :
    RelCT isa Q (rej8At P a w) fun x y => res x = res y := by
  refine callAtRet_tr C.okMx (hr.mxFree C.mx fun _ _ h => h) (rej8_args hS hc) (by simp only [List.map_cons, List.map_nil]; decide) ?_
  intro x y x1 y1 hp h1 h2
  obtain ⟨Lx, Ly, e, eb⟩ := hQ x y hp
  refine ⟨_, _, _, _, rej8_pre Lx hc h1, rej8_pre Ly hc h2, ?_, (rej8_cov Lx hc).1, (rej8_cov Lx hc).2,
    (rej8_cov Ly hc).1, (rej8_cov Ly hc).2, e.2⟩
  have hc' := hc
  simp only [rej8Chk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨_, c4⟩, c5⟩, c6⟩, _⟩, _⟩ := hc'
  sig_pub [Contract.mxFree, rejNTT8Contract, rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs]
  rw [h1.r0, h1.r1, h1.r2, h2.r0, h2.r1, h2.r2, h1.1.2, h2.1.2, h1.rsp, h2.rsp]
  simp only [Arg.val]
  rw [Lx.wbytesAt c4, Ly.wbytesAt c4, eb]
  exact ⟨by rw [e.2], rfl, e.pa (ptr_bs hS c4), e.pa (ptr_bs hS c5), e.pa (ptr_bs hS c6)⟩

/-! ## `RejNTTPoly` seven times, with blocks absorbed -/

/-- What the call needs of the layout, with `m` blocks of data at `d`. -/
def rej7Chk (bs wbs : List (Reg × Nat)) (a w d : Ptr) (m : Nat) : Bool :=
  sepB bs (sc oSB8) 272 (a.1, a.2 + 1024) 7168 && sepB bs (sc oSB8) 272 w 9216 &&
    sepB bs (a.1, a.2 + 1024) 7168 w 9216 && sepB bs (sc oSB8) 272 (sc 0) 200 &&
    sepB bs (a.1, a.2 + 1024) 7168 (sc 0) 200 && sepB bs w 9216 (sc 0) 200 && sepB bs d (136 * m) (sc 0) 200 &&
    sepB bs d (136 * m) (a.1, a.2 + 1024) 7168 && sepB bs d (136 * m) w 9216 && inB bs a 8192 &&
    inB wbs (a.1, a.2 + 1024) 7168 && inB wbs w 9216 && inB wbs (sc 0) 200 && decide (m ≠ 0) && decide (m ≤ 5)

/-- What `rej7Chk` says. -/
structure Rej7L (bs wbs : List (Reg × Nat)) (a w d : Ptr) (m : Nat) : Prop where
  sa : sepB bs (sc oSB8) 272 (a.1, a.2 + 1024) 7168 = true
  sw : sepB bs (sc oSB8) 272 w 9216 = true
  aw : sepB bs (a.1, a.2 + 1024) 7168 w 9216 = true
  sz : sepB bs (sc oSB8) 272 (sc 0) 200 = true
  az : sepB bs (a.1, a.2 + 1024) 7168 (sc 0) 200 = true
  wz : sepB bs w 9216 (sc 0) 200 = true
  dz : sepB bs d (136 * m) (sc 0) 200 = true
  da : sepB bs d (136 * m) (a.1, a.2 + 1024) 7168 = true
  dw : sepB bs d (136 * m) w 9216 = true
  ia : inB bs a 8192 = true
  wa : inB wbs (a.1, a.2 + 1024) 7168 = true
  ww : inB wbs w 9216 = true
  wz' : inB wbs (sc 0) 200 = true
  m0 : m ≠ 0
  m5 : m ≤ 5

theorem rej7Chk_spec {bs wbs : List (Reg × Nat)} {a w d : Ptr} {m : Nat} (h : rej7Chk bs wbs a w d m = true) :
    Rej7L bs wbs a w d m := by
  simp only [rej7Chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

abbrev rej7Args (a w d : Ptr) (m : Nat) : List (Reg × Arg) :=
  [(.rdi, .ptr (sc oSB8)), (.rsi, .ptr a), (.rdx, .ptr w), (.rcx, .ptr (sc 0)), (.r8, .ptr d), (.r9, .imm (5 - m))]

theorem rej7_args {bs wbs : List (Reg × Nat)} (L : LayOk bs) {a w d : Ptr} {m : Nat} (hc : Rej7L bs wbs a w d m) :
    ∀ x ∈ rej7Args a w d m, x.2.Ok ∧ x.1 ∈ argRegs := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨ptr_ok L (sepB_spec hc.sa).1, by decide⟩, ⟨ptr_ok L hc.ia, by decide⟩, ⟨ptr_ok L (sepB_spec hc.sw).2.1, by decide⟩,
    ⟨ptr_ok L (sepB_spec hc.sz).2.1, by decide⟩, ⟨ptr_ok L (sepB_spec hc.dz).1, by decide⟩,
    ⟨show 5 - m < 2 ^ 31 by omega_using [], by decide⟩⟩

/-- The regions the call may read, and write. -/
abbrev rej7R (s : State) (d : Ptr) (m : Nat) : List Region := [⟨pa s (sc oSB8), 272⟩, ⟨pa s d, 136 * m⟩]
abbrev rej7W (s : State) (a w : Ptr) : List Region := [⟨pa s (a.1, a.2 + 1024), 7168⟩, ⟨pa s w, 9216⟩, ⟨pa s (sc 0), 200⟩]

/-- What a sponge's state holds depends on its bytes. -/
theorem repr_congr {m m' : Mem} {q : Addr} (h : bytesAt m' q 200 = bytesAt m q 200) {rate : Nat} {msg : List Byte}
    (hR : Spec.Sha3.Repr m q rate msg) : Spec.Sha3.Repr m' q rate msg := by
  unfold Spec.Sha3.Repr at hR ⊢
  rw [← hR]
  exact Proof.Sha3.stateAt_congr fun i hi => by
    have := congrArg (·[i]!) h
    rwa [Proof.MlKem.bytesAt_getElem! _ _ hi, Proof.MlKem.bytesAt_getElem! _ _ hi] at this

theorem off_1024 (s : State) (a : Ptr) : pa s a + BitVec.ofNat 64 1024 = pa s (a.1, a.2 + 1024) := by
  simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {a w d : Ptr} {m : Nat}
  (hc : Rej7L (rbs ++ wbs) wbs a w d m)
include L hc

theorem rej7_cov : Covers (rej7R s d m ++ rej7W s a w) (s.rd ++ s.wr) ∧ Covers (rej7W s a w) s.wr := by
  have hw := Covers.cons (L.cW hc.wa) (Covers.cons (L.cW hc.ww) (L.cW hc.wz'))
  exact ⟨Covers.append_left (Covers.cons (L.cR (sepB_spec hc.sa).1) (L.cR (sepB_spec hc.dz).1)) (Covers.right hw), hw⟩

theorem rej7_pre {s1 : State} (h1 : Args (rej7Args a w d m) s s1) :
    (Rej8.gK m .eight).pre (s1.callEntry.withRegions (rej7R s d m) (rej7W s a w)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s1.callEntry.withRegions (rej7R s d m) (rej7W s a w) := ⟨_, rfl⟩
  have g : ∀ {r : Reg}, r ≠ .rsp → σ.gpr r = s1.gpr r := fun {r} hr => by
    rw [hσ, State.withRegions_gpr, State.callEntry_gpr _ hr]
  have gs : σ.gpr .rsp = s.gpr .rsp - 8 := by rw [hσ, State.withRegions_gpr, State.callEntry_rsp, h1.rsp]
  have g0 : σ.gpr .rdi = pa s (sc oSB8) := (g (by decide)).trans h1.r0
  have g1 : σ.gpr .rsi = pa s a := (g (by decide)).trans h1.r1
  have g2 : σ.gpr .rdx = pa s w := (g (by decide)).trans h1.r2
  have g3 : σ.gpr .rcx = pa s (sc 0) := (g (by decide)).trans h1.r3
  have g4 : σ.gpr .r8 = pa s d := (g (by decide)).trans h1.r4
  have g5 : σ.gpr .r9 = BitVec.ofNat 64 (5 - m) := (g (by decide)).trans h1.r5
  have esd : Rej8.sdR σ = ⟨pa s (sc oSB8), 272⟩ := by rw [Rej8.sdR, Rej8.sd, g0]
  have ea : Rej8.aR σ m .eight = ⟨pa s (a.1, a.2 + 1024), 7168⟩ := by
    rw [Rej8.aR, Rej8.aP, Rej8.lo_pos hc.m0, g1, off_1024]; rfl
  have es : Rej8.scrR σ = ⟨pa s w, 9216⟩ := by rw [Rej8.scrR, Rej8.scr, g2]
  have ez : Rej8.stR σ = ⟨pa s (sc 0), 200⟩ := by rw [Rej8.stR, g3]
  have ed : Rej8.datR σ m = ⟨pa s d, 136 * m⟩ := by rw [Rej8.datR, g4]
  have ek : Rej8.stkR σ = ⟨s.gpr .rsp - 8 - 24, 24⟩ := by rw [Rej8.stkR, gs]; rfl
  have er : retR σ = ⟨s.gpr .rsp - 8, 8⟩ := by rw [retR, gs]
  obtain ⟨i1, i2, _⟩ := sepB_spec hc.sa
  obtain ⟨_, i3, _⟩ := sepB_spec hc.sw
  obtain ⟨i4, i5, _⟩ := sepB_spec hc.dz
  rw [← hσ]
  show Rej8.Pre σ m .eight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc.m5, fun _ => ⟨g5, ?_, ?_⟩⟩
  · rw [Proof.Sha3.X86_64.Shake34.mem_ahR hc.m0, esd, g4, hσ, State.withRegions_rd]
  · rw [Proof.Sha3.X86_64.Shake34.mem_ahW hc.m0, ea, es, show Proof.Sha3.X86_64.Shake34.stR σ = _ from ez, hσ,
      State.withRegions_wr]
  · rw [esd, ea]; exact L.disj hc.sa
  · rw [esd, es]; exact L.disj hc.sw
  · rw [ea, es]; exact L.disj hc.aw
  · rw [er, ea]; exact L.ret8 i2
  · rw [er, es]; exact L.ret8 i3
  · rw [ek, esd]; exact L.stk24 i1
  · rw [ek, ea]; exact L.stk24 i2
  · rw [ek, es]; exact L.stk24 i3
  · rw [Rej8.scr, g2]; exact L.nwp i3
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [ez]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [esd]; exact L.disj hc.sz
    · rw [ea]; exact L.disj hc.az
    · rw [es]; exact L.disj hc.wz
    · rw [ed]; exact L.disj hc.dz
    · rw [ek]; exact L.stk24 i5
    · rw [er]; exact L.ret8 i5
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [ed]
    rcases hr with rfl | rfl | rfl
    · rw [ea]; exact L.disj hc.da
    · rw [es]; exact L.disj hc.dw
    · rw [ek]; exact (L.stk24 i4).symm

end

/-- The seven polynomials after that at `a`, if each seed gives one, and the `m` blocks at `d` absorbed. -/
theorem rej7At_ok {P : Prims} (C : RejhOk .eight P.rej7) {rbs wbs : List (Reg × Nat)}
    {s : State} (L : Lay rbs wbs s) {a w d : Ptr} {m : Nat} (hc : Rej7L (rbs ++ wbs) wbs a w d m) :
    WP isa (rej7At P a w d m) s fun s' => PPostB s s' [((a.1, a.2 + 1024), 7168), (w, 9216), (sc 0, 200)] ∧
      s'.gpr .r15 = s.gpr .r15 ∧
      (res s' = 1 → ∀ k < 7, Reduced s'.mem (poly4 (pa s (a.1, a.2 + 1024)) k)) ∧
      ((res s' = 1 ∧ ∀ k < 7, ∃ b : Bounds, rejNTTPoly b.rejNTT (seed4 s.mem (pa s (sc oSB8)) (k + 1)) =
          some (polyAt s'.mem (poly4 (pa s (a.1, a.2 + 1024)) k))) ∨
        (res s' = 0 ∧ ∃ k < 7, rejNTTPoly minBounds.rejNTT (seed4 s.mem (pa s (sc oSB8)) (k + 1)) = none)) ∧
      ∀ msg, Spec.Sha3.Repr s.mem (pa s (sc 0)) 136 msg → msg.length % 136 = 0 →
        Spec.Sha3.Repr s'.mem (pa s (sc 0)) 136 (msg ++ bytesAt s.mem (pa s d) (136 * m)) := by
  refine WP.mono (callAt_ok (C.ok m hc.m0) C.nosp C.depth (rej7_args L.ok hc)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => rej7_pre L hc h1) (rej7_cov L hc).1 (rej7_cov L hc).2)
    fun s' ⟨hP, s1, h1, s₂, hm₂, hg₂, hpost⟩ => ⟨hP.b, hP.cs .r15 (by decide), ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s1.callEntry.withRegions (rej7R s d m) (rej7W s a w) := ⟨_, rfl⟩
  rw [← hσ] at hpost
  have g : ∀ {r : Reg}, r ≠ .rsp → σ.gpr r = s1.gpr r := fun {r} hr => by
    rw [hσ, State.withRegions_gpr, State.callEntry_gpr _ hr]
  have hb : ∀ {q : Ptr} {n : Nat}, inB (rbs ++ wbs) q n = true → bytesAt σ.mem (pa s q) n = bytesAt s.mem (pa s q) n :=
    fun {q n} hi => by
      rw [hσ, State.withRegions_mem, State.callEntry_mem, h1.1.2, h1.rsp]
      exact L.wbytesAt hi _
  obtain ⟨i1, _, _⟩ := sepB_spec hc.sa
  obtain ⟨i4, i5, _⟩ := sepB_spec hc.dz
  have eB : ∀ k < 8, Rej8.B σ k = seed4 s.mem (pa s (sc oSB8)) k := fun k hk =>
    Rej8.seed4_of272 (by rw [Rej8.sd, g (by decide), h1.r0]; exact hb i1) hk
  have ep : ∀ k, poly4 (pa s a) (k + 1) = poly4 (pa s (a.1, a.2 + 1024)) k := fun k => by
    unfold poly4
    rw [← off_1024, show 1024 * (k + 1) = 1024 + 1024 * k by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc]
  obtain ⟨hr, hp, hz⟩ := hpost
  rw [hg₂ .rax (by decide)] at hr
  have hp : ∀ k < 7, (Rej8.L σ (k + 1)).length = 256 → PolyIs s'.mem (poly4 (pa s (a.1, a.2 + 1024)) k)
      (Proof.MlDsa.Sample.toPoly (Rej8.L σ (k + 1))) := fun k hk hl => by
    have := hp (k + 1) (by show k + 1 < 8; omega_using [hk]) (by rw [Rej8.lo_pos hc.m0]; omega_using []) hl
    rw [hm₂, Rej8.aP, g (by decide), h1.r1] at this
    rw [← ep]; exact this
  rw [← and_assoc]
  refine ⟨?_, fun msg hR hl => ?_⟩
  · unfold Rej8.okN at hr
    rw [Rej8.lo_pos hc.m0] at hr
    by_cases hall : ((List.range 8).all fun k => decide (k < 1) || (Rej8.L σ k).length == 256) = true
    · have hr := hr.trans (congrArg _ (ite_eq_left hall))
      have hs : ∀ k < 7, (Rej8.L σ (k + 1)).length = 256 := fun k hk => by
        have := List.all_eq_true.mp hall (k + 1) (List.mem_range.mpr (by omega_using [hk]))
        rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        exact this.resolve_left (by omega_using [])
      refine ⟨fun _ k hk => (hp k hk (hs k hk)).1, .inl ⟨hr, fun k hk => ⟨⟨0, 0, 1008, 0⟩, ?_⟩⟩⟩
      rw [← eB (k + 1) (by omega_using [hk]), Proof.MlDsa.Sample.rejNTT_some (hs k hk), (hp k hk (hs k hk)).2]
    · have hr := hr.trans (congrArg _ (ite_eq_right hall))
      refine ⟨fun h => absurd (hr.symm.trans h) (by decide), .inr ⟨hr, ?_⟩⟩
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Classical.not_forall,
        not_or] at hall
      obtain ⟨k, hk, h1, hn⟩ := hall
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega_using [h1]⟩
      exact ⟨j, by omega_using [hk], by rw [← eB (j + 1) hk]; exact Proof.MlDsa.Sample.rejNTT_none (B := 1008) (by decide) (by decide) hn⟩
  · have hz := hz hc.m0
    rw [show (m != 0) = true by simpa using hc.m0, ite_eq_left rfl, g (r := .rcx) (by decide), h1.r3,
      g (r := .r8) (by decide), h1.r4, hm₂] at hz
    simp only [Arg.val] at hz
    rw [hb i4] at hz
    exact hz msg (repr_congr (hb i5) hR) hl

/-- The result depends only on the seeds, which are public. -/
theorem _root_.VG.Proof.MlDsa.X86_64.RejhOk.retPub {N : Impl.MlDsa.X86_64.Sample.Rej8.Count} {c : Prog isa} (h : RejhOk N c)
    {m : Nat} (hm : m ≠ 0) : RetPub (Rej8.gK m N) c :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ => by
    have hr : ∀ {s t s'}, (Rej8.gK m N).pre s → Exec isa c s t s' →
        (s'.gpr .rax).setWidth 32 = BitVec.ofNat 32 (Rej8.okN s m N.num) := fun {s t s'} hs he => by
      obtain ⟨_, _, he', _, hpost⟩ := h.ok m hm s hs
      obtain ⟨rfl, rfl⟩ := Exec.det he he'
      exact hpost.1
    refine ⟨h.ct m hm s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂, ?_⟩
    have e : Rej8.okN s₁ m N.num = Rej8.okN s₂ m N.num := by
      unfold Rej8.okN
      refine congrArg (fun b : Bool => if b = true then 1 else 0) ?_
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      have es : ∀ k ∈ List.range N.num, Rej8.L s₁ k = Rej8.L s₂ k := fun k hk =>
        congrArg (fun b => Proof.MlDsa.Sample.rnFold [] (Spec.MlDsa.G b 1008))
          (Rej8.seed4_of272 hp.1.2.2.2.2 (Nat.lt_of_lt_of_le (List.mem_range.mp hk) N.num_le))
      exact ⟨fun H k hk => by rw [← es k hk]; exact H k hk, fun H k hk => by rw [es k hk]; exact H k hk⟩
    show _ = _
    rw [hr h₁ e₁, hr h₂ e₂, e]

theorem rej7At_tr {P : Prims} (C : RejhOk .eight P.rej7) {rbs wbs : List (Reg × Nat)}
    (hS : LayOk (rbs ++ wbs)) {a w d : Ptr} {m : Nat} (hc : Rej7L (rbs ++ wbs) wbs a w d m) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Lay rbs wbs x ∧ Lay rbs wbs y ∧ SameB x y ∧
      bytesAt x.mem (pa x (sc oSB8)) 272 = bytesAt y.mem (pa y (sc oSB8)) 272) :
    RelCT isa Q (rej7At P a w d m) fun x y => res x = res y := by
  refine callAtRet_tr (C.ok m hc.m0) (C.retPub hc.m0) (rej7_args hS hc)
    (by simp only [List.map_cons, List.map_nil]; decide) ?_
  intro x y x1 y1 hp h1 h2
  obtain ⟨Lx, Ly, e, eb⟩ := hQ x y hp
  refine ⟨_, _, _, _, rej7_pre Lx hc h1, rej7_pre Ly hc h2, ?_, (rej7_cov Lx hc).1, (rej7_cov Lx hc).2,
    (rej7_cov Ly hc).1, (rej7_cov Ly hc).2, e.2⟩
  obtain ⟨i1, _, _⟩ := sepB_spec hc.sa
  obtain ⟨_, i3, _⟩ := sepB_spec hc.sw
  obtain ⟨i4, i5, _⟩ := sepB_spec hc.dz
  show (_ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp,
    State.callEntry_gpr _ (show Reg.rdi ≠ .rsp by decide), State.callEntry_gpr _ (show Reg.rsi ≠ .rsp by decide),
    State.callEntry_gpr _ (show Reg.rdx ≠ .rsp by decide), State.callEntry_gpr _ (show Reg.rcx ≠ .rsp by decide),
    State.callEntry_gpr _ (show Reg.r8 ≠ .rsp by decide), State.callEntry_mem]
  rw [h1.r0, h1.r1, h1.r2, h1.r3, h1.r4, h2.r0, h2.r1, h2.r2, h2.r3, h2.r4, h1.1.2, h2.1.2, h1.rsp, h2.rsp]
  simp only [Arg.val]
  rw [Lx.wbytesAt i1, Ly.wbytesAt i1, eb]
  exact ⟨⟨e.pa (ptr_bs hS i1), e.pa (ptr_bs hS hc.ia), e.pa (ptr_bs hS i3), by rw [e.2], rfl⟩,
    fun _ => ⟨e.pa (ptr_bs hS i5), e.pa (ptr_bs hS i4)⟩⟩

/-! ## `SampleInBall` -/

def ballChk (bs wbs : List (Reg × Nat)) (ct : Ptr) (len : Nat) (c : Ptr) : Bool :=
  sepB bs ct len c 1024 && sepB bs ct len (sc oSS) 2048 && sepB bs c 1024 (sc oSS) 2048 &&
    inB bs ct len && inB bs c 1024 && inB bs (sc oSS) 2048 && inB wbs c 1024 && inB wbs (sc oSS) 2048

abbrev ballArgs (ct : Ptr) (len tau : Nat) (c : Ptr) : List (Reg × Arg) :=
  [(.rdi, .ptr ct), (.rsi, .imm len), (.rdx, .imm tau), (.rcx, .ptr c), (.r8, .ptr (sc oSS))]

theorem ball_args {bs wbs : List (Reg × Nat)} (L : LayOk bs) {ct c : Ptr} {len tau : Nat}
    (hp : (len, tau) ∈ ballParams) (hc : ballChk bs wbs ct len c = true) :
    ∀ x ∈ ballArgs ct len tau c, x.2.Ok ∧ x.1 ∈ argRegs := by
  simp only [ballChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, c4⟩, c5⟩, c6⟩, _⟩, _⟩ := hc
  simp only [ballParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨ptr_ok L c4, by decide⟩, ⟨show len < 2 ^ 31 by omega_using [hp], by decide⟩, ⟨show tau < 2 ^ 31 by omega_using [hp], by decide⟩,
    ⟨ptr_ok L c5, by decide⟩, ⟨ptr_ok L c6, by decide⟩⟩

section
variable {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay rbs wbs s) {ct c : Ptr} {len tau : Nat}
  (hp : (len, tau) ∈ ballParams) (hc : ballChk (rbs ++ wbs) wbs ct len c = true)
include L hc

omit hp in
theorem ball_cov : Covers ([⟨pa s ct, len⟩] ++ [⟨pa s c, 1024⟩, ⟨pa s (sc oSS), 2048⟩]) (s.rd ++ s.wr) ∧
    Covers [⟨pa s c, 1024⟩, ⟨pa s (sc oSS), 2048⟩] s.wr := by
  simp only [ballChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, c4⟩, _⟩, _⟩, c7⟩, c8⟩ := hc
  exact ⟨Covers.append_left (L.cR c4) (Covers.right (Covers.cons (L.cW c7) (L.cW c8))), Covers.cons (L.cW c7) (L.cW c8)⟩

include hp in
theorem ball_pre {s1 : State} (h1 : Args (ballArgs ct len tau c) s s1) :
    (sampleInBallContract X86_64.abi 16).pre
      (s1.callEntry.withRegions [⟨pa s ct, len⟩] [⟨pa s c, 1024⟩, ⟨pa s (sc oSS), 2048⟩]) := by
  simp only [ballChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, _⟩, _⟩ := hc
  have hl : len < 2 ^ 31 ∧ tau < 2 ^ 31 := by
    simp only [ballParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp; omega_using [hp]
  sig_pre [sampleInBallContract, sampleInBallSig, X86_64.abi, VG.X86_64.argRegs]
  rw [h1.r0, h1.r1, h1.r2, h1.r3, h1.r4, h1.rsp]
  simp only [Arg.val]
  rw [imm64 (show len < 2 ^ 64 by omega_using [hl]), imm32 (show tau < 2 ^ 32 by omega_using [hl])]
  exact ⟨L.sp16, by first | rfl | trivial, by first | rfl | trivial, L.disj c1, L.disj c2, L.disj c3, L.ret8 c4, L.ret8 c5, L.ret8 c6,
    L.stk16 c4, L.stk16 c5, L.stk16 c6, L.nwp c4, L.nwp c5, L.nwp c6, hp⟩

end

theorem ballAt_ok {P : Prims} (C : CalleeOk P.ball (sampleInBallContract X86_64.abi 16)) {rbs wbs : List (Reg × Nat)}
    {s : State} (L : Lay rbs wbs s) {ct c : Ptr} {len tau : Nat} (hp : (len, tau) ∈ ballParams)
    (hc : ballChk (rbs ++ wbs) wbs ct len c = true) :
    WP isa (ballAt P ct len tau c) s fun s' => PPostB s s' [(c, 1024), (sc oSS, 2048)] ∧ s'.gpr .r15 = s.gpr .r15 ∧
      (res s' = 1 → Reduced s'.mem (pa s c)) ∧
      Outcome (fun b => (sampleInBall tau b.ball (bytesAt s.mem (pa s ct) len)).map toRq) (res s')
        (polyAt s'.mem (pa s c)) := by
  refine WP.mono (callAt_ok C.correct C.nosp C.depth (ball_args L.ok hp hc)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => ball_pre L hp hc h1) (ball_cov L hc).1 (ball_cov L hc).2)
    fun s' ⟨hP, s1, h1, s₂, hm, hg, hq⟩ => ⟨hP.b, hP.cs .r15 (by decide), ?_⟩
  have hc' := hc
  simp only [ballChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨_, c4⟩, _⟩, _⟩, _⟩, _⟩ := hc'
  have hl : len < 2 ^ 31 ∧ tau < 2 ^ 31 := by
    simp only [ballParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp; omega_using [hp]
  sig_post [sampleInBallContract, sampleInBallSig, X86_64.abi, VG.X86_64.argRegs] at hq
  rw [h1.r0, h1.r1, h1.r2, h1.r3, hm, h1.rsp, h1.1.2, hg _ (by decide)] at hq
  simp only [Arg.val] at hq
  rw [imm64 (show len < 2 ^ 64 by omega_using [hl]), imm32 (show tau < 2 ^ 32 by omega_using [hl]), L.wbytesAt c4] at hq
  exact hq

theorem ballAt_tr {P : Prims} (C : CalleeOk P.ball (sampleInBallContract X86_64.abi 16)) {rbs wbs : List (Reg × Nat)}
    (hS : LayOk (rbs ++ wbs)) {ct c : Ptr} {len tau : Nat} (hp : (len, tau) ∈ ballParams)
    (hc : ballChk (rbs ++ wbs) wbs ct len c = true) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Lay rbs wbs x ∧ Lay rbs wbs y ∧ SameB x y ∧
      bytesAt x.mem (pa x ct) len = bytesAt y.mem (pa y ct) len) :
    RelCT isa Q (ballAt P ct len tau c) fun _ _ => True := by
  refine callAt_tr C.okMx (C.ctMx fun _ _ h => h) (ball_args hS hp hc) (by simp only [List.map_cons, List.map_nil]; decide) ?_
  intro x y x1 y1 hq h1 h2
  obtain ⟨Lx, Ly, e, eb⟩ := hQ x y hq
  refine ⟨_, _, _, _, ball_pre Lx hp hc h1, ball_pre Ly hp hc h2, ?_, (ball_cov Lx hc).1, (ball_cov Lx hc).2,
    (ball_cov Ly hc).1, (ball_cov Ly hc).2, e.2⟩
  have hc' := hc
  simp only [ballChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨_, c4⟩, c5⟩, c6⟩, _⟩, _⟩ := hc'
  have hl : len < 2 ^ 31 := by
    simp only [ballParams, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp; omega_using [hp]
  sig_pub [Contract.mxFree, sampleInBallContract, sampleInBallSig, X86_64.abi, VG.X86_64.argRegs]
  rw [h1.r0, h1.r1, h1.r2, h1.r3, h1.r4, h2.r0, h2.r1, h2.r2, h2.r3, h2.r4, h1.1.2, h2.1.2, h1.rsp, h2.rsp]
  simp only [Arg.val]
  rw [imm64 (show len < 2 ^ 64 by omega_using [hl]), Lx.wbytesAt c4, Ly.wbytesAt c4, eb]
  exact ⟨by rw [e.2], rfl, e.pa (ptr_bs hS c4), trivial, trivial, e.pa (ptr_bs hS c5), e.pa (ptr_bs hS c6)⟩

end VG.Proof.MlDsa.X86_64.Verify
