module

-- separate module: xmssPk's relational proof and taint checks, which only verify's layer loop needs

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyXmss
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyXmss
public meta import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on RISC-V: `xmssPk` is constant time

Two runs of `xmssPk` from states of `xmssPkContract`'s precondition that
agree on its public data (`scratch`, `idx`, `sig`, `sp`, the signature's
bytes and the message at `oMsg`, so the digits) leak the same trace
(`xmssPk_ct`). Each run keeps the invariants of its own correctness proof
(`VerifyXmss.lean`), with the same digits `D`, chain `c`, step `j` and height
`z`, so two runs agree on the registers that address memory and that the
branches and loops test; the code between the calls of the single-lane
`thash` is constant time by the taint analysis from those registers, for
each of the three sizes; the calls by `thash`'s contract (`RelCT.call`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.XmssPk

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (layout)

variable {p : Params}

/-- Two runs' states agree on the stack pointer and the registers `rs`. -/
abbrev Ag (P : State → State → Prop) (rs : List Reg) : Prop :=
  ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r

theorem sizes (hz : Sz p) : (p.n = 16 ∧ p.len = 35) ∨ (p.n = 24 ∧ p.len = 51) ∨ (p.n = 32 ∧ p.len = 67) := by
  have hl := hz.len
  rcases hz.nv with e | e | e <;> rw [hl, e] <;> simp

/-! ## The blocks, by the taint analysis -/

section
variable {P : State → State → Prop}

theorem ct_nil (hr : Ag P []) : RelCT isa P (.block []) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_stail (hr : Ag P []) : RelCT isa P (.block [.addi .s6 .s6 1, .addi .t0 .s6 (-15)]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_pinit (hr : Ag P []) : RelCT isa P (.block [.li .s8 0, Thash4.mov .s9 .s3]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_ptail (hh : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9) (hr : Ag P []) :
    RelCT isa P (.block [.addi .s8 .s8 1, .addi .t0 .s8 (-(p.hp : Int))]) fun _ _ => True := by
  rcases hh with h | h | h | h <;> simp only [h] <;> exact taintR _ hr (by taint_decide)

variable (hz : Sz p)
include hz

theorem ct_entry (hr : Ag P [.a0]) :
    RelCT isa P (.seq (.block Verify.xpro) (.seq (Xmss.digits (layout p)) (.block [.li .s5 0]))) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, hn, hl] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_cstart (hr : Ag P [.s2, .s4, .s5]) :
    RelCT isa P (.block (Verify.chainStart p)) fun _ _ => True := by
  simp only [Verify.chainStart]
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.adrsOff, Layout.msgOff, hn, hl] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_sfield (hr : Ag P [.s2]) :
    RelCT isa P (.block (setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 28) .s6)) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.adrsOff, hn] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_argsF (hr : Ag P []) :
    RelCT isa P (.block (thashArgs (layout p) Layout.oA Layout.strideA (2 * p.n + 32))) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, hn, hl] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_argsH (hr : Ag P []) :
    RelCT isa P (.block (thashArgs (layout p) Layout.oA Layout.strideA (3 * p.n + 32))) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, hn, hl] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_argsT (hr : Ag P []) :
    RelCT isa P (.block (thashArgs (layout p) Layout.oB Layout.strideB (p.n + 32 + p.len * p.n))) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, hn, hl] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_ctail (hr : Ag P [.s2, .s5]) :
    RelCT isa P (.block ([Thash4.mov .t4 .s5] ++ mulN p.n .t4 .t5 ++ ([.add .t4 .t4 .s2] : List Instr) ++
        lea .a4 .t4 (Layout.laneB 0 + (layout p).msgOff) ++
        copyWords .a4 0 .s2 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
        ([.addi .s5 .s5 1, .addi .t0 .s5 (-(p.len : Int))] : List Instr))) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.msgOff, hn, hl] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_wfields (hr : Ag P [.s2]) :
    RelCT isa P (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).adrsOff) ++ setField .t2 16 1 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0)) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.adrsOff, hn] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_wcopy (hr : Ag P [.s2]) :
    RelCT isa P (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).msgOff) ++
      copyWords .s2 (Layout.laneA 0 + (layout p).msgOff) .t2 0 (p.n / 8))) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.msgOff, hn] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_pb1 (hr : Ag P []) :
    RelCT isa P (.block ([Thash4.mov .t4 .s8] ++ mulN p.n .t4 .t5 ++
      ([.add .t4 .t4 .s4] : List Instr) ++ movV .t5 (p.len * p.n) ++ ([.add .t4 .t4 .t5, .li .t0 1, .logic .and .t0 .s9 .t0] : List Instr)))
      fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [hn, hl] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_pthen (hr : Ag P [.s2, .t4]) :
    RelCT isa P (.block (copyWordsU .s2 (Layout.laneA 0 + (layout p).msgOff + p.n) .t4 0 (p.n / 8)))
      fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.msgOff, hn] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_pelse (hr : Ag P [.s2, .t4]) :
    RelCT isa P (.block (copyWords .s2 (Layout.laneA 0 + (layout p).msgOff + p.n) .s2
      (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
      copyWordsU .s2 (Layout.laneA 0 + (layout p).msgOff) .t4 0 (p.n / 8))) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.msgOff, hn] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_pfields (hr : Ag P [.s2]) :
    RelCT isa P (.block (setField .s2 (Layout.laneA 0 + (layout p).adrsOff + 16) 2 ++
      setField .s2 (Layout.laneA 0 + (layout p).adrsOff + 20) 0 ++
      ([.addi .t2 .s8 1] : List Instr) ++ setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 24) .t2 ++
      ([.shift .srl .d .s9 .s9 1] : List Instr) ++ setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 28) .s9))
      fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.adrsOff, hn] <;>
    exact taintR _ hr (by taint_decide)

theorem ct_final (hr : Ag P [.s2]) :
    RelCT isa P (.block (copyWords .s2 Layout.oMsg .s2 (Layout.laneA 0 + (layout p).msgOff) (p.n / 8) ++
      restoreRegs 1 Verify.xsaved)) fun _ _ => True := by
  rcases sizes hz with ⟨hn, hl⟩ | ⟨hn, hl⟩ | ⟨hn, hl⟩ <;> simp only [layout, Layout.msgOff, hn] <;>
    exact taintR _ hr (by taint_decide)

end

/-! ## What each run keeps, between the blocks -/

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- A step's hash address keeps `XK`. -/
theorem sfield_ok (hz : Sz p) {t : State} (hx : XK p σ S sig pk a D t) :
    WP isa (.block (setFieldR .s2 (Layout.laneA 0 + (layout p).adrsOff + 28) .s6)) t (XK p σ S sig pk a D) := by
  have hn32 := hz.n32
  have eA : Layout.laneA 0 = 1024 := rfl
  simp only [layout, Layout.adrsOff]
  rw [← List.append_nil (setFieldR .s2 _ .s6)]
  refine setFieldR_ok (b := .s2) (r := .s6) (by decide) (by decide) (by rw [eA]; omega)
    (by rw [hx.s2]; exact in_scr hx.wS (by rw [eA]; omega)) fun t₁ P₁ => WP.block_nil ?_
  have f₁ := P₁.frame
  rw [hx.s2] at f₁
  exact hx.step hz (by decide) P₁.keep f₁ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, _, rfl, .inr (.inr (.inl ⟨by omega, by rw [Layout.strideA, eA]; omega⟩))⟩

/-- The fields of lane 0 of `B`'s address keep `XK`. -/
theorem wfields_ok (hz : Sz p) {t : State} (hx : XK p σ S sig pk a D t) :
    WP isa (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).adrsOff) ++ setField .t2 16 1 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0)) t (XK p σ S sig pk a D) := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eB : Layout.laneB 0 = 3488 := rfl
  have hfit := hx.fit
  simp only [layout, Layout.adrsOff]
  rw [← List.append_nil (setField .t2 28 0)]
  simp only [List.append_assoc]
  refine lea_ok (Or.inr (by decide)) (by rw [eB]; omega) fun t₁ o₁ e₁ => ?_
  have e₁' : t₁.gpr .t2 = at' S (Layout.laneB 0 + p.n) := by rw [e₁, hx.s2]
  have al : ∀ i, i % 4 = 0 → i ≤ 28 → (t₁.gpr .t2 + BitVec.ofNat 64 i).toNat % 4 = 0 := fun i h₁ h₂ => by
    rw [e₁', at_add]; exact al4_at hx.reg.scr_al (by rw [eB]; omega) (by rw [eB]; omega)
  have inB : ∀ i, i ≤ 28 → InRegions t.wr (t₁.gpr .t2 + BitVec.ofNat 64 i) 4 := fun i h => by
    rw [e₁', at_add]; exact in_scr hx.wS (by rw [eB]; omega)
  refine setField_ok (b := .t2) (by decide) (d := 16) (v := 1) (by decide) (al 16 rfl (by decide))
    (by rw [o₁.wr]; exact inB 16 (by decide)) fun t₂ P₂ => ?_
  have g₂ : t₂.gpr .t2 = t₁.gpr .t2 := P₂.keep.get _ (by decide)
  refine setFieldR_ok (b := .t2) (r := .s3) (by decide) (by decide) (d := 20) (by decide)
    (by rw [g₂, P₂.keep.wr, o₁.wr]; exact inB 20 (by decide)) fun t₃ P₃ => ?_
  have g₃ : t₃.gpr .t2 = t₁.gpr .t2 := by rw [P₃.keep.get _ (by decide), g₂]
  refine setField_ok (b := .t2) (by decide) (d := 24) (v := 0) (by decide) (by rw [g₃]; exact al 24 rfl (by decide))
    (by rw [g₃, P₃.keep.wr, P₂.keep.wr, o₁.wr]; exact inB 24 (by decide)) fun t₄ P₄ => ?_
  have g₄ : t₄.gpr .t2 = t₁.gpr .t2 := by rw [P₄.keep.get _ (by decide), g₃]
  refine setField_ok (b := .t2) (by decide) (d := 28) (v := 0) (by decide) (by rw [g₄]; exact al 28 rfl (by decide))
    (by rw [g₄, P₄.keep.wr, P₃.keep.wr, P₂.keep.wr, o₁.wr]; exact inB 28 (by decide)) fun t₅ P₅ => WP.block_nil ?_
  have f₂ := P₂.frame
  have f₃ := P₃.frame
  have f₄ := P₄.frame
  have f₅ := P₅.frame
  rw [e₁', at_add] at f₂
  rw [g₂, e₁', at_add] at f₃
  rw [g₃, e₁', at_add] at f₄
  rw [g₄, e₁', at_add] at f₅
  rw [o₁.mem] at f₂
  have F5 : Frame [(⟨at' S (Layout.laneB 0 + p.n + 16), 4⟩ : Region), ⟨at' S (Layout.laneB 0 + p.n + 20), 4⟩,
      ⟨at' S (Layout.laneB 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneB 0 + p.n + 28), 4⟩] t.mem t₅.mem :=
    (((f₂.mono (by simp)).trans (f₃.mono (by simp))).trans (f₄.mono (by simp))).trans (f₅.mono (by simp))
  have K5 : Keep [.t2, .t0] t t₅ := ((o₁.keep.trans ((P₂.keep.trans P₃.keep).trans (P₄.keep.trans P₅.keep)))).mono
    (by decide)
  exact hx.step hz (by decide) K5 F5 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, .inr (.inr (.inr ⟨by omega, by rw [Layout.strideB, eB]; omega⟩))⟩

/-- The start of the path: height 0 and `idx`. -/
theorem pinit_ok (hz : Sz p) {node0 : List Byte} {t : State} (hx : XK p σ S sig pk a D t)
    (hn : bytesAt t.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n = node0) :
    WP isa (.block [.li .s8 0, Thash4.mov .s9 .s3]) t (PI p σ S sig pk a D node0 0) := by
  refine wp_li (imm := 0) (by decide) fun u₃ v₃ => wp_mv fun u₄ v₄ => WP.block_nil ?_
  have K4 : Keep [.s8, .s9] t u₄ := ((upd_only v₃).trans (upd_only v₄)).keep.mono (by decide)
  have m4 : u₄.mem = t.mem := by rw [v₄.mem, v₃.mem]
  exact ⟨hx.step hz (by decide) K4 (W := []) (by rw [m4]; exact Frame.refl _ _) (fun r hr => absurd hr List.not_mem_nil),
    by rw [v₄.other _ (by decide), v₃.gpr],
    by rw [v₄.gpr, v₃.other _ (by decide), hx.s3, Nat.pow_zero, Nat.div_one]; exact ofNat_of_toNat rfl,
    by rw [m4, hn]; rfl⟩

end

/-! ## The calls of `thash` in two runs -/

/-- The values `thash`'s arguments leave. -/
abbrev AV (p : Params) (S : Addr) (o st len : Nat) (u : State) : Prop :=
  u.gpr .a0 = at' S o ∧ u.gpr .a1 = BitVec.ofNat 64 st ∧ u.gpr .a2 = BitVec.ofNat 64 len ∧
    u.gpr .a3 = at' S (o + p.n + 32) ∧ u.gpr .a4 = at' S Layout.oW

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- `thash`'s precondition, from `XK` and its arguments. -/
theorem th1pre (hz : Sz p) {o st len : Nat} (hl : Lane1 o st) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st)
    (hlo : (famOf p).LenOk p.n len) {u : State} (hx : XK p σ S sig pk a D u) (hv : AV p S o st len u) :
    (t1K p).pre (u.callEntry.withRegions [] (t1wr S o st)) := by
  have hn32 := hz.n32
  have hkey : bytesAt u.mem (at' S o) p.n = pk := by
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hx.env.seedA 0 (by decide)
    · exact hx.env.seedB 0 (by decide)
  exact t1pre hx.fit hx.reg.scr_al hl hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 hlp hlm hll
    (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) hlo (by rw [hx.sp]; exact hx.reg.sp_al)
    (by rw [hx.sp]; exact hx.reg.sp_le) (by rw [hx.sp]; exact hx.reg.stk_scr) (by rw [hkey]; exact hx.env.ready)

end

section
variable {σ₁ σ₂ : State} {S sig : Addr} {pk₁ a₁ pk₂ a₂ : List Byte} {D : List Nat}

/-- A call of the single-lane `thash` in two runs, each with `XK`. -/
theorem th1_rel (hz : Sz p) {t1 : Prog isa} (hv : T1Ok p t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub t1) (name : String) {o st len : Nat} (hl : Lane1 o st)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) (hsp : σ₁.sp = σ₂.sp)
    (hargs : ∀ {P : State → State → Prop}, Ag P [] →
      RelCT isa P (.block (thashArgs (layout p) o st len)) fun _ _ => True)
    {P : State → State → Prop} (hP : ∀ x y, P x y → XK p σ₁ S sig pk₁ a₁ D x ∧ XK p σ₂ S sig pk₂ a₂ D y) :
    RelCT isa P (thashCall (layout p) name t1 o st len) fun _ _ => True := by
  refine RelCT.seq (RelCT.mono (RelCT.wp (F₁ := fun u => XK p σ₁ S sig pk₁ a₁ D u ∧ AV p S o st len u)
      (F₂ := fun u => XK p σ₂ S sig pk₂ a₂ D u ∧ AV p S o st len u)
      (hargs fun x y h => ⟨by rw [(hP x y h).1.sp, (hP x y h).2.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
      fun x y h => ⟨WP.mono (targs1_ok hz hl hll (hP x y h).1.s2) fun u hu =>
          show XK p σ₁ S sig pk₁ a₁ D u ∧ AV p S o st len u from ⟨(hP x y h).1.step hz (by decide) hu.1.keep (W := []) (by rw [hu.1.mem]; exact Frame.refl _ _)
            (fun r hr => absurd hr List.not_mem_nil), hu.2⟩,
        WP.mono (targs1_ok hz hl hll (hP x y h).2.s2) fun u hu =>
          show XK p σ₂ S sig pk₂ a₂ D u ∧ AV p S o st len u from ⟨(hP x y h).2.step hz (by decide) hu.1.keep (W := []) (by rw [hu.1.mem]; exact Frame.refl _ _)
            (fun r hr => absurd hr List.not_mem_nil), hu.2⟩⟩) (fun _ _ h => h) fun _ _ h => h.2) ?_
  refine RelCT.call hv hct [] (t1wr S o st) fun x y ⟨⟨xa, va⟩, ⟨xb, vb⟩⟩ => ?_
  obtain ⟨c₁, w₁⟩ := t1cov xa.wS hl
  obtain ⟨c₂, w₂⟩ := t1cov xb.wS hl
  refine ⟨th1pre hz hl hlp hlm hll hlo xa va, th1pre hz hl hlp hlm hll hlo xb vb, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    c₁, w₁, c₂, w₂⟩
  · rw [ceg _ _ (by decide), ceg _ _ (by decide), va.1, vb.1]
  · rw [ceg _ _ (by decide), ceg _ _ (by decide), va.2.1, vb.2.1]
  · rw [ceg _ _ (by decide), ceg _ _ (by decide), va.2.2.1, vb.2.2.1]
  · rw [ceg _ _ (by decide), ceg _ _ (by decide), va.2.2.2.1, vb.2.2.2.1]
  · rw [ceg _ _ (by decide), ceg _ _ (by decide), va.2.2.2.2, vb.2.2.2.2]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [xa.sp, xb.sp, hsp]

end

/-! ## The loops in two runs -/

section
variable {σ₁ σ₂ : State} {S sig : Addr} {pk₁ a₁ pk₂ a₂ : List Byte} {D : List Nat}

/-- A step of a chain, in two runs. -/
theorem step_rel (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1) (hd : sdepth f.t1 ≤ t4Stack) (hsp : σ₁.sp = σ₂.sp)
    {c : Nat} (m : Nat) :
    RelCT isa (fun x y => StI p σ₁ S sig pk₁ a₁ D c m x ∧ StI p σ₂ S sig pk₂ a₂ D c m y)
      (Verify.stepBody p f) fun _ _ => True := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  unfold Verify.stepBody
  refine relSeq (B₁ := XK p σ₁ S sig pk₁ a₁ D) (B₂ := XK p σ₂ S sig pk₂ a₂ D)
    (ct_sfield hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.2.2.xk.sp, hy.2.2.xk.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.2.2.xk.s2, hy.2.2.xk.s2]⟩)
    (fun u hu => sfield_ok hz hu.2.2.xk) (fun u hu => sfield_ok hz hu.2.2.xk) ?_
  refine relSeq (B₁ := XK p σ₁ S sig pk₁ a₁ D) (B₂ := XK p σ₂ S sig pk₂ a₂ D)
    (th1_rel hz hv hct f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩) (by omega) (by omega) (by simp only [Layout.strideA]; omega)
      (fokX hz).lenF hsp (fun hr => ct_argsF hz hr) fun _ _ h => h)
    (fun u hu => th1_ok hz hv hd f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩) (by omega) (by omega)
      (by simp only [Layout.strideA]; omega) (fokX hz).lenF hu fun t' X _ _ _ => X)
    (fun u hu => th1_ok hz hv hd f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩) (by omega) (by omega)
      (by simp only [Layout.strideA]; omega) (fokX hz).lenF hu fun t' X _ _ _ => X) ?_
  exact ct_stail fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩

/-- A chain's steps, from its digit, in two runs. -/
theorem steps_rel (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1) (hd : sdepth f.t1 ≤ t4Stack) (hsp : σ₁.sp = σ₂.sp)
    {c : Nat} (hc : c < p.len) (hD : D.getD c 0 < 16) :
    RelCT isa (fun x y =>
        (SI p σ₁ S sig pk₁ a₁ D c (D.getD c 0) x ∧ x.gpr .t0 = BitVec.ofNat 64 (D.getD c 0) - BitVec.ofNat 64 15) ∧
        (SI p σ₂ S sig pk₂ a₂ D c (D.getD c 0) y ∧ y.gpr .t0 = BitVec.ofNat 64 (D.getD c 0) - BitVec.ofNat 64 15))
      (.ite (.zero .t0) (.block []) (.loop (Verify.stepBody p f) (.nonzero .t0))) fun _ _ => True := by
  refine RelCT.ite (fun x y ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ => by rw [Steps.eval_zero, Steps.eval_zero, hx, hy]) ?_ ?_
  · exact ct_nil fun x y ⟨⟨⟨hx, _⟩, ⟨hy, _⟩⟩, _⟩ =>
      ⟨by rw [hx.xk.sp, hy.xk.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩
  · refine RelCT.mono (relLoop (I₁ := StI p σ₁ S sig pk₁ a₁ D c) (I₂ := StI p σ₂ S sig pk₂ a₂ D c)
      (fun m => decide (m ≠ 1)) (fun m => m - 1) (fun m => step_rel hz hv hct hd hsp m)
      (steps_step hz hv hd hc) (steps_step hz hv hd hc) (15 - D.getD c 0)) (fun x y ⟨⟨⟨hx, h0⟩, ⟨hy, _⟩⟩, he⟩ => ?_)
      fun _ _ _ => trivial
    rw [Steps.eval_zero, h0, sub_beq (by omega) (by decide)] at he
    have e : D.getD c 0 ≠ 15 := of_decide_eq_false (Option.some.inj he)
    exact ⟨⟨by omega, Nat.le_refl _, by rw [show 15 - (15 - D.getD c 0) = D.getD c 0 by omega]; exact hx⟩,
      ⟨by omega, Nat.le_refl _, by rw [show 15 - (15 - D.getD c 0) = D.getD c 0 by omega]; exact hy⟩⟩

/-- A chain, in two runs. -/
theorem chain_rel (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1) (hd : sdepth f.t1 ≤ t4Stack) (hsp : σ₁.sp = σ₂.sp)
    (hD : ∀ i < p.len, D.getD i 0 < 16) (m : Nat) :
    RelCT isa (fun x y => ChI p σ₁ S sig pk₁ a₁ D m x ∧ ChI p σ₂ S sig pk₂ a₂ D m y)
      (Verify.chainBody p f) fun _ _ => True := by
  by_cases hm : 1 ≤ m ∧ m ≤ p.len
  swap
  · exact RelCT.of_false fun x y ⟨hx, _⟩ => hm ⟨hx.1, hx.2.1⟩
  have hc : p.len - m < p.len := by omega
  unfold Verify.chainBody
  refine relSeq (B₁ := fun u => SI p σ₁ S sig pk₁ a₁ D (p.len - m) (D.getD (p.len - m) 0) u ∧
      u.gpr .t0 = BitVec.ofNat 64 (D.getD (p.len - m) 0) - BitVec.ofNat 64 15)
    (B₂ := fun u => SI p σ₂ S sig pk₂ a₂ D (p.len - m) (D.getD (p.len - m) 0) u ∧
      u.gpr .t0 = BitVec.ofNat 64 (D.getD (p.len - m) 0) - BitVec.ofNat 64 15)
    (ct_cstart hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.2.2.xk.sp, hy.2.2.xk.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hx.2.2.xk.s2, hy.2.2.xk.s2]
      · rw [hx.2.2.xk.s4, hy.2.2.xk.s4]
      · rw [hx.2.2.s5, hy.2.2.s5]⟩)
    (fun u hu => chainStart_ok hz hc hu.2.2) (fun u hu => chainStart_ok hz hc hu.2.2) ?_
  refine relSeq (B₁ := SI p σ₁ S sig pk₁ a₁ D (p.len - m) 15) (B₂ := SI p σ₂ S sig pk₂ a₂ D (p.len - m) 15)
    (steps_rel hz hv hct hd hsp hc (hD _ hc)) (fun u hu => steps_ok hz hv hd hc (hD _ hc) hu.1 hu.2)
    (fun u hu => steps_ok hz hv hd hc (hD _ hc) hu.1 hu.2) ?_
  exact ct_ctail hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.xk.sp, hy.xk.sp, hsp], fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx.xk.s2, hy.xk.s2]
    · rw [hx.s5, hy.s5]⟩

/-- The chains, in two runs. -/
theorem chains_rel (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1) (hd : sdepth f.t1 ≤ t4Stack) (hsp : σ₁.sp = σ₂.sp)
    (hD : ∀ i < p.len, D.getD i 0 < 16) :
    RelCT isa (fun x y => CI p σ₁ S sig pk₁ a₁ D 0 x ∧ CI p σ₂ S sig pk₂ a₂ D 0 y)
      (.loop (Verify.chainBody p f) (.nonzero .t0)) fun _ _ => True := by
  have hl := hz.len
  exact RelCT.mono (relLoop (I₁ := ChI p σ₁ S sig pk₁ a₁ D) (I₂ := ChI p σ₂ S sig pk₂ a₂ D)
    (fun m => decide (m ≠ 1)) (fun m => m - 1) (chain_rel hz hv hct hd hsp hD)
    (chains_step hz hv hd hD) (chains_step hz hv hd hD) p.len)
    (fun x y ⟨hx, hy⟩ => ⟨⟨by omega, Nat.le_refl _, by rw [Nat.sub_self]; exact hx⟩,
      ⟨by omega, Nat.le_refl _, by rw [Nat.sub_self]; exact hy⟩⟩) fun _ _ _ => trivial

/-- The WOTS⁺ public key, in two runs. -/
theorem wotsPk_rel (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1) (hd : sdepth f.t1 ≤ t4Stack) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (fun x y => CI p σ₁ S sig pk₁ a₁ D p.len x ∧ CI p σ₂ S sig pk₂ a₂ D p.len y)
      (Verify.wotsPk p f) fun _ _ => True := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hln := len_n hz
  have hm8 : p.len * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero, Nat.zero_mod]
  unfold Verify.wotsPk
  refine relSeq (B₁ := XK p σ₁ S sig pk₁ a₁ D) (B₂ := XK p σ₂ S sig pk₂ a₂ D)
    (ct_wfields hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.xk.sp, hy.xk.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.xk.s2, hy.xk.s2]⟩)
    (fun u hu => wfields_ok hz hu.xk) (fun u hu => wfields_ok hz hu.xk) ?_
  refine relSeq (B₁ := XK p σ₁ S sig pk₁ a₁ D) (B₂ := XK p σ₂ S sig pk₂ a₂ D)
    (th1_rel hz hv hct f.t1name (o := Layout.oB) (st := Layout.strideB) (.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by simp only [Layout.strideB]; omega)
      (fokX hz).lenT hsp (fun hr => ct_argsT hz hr) fun _ _ h => h)
    (fun u hu => th1_ok hz hv hd f.t1name (o := Layout.oB) (st := Layout.strideB) (.inr ⟨rfl, rfl⟩) (by omega) (by omega)
      (by simp only [Layout.strideB]; omega) (fokX hz).lenT hu fun t' X _ _ _ => X)
    (fun u hu => th1_ok hz hv hd f.t1name (o := Layout.oB) (st := Layout.strideB) (.inr ⟨rfl, rfl⟩) (by omega) (by omega)
      (by simp only [Layout.strideB]; omega) (fokX hz).lenT hu fun t' X _ _ _ => X) ?_
  exact ct_wcopy hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.s2, hy.s2]⟩

/-- A height of the path, in two runs. -/
theorem pbody_rel (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1) (hd : sdepth f.t1 ≤ t4Stack) (hsp : σ₁.sp = σ₂.sp)
    (hidx₁ : (σ₁.gpr .a1).toNat < 2 ^ 32) (hidx : σ₁.gpr .a1 = σ₂.gpr .a1) (hh : p.hp ≤ 9)
    (hhp : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9) {node₁ node₂ : List Byte} (m : Nat) :
    RelCT isa (fun x y => PaI p σ₁ S sig pk₁ a₁ D node₁ m x ∧ PaI p σ₂ S sig pk₂ a₂ D node₂ m y)
      (Verify.pathBody p f) fun _ _ => True := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  by_cases hm : 1 ≤ m ∧ m ≤ p.hp
  swap
  · exact RelCT.of_false fun x y ⟨hx, _⟩ => hm ⟨hx.1, hx.2.1⟩
  have hzh : p.hp - m < p.hp := by omega
  have hidx₂ : (σ₂.gpr .a1).toNat < 2 ^ 32 := hidx ▸ hidx₁
  unfold Verify.pathBody
  refine relSeq (B₁ := P1 p σ₁ S sig pk₁ a₁ D node₁ (p.hp - m)) (B₂ := P1 p σ₂ S sig pk₂ a₂ D node₂ (p.hp - m))
    (ct_pb1 hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.2.2.xk.sp, hy.2.2.xk.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
    (fun u hu => pb1_ok hz hidx₁ hu.2.2) (fun u hu => pb1_ok hz hidx₂ hu.2.2) ?_
  refine relSeq (B₁ := P2 p σ₁ S sig pk₁ a₁ D node₁ (p.hp - m)) (B₂ := P2 p σ₂ S sig pk₂ a₂ D node₂ (p.hp - m))
    (RelCT.ite (fun x y ⟨hx, hy⟩ => by rw [Steps.eval_zero, Steps.eval_zero, hx.t0, hy.t0, hidx])
      (ct_pthen hz fun x y ⟨⟨hx, hy⟩, _⟩ => ⟨by rw [hx.xk.sp, hy.xk.sp, hsp], fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hx.xk.s2, hy.xk.s2]
        · rw [hx.t4, hy.t4]⟩)
      (ct_pelse hz fun x y ⟨⟨hx, hy⟩, _⟩ => ⟨by rw [hx.xk.sp, hy.xk.sp, hsp], fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hx.xk.s2, hy.xk.s2]
        · rw [hx.t4, hy.t4]⟩))
    (fun u hu => pite_ok hz hidx₁ hzh hu) (fun u hu => pite_ok hz hidx₂ hzh hu) ?_
  refine relSeq (B₁ := XK p σ₁ S sig pk₁ a₁ D) (B₂ := XK p σ₂ S sig pk₂ a₂ D)
    (ct_pfields hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.xk.sp, hy.xk.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.xk.s2, hy.xk.s2]⟩)
    (fun u hu => WP.mono (pfields_ok hz hidx₁ hzh hh hu) fun _ h => h.1)
    (fun u hu => WP.mono (pfields_ok hz hidx₂ hzh hh hu) fun _ h => h.1) ?_
  refine relSeq (B₁ := XK p σ₁ S sig pk₁ a₁ D) (B₂ := XK p σ₂ S sig pk₂ a₂ D)
    (th1_rel hz hv hct f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩) (by omega) (by omega) (by simp only [Layout.strideA]; omega)
      (fokX hz).lenH hsp (fun hr => ct_argsH hz hr) fun _ _ h => h)
    (fun u hu => th1_ok hz hv hd f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩) (by omega) (by omega)
      (by simp only [Layout.strideA]; omega) (fokX hz).lenH hu fun t' X _ _ _ => X)
    (fun u hu => th1_ok hz hv hd f.t1name (o := Layout.oA) (st := Layout.strideA) (.inl ⟨rfl, rfl⟩) (by omega) (by omega)
      (by simp only [Layout.strideA]; omega) (fokX hz).lenH hu fun t' X _ _ _ => X) ?_
  exact ct_ptail hhp fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩

/-- The path, in two runs. -/
theorem path_rel (hz : Sz p) {f : Shake.Fns} (hv : T1Ok p f.t1)
    (hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1) (hd : sdepth f.t1 ≤ t4Stack) (hsp : σ₁.sp = σ₂.sp)
    (hidx₁ : (σ₁.gpr .a1).toNat < 2 ^ 32) (hidx : σ₁.gpr .a1 = σ₂.gpr .a1) (hh1 : 1 ≤ p.hp) (hh : p.hp ≤ 9)
    (hhp : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9) {node₁ node₂ : List Byte} :
    RelCT isa (fun x y => PI p σ₁ S sig pk₁ a₁ D node₁ 0 x ∧ PI p σ₂ S sig pk₂ a₂ D node₂ 0 y)
      (.loop (Verify.pathBody p f) (.nonzero .t0)) fun _ _ => True := by
  have hidx₂ : (σ₂.gpr .a1).toNat < 2 ^ 32 := hidx ▸ hidx₁
  exact RelCT.mono (relLoop (I₁ := PaI p σ₁ S sig pk₁ a₁ D node₁) (I₂ := PaI p σ₂ S sig pk₂ a₂ D node₂)
    (fun m => decide (m ≠ 1)) (fun m => m - 1) (pbody_rel hz hv hct hd hsp hidx₁ hidx hh hhp)
    (path_step hz hv hd hidx₁ hh) (path_step hz hv hd hidx₂ hh) p.hp)
    (fun x y ⟨hx, hy⟩ => ⟨⟨hh1, Nat.le_refl _, by rw [Nat.sub_self]; exact hx⟩,
      ⟨hh1, Nat.le_refl _, by rw [Nat.sub_self]; exact hy⟩⟩) fun _ _ _ => trivial

end

/-! ## The whole function -/

/-- **`xmssPk` is constant time**: two runs from states of `xmssPkContract`'s
precondition that agree on its public data leak the same trace, for any
single-lane `thash` meeting `thash4Contract (famOf p) 1 p.n`. -/
theorem xmssPk_ct (hz : Sz p) {f : Shake.Fns}
    (ht1 : Verified RISCV64.target f.t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth f.t1 ≤ 608)
    (hhp : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9) :
    ConstantTime isa (xmssPkContract p).pre (xmssPkContract p).pub (Verify.xmssPk p f) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hh1 : 1 ≤ p.hp := by omega
  have hh : p.hp ≤ 9 := by omega
  have hv : T1Ok p f.t1 := ht1.1
  have hct : ConstantTime isa (t1K p).pre (t1K p).pub f.t1 := ht1.2.1
  have hd : sdepth f.t1 ≤ t4Stack := hd1
  obtain ⟨hR₁, ⟨pk₁, a₁, hE₁⟩, hidx₁⟩ := h₁
  obtain ⟨hR₂, ⟨pk₂, a₂, hE₂⟩, -⟩ := h₂
  obtain ⟨p0, p1, p2, hsp, -, pmsg⟩ := hpub
  obtain ⟨S, hS₁⟩ : ∃ S, s₁.gpr .a0 = S := ⟨_, rfl⟩
  have hS₂ : s₂.gpr .a0 = S := p0.symm.trans hS₁
  rw [hS₁] at hR₁ hE₁
  rw [hS₂] at hR₂ hE₂
  rw [hS₁, hS₂] at pmsg
  have hidx32 : (s₁.gpr .a1).toNat < 2 ^ 32 :=
    Nat.lt_of_lt_of_le hidx₁ (Nat.le_trans (Nat.pow_le_pow_right (by decide) hh) (by decide))
  let D := wotsDigits p (bytesAt s₁.mem (at' S Layout.oMsg) p.n)
  have hD : ∀ i < p.len, D.getD i 0 < 16 := fun i _ => by
    have := Proof.SlhDsa.wotsDigits_getD_lt (p := p) (bytesAt s₁.mem (at' S Layout.oMsg) p.n) i
    simp only [Params.w, hz.lgw] at this; exact this
  let sig := s₁.gpr .a2
  refine (?_ : RelCT isa (fun x y => x = s₁ ∧ y = s₂) (Verify.xmssPk p f) fun _ _ => True)
    _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂ |>.1
  unfold Verify.xmssPk
  refine relSeq (A₁ := (· = s₁)) (A₂ := (· = s₂)) (B₁ := CI p s₁ S sig pk₁ a₁ D 0) (B₂ := CI p s₂ S sig pk₂ a₂ D 0)
    (ct_entry hz fun x y ⟨ex, ey⟩ => by
      subst ex ey; exact ⟨hsp, fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact p0⟩)
    (fun u hu => by
      subst hu
      exact WP.mono (entry_ok hz hS₁ hR₁ hE₁) fun t ⟨ht, h5⟩ =>
        ⟨ht, h5, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩)
    (fun u hu => by
      subst hu
      refine WP.mono (entry_ok hz hS₂ hR₂ hE₂) fun t ⟨ht, h5⟩ => ?_
      rw [← pmsg, ← p2] at ht
      exact ⟨ht, h5, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩) ?_
  refine relSeq (B₁ := CI p s₁ S sig pk₁ a₁ D p.len) (B₂ := CI p s₂ S sig pk₂ a₂ D p.len)
    (chains_rel hz hv hct hd hsp hD) (fun u hu => chains_ok hz hv hd hD hu) (fun u hu => chains_ok hz hv hd hD hu) ?_
  refine relSeq
    (B₁ := fun u => XK p s₁ S sig pk₁ a₁ D u ∧ bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
      T p pk₁ (Proof.SlhDsa.adrsOf a₁ 1 (s₁.gpr .a1).toNat 0 0) ((List.range p.len).flatMap (chainEnd p s₁ sig pk₁ a₁ D)))
    (B₂ := fun u => XK p s₂ S sig pk₂ a₂ D u ∧ bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
      T p pk₂ (Proof.SlhDsa.adrsOf a₂ 1 (s₂.gpr .a1).toNat 0 0) ((List.range p.len).flatMap (chainEnd p s₂ sig pk₂ a₂ D)))
    (wotsPk_rel hz hv hct hd hsp) (fun u hu => wotsPk_ok hz hv hd hu) (fun u hu => wotsPk_ok hz hv hd hu) ?_
  refine relSeq
    (B₁ := PI p s₁ S sig pk₁ a₁ D (T p pk₁ (Proof.SlhDsa.adrsOf a₁ 1 (s₁.gpr .a1).toNat 0 0)
      ((List.range p.len).flatMap (chainEnd p s₁ sig pk₁ a₁ D))) 0)
    (B₂ := PI p s₂ S sig pk₂ a₂ D (T p pk₂ (Proof.SlhDsa.adrsOf a₂ 1 (s₂.gpr .a1).toNat 0 0)
      ((List.range p.len).flatMap (chainEnd p s₂ sig pk₂ a₂ D))) 0)
    (ct_pinit fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.sp, hy.1.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
    (fun u hu => pinit_ok hz hu.1 hu.2) (fun u hu => pinit_ok hz hu.1 hu.2) ?_
  refine relSeq (B₁ := PI p s₁ S sig pk₁ a₁ D _ p.hp) (B₂ := PI p s₂ S sig pk₂ a₂ D _ p.hp)
    (path_rel hz hv hct hd hsp hidx32 p1 hh1 hh hhp) (fun u hu => path_ok hz hv hd hidx32 hh1 hh hu)
    (fun u hu => path_ok hz hv hd (p1 ▸ hidx32) hh1 hh hu) ?_
  exact ct_final hz fun x y ⟨hx, hy⟩ => ⟨by rw [hx.xk.sp, hy.xk.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.xk.s2, hy.xk.s2]⟩

end VG.Proof.SlhDsa.RISCV64.XmssPk
