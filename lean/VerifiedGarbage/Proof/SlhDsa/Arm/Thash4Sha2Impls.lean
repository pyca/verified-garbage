module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Correct
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Lane
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Build
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Lit
import VerifiedGarbage.Proof.Sha256.Arm.Compress
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
public import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Impl
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Correct
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Lane
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Build
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Sha256.Arm.Compress
meta import VerifiedGarbage.Proof.Framework.Arm.RelCT
meta import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

-- separate module: the record the code above `thash4` and its registration use (`sha2Impl`), with its constant-time
-- proof, which evaluates the code

/-!
# SLH-DSA on ARMv7: the implementation of SHA2's `thash4`

`Thash4Sha2.thash4` meets `thash4Contract sha2Fam 16`: its correctness
(`Thash4Sha2.correct`), its constant time, and a state its precondition holds
in (`thash4Sha2_verified`); it is a `Thash4Impl .sha2 16` (`sha2Impl`).

The taint analysis cannot follow the compression function's saves of
`r4`–`r11` and of its pointers in its scratch space, which the code points
`r3` at with an `add` (`work + 768`, not the base of a region the analysis
knows). So `thash4` is proven constant time by relating two runs (`RelCT`),
piece by piece: the code between the calls by the taint analysis, from the
public arguments for the prologue and from the registers holding the code's
variables afterwards (`r4`–`r9`, which the correctness proof determines from
the public arguments), and each call by the compression function's contract
(`call_rel`: `RelCT.call`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4Sha2

open VG VG.Arm VG.Arm.Steps
open VG.Impl.SlhDsa.Arm.Thash4Sha2 (oBuf oKey oSt oMid oScr save args keyBlock compressAt padding restore thash4 lane
  laneHead msgCopy out)
open VG.Impl.SlhDsa.Arm (lea)
open VG.Proof.SlhDsa.Arm (sha2Fam Thash4Pre thash4Contract Thash4Impl Thash4Fam)

/-! ## The pieces between the calls pass the taint analysis -/

/-- The registers holding the code's variables in a lane. -/
abbrev laneRegs : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9]

theorem ck_pro : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs [.r0, .r1, .r2, .r3, .r4])
    (.block (save ++ args ++ keyBlock)) hc).isSome = true := ⟨_, by taint_decide⟩

theorem ck_keySetup : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs [.r4])
    (.block (([.dp .add .r0 .r4 (.imm (BitVec.ofNat 32 oMid))] : List Instr) ++ lea .r1 .r4 oKey ++
      ([.mov .r2 (.imm 1), .dp .add .r3 .r4 (.imm (BitVec.ofNat 32 oScr))] : List Instr))) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem ck_padding : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs [.r4, .r7, .r8]) padding hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem ck_head : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs laneRegs) (.block laneHead) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem ck_msg : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs laneRegs) msgCopy hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem ck_setup : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs laneRegs)
    (.block (([.dp .add .r0 .r4 (.imm (BitVec.ofNat 32 oSt))] : List Instr) ++ lea .r1 .r4 oBuf ++
      ([Impl.SlhDsa.Arm.mov .r2 .r8, .dp .add .r3 .r4 (.imm (BitVec.ofNat 32 oScr))] : List Instr))) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem ck_out : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs laneRegs) (.block out) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem ck_restore : ∃ hc, (VG.Taint.check taint (VG.Arm.Taint.ofRegs [.r4]) (.block restore) hc).isSome = true :=
  ⟨_, by taint_decide⟩

/-! ## Two runs -/

section CT
variable {σ₁ σ₂ : State} (hp₁ : Thash4Pre sha2Fam 16 σ₁) (hp₂ : Thash4Pre sha2Fam 16 σ₂)
  (hpub : (thash4Contract sha2Fam 16).pub σ₁ σ₂)

include hpub

theorem r0_eq : σ₁.gpr .r0 = σ₂.gpr .r0 := hpub.1
theorem r1_eq : σ₁.gpr .r1 = σ₂.gpr .r1 := hpub.2.1
theorem r2_eq' : σ₁.gpr .r2 = σ₂.gpr .r2 := hpub.2.2.1
theorem r3_eq : σ₁.gpr .r3 = σ₂.gpr .r3 := hpub.2.2.2.1
theorem W_eq : W σ₁ = W σ₂ := hpub.2.2.2.2.1
theorem WA_eq : WA σ₁ = WA σ₂ := by simp only [WA, W_eq hpub]
theorem cnt_eq : cnt σ₁ = cnt σ₂ := by simp only [cnt, r3_eq hpub]
theorem nb_eq' : nb σ₁ = nb σ₂ := by simp only [nb, len, r2_eq' hpub]
theorem laneR_eq (k : Nat) : laneR σ₁ k = laneR σ₂ k := by simp only [laneR, str, r0_eq hpub, r1_eq hpub]

theorem base_agree {s₁ s₂ : State} (h₁ : Base σ₁ s₁) (h₂ : Base σ₂ s₂) :
    s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.gpr .r8 = s₂.gpr .r8 :=
  ⟨by rw [h₁.r4, h₂.r4, W_eq hpub], by rw [h₁.r6, h₂.r6, r1_eq hpub], by rw [h₁.r7, h₂.r7, r2_eq' hpub],
    by rw [h₁.r8, h₂.r8, nb_eq' hpub]⟩

theorem linv_agree {k : Nat} {s₁ s₂ : State} (h₁ : LInv σ₁ k s₁) (h₂ : LInv σ₂ k s₂) :
    VG.Arm.Taint.Agree (VG.Arm.Taint.ofRegs laneRegs) s₁ s₂ := by
  obtain ⟨e4, e6, e7, e8⟩ := base_agree hpub h₁.base h₂.base
  refine VG.Arm.Taint.agree_ofRegs fun r hr => ?_
  simp only [laneRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact e4
  · rw [h₁.r5, h₂.r5, laneR_eq hpub]
  · exact e6
  · exact e7
  · exact e8
  · rw [h₁.r9, h₂.r9, cnt_eq hpub]

include hp₁ hp₂ in
/-- A call of the compression function leaks the same in two runs whose
arguments are the same function of the entry states'. -/
theorem call_rel {st buf n : Nat} (hst : st + 32 ≤ 768) (hbuf : buf + 64 * n ≤ 768)
    (hsep : st + 32 ≤ buf ∨ buf + 64 * n ≤ st) {P : State → State → Prop}
    (hP : ∀ s₁ s₂, P s₁ s₂ → CallArgs σ₁ st buf n s₁ ∧ CallArgs σ₂ st buf n s₂) :
    RelCT isa P (.call "vg_sha256_compress" Impl.Sha256.Arm.compress) fun _ _ => True := by
  refine RelCT.call Proof.Sha256.Arm.compress_verified.1 Proof.Sha256.Arm.compress_verified.2.1
    (callRd σ₁ buf n) (callWr σ₁ st) fun s₁ s₂ hp => ?_
  obtain ⟨a₁, a₂⟩ := hP s₁ s₂ hp
  obtain ⟨p₁, c₁, w₁⟩ := callArgs_pre hp₁ a₁ hst hbuf hsep
  obtain ⟨p₂, c₂, w₂⟩ := callArgs_pre hp₂ a₂ hst hbuf hsep
  have e : WA σ₂ = WA σ₁ := (WA_eq hpub).symm
  have er : callRd σ₂ buf n = callRd σ₁ buf n := by simp only [callRd, e]
  have ew : callWr σ₂ st = callWr σ₁ st := by simp only [callWr, e]
  rw [er, ew] at p₂ c₂
  rw [ew] at w₂
  have ce : ∀ (s : State) (r : Reg), r ∉ linkRegs →
      (s.callEntry.withRegions (callRd σ₁ buf n) (callWr σ₁ st)).gpr r = s.gpr r :=
    fun s r hr => by rw [State.withRegions_gpr]; exact State.callEntry_gpr _ hr
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [ce _ _ (by decide), ce _ _ (by decide), a₁.r0, a₂.r0, W_eq hpub]
  · rw [ce _ _ (by decide), ce _ _ (by decide), a₁.r1, a₂.r1, W_eq hpub]
  · rw [ce _ _ (by decide), ce _ _ (by decide), a₁.r2, a₂.r2]
  · rw [ce _ _ (by decide), ce _ _ (by decide), a₁.r3, a₂.r3, W_eq hpub]

include hp₁ hp₂

/-- A lane, in two runs. -/
theorem lane_rel {k : Nat} (hk : k < cnt σ₁) :
    RelCT isa (fun s₁ s₂ => LInv σ₁ k s₁ ∧ LInv σ₂ k s₂) lane
      (fun s₁ s₂ => (LInv σ₁ (k + 1) s₁ ∧ s₁.z = decide (k + 1 = cnt σ₁)) ∧
        (LInv σ₂ (k + 1) s₂ ∧ s₂.z = decide (k + 1 = cnt σ₂))) := by
  have hk₂ : k < cnt σ₂ := cnt_eq hpub ▸ hk
  have hk4 : k < 4 := by have := (dims hp₁).cnt_le; omega
  have hn := (dims hp₁).nb_hi
  unfold lane compressAt
  have A := rel_agree (F := LInv σ₁ k) (F' := LInv σ₂ k) (G := L1 σ₁ k) (G' := L1 σ₂ k)
    (VG.Arm.Taint.ofRegs laneRegs) (fun _ _ h₁ h₂ => linv_agree hpub h₁ h₂) ck_head
    (fun _ h => head_ok hp₁ hk4 h) (fun _ h => head_ok hp₂ hk4 h)
  have B := rel_agree (F := L1 σ₁ k) (F' := L1 σ₂ k) (G := L2 σ₁ k) (G' := L2 σ₂ k)
    (VG.Arm.Taint.ofRegs laneRegs) (fun _ _ h₁ h₂ => linv_agree hpub h₁.1 h₂.1) ck_msg
    (fun _ h => msgCopy_ok hp₁ hk4 h) (fun _ h => msgCopy_ok hp₂ hk4 h)
  have C₁ := rel_agree (F := L2 σ₁ k) (F' := L2 σ₂ k) (G := L3 σ₁ k) (G' := L3 σ₂ k)
    (VG.Arm.Taint.ofRegs laneRegs) (fun _ _ h₁ h₂ => linv_agree hpub h₁.1 h₂.1) ck_setup
    (fun _ h => setup_ok h) (fun _ h => setup_ok h)
  have C₂ : RelCT isa (fun s₁ s₂ => L3 σ₁ k s₁ ∧ L3 σ₂ k s₂) (.call "vg_sha256_compress" Impl.Sha256.Arm.compress)
      fun s₁ s₂ => L4 σ₁ k s₁ ∧ L4 σ₂ k s₂ :=
    ((call_rel hp₁ hp₂ hpub (st := oSt) (buf := oBuf) (n := nb σ₁) (by decide) (by simp only [oBuf]; omega)
      (by simp only [oBuf, oSt]; omega) fun _ _ h => ⟨h.1.2, by rw [nb_eq' hpub]; exact h.2.2⟩).wp
      fun _ _ h => ⟨laneCall_ok hp₁ h.1, laneCall_ok hp₂ h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2
  have D := rel_agree (F := L4 σ₁ k) (F' := L4 σ₂ k)
    (G := fun t => LInv σ₁ (k + 1) t ∧ t.z = decide (k + 1 = cnt σ₁))
    (G' := fun t => LInv σ₂ (k + 1) t ∧ t.z = decide (k + 1 = cnt σ₂))
    (VG.Arm.Taint.ofRegs laneRegs) (fun _ _ h₁ h₂ => linv_agree hpub h₁.1 h₂.1) ck_out
    (fun _ h => out_ok hp₁ hk h) (fun _ h => out_ok hp₂ hk₂ h)
  exact A.seq (B.seq ((C₁.seq C₂).seq D))

/-- The lanes, in two runs. -/
theorem lanes_rel : ∀ n, RelCT isa (fun s₁ s₂ => ∃ k, n = cnt σ₁ - k ∧ k < cnt σ₁ ∧ LInv σ₁ k s₁ ∧ LInv σ₂ k s₂)
    (.loop lane .ne) (fun s₁ s₂ => LInv σ₁ (cnt σ₁) s₁ ∧ LInv σ₂ (cnt σ₂) s₂) := by
  refine RelCT.loop _ fun n => RelCT.exists_ fun k => fun s₁ s₂ t₁ t₂ s₁' s₂' hP e₁ e₂ => ?_
  obtain ⟨hn, hk, h₁, h₂⟩ := hP
  obtain ⟨ht, ⟨h₁', z₁⟩, ⟨h₂', z₂⟩⟩ := lane_rel hp₁ hp₂ hpub hk s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂⟩ e₁ e₂
  have ev : ∀ s : State, isa.eval .ne s = some (!s.z) := fun _ => rfl
  have ec := cnt_eq hpub
  refine ⟨ht, by rw [ev, ev, z₁, z₂, ec], fun e => ?_, fun e => ?_⟩
  · rw [ev, z₁] at e
    have : k + 1 = cnt σ₁ := by simpa using e
    exact ⟨this ▸ h₁', by rw [← ec, ← this]; exact h₂'⟩
  · rw [ev, z₁] at e
    have : k + 1 ≠ cnt σ₁ := by simpa using e
    exact ⟨cnt σ₁ - (k + 1), by omega, k + 1, rfl, by omega, h₁', h₂'⟩

theorem rel : RelCT isa (fun s₁ s₂ => s₁ = σ₁ ∧ s₂ = σ₂) thash4 fun _ _ => True := by
  have hc := (dims hp₁).cnt_pos
  unfold thash4 compressAt
  have pro := rel_agree (F := fun s => s = σ₁) (F' := fun s => s = σ₂) (G := ProPost σ₁) (G' := ProPost σ₂)
    (VG.Arm.Taint.ofRegs [.r0, .r1, .r2, .r3, .r4]) (fun s s' e e' => by
      subst e e'
      refine VG.Arm.Taint.agree_ofRegs fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact r0_eq hpub
      · exact r1_eq hpub
      · exact r2_eq' hpub
      · exact r3_eq hpub
      · exact W_eq hpub) ck_pro
    (fun s e => by subst e; exact pro_ok hp₁) (fun s e => by subst e; exact pro_ok hp₂)
  have ks := rel_agree (F := ProPost σ₁) (F' := ProPost σ₂) (G := M2 σ₁) (G' := M2 σ₂)
    (VG.Arm.Taint.ofRegs [.r4]) (fun _ _ h₁ h₂ => VG.Arm.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact (base_agree hpub h₁.base h₂.base).1) ck_keySetup
    (fun _ h => keySetup_ok h) (fun _ h => keySetup_ok h)
  have kc : RelCT isa (fun s₁ s₂ => M2 σ₁ s₁ ∧ M2 σ₂ s₂) (.call "vg_sha256_compress" Impl.Sha256.Arm.compress)
      fun s₁ s₂ => M3 σ₁ s₁ ∧ M3 σ₂ s₂ :=
    ((call_rel hp₁ hp₂ hpub (st := oMid) (buf := oKey) (n := 1) (by decide) (by decide) (by decide)
      fun _ _ h => ⟨h.1.2, h.2.2⟩).wp fun _ _ h => ⟨keyCall_ok hp₁ h.1, keyCall_ok hp₂ h.2⟩).mono
      (fun _ _ h => h) fun _ _ h => h.2
  have pd := rel_agree (F := M3 σ₁) (F' := M3 σ₂) (G := LInv σ₁ 0) (G' := LInv σ₂ 0)
    (VG.Arm.Taint.ofRegs [.r4, .r7, .r8]) (fun _ _ h₁ h₂ => VG.Arm.Taint.agree_ofRegs fun r hr => by
      obtain ⟨e4, -, e7, e8⟩ := base_agree hpub h₁.base h₂.base
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact e4
      · exact e7
      · exact e8) ck_padding
    (fun _ h => padStart_ok hp₁ h) (fun _ h => padStart_ok hp₂ h)
  have lp := (lanes_rel hp₁ hp₂ hpub (cnt σ₁ - 0)).mono
    (fun s₁ s₂ (h : LInv σ₁ 0 s₁ ∧ LInv σ₂ 0 s₂) => ⟨0, rfl, hc, h.1, h.2⟩) fun _ _ h => h
  have rs := rel_agree (F := LInv σ₁ (cnt σ₁)) (F' := LInv σ₂ (cnt σ₂)) (G := fun _ => True) (G' := fun _ => True)
    (VG.Arm.Taint.ofRegs [.r4]) (fun _ _ h₁ h₂ => VG.Arm.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact (base_agree hpub h₁.base h₂.base).1) ck_restore
    (fun _ h => WP.mono (restore_ok hp₁ h) fun _ _ => trivial) (fun _ h => WP.mono (restore_ok hp₂ h) fun _ _ => trivial)
  exact pro.seq ((ks.seq kc).seq (pd.seq (lp.seq (rs.mono (fun _ _ h => h) fun _ _ _ => trivial))))

end CT

theorem ct : ConstantTime isa (thash4Contract sha2Fam 16).pre (thash4Contract sha2Fam 16).pub thash4 :=
  fun _ _ _ _ _ _ h₁ h₂ hpub e₁ e₂ => (rel h₁ h₂ hpub _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## The implementation -/

/-- A state `thash4`'s precondition holds in, for SHA2. -/
def sat : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 128 | .r2 => 64 | .r3 => 1 | .r4 => 0x20000
    | _ => 0
  sp := 0x40000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := []
  wr := [⟨State.addr 0x10000, 512⟩, ⟨State.addr 0x20000, 1024⟩]

theorem sat_pre : Thash4Pre sha2Fam 16 sat :=
  ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ⟨by decide, by decide⟩⟩

theorem thash4Sha2_verified : Verified Arm.target thash4 (thash4Contract sha2Fam 16) :=
  ⟨fun _ hs => by
    obtain ⟨t, s', he, h₁, h₂⟩ := correct hs
    exact ⟨t, s', he, h₁, h₂⟩, ct, ⟨sat, sat_pre⟩⟩

/-- SHA2's `thash4`, for outputs of 16 bytes. -/
def sha2Impl : Thash4Impl .sha2 16 where
  code := thash4
  verified := thash4Sha2_verified
  noFrames := by lit_decide
  codeOk := by lit_decide

end VG.Proof.SlhDsa.Arm.Thash4Sha2
