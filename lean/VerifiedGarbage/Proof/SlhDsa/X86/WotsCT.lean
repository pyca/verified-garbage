module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.SlhDsa.X86.WotsMain
public import VerifiedGarbage.Proof.SlhDsa.X86.WotsTaint
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.SlhDsa.X86.TabWitness
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: the internal function's proof, which its callers use through `Instances`.

/-!
# SLH-DSA on x86 (32-bit), `wotsLeaves4`: constant time, and `Verified`

The function as pieces (`Piece`, `Proof/MlKem/X86/Piece.lean`): each
straight-line block is checked by the taint analysis (`WotsTaint`) from the
taint `τA rs`, whose public registers and arguments the invariants of both
runs determine alike (`agreeA`); each call of `thash4` is `thashCall_piece`;
the loops' conditions are the counters', which correctness determines. The
invariants of the pieces are those of the correctness proof, from the entry
state (`CI`, `SI`, …). The whole function is the leaf around them, and gives
`Verified` (`wots4_verified`) with a state that satisfies the precondition
(`wsat_pre`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR P0_esp P0_wr LeafEnd LeafPost)

/-! ## Pieces the taint analysis checks from the arguments -/

/-- Code the taint analysis proves constant time from the taint `τ`, which
both runs agree on. -/
theorem pieceTaint {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop}
    {c : Prog isa} (τ : VG.X86.Taint.T)
    (hw : ∀ s₀ s, Pre s₀ → A s₀ s → WP isa c s (B s₀))
    (hA : ∀ s₀ s₀' s s', Pre s₀ → Pre s₀' → Pub s₀ s₀' → A s₀ s → A s₀' s' → VG.X86.Taint.Agree τ s s')
    {hc : Taint.Hint VG.X86.Taint.T} (h : (VG.X86.sseTaint.check τ c hc).isSome = true) :
    Piece Pre Pub A B c where
  wp := hw
  ct _ _ h₀ h₀' hp := RelCT.taint (A := VG.X86.sseTaint) τ (fun _ _ ⟨a, a'⟩ => hA _ _ _ _ h₀ h₀' hp a a') h

variable {p : Params} {stk4 : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- The return address and the arguments `kp` and `sig` are apart from the
regions the body may write. -/
theorem args_wr (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) :
    ∀ r ∈ below (σ.gpr .esp) 16 :: σ.wr, Region.Disjoint ⟨(σ.gpr .esp).setWidth 64, 12⟩ r := by
  have h16 : 16 ≤ (σ.gpr .esp).toNat := by have := hE.esp36; omega_using [this]
  have hfit : (σ.gpr .esp).toNat + 4 + 8 ≤ 2 ^ 32 := by have := hE.reg.sp'; omega_using [this]
  have hsub : Region.Sub ⟨addr (σ.gpr .esp) 4, 8⟩ (argsR σ 3) := Region.sub_prefix (by decide)
  intro r hr
  refine VG.X86.Taint.frame_disjoint (n := 8) hfit ?_ ?_
  · rcases List.mem_cons.mp hr with rfl | hr
    · have e : below (σ.gpr .esp) 16 = ⟨(σ.gpr .esp).setWidth 64 - BitVec.ofNat 64 16, 16⟩ := by
        simp only [below]; rw [Taint.sub_setWidth h16]
      rw [e]; exact Offset.base_disjoint_below _ (by omega_using [])
    · rw [hE.reg.wr_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hE.reg.ret_scr, hE.reg.ret_out]
  · refine Region.Disjoint.sub_left ?_ hsub
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (hE.reg.stk_args.sub_left hE.frame_sub).symm
    · rw [hE.reg.wr_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hE.reg.args_scr, hE.reg.args_out]

theorem argByte16 (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base p stk4 σ S sig kp t)
    (k : Nat) : VG.X86.Taint.argByte t (16 + k) = VG.X86.Taint.argByte σ k := by
  have h16 : 16 ≤ (σ.gpr .esp).toNat := by have := hE.esp36; omega_using [this]
  simp only [VG.X86.Taint.argByte, hb.esp]
  rw [show σ.gpr .esp - 16 = σ.gpr .esp - BitVec.ofNat 32 16 from rfl, Taint.sub_setWidth h16,
    ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem wfA (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base p stk4 σ S sig kp t)
    (rs : List Reg) : VG.X86.Taint.Wf (τA rs) t := by
  have hfit := hE.reg.sp'
  have h16 : 16 ≤ (σ.gpr .esp).toNat := by have := hE.esp36; omega_using [this]
  have hesp : (t.gpr .esp).toNat = (σ.gpr .esp).toNat - 16 := by
    rw [hb.esp, show σ.gpr .esp - 16 = σ.gpr .esp - BitVec.ofNat 32 16 from rfl, sub_toNat h16]
  refine ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => ⟨?_, ?_⟩, fun _ h => (List.not_mem_nil h).elim, ?_, fun _ h => (List.not_mem_nil h).elim,
    fun h => absurd h (Nat.lt_irrefl 0)⟩
  · show (t.gpr .esp).toNat + 16 + 12 ≤ 2 ^ 32
    rw [hesp]; omega_using [hfit, h16]
  · intro r hr
    rw [show VG.X86.Taint.depth (τA rs).stk = 16 + 0 from rfl, argByte16 hE hb, VG.X86.Taint.argByte,
      BitVec.add_zero]
    rw [hb.wr] at hr
    exact args_wr hE r hr
  · show (t.gpr .esp).toNat + 16 < 2 ^ 32
    rw [hesp]; omega_using [hfit, h16]

/-- Two runs in the body agree on `τA rs` when they agree on `rs`, and their
entry states on `esp`, `kp` and `sig`. -/
theorem agreeA {σ' : State} {S' sig' : Addr} {kp' idx' : Nat} {pkSeed' a16' skSeed' : List Byte}
    (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hE' : Entry p stk4 σ' S' sig' kp' idx' pkSeed' a16' skSeed')
    (hz : Sz p) (hesp : σ.gpr .esp = σ'.gpr .esp) (ha0 : arg σ 0 = arg σ' 0) (ha1 : arg σ 1 = arg σ' 1)
    {t t' : State} (hb : Base p stk4 σ S sig kp t) (hb' : Base p stk4 σ' S' sig' kp' t') {rs : List Reg}
    (hrs : ∀ r ∈ rs, t.gpr r = t'.gpr r) : VG.X86.Taint.Agree (τA rs) t t' := by
  have f₁ := hE.reg.sp'; have f₂ := hE'.reg.sp'
  refine ⟨⟨fun r hr => hrs r (by simpa [τA, RegSet.mem_ofList] using hr), fun h => nomatch h⟩, fun h => absurd rfl h,
    wfA hE hb rs, wfA hE' hb' rs, VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty,
    fun _ => by rw [hb.esp, hb'.esp, hesp], fun k h4 hk => ?_⟩
  simp only [τA] at hk
  rw [show VG.X86.Taint.depth (τA rs).stk = 16 from rfl, argByte16 hE hb, argByte16 hE' hb',
    VG.X86.Taint.argByte_eq (n := 12) (by omega_using [f₁]) h4 hk,
    VG.X86.Taint.argByte_eq (n := 12) (by omega_using [f₂]) h4 hk,
    Mem.readW_byte t.mem _ (Nat.mod_lt _ (by omega_using [])),
    Mem.readW_byte t'.mem _ (Nat.mod_lt _ (by omega_using [])),
    hb.arg hE hz (by omega_using [hk]), hb'.arg hE' hz (by omega_using [hk])]
  have : (k - 4) / 4 = 0 ∨ (k - 4) / 4 = 1 := by omega_using [h4, hk]
  rcases this with e | e <;> rw [e]
  exacts [by rw [ha0], by rw [ha1]]

/-! ## The invariants, from the entry state -/

section
variable (p : Params) (stk4 : Nat)

/-- The arguments of the invariants, from the entry state `s₀`. -/
abbrev sigOf (s₀ : State) : Addr := (arg s₀ 1).setWidth 64
abbrev kpOf (s₀ : State) : Nat := (arg s₀ 0).toNat
abbrev idxOf (s₀ : State) : Nat := (arg s₀ 2).toNat
abbrev pkOf (s₀ : State) : List Byte := bytesAt s₀.mem (at' (scrA s₀) (Layout.laneA 0)) p.n
abbrev a16Of (s₀ : State) : List Byte := bytesAt s₀.mem (at' (scrA s₀) (Layout.laneA 0 + p.n)) 16
abbrev skOf (s₀ : State) : List Byte := bytesAt s₀.mem (at' (scrA s₀) Layout.oSkSeed) p.n

abbrev Pre : State → Prop := (wots4Contract p (stk4 + 36)).pre
abbrev Pub : State → State → Prop := (wots4Contract p (stk4 + 36)).pub

abbrev BA (s₀ s : State) : Prop := Base p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) s
abbrev CI (i : Nat) (s₀ s : State) : Prop :=
  ChainInv p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) i s
abbrev PP (i : Nat) (s₀ s : State) : Prop :=
  PrfPost p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) i s
abbrev HM (i : Nat) (s₀ s : State) : Prop :=
  HeadMid p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) i s
abbrev SI (i j : Nat) (s₀ s : State) : Prop :=
  StepI p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) i j s
abbrev SA (i j d : Nat) (s₀ s : State) : Prop :=
  StepAt p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) i j d s
abbrev LM (s₀ s : State) : Prop :=
  LeavesMid p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) s
abbrev DN (s₀ s : State) : Prop :=
  Done p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) s

end

theorem entryOf {s₀ : State} (h : Pre p stk4 s₀) :
    Entry p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀) (idxOf s₀) (pkOf p s₀) (a16Of p s₀) (skOf p s₀) := by
  obtain ⟨hreg, ⟨pk, a, henv⟩, hkp4, hkpN, hidx, hdig⟩ := h
  have e₁ : pk = pkOf p s₀ := (henv.seedA 0 (by decide)).symm
  have e₂ : a = a16Of p s₀ := (henv.adrsA 0 (by decide)).symm
  subst e₁ e₂
  exact ⟨rfl, rfl, rfl, rfl, hreg, henv, rfl, hkp4, hkpN, hidx, hdig⟩

/-- Agreement of two runs in the body, from their entry states and `Base`. -/
theorem agreeB (hz : Sz p) {s₀ s₀' s s' : State} (h₀ : Pre p stk4 s₀) (h₀' : Pre p stk4 s₀')
    (hp : Pub p stk4 s₀ s₀') (hb : BA p stk4 s₀ s) (hb' : BA p stk4 s₀' s') {rs : List Reg}
    (hrs : ∀ r ∈ rs, r ≠ .esp → r ≠ .ebx → s.gpr r = s'.gpr r) : VG.X86.Taint.Agree (τA rs) s s' :=
  agreeA (entryOf h₀) (entryOf h₀') hz hp.2.1 hp.2.2.1 hp.2.2.2 hb hb' fun r hr => by
    by_cases e₁ : r = .esp
    · subst e₁; rw [hb.esp, hb'.esp, hp.2.1]
    by_cases e₂ : r = .ebx
    · subst e₂; rw [hb.ebx, hb'.ebx, hp.1]
    exact hrs r hr e₁ e₂

theorem esi_only {s s' : State} {i : Nat} (h : s.gpr .esi = BitVec.ofNat 32 i) (h' : s'.gpr .esi = BitVec.ofNat 32 i) :
    ∀ r ∈ [Reg.esp, .ebx, .esi], r ≠ .esp → r ≠ .ebx → s.gpr r = s'.gpr r := by
  intro r hr e₁ e₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact absurd rfl e₁
  · exact absurd rfl e₂
  · rw [h, h']

theorem no_more : ∀ r ∈ [Reg.esp, .ebx], r ≠ .esp → r ≠ .ebx → ∀ (s s' : State), s.gpr r = s'.gpr r := by
  intro r hr e₁ e₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact absurd rfl e₁
  · exact absurd rfl e₂

/-- The lanes of `A` for `thash4`. -/
theorem geoA (hz : Sz p) : Geo (famOf p) p.n Layout.oA Layout.strideA (2 * (L p).n + 32) := by
  have hn := hz.n32
  refine ⟨by decide, by decide, ?_, by omega_using [], ?_, ?_, hz.fam.lenF⟩
  · rw [strideA_eq]; omega_using [hn]
  · show (2 * p.n + 32) % 8 = 0; rcases hz.nv with e | e <;> rw [e]
  · rw [strideA_eq]; show 2 * p.n + 32 ≤ 128; omega_using [hn]

/-- The lanes of `B` for `thash4`. -/
theorem geoB (hz : Sz p) : Geo (famOf p) p.n Layout.oB Layout.strideB ((L p).n + 32 + (L p).len * (L p).n) := by
  have hn := hz.n32
  have hl := hz.len
  refine ⟨by decide, by decide, ?_, by omega_using [], ?_, ?_, hz.fam.lenT⟩
  · rw [strideB_eq]; omega_using [hn]
  · show (p.n + 32 + p.len * p.n) % 8 = 0; rw [hl]; rcases hz.nv with e | e <;> rw [e]
  · rw [strideB_eq]; show p.n + 32 + p.len * p.n ≤ 2208; rw [hl]; rcases hz.nv with e | e <;> rw [e] <;> decide

/-! ## The pieces -/

section
variable (hz : Sz p) {t4name : String} {t4 : Prog isa}
  (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
  (hT : TaintOk (L p))
include hz hv hsp hsu hT

omit hT in
/-- A call of `thash4` from states with `Base`. -/
theorem callPiece {A : State → State → Prop} (hA : ∀ s₀ s, Pre p stk4 s₀ → A s₀ s → BA p stk4 s₀ s)
    {o stride len : Nat} (hg : Geo (famOf p) p.n o stride len) :
    Piece (Pre p stk4) (Pub p stk4) A (fun s₀ s' => ∃ s, A s₀ s ∧ TPost (famOf p) p.n o stride len stk4 s s')
      (thashCall t4name t4 o stride len) :=
  thashCall_piece hv hsp hsu hg (fun s₀ => s₀.gpr .ebx) (fun s₀ => s₀.gpr .esp - 16)
    (fun s₀ s h₀ ha => ⟨(hA _ _ h₀ ha).tc (entryOf h₀) hz, (hA _ _ h₀ ha).ebx, (hA _ _ h₀ ha).esp⟩)
    (fun _ _ _ _ hp => ⟨hp.1, by rw [hp.2.1]⟩)

/-- A step of the chains. -/
theorem stepPiece {i j : Nat} (hi : i < p.len) (hj : j < 15) :
    Piece (Pre p stk4) (Pub p stk4) (SI p stk4 i j)
      (fun s₀ s => SI p stk4 i (j + 1) s₀ s ∧ isa.eval .ne s = some (decide (j + 1 < 15)))
      (Wots.stepBody (L p) t4name t4) := by
  obtain ⟨hc, hck⟩ := hT.stepPre
  refine Piece.seq (B := SA p stk4 i j j) ?_ (Piece.seq (B := SA p stk4 i j (j + 1)) ?_ ?_)
  · exact pieceTaint (τA [.esp, .ebx, .esi]) (fun s₀ s h₀ h => stepPre_ok (entryOf h₀) hz hi hj h)
      (fun s₀ s₀' s s' h₀ h₀' hp ⟨_, _, hs⟩ ⟨_, _, hs'⟩ => agreeB hz h₀ h₀' hp hs.base hs'.base (esi_only hs.esi hs'.esi))
      (hc := hc) hck
  · exact (callPiece hz hv hsp hsu (A := SA p stk4 i j j) (fun _ _ _ ⟨_, _, hb, _⟩ => hb) (geoA hz)).mono
      (fun _ _ _ h => h) fun s₀ s' h₀ ⟨s, hs, tp⟩ => stepCall (entryOf h₀) hz hi hs tp
  · exact pieceSse [] (fun s₀ s _ h => stepEnd_ok hj h) (fun _ _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim)
      stepEnd_taint

/-- A chain of the four lanes. -/
theorem chainPiece {i : Nat} (hi : i < p.len) :
    Piece (Pre p stk4) (Pub p stk4) (CI p stk4 i)
      (fun s₀ s => CI p stk4 (i + 1) s₀ s ∧ isa.eval .ne s = some (decide (i + 1 < p.len)))
      (Wots.chainBody (L p) t4name t4) := by
  obtain ⟨hc₁, hck₁⟩ := hT.prf
  obtain ⟨hc₂, hck₂⟩ := hT.hashType
  obtain ⟨hc₃, hck₃⟩ := hT.final
  refine Piece.seq (B := PP p stk4 i) ?_ (Piece.seq (B := HM p stk4 i) ?_ (Piece.seq (B := SI p stk4 i 0) ?_
    (Piece.seq (B := SI p stk4 i 15) ?_ ?_)))
  · exact pieceTaint (τA [.esp, .ebx, .esi]) (fun s₀ s h₀ h => prfs_ok (entryOf h₀) hz hi h)
      (fun s₀ s₀' s s' h₀ h₀' hp h h' => agreeB hz h₀ h₀' hp h.base h'.base (esi_only h.esi h'.esi)) (hc := hc₁) hck₁
  · exact (callPiece hz hv hsp hsu (A := PP p stk4 i) (fun _ _ _ ⟨_, _, hb, _⟩ => hb) (geoA hz)).mono
      (fun _ _ _ h => h) fun s₀ s' h₀ ⟨s, hs, tp⟩ => prfCall (entryOf h₀) hz hi hs tp
  · exact pieceTaint (τA [.esp, .ebx, .esi]) (fun s₀ s h₀ h => hashType_ok (entryOf h₀) hz hi h)
      (fun s₀ s₀' s s' h₀ h₀' hp ⟨_, _, hb, hsi, _⟩ ⟨_, _, hb', hsi', _⟩ => agreeB hz h₀ h₀' hp hb hb' (esi_only hsi hsi'))
      (hc := hc₂) hck₂
  · exact Piece.loop (Inv := fun j => SI p stk4 i j) (N := 15) (by decide) fun j hj => stepPiece hz hv hsp hsu hT hi hj
  · exact pieceTaint (τA [.esp, .ebx, .esi]) (fun s₀ s h₀ h => chainEnd_ok (entryOf h₀) hz hi h)
      (fun s₀ s₀' s s' h₀ h₀' hp ⟨_, _, hs⟩ ⟨_, _, hs'⟩ => agreeB hz h₀ h₀' hp hs.base hs'.base (esi_only hs.esi hs'.esi))
      (hc := hc₃) hck₃

/-- The body of the leaf. -/
theorem bodyPiece :
    Piece (Pre p stk4) (Pub p stk4) (fun s₀ s => s = P0 s₀) (DN p stk4)
      (.seq (.block (Wots.setup (L p))) (.seq (.loop (Wots.chainBody (L p) t4name t4) .ne)
        (Wots.leaves (L p) t4name t4))) := by
  obtain ⟨hc₀, hck₀⟩ := hT.setup
  obtain ⟨hc₄, hck₄⟩ := hT.leaf
  refine Piece.seq (B := CI p stk4 0) ?_ (Piece.seq (B := CI p stk4 p.len) ?_ ?_)
  · exact pieceTaint (τA [.esp, .ebx])
      (fun s₀ s h₀ e => e ▸ (setup_ok (entryOf h₀) hz).mono fun t h => chain0 (entryOf h₀) h)
      (fun s₀ s₀' s s' h₀ h₀' hp e e' => agreeB hz h₀ h₀' hp (e ▸ base_P0) (e' ▸ base_P0)
        fun r hr e₁ e₂ => no_more r hr e₁ e₂ s s') (hc := hc₀) hck₀
  · exact Piece.loop (Inv := fun i => CI p stk4 i) (N := p.len) (by have := hz.len; omega_using [this])
      fun i hi => chainPiece hz hv hsp hsu hT hi
  · refine Piece.seq (B := LM p stk4) ?_ ?_
    · exact (callPiece hz hv hsp hsu (A := CI p stk4 p.len) (fun _ _ _ h => h.base) (geoB hz)).mono
        (fun _ _ _ h => h) fun s₀ s' h₀ ⟨s, hs, tp⟩ => leavesCall (entryOf h₀) hz hs tp
    · exact pieceTaint (τA [.esp, .ebx]) (fun s₀ s h₀ h => leafCopy_ok (entryOf h₀) hz h)
        (fun s₀ s₀' s s' h₀ h₀' hp h h' => agreeB hz h₀ h₀' hp h.base h'.base
          fun r hr e₁ e₂ => no_more r hr e₁ e₂ s s') (hc := hc₄) hck₄

end


/-! ## The whole function -/

/-- The layout of `p` is one of the two the taint analysis checked. -/
theorem Sz.lay (hz : Sz p) : L p = L16 ∨ L p = L32 := by
  rcases hz.nv with e | e
  · left; show (⟨p.n, p.len⟩ : Layout) = ⟨16, 35⟩; rw [hz.len, e]
  · right; show (⟨p.n, p.len⟩ : Layout) = ⟨32, 67⟩; rw [hz.len, e]

theorem Sz.taintOk (hz : Sz p) : TaintOk (L p) := by
  rcases hz.lay with e | e <;> rw [e]
  exacts [taintOk16, taintOk32]

theorem Sz.noSpOk (hz : Sz p) : NoSpOk (L p) := by
  rcases hz.lay with e | e <;> rw [e]
  exacts [noSpOk16, noSpOk32]

theorem nosp_block {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .esp) = true) :
    NoSp (.block is) :=
  fun i hi => by simpa using List.all_eq_true.mp h i hi

theorem fp_block {is : List Instr} (h : is.all (fun i => !VG.X86.Taint.clobbers i .ebp) = true) :
    noFp (.block is) = true :=
  noFp_of_instrs fun i hi => by simpa using List.all_eq_true.mp h i hi

/-- The body of the leaf never writes `esp` itself. -/
theorem body_nosp {L : Layout} (hN : NoSpOk L) (t4name : String) {t4 : Prog isa} (hsp : NoSp t4) :
    NoSp (.seq (.block (Wots.setup L)) (.seq (.loop (Wots.chainBody L t4name t4) .ne) (Wots.leaves L t4name t4))) :=
  NoSp.seq (nosp_block hN.setup) (NoSp.seq (NoSp.loop (NoSp.seq (nosp_block hN.prf)
    (NoSp.seq (thashCall_nosp _ _ _ hsp) (NoSp.seq (nosp_block hN.hashType) (NoSp.seq (NoSp.loop
      (NoSp.seq (nosp_block hN.stepPre) (NoSp.seq (thashCall_nosp _ _ _ hsp) (nosp_block rfl))))
      (nosp_block hN.final))))))
    (NoSp.seq (thashCall_nosp _ _ _ hsp) (nosp_block hN.leaf)))

/-- The body of the leaf never writes `ebp` itself. -/
theorem body_fp {L : Layout} (hN : NoSpOk L) (t4name : String) {t4 : Prog isa} (hsp : noFp t4 = true) :
    noFp (.seq (.block (Wots.setup L)) (.seq (.loop (Wots.chainBody L t4name t4) .ne) (Wots.leaves L t4name t4))) = true :=
  noFp_seq (fp_block hN.fpSetup) (noFp_seq (noFp_loop (noFp_seq (fp_block hN.fpPrf)
    (noFp_seq (thashCall_fp _ _ _ hsp) (noFp_seq (fp_block hN.fpHashType) (noFp_seq (noFp_loop
      (noFp_seq (fp_block hN.fpStepPre) (noFp_seq (thashCall_fp _ _ _ hsp) (fp_block rfl))))
      (fp_block hN.fpFinal))))))
    (noFp_seq (thashCall_fp _ _ _ hsp) (fp_block hN.fpLeaf)))

/-- `wotsLeaves4` never writes `esp` itself. -/
theorem wots4_nosp {L : Layout} (hN : NoSpOk L) (t4name : String) {t4 : Prog isa} (hsp : NoSp t4) :
    NoSp (Wots.wotsLeaves4 L t4name t4) :=
  NoSp.leaf (body_nosp hN t4name hsp)

/-- `wotsLeaves4` never writes `ebp` itself. -/
theorem wots4_fp {L : Layout} (hN : NoSpOk L) (t4name : String) {t4 : Prog isa} (hsp : noFp t4 = true) :
    noFp (Wots.wotsLeaves4 L t4name t4) = true :=
  Fp.leaf (body_fp hN t4name hsp)

/-- The stack `wotsLeaves4` and its calls use: its frame, a call's frames
and return address, and `thash4`'s. -/
theorem wots4_stackUse (L : Layout) (t4name : String) (t4 : Prog isa) :
    stackUse (Wots.wotsLeaves4 L t4name t4) = stackUse t4 + 36 := by
  simp only [Wots.wotsLeaves4, Impl.MlKem.X86.leaf, Wots.chainBody, Wots.stepBody, Wots.leaves, thashCall,
    Impl.MlKem.X86.callWith, stackUse, frameBytes, Impl.MlKem.X86.saveRegs, List.length_cons, List.length_nil,
    Nat.zero_max, Nat.max_zero, Nat.max_self]

/-- What `wotsLeaves4` may change is apart from its frame and its return address. -/
theorem wch_leaf (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    ∀ r ∈ wch p stk4 σ S sig kp, (below (σ.gpr .esp) 16).Disjoint r ∧
      Region.Disjoint ⟨(σ.gpr .esp).setWidth 64, 4⟩ r := by
  have h16 : 16 ≤ (σ.gpr .esp).toNat := by have := hE.esp36; omega_using [this]
  intro r hr
  simp only [wch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | rfl | rfl
  · have hs := wotsChanges_sub hz hE.kpN r hr
    have h₁ := hE.reg.stk_scr
    have h₂ := hE.reg.ret_scr
    simp only [scrR, scrA, hE.S_eq] at h₁ h₂
    have hs' : Region.Sub r ⟨S, scratchLen⟩ := fun x hx => Region.sub_prefix (by simp only [scratchLen]; decide) x (hs x hx)
    exact ⟨(h₁.sub_left hE.frame_sub).sub_right hs', h₂.sub_right hs'⟩
  · exact ⟨hE.reg.stk_out.sub_left hE.frame_sub, hE.reg.ret_out⟩
  · refine ⟨hE.stk_frame.symm, ?_⟩
    have e : below (σ.gpr .esp) (stk4 + 36) =
        ⟨(σ.gpr .esp).setWidth 64 - BitVec.ofNat 64 (stk4 + 36), stk4 + 36⟩ := by
      simp only [below]; rw [Taint.sub_setWidth hE.esp36]
    have := Offset.base_disjoint_below ((σ.gpr .esp).setWidth 64) (n := stk4 + 36) (k := 4)
      (by have := (σ.gpr .esp).isLt; omega_using [this, hE.esp36])
    rw [← e] at this
    exact this.sub_right hE.stk_sub

/-- The body ends in a state from which the leaf returns. -/
theorem leafEnd {t : State} (hb : Base p stk4 σ S sig kp t) : LeafEnd σ (wch p stk4 σ S sig kp) t :=
  ⟨hb.frame, by rw [hb.esp, P0_esp], by rw [hb.rd, pushed_rd], by rw [hb.wr, P0_wr]⟩

/-- `wotsLeaves4` as a piece: from its entry state, correct and constant time. -/
theorem wots4_piece (hz : Sz p) (t4name : String) {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4)
    (hfp : noFp t4 = true) (hsu : stackUse t4 ≤ stk4) :
    Piece (Pre p stk4) (Pub p stk4) (fun s₀ s => s = s₀)
      (fun s₀ s' => abiPreserved s₀ s' ∧ (wots4Contract p (stk4 + 36)).post s₀ s')
      (Wots.wotsLeaves4 (L p) t4name t4) := by
  have hb := (bodyPiece hz hv hsp hsu hz.taintOk (t4name := t4name)).mono (A' := fun s₀ s => s = P0 s₀)
    (B' := fun s₀ s => LeafEnd s₀ (wch p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀)) s ∧ DN p stk4 s₀ s)
    (fun _ _ _ h => h) fun s₀ s _ h => ⟨leafEnd h.base, h⟩
  refine (Piece.leaf (fun s₀ => wch p stk4 s₀ (scrA s₀) (sigOf s₀) (kpOf s₀)) (body_nosp hz.noSpOk t4name hsp) (body_fp hz.noSpOk t4name hfp)
    (fun s₀ h₀ => ⟨by have := (entryOf h₀).esp36; show 16 ≤ (s₀.gpr .esp).toNat; omega_using [this],
      by have := (entryOf h₀).reg.sp'; show (s₀.gpr .esp).toNat + 4 ≤ 2 ^ 32; omega_using [this]⟩)
    (fun s₀ h₀ => wch_leaf (entryOf h₀) hz) (fun _ _ _ _ hp => hp.2.1) hb).mono (fun _ _ _ h => h) ?_
  intro s₀ s h₀ h
  exact ⟨h.1, post_ok (entryOf h₀) hz h⟩

/-! ## A state satisfying the precondition -/

/-- `wotsLeaves4(0, 0, 0)`, with `esp = 0x5000`, `scratch` at `0x10000`, the
signature at 0, and memory all zero but for the table of `thash4`. -/
def wsat (p : Params) : State where
  gpr r := match r with
    | .esp => 0x5000 | .ebx => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := withTab ((0x10000 : BitVec 32).setWidth 64) fun _ => 0
  rd := [⟨0x5004, 12⟩]
  wr := [⟨0x10000, 65536⟩, ⟨0, p.len * p.n⟩]

theorem bytesAt_zero (a : Addr) (n : Nat) : bytesAt (fun _ => 0) a n = List.replicate n 0 := by
  simp only [bytesAt]; rw [List.map_const', List.length_range]

/-- The bytes of `scratch` past the table are zero. -/
theorem wsat_zero (p : Params) {o l : Nat} (h : 1632 ≤ o) (hl : o + l < 2 ^ 64) :
    bytesAt (wsat p).mem (at' (scrA (wsat p)) o) l = List.replicate l 0 :=
  (bytesAt_withTab _ _ (.inr h) hl).trans (bytesAt_zero _ _)

theorem wsat_pre (hz : Sz p) (hf : Proof.SlhDsa.Fam7 p) (hstk : stk4 ≤ 4096) :
    (wots4Contract p (stk4 + 36)).pre (wsat p) := by
  have hN := hz.lenN
  obtain a0 : arg (wsat p) 0 = 0 :=
    (show Mem.readW (withTab ((0x10000 : BitVec 32).setWidth 64) fun _ => 0) ((0x5000 + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64) 32 = (0 : BitVec 32) by decide)
  obtain a1 : arg (wsat p) 1 = 0 :=
    (show Mem.readW (withTab ((0x10000 : BitVec 32).setWidth 64) fun _ => 0) ((0x5000 + BitVec.ofNat 32 (4 + 4 * 1)).setWidth 64) 32 = (0 : BitVec 32) by decide)
  obtain a2 : arg (wsat p) 2 = 0 :=
    (show Mem.readW (withTab ((0x10000 : BitVec 32).setWidth 64) fun _ => 0) ((0x5000 + BitVec.ofNat 32 (4 + 4 * 2)).setWidth 64) 32 = (0 : BitVec 32) by decide)
  obtain e0 : argAddr (wsat p) 0 = 0x5004 :=
    (show ((0x5000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64 = 0x5004 by decide)
  obtain esp : (wsat p).gpr .esp = 0x5000 := rfl
  obtain ebx : (wsat p).gpr .ebx = 0x10000 := rfl
  obtain z64 : ((0 : BitVec 32).setWidth 64).toNat = 0 := rfl
  have hb : (below (0x5000 : BitVec 32) (stk4 + 36)).base.toNat = 0x5000 - (stk4 + 36) := by
    show (((0x5000 : BitVec 32) - BitVec.ofNat 32 (stk4 + 36)).setWidth 64).toNat = _
    rw [Proof.MlKem.X86.toNat_setWidth64, sub_toNat (by show stk4 + 36 ≤ 0x5000; omega_using [hstk])]
    rfl
  have hl : (below (0x5000 : BitVec 32) (stk4 + 36)).len = stk4 + 36 := rfl
  have hlo : ({ base := (0 : BitVec 32).setWidth 64, len := p.len * p.n } : Region).len = p.len * p.n := rfl
  have hreg : Regions 3 (stk4 + 36) (wsat p) [] ⟨(arg (wsat p) 1).setWidth 64, p.len * p.n⟩ := by
    rw [a1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim, ?_, ?_, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    · show ([⟨0x5004, 12⟩] : List Region) = [⟨argAddr (wsat p) 0, 4 * 3⟩]
      rw [e0]
    · rfl
    · rw [esp]
      show stk4 + 36 ≤ 0x5000
      omega_using [hstk, hl]
    · rw [esp]
      decide
    · rw [ebx]
      decide
    · show ((0 : BitVec 32).setWidth 64).toNat + p.len * p.n ≤ 2 ^ 32
      rw [z64]
      omega_using [hN, hlo]
    · simp only [scrA, ebx]
      refine Region.disjoint_of_le (Or.inl ?_) (by dsimp only; rw [z64]; omega_using [hN, hlo]) (by decide)
      rw [z64]
      show _ ≤ 0x10000
      omega_using [hN, hlo]
    · simp only [argsR, scrR, scrA, e0, ebx]
      exact Region.disjoint_of_sep (by decide)
    · simp only [argsR, e0]
      refine Region.disjoint_of_le (Or.inr ?_) (by decide) (by dsimp only; rw [z64]; omega_using [hN, hlo])
      rw [z64]
      show _ ≤ 0x5004
      omega_using [hN, hlo]
    · simp only [retR, scrR, scrA, esp, ebx]
      exact Region.disjoint_of_sep (by decide)
    · simp only [retR, esp]
      refine Region.disjoint_of_le (Or.inr ?_) (by decide) (by dsimp only; rw [z64]; omega_using [hN, hlo])
      rw [z64]
      show _ ≤ 0x5000
      omega_using [hN, hlo]
    · simp only [scrR, scrA, esp, ebx]
      refine Region.disjoint_of_le (Or.inl ?_) (by rw [hb]; show _ + (stk4 + 36) ≤ _; omega_using [hstk, hl]) (by decide)
      rw [hb]
      show _ ≤ 0x10000
      omega_using [hstk, hl]
    · simp only [esp]
      refine Region.disjoint_of_le (Or.inr ?_) (by rw [hb]; show _ + (stk4 + 36) ≤ _; omega_using [hstk, hl]) (by dsimp only; rw [z64]; omega_using [hN, hlo])
      rw [hb, z64]
      omega_using [hstk, hN, hl, hlo]
    · simp only [argsR, esp, e0]
      refine Region.disjoint_of_le (Or.inl ?_) (by rw [hb]; show _ + (stk4 + 36) ≤ _; omega_using [hstk, hl]) (by decide)
      rw [hb]
      show _ ≤ 0x5004
      omega_using [hstk, hl]
  refine ⟨hreg, ⟨List.replicate p.n 0, List.replicate 16 0, ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩⟩, ?_, ?_, ?_, fun i hi => ?_⟩
  · exact withTab_tab hf _ _
  all_goals have := hz.n32
  · exact wsat_zero p (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [])
      (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [this, hk])
  · exact wsat_zero p (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_using [])
      (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_using [this, hk])
  · exact wsat_zero p (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [])
      (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [this, hk])
  · exact wsat_zero p (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_using [])
      (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_using [this, hk])
  · rw [a0]; decide
  · rw [a0]
    show (0 + 4) * p.n ≤ 32 * 520
    have := hz.n32
    omega_using [this]
  · rw [a2]; decide
  · have l67 := hz.len67
    have e := withTab_off (scrA (wsat p)) (fun _ => (0 : Byte)) (q := Layout.oDigits + i)
      (.inr (by rw [show Layout.oDigits = 30368 from rfl]; omega_using []))
      (by rw [show Layout.oDigits = 30368 from rfl]; omega_using [hi, l67])
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg BitVec.toNat e)) (by decide)

/-! ## `Verified` -/

/-- `wotsLeaves4` of a SHAKE parameter set with `n` 16 or 32 (SLH-DSA-SHAKE-128s,
-128f and -256s) or of SLH-DSA-SHA2-128s, calling a `thash4` verified against its contract with
`stk4` bytes of stack, meets `wots4Contract` with `stk4 + 36` bytes. -/
theorem wots4_verified (hn : p.n = 16 ∨ p.n = 32) (hlen : p.len = 2 * p.n + 3) (hw : p.lgw = 4)
    (hf : Proof.SlhDsa.Fam7 p) (hstk : stk4 ≤ 4096) (t4name : String) {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hfp : noFp t4 = true)
    (hsu : stackUse t4 ≤ stk4) :
    Verified X86.target (Wots.wotsLeaves4 (Shake.layout p) t4name t4) (wots4Contract p (stk4 + 36)) :=
  have hz : Sz p := ⟨hn, hlen, hw, FamOk.of_fam7 hf⟩
  Piece.verified (wots4_piece hz t4name hv hsp hfp hsu) ⟨wsat p, wsat_pre hz hf hstk⟩

/-- `wotsLeaves4` never writes `esp` itself. -/
theorem wotsLeaves4_nosp (hn : p.n = 16 ∨ p.n = 32) (hlen : p.len = 2 * p.n + 3) (t4name : String) {t4 : Prog isa}
    (hsp : NoSp t4) : NoSp (Wots.wotsLeaves4 (Shake.layout p) t4name t4) := by
  have hl : L p = L16 ∨ L p = L32 := by
    rcases hn with e | e
    · left; show (⟨p.n, p.len⟩ : Layout) = ⟨16, 35⟩; rw [hlen, e]
    · right; show (⟨p.n, p.len⟩ : Layout) = ⟨32, 67⟩; rw [hlen, e]
  have hN : NoSpOk (L p) := by
    rcases hl with e | e <;> rw [e]
    exacts [noSpOk16, noSpOk32]
  exact wots4_nosp hN t4name hsp

/-- `wotsLeaves4` never writes `ebp` itself. -/
theorem wotsLeaves4_fp (hn : p.n = 16 ∨ p.n = 32) (hlen : p.len = 2 * p.n + 3) (t4name : String) {t4 : Prog isa}
    (hsp : noFp t4 = true) : noFp (Wots.wotsLeaves4 (Shake.layout p) t4name t4) = true := by
  have hl : L p = L16 ∨ L p = L32 := by
    rcases hn with e | e
    · left; show (⟨p.n, p.len⟩ : Layout) = ⟨16, 35⟩; rw [hlen, e]
    · right; show (⟨p.n, p.len⟩ : Layout) = ⟨32, 67⟩; rw [hlen, e]
  have hN : NoSpOk (L p) := by
    rcases hl with e | e <;> rw [e]
    exacts [noSpOk16, noSpOk32]
  exact wots4_fp hN t4name hsp

/-- The stack `wotsLeaves4` and its calls use. -/
theorem wotsLeaves4_stackUse (t4name : String) {t4 : Prog isa} (hsu : stackUse t4 ≤ stk4) :
    stackUse (Wots.wotsLeaves4 (Shake.layout p) t4name t4) ≤ stk4 + 36 := by
  rw [wots4_stackUse]; omega_using [hsu]

end VG.Proof.SlhDsa.X86.Wots4
