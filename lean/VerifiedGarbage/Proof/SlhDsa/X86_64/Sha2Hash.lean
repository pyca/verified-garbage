module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopHash
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Calls
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
public import VerifiedGarbage.Spec.Mgf1
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Build
import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenPro
import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGen
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsBlocks
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsMain

/-!
# SLH-DSA (SHA2) on x86-64: the hashes of the message

Untrusted: everything here is checked by Lean. The code of
`Impl.SlhDsa.X86_64.Sha2` that hashes the message, `hashM` (SHA-256 of
pieces and then `M′`, through SHA-256's streaming functions), in any frame
that keeps what a frame of `sign` or `verify` keeps (`HEnv`): its
arguments (`argsW_ok`), the calls of the streaming functions, which keep
MXCSR (`init_callMx`, `upd_callMx`, `fin_callMx`), and SHA-256 of what
they absorbed (`hashM_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Sha2Hash

open VG VG.X86_64
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.Shake (Arg stk)
open VG.Proof.Sha3.X86_64 (Upd wp_mov wp_movm wp_store wp_addi wp_mov32i ea_at)
open VG.Proof.SlhDsa.X86_64.SignTop (MxEq MxEq.of_eq stk_ea setWidth_ofNat32)
open VG.Proof.Pbkdf2.Md.X86_64.Calls (StreamOK UpdArgs FinArgs After init_call upd_call fin_call)

/-! ## Arguments -/

/-- What an argument is, for `Arg.mov`. -/
def ArgOk : Arg → Prop
  | .slot f => f + 8 ≤ 72
  | .slotOff f o => f + 8 ≤ 72 ∧ o < 2 ^ 31
  | .scr o => o < 2 ^ 31
  | .imm v => v < 2 ^ 31
  | .sp => True
  | .ret => True

/-- The value `Arg.mov` moves, with `scratch` at `S` and `rsp` at `SP`, from the state `t`. -/
def argW (S SP : Addr) (t : State) : Arg → BitVec 64
  | .slot f => t.mem.readW (SP + BitVec.ofNat 64 f) 64
  | .slotOff f o => t.mem.readW (SP + BitVec.ofNat 64 f) 64 + BitVec.ofNat 64 o
  | .scr o => S + BitVec.ofNat 64 o
  | .imm v => BitVec.ofNat 64 v
  | .sp => SP
  | .ret => t.gpr .rax

theorem argW_congr {S SP : Addr} {t t' : State} (hm : t'.mem = t.mem) (hx : t'.gpr .rax = t.gpr .rax) (a : Arg) :
    argW S SP t' a = argW S SP t a := by
  cases a <;> simp only [argW, hm, hx]

theorem argMov_ok {S SP : Addr} {t : State} (hb : t.gpr .rbx = S) (hsp : t.gpr .rsp = SP)
    (hin : ∀ f, f + 8 ≤ 72 → InRegions (t.rd ++ t.wr) (SP + BitVec.ofNat 64 f) 8)
    {d : Reg} {a : Arg} (ha : ArgOk a) {is : List Instr} {Q : State → Prop}
    (k : ∀ t', Upd t t' d (argW S SP t a) → WP isa (.block is) t' Q) :
    WP isa (.block (a.mov d ++ is)) t Q := by
  cases a with
  | slot f =>
    exact wp_movm (a := SP + BitVec.ofNat 64 f) (by rw [stk_ea, hsp]) (hin f ha) k
  | slotOff f o =>
    refine wp_movm (a := SP + BitVec.ofNat 64 f) (by rw [stk_ea, hsp]) (hin f ha.1) fun t₁ u₁ =>
      wp_addi fun t₂ u₂ => k t₂ ⟨?_, fun r h => by rw [u₂.other r h, u₁.other r h],
        by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr]⟩
    rw [u₂.gpr, u₁.gpr, Levels.sx_ofNat ha.2]; rfl
  | scr o =>
    refine wp_mov fun t₁ u₁ => wp_addi fun t₂ u₂ => k t₂ ⟨?_, fun r h => by rw [u₂.other r h, u₁.other r h],
      by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr]⟩
    rw [u₂.gpr, u₁.gpr, hb, Levels.sx_ofNat ha]; rfl
  | imm v =>
    refine wp_mov32i fun t₁ u₁ => k t₁ ?_
    have := setWidth_ofNat32 (v := v) (by have : v < 2 ^ 31 := ha; omega)
    show Upd t t₁ d (BitVec.ofNat 64 v)
    rw [← this]; exact u₁
  | sp => exact wp_mov fun t₁ u₁ => k t₁ (by rw [show argW S SP t .sp = t.gpr .rsp by rw [hsp]; rfl]; exact u₁)
  | ret => exact wp_mov fun t₁ u₁ => k t₁ u₁

/-- A block of argument moves, to distinct registers other than `rax`, `rbx` and `rsp`. -/
theorem argsW_ok₀ {S SP : Addr} : ∀ (ps : List (Reg × Arg)) {t : State} {Q : State → Prop},
    t.gpr .rbx = S → t.gpr .rsp = SP →
    (∀ f, f + 8 ≤ 72 → InRegions (t.rd ++ t.wr) (SP + BitVec.ofNat 64 f) 8) →
    (∀ p ∈ ps, ArgOk p.2 ∧ p.1 ≠ .rax ∧ p.1 ≠ .rbx ∧ p.1 ≠ .rsp) → (ps.map Prod.fst).Nodup →
    (∀ t', t'.mem = t.mem → t'.rd = t.rd → t'.wr = t.wr → (∀ r, r ∉ ps.map Prod.fst → t'.gpr r = t.gpr r) →
      (∀ p ∈ ps, t'.gpr p.1 = argW S SP t p.2) → Q t') →
    WP isa (.block (ps.flatMap fun (d, a) => a.mov d)) t Q
  | [], t, _, _, _, _, _, _, k => WP.block_nil (k t rfl rfl rfl (fun _ _ => rfl) fun _ h => absurd h List.not_mem_nil)
  | (d, a) :: ps, t, Q, hb, hsp, hin, hok, hnd, k => by
    simp only [List.flatMap_cons]
    obtain ⟨ha, hd1, hd2, hd3⟩ := hok (d, a) (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine argMov_ok hb hsp hin ha fun t₁ u₁ => ?_
    have hrd : t₁.rd ++ t₁.wr = t.rd ++ t.wr := by rw [u₁.rd, u₁.wr]
    refine argsW_ok₀ ps (by rw [u₁.other _ (Ne.symm hd2), hb]) (by rw [u₁.other _ (Ne.symm hd3), hsp])
      (fun f hf => by rw [hrd]; exact hin f hf) (fun p hp => hok p (List.mem_cons_of_mem _ hp)) hnd.2
      fun t' hm hr hw hg hv => k t' (by rw [hm, u₁.mem]) (by rw [hr, u₁.rd]) (by rw [hw, u₁.wr]) (fun r hr' => ?_)
        fun p hp => ?_
    · simp only [List.map_cons, List.mem_cons, not_or] at hr'
      rw [hg r hr'.2, u₁.other r hr'.1]
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [hg d hnd.1, u₁.gpr]
      · rw [hv p hp, argW_congr u₁.mem (u₁.other _ (Ne.symm hd1))]

/-! ## The streaming functions' calls, keeping MXCSR -/

section
variable {H : Impl.Pbkdf2.Md.X86_64.Stream} (hH : StreamOK H)

theorem init_callMx {s : State} {st : Addr} (hdi : s.gpr .rdi = st) (hc : Covers [⟨st, H.S⟩] s.wr)
    (hstk : (below (s.gpr .rsp) 16).Disjoint ⟨st, H.S⟩) {Q : State → Prop}
    (hQ : ∀ s', After s [⟨st, H.S⟩] s' → hH.SH.Repr s'.mem st [] → MxEq s s' → Q s') :
    WP isa (.call H.initN H.initC) s Q := by
  refine WP.call_mx (k := Proof.Pbkdf2.Md.X86_64.Calls.initK H.S hH.SH.Repr) hH.init.1 hH.initSp
    (by have := hH.initDepth; omega) (rd := []) (wr := [⟨st, H.S⟩]) ?_
    (Proof.Pbkdf2.Md.X86_64.Calls.covers_wr hc) hc ?_
  · refine ⟨rfl, by simp [Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rdi ≠ .rsp), hdi], ?_⟩
    simp only [State.withRegions_gpr, Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rdi ≠ .rsp), hdi]
    exact hstk.sub_left (Proof.Pbkdf2.Md.X86_64.Calls.ret_sub s)
  · intro s' h₁ h₂ h₃ h₄ _ ⟨s₂, hm, _, hpost⟩ hmx
    refine hQ s' ⟨h₁, h₂, h₃, Proof.Pbkdf2.Md.X86_64.Calls.frame_depth hH.initDepth h₄⟩ ?_ hmx
    simp only [Proof.Pbkdf2.Md.X86_64.Calls.initK, State.withRegions_gpr,
      Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rdi ≠ .rsp), hdi, hm] at hpost
    exact hpost

theorem upd_callMx {s : State} {st d sc : Addr} {len : Nat} (h : UpdArgs hH s st d sc len)
    (hlen : len ≤ 2 ^ 64) {Q : State → Prop}
    (hQ : ∀ s', After s [⟨st, H.S⟩, ⟨sc, hH.Wb⟩] s' →
      (∀ m, hH.SH.Repr s.mem st m → s.gpr .rsi = BitVec.ofNat 64 m.length →
        hH.SH.Repr s'.mem st (m ++ bytesAt s.mem d len)) → MxEq s s' → Q s') :
    WP isa (.call H.updN H.updC) s Q := by
  refine WP.call_mx (k := Proof.Pbkdf2.Md.X86_64.Calls.updK H.S hH.Wb hH.SH.Repr) hH.upd.1 hH.updSp
    (by have := hH.updDepth; omega) (h.pre hH) (h.covers hH) h.cw ?_
  intro s' h₁ h₂ h₃ h₄ _ ⟨s₂, hm, _, hpost⟩ hmx
  refine hQ s' ⟨h₁, h₂, h₃, Proof.Pbkdf2.Md.X86_64.Calls.frame_depth hH.updDepth h₄⟩ (fun m hr hc => ?_) hmx
  simp only [Proof.Pbkdf2.Md.X86_64.Calls.updK, State.withRegions_gpr, State.withRegions_mem,
    Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rdi ≠ .rsp),
    Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rdx ≠ .rsp),
    Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rcx ≠ .rsp),
    Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rdx, h.rcx, hm] at hpost
  have hS := hH.hSB
  have e : bytesAt s.callEntry.mem d len = bytesAt s.mem d len := by
    simp only [bytesAt]
    exact List.map_congr_left fun i hi =>
      Proof.Pbkdf2.Md.X86_64.Calls.callEntry_bytes s h.stk_d hlen (List.mem_range.mp hi)
  rw [← e]
  exact hpost m (hH.repr _ _ _ _ _ (fun i hi =>
    Proof.Pbkdf2.Md.X86_64.Calls.callEntry_bytes s h.stk_st (by omega) hi) hr) hc

theorem fin_callMx {s : State} {st o sc : Addr} (h : FinArgs hH s st o sc) {Q : State → Prop}
    (hQ : ∀ s', After s [⟨st, H.S⟩, ⟨o, H.F⟩, ⟨sc, hH.Wb⟩] s' →
      (∀ m, hH.SH.Repr s.mem st m → m.length < 2 ^ 64 → s.gpr .rsi = BitVec.ofNat 64 m.length →
        (bytesAt s'.mem o H.F).take H.D = hH.SH.H.hash m) → MxEq s s' → Q s') :
    WP isa (.call H.finN H.finC) s Q := by
  refine WP.call_mx (k := Proof.Pbkdf2.Md.X86_64.Calls.finK H.S hH.Wb H.F H.D hH.SH.Repr hH.SH.H.hash)
    hH.fin.1 hH.finSp (by have := hH.finDepth; omega) (h.pre hH)
    (Proof.Pbkdf2.Md.X86_64.Calls.covers_wr h.cw) h.cw ?_
  intro s' h₁ h₂ h₃ h₄ _ ⟨s₂, hm, _, hpost⟩ hmx
  refine hQ s' ⟨h₁, h₂, h₃, Proof.Pbkdf2.Md.X86_64.Calls.frame_depth hH.finDepth h₄⟩ (fun m hr hl hc => ?_) hmx
  simp only [Proof.Pbkdf2.Md.X86_64.Calls.finK, State.withRegions_gpr, State.withRegions_mem,
    Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rdi ≠ .rsp),
    Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rdx ≠ .rsp),
    Proof.Pbkdf2.Md.X86_64.Calls.ne_rsp (by decide : Reg.rsi ≠ .rsp), h.rdi, h.rdx, hm] at hpost
  have hS := hH.hSB
  exact hpost m (hH.repr _ _ _ _ _ (fun i hi =>
    Proof.Pbkdf2.Md.X86_64.Calls.callEntry_bytes s h.stk_st (by omega) hi) hr) hl hc

end

theorem wp_addm {is : List Instr} {s : State} {Q : State → Prop} {d : Reg} {m : MemOp} {a : Addr}
    (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' d (s.gpr d + s.mem.readW a 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.mem m) :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := (arithFlags s (s.gpr d + s.mem.readW a 64)
    (2 ^ 64 ≤ (s.gpr d).toNat + (s.mem.readW a 64).toNat)
    (addOverflow (s.gpr d) (s.mem.readW a 64) (s.gpr d + s.mem.readW a 64))).setReg d
    (s.gpr d + s.mem.readW a 64)) ?_ (k _ (VG.Proof.Sha3.X86_64.Upd.flags _ _ _ _ _ _))
  simp [reduceExec, execAlu, readSrc, State.load64, ha, hin]

/-! ## The frame -/

open VG.Impl.SlhDsa.X86_64.Sha2 (oHs oHw oKp oIh oMb scrA)

/-- The streaming state and the working space of its functions. -/
abbrev workR (S : Addr) : Region := ⟨at' S oHs, 1152⟩

/-- What the hashes of the message need of the frame they run in: where
`scratch` and the frame are, a context `C` that code changing only
caller-saved registers keeps, and calls that change only `Free` regions
(the working space among them, and the 16 bytes below the frame); the
frame's slots, which hold the same values in every state of `C`, and its
first two bytes. -/
structure HEnv where
  S : Addr
  SP : Addr
  C : State → Prop
  Free : Region → Prop
  rsp : ∀ {t}, C t → t.gpr .rsp = SP
  rbx : ∀ {t}, C t → t.gpr .rbx = S
  slotIn : ∀ {t}, C t → ∀ f, f + 8 ≤ 72 → InRegions (t.rd ++ t.wr) (SP + BitVec.ofNat 64 f) 8
  regs : ∀ {t t'}, C t → t'.rd = t.rd → t'.wr = t.wr → t'.mem = t.mem →
    (∀ r ∈ calleeSaved, t'.gpr r = t.gpr r) → C t'
  call : ∀ {t t' : State} {rs : List Region}, C t → t'.rd = t.rd → t'.wr = t.wr →
    (∀ r ∈ calleeSaved, t'.gpr r = t.gpr r) → Frame rs t.mem t'.mem → (∀ r ∈ rs, Free r) → C t'
  wk : ∀ {t}, C t → (⟨S, 65536⟩ : Region) ∈ t.wr
  workFree : ∀ {o l}, oHs ≤ o → o + l ≤ oHs + 1316 → Free ⟨at' S o, l⟩
  stkFree : Free (below SP 16)
  stkWork : (below SP 16).Disjoint (workR S)
  stkScr : (below SP 16).Disjoint ⟨S, 65536⟩
  nS : S.toNat + 65536 ≤ 2 ^ 64
  slot : Nat → BitVec 64
  slotOk : ∀ {t}, C t → ∀ j, 1 ≤ j → j < 9 → t.mem.readW (SP + BitVec.ofNat 64 (8 * j)) 64 = slot (8 * j)

namespace HEnv

variable (E : HEnv)

theorem sub_work {o l : Nat} (h₁ : oHs ≤ o) (h₂ : o + l ≤ oHs + 1152) : Region.Sub ⟨at' E.S o, l⟩ (workR E.S) :=
  Offset.sub E.S h₁ h₂

theorem covers_scr {t : State} (hc : E.C t) {o l : Nat} (h : o + l ≤ 65536) :
    Covers [⟨at' E.S o, l⟩] t.wr :=
  Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, E.wk hc, o, rfl, h⟩

/-- `is` moves `v` into the caller-saved register `d` from every state of
`C`, changing nothing else, and loads no MXCSR. -/
def Mv (is : List Instr) (d : Reg) (v : BitVec 64) : Prop :=
  is.all (fun i => !loadsMxcsr i) = true ∧ d ∉ calleeSaved ∧
    ∀ t, E.C t → ∀ (is' : List Instr) (Q : State → Prop), (∀ t', Upd t t' d v → WP isa (.block is') t' Q) →
      WP isa (.block (is ++ is')) t Q

theorem mv_arg {a : Arg} (ha : ArgOk a) {d : Reg} (hd : d ∉ calleeSaved) {v : BitVec 64}
    (hv : ∀ t, E.C t → argW E.S E.SP t a = v) : E.Mv (a.mov d) d v := by
  refine ⟨by cases a <;> rfl, hd, fun t hc is' Q k => argMov_ok (E.rbx hc) (E.rsp hc) (E.slotIn hc) ha fun t' u => ?_⟩
  rw [hv t hc] at u; exact k t' u

theorem mv_scr {o : Nat} (ho : o < 2 ^ 31) {d : Reg} (hd : d ∉ calleeSaved) :
    E.Mv (scrA d o) d (at' E.S o) :=
  E.mv_arg (a := .scr o) ho hd fun _ _ => rfl

theorem ctx_upd {t t' : State} (hc : E.C t) {d : Reg} {v : BitVec 64} (hd : d ∉ calleeSaved) (u : Upd t t' d v) :
    E.C t' :=
  E.regs hc u.rd u.wr u.mem fun r hr => u.other r (by intro e; subst e; exact hd hr)

/-- Five moves, then what follows. -/
theorem mv5 {i₁ i₂ i₃ i₄ i₅ : List Instr} {d₁ d₂ d₃ d₄ d₅ : Reg} {v₁ v₂ v₃ v₄ v₅ : BitVec 64}
    (h₁ : E.Mv i₁ d₁ v₁) (h₂ : E.Mv i₂ d₂ v₂) (h₃ : E.Mv i₃ d₃ v₃) (h₄ : E.Mv i₄ d₄ v₄) (h₅ : E.Mv i₅ d₅ v₅)
    (hd : [d₁, d₂, d₃, d₄, d₅].Nodup) {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → t'.mem = t.mem → t'.rd = t.rd → t'.wr = t.wr →
      (∀ r, r ∉ [d₁, d₂, d₃, d₄, d₅] → t'.gpr r = t.gpr r) →
      t'.gpr d₁ = v₁ → t'.gpr d₂ = v₂ → t'.gpr d₃ = v₃ → t'.gpr d₄ = v₄ → t'.gpr d₅ = v₅ → MxEq t t' → Q t') :
    WP isa (.block (i₁ ++ i₂ ++ i₃ ++ i₄ ++ i₅)) t Q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45, -⟩ := hd
  refine WP.mono_mx (Q := fun t' => E.C t' ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      (∀ r, r ∉ [d₁, d₂, d₃, d₄, d₅] → t'.gpr r = t.gpr r) ∧
      t'.gpr d₁ = v₁ ∧ t'.gpr d₂ = v₂ ∧ t'.gpr d₃ = v₃ ∧ t'.gpr d₄ = v₄ ∧ t'.gpr d₅ = v₅)
    (by simp only [Code.allInstrs_eq, instrs, List.all_append, h₁.1, h₂.1, h₃.1, h₄.1, h₅.1, Bool.and_self])
    ?_ fun t' ⟨c', a, b, c, d, e, f, g, h, i⟩ hm => k t' c' a b c d e f g h i (MxEq.of_eq hm)
  simp only [List.append_assoc]
  refine h₁.2.2 t hc _ _ fun t₁ u₁ => ?_
  have c₁ := E.ctx_upd hc h₁.2.1 u₁
  refine h₂.2.2 t₁ c₁ _ _ fun t₂ u₂ => ?_
  have c₂ := E.ctx_upd c₁ h₂.2.1 u₂
  refine h₃.2.2 t₂ c₂ _ _ fun t₃ u₃ => ?_
  have c₃ := E.ctx_upd c₂ h₃.2.1 u₃
  refine h₄.2.2 t₃ c₃ _ _ fun t₄ u₄ => ?_
  have c₄ := E.ctx_upd c₃ h₄.2.1 u₄
  rw [← List.append_nil i₅]
  refine h₅.2.2 t₄ c₄ [] _ fun t₅ u₅ => WP.block_nil ⟨E.ctx_upd c₄ h₅.2.1 u₅,
    by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd],
    by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr], fun r hr => ?_, ?_, ?_, ?_, ?_, u₅.gpr⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₅.other _ hr.2.2.2.2, u₄.other _ hr.2.2.2.1, u₃.other _ hr.2.2.1, u₂.other _ hr.2.1, u₁.other _ hr.1]
  · rw [u₅.other _ n15, u₄.other _ n14, u₃.other _ n13, u₂.other _ n12, u₁.gpr]
  · rw [u₅.other _ n25, u₄.other _ n24, u₃.other _ n23, u₂.gpr]
  · rw [u₅.other _ n35, u₄.other _ n34, u₃.gpr]
  · rw [u₅.other _ n45, u₄.gpr]

/-- Four moves. -/
theorem mv4 {i₁ i₂ i₃ i₄ : List Instr} {d₁ d₂ d₃ d₄ : Reg} {v₁ v₂ v₃ v₄ : BitVec 64}
    (h₁ : E.Mv i₁ d₁ v₁) (h₂ : E.Mv i₂ d₂ v₂) (h₃ : E.Mv i₃ d₃ v₃) (h₄ : E.Mv i₄ d₄ v₄)
    (hd : [d₁, d₂, d₃, d₄].Nodup) {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → t'.mem = t.mem → t'.rd = t.rd → t'.wr = t.wr →
      t'.gpr d₁ = v₁ → t'.gpr d₂ = v₂ → t'.gpr d₃ = v₃ → t'.gpr d₄ = v₄ → MxEq t t' → Q t') :
    WP isa (.block (i₁ ++ i₂ ++ i₃ ++ i₄)) t Q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hd
  refine WP.mono_mx (Q := fun t' => E.C t' ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      t'.gpr d₁ = v₁ ∧ t'.gpr d₂ = v₂ ∧ t'.gpr d₃ = v₃ ∧ t'.gpr d₄ = v₄)
    (by simp only [Code.allInstrs_eq, instrs, List.all_append, h₁.1, h₂.1, h₃.1, h₄.1, Bool.and_self])
    ?_ fun t' ⟨c', a, b, c, e, f, g, h⟩ hm => k t' c' a b c e f g h (MxEq.of_eq hm)
  simp only [List.append_assoc]
  refine h₁.2.2 t hc _ _ fun t₁ u₁ => ?_
  have c₁ := E.ctx_upd hc h₁.2.1 u₁
  refine h₂.2.2 t₁ c₁ _ _ fun t₂ u₂ => ?_
  have c₂ := E.ctx_upd c₁ h₂.2.1 u₂
  refine h₃.2.2 t₂ c₂ _ _ fun t₃ u₃ => ?_
  have c₃ := E.ctx_upd c₂ h₃.2.1 u₃
  rw [← List.append_nil i₄]
  refine h₄.2.2 t₃ c₃ [] _ fun t₄ u₄ => WP.block_nil ⟨E.ctx_upd c₃ h₄.2.1 u₄,
    by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd],
    by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr], ?_, ?_, ?_, u₄.gpr⟩
  · rw [u₄.other _ n14, u₃.other _ n13, u₂.other _ n12, u₁.gpr]
  · rw [u₄.other _ n24, u₃.other _ n23, u₂.gpr]
  · rw [u₄.other _ n34, u₃.gpr]

section
variable {H : Impl.Pbkdf2.Md.X86_64.Stream} (hH : StreamOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 1024)
  (hF : H.F = 32)

theorem stk_work (t : State) (ht : E.C t) {o l : Nat} (h₁ : oHs ≤ o) (h₂ : o + l ≤ oHs + 1152) :
    (below (t.gpr .rsp) 16).Disjoint ⟨at' E.S o, l⟩ := by
  rw [E.rsp ht]; exact E.stkWork.sub_right (E.sub_work h₁ h₂)

include hS hWb in
/-- A call of `update` with the count `c`, the `l` bytes at `A`. -/
theorem upd_ok {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .rsi (BitVec.ofNat 64 c)) (h2 : E.Mv src .rdx A) (h3 : E.Mv len .rcx (BitVec.ofNat 64 l))
    (hl : l < 2 ^ 64) (hAc : ∀ t, E.C t → Covers [⟨A, l⟩] (t.rd ++ t.wr)) (hAw : Region.Disjoint ⟨A, l⟩ (workR E.S))
    (hAk : Region.Disjoint (below E.SP 16) ⟨A, l⟩) {t : State} (hc : E.C t) {m : List Byte}
    (hR : hH.SH.Repr t.mem (at' E.S oHs) m) (hm : m.length = c) {Q : State → Prop}
    (k : ∀ t', E.C t' → hH.SH.Repr t'.mem (at' E.S oHs) (m ++ bytesAt t.mem A l) →
      Frame [workR E.S, below E.SP 16] t.mem t'.mem → MxEq t t' → Q t') :
    WP isa (.seq (.block (scrA .rdi oHs ++ cnt ++ src ++ len ++ scrA .r8 oHw)) (.call H.updN H.updC)) t Q := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36992 := rfl
  refine WP.seq (E.mv5 (E.mv_scr (by decide) (by decide)) h1 h2 h3 (E.mv_scr (by decide) (by decide)) (by decide) hc
    fun t₁ c₁ m₁ r₁ w₁ _ e1 e2 e3 e4 e5 mx₁ => ?_)
  have ua : UpdArgs hH t₁ (at' E.S oHs) A (at' E.S oHw) l :=
    { rdi := e1, rdx := e3, rcx := by rw [e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl], r8 := e5, cd := hAc t₁ c₁,
      cw := Covers.pair (E.covers_scr c₁ (by rw [hS, o1]; omega)) (E.covers_scr c₁ (by rw [o2]; omega)),
      st_sc := Levels.disj_scr E.S (by rw [hS, o1, o2]; omega) (by rw [hS, o1]; omega) (by rw [o2]; omega),
      d_st := hAw.sub_right (E.sub_work (Nat.le_refl _) (by rw [hS]; omega)),
      d_sc := hAw.sub_right (E.sub_work (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)),
      stk_st := E.stk_work t₁ c₁ (Nat.le_refl _) (by rw [hS]; omega),
      stk_d := by rw [E.rsp c₁]; exact hAk,
      stk_sc := E.stk_work t₁ c₁ (by rw [o1, o2]; omega) (by rw [o1, o2]; omega) }
  refine upd_callMx hH ua (by omega) fun t' af hpost mx' => k t' (E.call c₁ af.rd af.wr af.cs af.frame
    fun r hr => ?_) ?_ ?_ (mx₁.trans mx')
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact E.workFree (Nat.le_refl _) (by rw [hS]; omega)
    · exact E.workFree (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)
    · rw [E.rsp c₁]; exact E.stkFree
  · have := hpost m (by rw [m₁]; exact hR) (by rw [e2, hm])
    rwa [m₁] at this
  · rw [← m₁]
    refine af.frame.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self .., E.sub_work (Nat.le_refl _) (by rw [hS]; omega)⟩
    · exact ⟨_, List.mem_cons_self .., E.sub_work (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)⟩
    · rw [E.rsp c₁]; exact ⟨_, by simp, fun _ h => h⟩

include hS in
/-- The call of `init`. -/
theorem init_ok {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → hH.SH.Repr t'.mem (at' E.S oHs) [] → Frame [workR E.S, below E.SP 16] t.mem t'.mem →
      MxEq t t' → Q t') :
    WP isa (.seq (.block (scrA .rdi oHs)) (.call H.initN H.initC)) t Q := by
  have o1 : oHs = 36864 := rfl
  have hmv := E.mv_scr (o := oHs) (d := .rdi) (by decide) (by decide)
  refine WP.seq (WP.mono_mx (Q := fun t₁ => E.C t₁ ∧ t₁.gpr .rdi = at' E.S oHs ∧ t₁.mem = t.mem ∧
      (∀ r ∈ calleeSaved, t₁.gpr r = t.gpr r)) (by simp only [Code.allInstrs_eq, instrs]; exact hmv.1)
    (by rw [← List.append_nil (scrA .rdi oHs)]
        exact hmv.2.2 t hc [] _ fun t₁ u₁ => WP.block_nil ⟨E.ctx_upd hc (by decide) u₁, u₁.gpr, u₁.mem,
          fun r hr => u₁.other r (by intro e; subst e; revert hr; decide)⟩)
    fun t₁ ⟨c₁, e1, m₁, _⟩ hm₁ => ?_)
  refine init_callMx hH e1 (E.covers_scr c₁ (by rw [hS, o1]; omega)) (E.stk_work t₁ c₁ (Nat.le_refl _) (by rw [hS]; omega))
    fun t' af hR mx' => k t' (E.call c₁ af.rd af.wr af.cs af.frame fun r hr => ?_) hR ?_ ((MxEq.of_eq hm₁).trans mx')
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact E.workFree (Nat.le_refl _) (by rw [hS]; omega)
    · rw [E.rsp c₁]; exact E.stkFree
  · rw [← m₁]
    refine af.frame.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., E.sub_work (Nat.le_refl _) (by rw [hS]; omega)⟩
    · rw [E.rsp c₁]; exact ⟨_, by simp, fun _ h => h⟩

include hS hWb hF in
/-- A call of `finalize` with the count `c`, to the 32 bytes at `D`. -/
theorem fin_ok {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .rsi (BitVec.ofNat 64 c)) (h2 : E.Mv dst .rdx D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : Region.Disjoint (below E.SP 16) ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {m : List Byte} (hR : hH.SH.Repr t.mem (at' E.S oHs) m) (hm : m.length = c)
    (hm64 : m.length < 2 ^ 64) {Q : State → Prop}
    (k : ∀ t', E.C t' → (bytesAt t'.mem D 32).take H.D = hH.SH.H.hash m →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 16] t.mem t'.mem → MxEq t t' → Q t') :
    WP isa (.seq (.block (scrA .rdi oHs ++ cnt ++ dst ++ scrA .rcx oHw)) (.call H.finN H.finC)) t Q := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36992 := rfl
  refine WP.seq (E.mv4 (E.mv_scr (by decide) (by decide)) h1 h2 (E.mv_scr (by decide) (by decide)) (by decide) hc
    fun t₁ c₁ m₁ r₁ w₁ e1 e2 e3 e4 mx₁ => ?_)
  have fa : FinArgs hH t₁ (at' E.S oHs) D (at' E.S oHw) :=
    { rdi := e1, rdx := e3, rcx := e4,
      cw := Covers.cons (E.covers_scr c₁ (by rw [hS, o1]; omega))
        (Covers.pair (by rw [hF]; exact hDc t₁ c₁) (E.covers_scr c₁ (by rw [o2]; omega))),
      st_o := by rw [hF]; exact (hDw.sub_right (E.sub_work (Nat.le_refl _) (by rw [hS]; omega))).symm,
      st_sc := Levels.disj_scr E.S (by rw [hS, o1, o2]; omega) (by rw [hS, o1]; omega) (by rw [o2]; omega),
      o_sc := by rw [hF]; exact hDw.sub_right (E.sub_work (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)),
      stk_st := E.stk_work t₁ c₁ (Nat.le_refl _) (by rw [hS]; omega),
      stk_o := by rw [E.rsp c₁, hF]; exact hDk,
      stk_sc := E.stk_work t₁ c₁ (by rw [o1, o2]; omega) (by rw [o1, o2]; omega) }
  refine fin_callMx hH fa fun t' af hpost mx' => k t' (E.call c₁ af.rd af.wr af.cs af.frame
    fun r hr => ?_) ?_ ?_ (mx₁.trans mx')
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact E.workFree (Nat.le_refl _) (by rw [hS]; omega)
    · rw [hF]; exact hDf
    · exact E.workFree (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)
    · rw [E.rsp c₁]; exact E.stkFree
  · have := hpost m (by rw [m₁]; exact hR) hm64 (by rw [e2, hm])
    rwa [hF] at this
  · rw [← m₁]
    refine af.frame.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self .., E.sub_work (Nat.le_refl _) (by rw [hS]; omega)⟩
    · rw [hF]; exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, List.mem_cons_self .., E.sub_work (by rw [o1, o2]; omega) (by rw [o1, o2]; omega)⟩
    · rw [E.rsp c₁]; exact ⟨_, by simp, fun _ h => h⟩

/-- A piece of a message: its argument `a`, its length `l`, and where it is,
apart from the working space and the calls' stack. -/
structure Piece (a : Arg) (l : Nat) (A : Addr) : Prop where
  ok : ArgOk a
  val : ∀ t, E.C t → argW E.S E.SP t a = A
  len : l < 2 ^ 31
  cov : ∀ t, E.C t → Covers [⟨A, l⟩] (t.rd ++ t.wr)
  work : Region.Disjoint ⟨A, l⟩ (workR E.S)
  stk : Region.Disjoint (below E.SP 16) ⟨A, l⟩

theorem keep {A : Addr} {l : Nat} (hw : Region.Disjoint ⟨A, l⟩ (workR E.S)) (hk : Region.Disjoint (below E.SP 16) ⟨A, l⟩)
    (hl : l ≤ 2 ^ 64) {m m' : Mem} (hf : Frame [workR E.S, below E.SP 16] m m') : bytesAt m' A l = bytesAt m A l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hw
    · exact hk.symm) hl

theorem frame_trans {m₁ m₂ m₃ : Mem} (h₁ : Frame [workR E.S, below E.SP 16] m₁ m₂)
    (h₂ : Frame [workR E.S, below E.SP 16] m₂ m₃) : Frame [workR E.S, below E.SP 16] m₁ m₃ := h₁.trans h₂

include hS hWb in
theorem pieces_ok {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H) (qs : List (Arg × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa} {t : State} {m : List Byte} {Q : State → Prop},
    (∀ q ∈ qs, E.Piece q.1 q.2.1 q.2.2) → c + (qs.map (·.2.1)).sum < 2 ^ 31 → E.C t →
    hH.SH.Repr t.mem (at' E.S oHs) m → m.length = c →
    (∀ t', E.C t' → hH.SH.Repr t'.mem (at' E.S oHs) (m ++ qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1)) →
      Frame [workR E.S, below E.SP 16] t.mem t'.mem → MxEq t t' → WP isa K t' Q) →
    WP isa (Impl.SlhDsa.X86_64.Sha2.sPieces f c (qs.map fun q => (q.1, q.2.1)) K) t Q := by
  subst hf
  induction qs with
  | nil =>
    intro c K t m Q _ _ hc hR _ k
    simp only [List.map_nil, Impl.SlhDsa.X86_64.Sha2.sPieces]
    exact k t hc (by simpa using hR) (Frame.refl _ _) rfl
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K t m Q hq hsum hc hR hm k
    have hp := hq (a, l, A) (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons] at hsum
    simp only [List.map_cons, Impl.SlhDsa.X86_64.Sha2.sPieces]
    refine WP.seq (E.upd_ok hH hS hWb (c := c) (l := l) (A := A)
      (E.mv_arg (a := .imm c) (show c < 2 ^ 31 by omega) (by decide) fun _ _ => rfl)
      (E.mv_arg hp.ok (by decide) hp.val)
      (E.mv_arg (a := .imm l) (show l < 2 ^ 31 by omega) (by decide) fun _ _ => rfl)
      (by have := hp.len; omega) hp.cov hp.work hp.stk hc hR hm fun t₁ c₁ hR₁ hf₁ mx₁ => ?_)
    refine ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega) c₁ hR₁
      (by simp only [List.length_append, bytesAt_length', hm]) fun t' c' hR' hf' mx' => k t' c' ?_ (hf₁.trans hf')
        (mx₁.trans mx')
    have e : qs.flatMap (fun q => bytesAt t₁.mem q.2.2 q.2.1) = qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1) :=
      by
        simp only [List.flatMap]
        exact congrArg List.flatten (List.map_congr_left fun q hq' => by
          have hp' := hq q (List.mem_cons_of_mem _ hq')
          exact E.keep hp'.work hp'.stk (by have := hp'.len; omega) hf₁)
    rw [e] at hR'
    simpa only [List.flatMap_cons, List.append_assoc] using hR'

theorem add_ofNat (x : BitVec 64) (n : Nat) : x + BitVec.ofNat 64 n = BitVec.ofNat 64 (n + x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The count of `finalize` after the message: `ctx_len + msg_len + o`. -/
theorem mv_sum {o : Nat} (ho : o < 2 ^ 31) :
    E.Mv [.mov .rsi (.mem (stk Impl.SlhDsa.X86_64.Shake.fCtxLen)), .alu .add .rsi (.mem (stk Impl.SlhDsa.X86_64.Shake.fLen)),
      .alu .add .rsi (.imm (BitVec.ofNat 32 o))] .rsi
      (BitVec.ofNat 64 (o + (E.slot 32).toNat + (E.slot 48).toNat)) := by
  refine ⟨rfl, by decide, fun t hc is' Q k => ?_⟩
  have s4 := E.slotOk hc 4 (by omega) (by omega)
  have s6 := E.slotOk hc 6 (by omega) (by omega)
  refine wp_movm (a := E.SP + BitVec.ofNat 64 32) (by rw [stk_ea, E.rsp hc]; rfl) (E.slotIn hc 32 (by omega))
    fun t₁ u₁ => wp_addm (a := E.SP + BitVec.ofNat 64 48) (by rw [stk_ea, u₁.other _ (by decide), E.rsp hc]; rfl)
      (by rw [u₁.rd, u₁.wr]; exact E.slotIn hc 48 (by omega)) fun t₂ u₂ => wp_addi fun t₃ u₃ => k t₃
        ⟨?_, fun r h => by rw [u₃.other r h, u₂.other r h, u₁.other r h], by rw [u₃.mem, u₂.mem, u₁.mem],
          by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr]⟩
  rw [u₃.gpr, u₂.gpr, u₁.gpr, u₁.mem, Levels.sx_ofNat ho]
  simp only [Nat.reduceMul] at s4 s6
  rw [s4, s6]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem length_pieces (m : Mem) (qs : List (Arg × Nat × Addr)) :
    (qs.flatMap fun (q : Arg × Nat × Addr) => bytesAt m q.2.2 q.2.1).length = (qs.map (·.2.1)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons, List.length_append, bytesAt_length', ih, List.map_cons, List.sum_cons]

include hS hWb hF in
/-- `hashM`: SHA-256 of the pieces `qs`, then of `M′` (the frame's first two
bytes, `ctx_len` bytes at `ctx`, `msg_len` bytes at `msg`, from the frame's
slots), to the 32 bytes at `D`. -/
theorem hashM_ok {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x) {qs : List (Arg × Nat × Addr)}
    (hq : ∀ q ∈ qs, E.Piece q.1 q.2.1 q.2.2) (hsum : (qs.map (·.2.1)).sum + 2 < 2 ^ 31)
    (phdr : E.Piece .sp 2 E.SP)
    (pctx : ∀ t, E.C t → Covers [⟨E.slot 40, (E.slot 32).toNat⟩] (t.rd ++ t.wr))
    (wctx : Region.Disjoint ⟨E.slot 40, (E.slot 32).toNat⟩ (workR E.S))
    (kctx : Region.Disjoint (below E.SP 16) ⟨E.slot 40, (E.slot 32).toNat⟩)
    (pmsg : ∀ t, E.C t → Covers [⟨E.slot 56, (E.slot 48).toNat⟩] (t.rd ++ t.wr))
    (wmsg : Region.Disjoint ⟨E.slot 56, (E.slot 48).toNat⟩ (workR E.S))
    (kmsg : Region.Disjoint (below E.SP 16) ⟨E.slot 56, (E.slot 48).toNat⟩)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.slot 32).toNat + (E.slot 48).toNat < 2 ^ 64)
    {dst : Arg} {D : Addr} (hdo : ArgOk dst) (hdv : ∀ t, E.C t → argW E.S E.SP t dst = D)
    (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : Region.Disjoint (below E.SP 16) ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem D 32 = Spec.Sha256.hash ((qs.flatMap fun q => bytesAt t.mem q.2.2 q.2.1) ++
        bytesAt t.mem E.SP 2 ++ bytesAt t.mem (E.slot 40) (E.slot 32).toNat ++
        bytesAt t.mem (E.slot 56) (E.slot 48).toNat) →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 16] t.mem t'.mem → MxEq t t' → Q t') :
    WP isa (Impl.SlhDsa.X86_64.Sha2.hashM f (qs.map fun q => (q.1, q.2.1)) dst) t Q := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have s4 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 32) 64 = E.slot 32 := fun hc' =>
    E.slotOk hc' 4 (by omega) (by omega)
  have s5 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 40) 64 = E.slot 40 := fun hc' =>
    E.slotOk hc' 5 (by omega) (by omega)
  have s6 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 48) 64 = E.slot 48 := fun hc' =>
    E.slotOk hc' 6 (by omega) (by omega)
  have s7 : ∀ {t}, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 56) 64 = E.slot 56 := fun hc' =>
    E.slotOk hc' 7 (by omega) (by omega)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hl32 : (E.slot 32).toNat < 2 ^ 64 := BitVec.isLt _
  have hl48 : (E.slot 48).toNat < 2 ^ 64 := BitVec.isLt _
  unfold Impl.SlhDsa.X86_64.Sha2.hashM
  simp only [es, hcs]
  subst hf
  -- `init`
  refine WP.seq (E.init_ok hH hS hc fun t₀ c₀ hR₀ hf₀ mx₀ => ?_)
  -- the pieces
  refine E.pieces_ok hH hS hWb rfl qs 0 hq (by omega) c₀ hR₀ rfl fun t₁ c₁ hR₁ hf₁ mx₁ => ?_
  have hm₁ : ([] ++ qs.flatMap fun (q : Arg × Nat × Addr) => bytesAt t₀.mem q.2.2 q.2.1).length = c := by
    rw [List.nil_append, length_pieces, hcs]
  -- the frame's two bytes
  refine WP.seq (E.upd_ok hH hS hWb (c := c) (l := 2) (A := E.SP)
    (E.mv_arg (a := .imm c) (show c < 2 ^ 31 by omega) (by decide) fun _ _ => rfl)
    (E.mv_arg (a := .sp) trivial (by decide) fun _ _ => rfl)
    (E.mv_arg (a := .imm 2) (show 2 < 2 ^ 31 by omega) (by decide) fun _ _ => rfl)
    (by omega) phdr.cov phdr.work phdr.stk c₁ hR₁ hm₁ fun t₂ c₂ hR₂ hf₂ mx₂ => ?_)
  -- the context string
  refine WP.seq (E.upd_ok hH hS hWb (c := c + 2) (l := (E.slot 32).toNat) (A := E.slot 40)
    (E.mv_arg (a := .imm (c + 2)) (show c + 2 < 2 ^ 31 by omega) (by decide) fun _ _ => rfl)
    (E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fCtx) (show 40 + 8 ≤ 72 by omega) (by decide)
      fun _ hc' => s5 hc')
    (E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fCtxLen) (show 32 + 8 ≤ 72 by omega) (by decide)
      fun _ hc' => by rw [show argW E.S E.SP _ (.slot Impl.SlhDsa.X86_64.Shake.fCtxLen) = _ from s4 hc',
        Levels.ofNat_toNat64])
    hl32 pctx wctx kctx c₂ hR₂ (by rw [List.length_append, hm₁, bytesAt_length']) fun t₃ c₃ hR₃ hf₃ mx₃ => ?_)
  -- the message
  refine WP.seq (E.upd_ok hH hS hWb (c := c + 2 + (E.slot 32).toNat) (l := (E.slot 48).toNat) (A := E.slot 56)
    (E.mv_arg (a := .slotOff Impl.SlhDsa.X86_64.Shake.fCtxLen (c + 2)) ⟨show 32 + 8 ≤ 72 by omega, by omega⟩
      (by decide) fun _ hc' => by
        rw [show argW E.S E.SP _ (.slotOff Impl.SlhDsa.X86_64.Shake.fCtxLen (c + 2)) = _ + _ from rfl,
          show Impl.SlhDsa.X86_64.Shake.fCtxLen = 32 from rfl, s4 hc', add_ofNat, Nat.add_comm])
    (E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fMsg) (show 56 + 8 ≤ 72 by omega) (by decide)
      fun _ hc' => s7 hc')
    (E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fLen) (show 48 + 8 ≤ 72 by omega) (by decide)
      fun _ hc' => by rw [show argW E.S E.SP _ (.slot Impl.SlhDsa.X86_64.Shake.fLen) = _ from s6 hc',
        Levels.ofNat_toNat64])
    hl48 pmsg wmsg kmsg c₃ hR₃ (by rw [List.length_append, List.length_append, hm₁, bytesAt_length', bytesAt_length'])
    fun t₄ c₄ hR₄ hf₄ mx₄ => ?_)
  -- `finalize`
  refine E.fin_ok hH hS hWb hF (c := c + 2 + (E.slot 32).toNat + (E.slot 48).toNat)
    (by have := E.mv_sum (o := c + 2) (by omega); rwa [show c + 2 + (E.slot 32).toNat + (E.slot 48).toNat =
      c + 2 + (E.slot 32).toNat + (E.slot 48).toNat from rfl] at this)
    (E.mv_arg hdo (by decide) hdv) hDc hDw hDk hDf c₄ hR₄
    (by rw [List.length_append, List.length_append, List.length_append, hm₁, bytesAt_length', bytesAt_length',
      bytesAt_length'])
    (by rw [List.length_append, List.length_append, List.length_append, hm₁, bytesAt_length', bytesAt_length',
      bytesAt_length']; omega)
    fun t' c' hd' hf' mx' => k t' c' ?_ ?_ (mx₀.trans (mx₁.trans (mx₂.trans (mx₃.trans (mx₄.trans mx')))))
  · have hk : ∀ {A : Addr} {l : Nat}, Region.Disjoint ⟨A, l⟩ (workR E.S) → Region.Disjoint (below E.SP 16) ⟨A, l⟩ →
        l ≤ 2 ^ 64 → ∀ {m m' : Mem}, Frame [workR E.S, below E.SP 16] m m' → bytesAt m' A l = bytesAt m A l :=
      fun hw hk hl _ _ hf => E.keep hw hk hl hf
    have e0 : qs.flatMap (fun q => bytesAt t₀.mem q.2.2 q.2.1) = qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => by
        have hp' := hq q hq'
        exact hk hp'.work hp'.stk (by have := hp'.len; omega) hf₀)
    have f01 := hf₀.trans hf₁
    have f02 := f01.trans hf₂
    have f03 := f02.trans hf₃
    rw [hk phdr.work phdr.stk (by omega) f01, hk wctx kctx (by omega) f02, hk wmsg kmsg (by omega) f03, e0,
      hD, hhash] at hd'
    rw [List.nil_append, List.take_of_length_le (by rw [bytesAt_length'])] at hd'
    exact hd'
  · refine ((((hf₀.trans hf₁).trans hf₂).trans hf₃).trans hf₄).sub (fun r hr => ?_) |>.trans hf'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩

/-- Byte `j` of the padded key `K` XORed with `pb`. -/
abbrev kbyte (K : List Byte) (pb : Byte) (j : Nat) : Byte := (K ++ List.replicate 48 0).getD j 0 ^^^ pb

theorem extract_xor (x y : BitVec 64) (k : Nat) :
    (x ^^^ y).extractLsb' k 8 = x.extractLsb' k 8 ^^^ y.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem cont_bytesAt {m : Mem} {B : Addr} {f : Nat → Byte} {n : Nat} (h : Thash4Sha2.Cont m B f n) :
    bytesAt m B n = (List.range n).map f :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- `padKey` for `n = 16`: the key `K` (`SK.prf`), padded to a block and
XORed with the byte `pb` of which `pad` is eight, at `oKp`. -/
theorem padKey_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {pad : BitVec 64} {pb : Byte}
    (hpb : ∀ i < 8, pad.extractLsb' (8 * i) 8 = pb) {t : State} (hc : E.C t) {K : List Byte}
    (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K) {Q : State → Prop}
    (k : ∀ t', E.C t' → Thash4Sha2.Cont t'.mem (at' E.S oKp) (kbyte K pb) 64 →
      Frame [⟨at' E.S oKp, 64⟩] t.mem t'.mem → MxEq t t' → Q t') :
    WP isa (.block (Impl.SlhDsa.X86_64.Sha2.padKey p pad)) t Q := by
  have ok : oKp = 38016 := rfl
  have os : Layout.oSkPrf = 3200 := rfl
  have hw := E.wk hc
  have hb := E.rbx hc
  have hKl : K.length = 16 := by rw [← hK, bytesAt_length']
  simp only [Impl.SlhDsa.X86_64.Sha2.padKey, h16, Nat.reduceDiv, Nat.reduceSub, List.cons_append]
  refine WP.mono_mx (Q := fun t' => E.C t' ∧ Thash4Sha2.Cont t'.mem (at' E.S oKp) (kbyte K pb) 64 ∧
      Frame [⟨at' E.S oKp, 64⟩] t.mem t'.mem) (by
        simp [Code.allInstrs_eq, instrs, List.all_flatMap, List.all_map, loadsMxcsr])
    ?_ fun t' ⟨a, b, c⟩ hm => k t' a b c (MxEq.of_eq hm)
  refine VG.Proof.Sha3.X86_64.wp_movi64 fun t₁ u₁ => ?_
  -- the key's two words
  refine WP.block_append (WP.mono (KeyGen.wp_flatMap (P := fun i u => (∀ g, g ≠ .rax → u.gpr g = t₁.gpr g) ∧ u.rd = t.rd ∧
      u.wr = t.wr ∧ Thash4Sha2.Cont u.mem (at' E.S oKp) (kbyte K pb) (8 * i) ∧
      Frame [⟨at' E.S oKp, 64⟩] t.mem u.mem) 2
    ⟨fun _ _ => rfl, u₁.rd, u₁.wr, Thash4Sha2.cont_zero _ _ _, by rw [u₁.mem]; exact Frame.refl _ _⟩
    fun i hi u ⟨g, r, w, c, f⟩ => ?_) fun u ⟨g, r, w, c, f⟩ => ?_)
  · refine wp_movm (a := at' E.S (Layout.oSkPrf + 8 * i)) (by rw [ea_at, g _ (by decide), u₁.other _ (by decide), hb])
      (by rw [r, w]; exact Levels.in_scr' hw (by omega)) fun u₂ v₂ => VG.Proof.Sha3.X86_64.wp_xor fun u₃ v₃ =>
        wp_store (a := at' E.S oKp + BitVec.ofNat 64 (8 * i))
          (by rw [ea_at, v₃.other _ (by decide), v₂.other _ (by decide), g _ (by decide), u₁.other _ (by decide), hb,
            Thash4Sha2.add_ofNat])
          (by rw [v₃.wr, v₂.wr, w, Thash4Sha2.add_ofNat]; exact Levels.in_scr hw (by omega))
          fun u₄ g₄ m₄ r₄ w₄ => WP.block_nil ?_
    refine ⟨fun g' h => by rw [g₄, v₃.other _ h, v₂.other _ h, g _ h], by rw [r₄, v₃.rd, v₂.rd, r],
      by rw [w₄, v₃.wr, v₂.wr, w], ?_, ?_⟩
    · rw [m₄, v₃.gpr, v₂.other .rcx (by decide), v₂.gpr, v₃.mem, v₂.mem, g .rcx (by decide), u₁.gpr,
        show 8 * (i + 1) = 8 * i + 8 by omega]
      refine Thash4Sha2.cont_writeW64 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [extract_xor, hpb j hj, Thash4Sha2.byte_readW64 _ _ hj, Thash4Sha2.add_ofNat]
      have hk := congrArg (fun l => l.getD (8 * i + j) 0) hK
      simp only [bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show 8 * i + j < 16 by omega), Option.map_some, Option.getD_some] at hk
      rw [kbyte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hKl]; omega), ← hk,
        Thash4Sha2.add_ofNat, Nat.add_assoc]
      have hf : Frame [⟨at' E.S oKp, 64⟩] t.mem u.mem := f
      rw [show u.mem = u.mem from rfl]
      congr 1
      refine (hf _ fun r hr hc' => ?_).symm.symm
      simp only [List.mem_singleton] at hr; subst hr
      exact Thash4Sha2.not_contains_off E.S (by omega) (by omega) (by omega) (by omega) hc'
    · rw [m₄, v₃.mem, v₂.mem]
      refine f.writeW (List.mem_singleton_self _) _ ?_
      exact Offset.contains_base (d := 8 * i) (n := 8) (k := 64) _ (by omega) (by omega)
  -- the pad's six words
  · refine WP.mono (Levels.wp_rangeMap (P := fun i v => (∀ g, g ≠ .rax → v.gpr g = t₁.gpr g) ∧ v.rd = t.rd ∧
      v.wr = t.wr ∧ Thash4Sha2.Cont v.mem (at' E.S oKp) (kbyte K pb) (16 + 8 * i) ∧
      Frame [⟨at' E.S oKp, 64⟩] t.mem v.mem) 6 ⟨g, r, w, c, f⟩ fun i hi v ⟨g', r', w', c', f'⟩ => ?_)
      fun v ⟨g', r', w', c', f'⟩ => ⟨E.call hc r' w' (fun q hq => by
        rw [g' _ (by intro e; subst e; revert hq; decide), u₁.other _ (by intro e; subst e; revert hq; decide)]) f'
        fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq
          exact E.workFree (by rw [ok]; decide) (by rw [ok]; decide), c', f'⟩
    refine wp_store (a := at' E.S oKp + BitVec.ofNat 64 (16 + 8 * i))
      (by rw [ea_at, g' _ (by decide), u₁.other _ (by decide), hb, Thash4Sha2.add_ofNat, Nat.add_assoc])
      (by rw [w', Thash4Sha2.add_ofNat]; exact Levels.in_scr hw (by omega)) fun u₄ g₄ m₄ r₄ w₄ => WP.block_nil ?_
    refine ⟨fun g'' h => by rw [g₄, g' _ h], by rw [r₄, r'], by rw [w₄, w'], ?_, ?_⟩
    · rw [m₄, g' _ (by decide), u₁.gpr, show 16 + 8 * (i + 1) = 16 + 8 * i + 8 by omega]
      refine Thash4Sha2.cont_writeW64 c' (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [hpb j hj, kbyte, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hKl]; omega), hKl,
        List.getElem?_replicate]
      simp only [show 16 + 8 * i + j - 16 < 48 by omega, ite_true, Option.getD_some]
      apply BitVec.eq_of_getLsbD_eq; intro q hq; simp
    · rw [m₄]
      refine f'.writeW (List.mem_singleton_self _) _ ?_
      exact Offset.contains_base (d := 16 + 8 * i) (n := 8) (k := 64) _ (by omega) (by omega)

theorem xorPad_eq {K : List Byte} (hK : K.length = 16) (pb : Byte) :
    (List.range 64).map (kbyte K pb) = Spec.Hmac.xorPad (K ++ List.replicate 48 0) pb := by
  apply List.ext_getElem (by simp [Spec.Hmac.xorPad, hK])
  intro i h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_range, Spec.Hmac.xorPad, kbyte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < (K ++ List.replicate 48 0).length by simp [hK]; omega), Option.getD_some]

theorem hmac_eq {K : List Byte} (hK : K.length = 16) (text : List Byte) :
    Spec.Hmac.hmac Spec.Hmac.sha256 K text =
      Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad ++
        Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.ipad ++ text)) := by
  simp only [Spec.Hmac.hmac, Spec.Hmac.hmacBlockKey, Spec.Hmac.blockKey, Spec.Hmac.sha256, hK,
    show ¬ (64 < 16) by decide, ite_false]

/-- The bytes of `scratch` below the hashes' buffers, through the hashes' writes. -/
theorem keep_lo {m m' : Mem} {rs : List Region} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, (∃ o l, r = ⟨at' E.S o, l⟩ ∧ oHs ≤ o ∧ o + l ≤ 65536) ∨ r = below E.SP 16)
    {o l : Nat} (h : o + l ≤ oHs) : bytesAt m' (at' E.S o) l = bytesAt m (at' E.S o) l :=
  bytesAt_frame hf (fun r hr => by
    rcases hrs r hr with ⟨o', l', rfl, h₁, h₂⟩ | rfl
    · exact Levels.disj_scr E.S (by simp only [oHs] at h h₁; omega) (by simp only [oHs] at h; omega) h₂
    · exact (E.stkScr.sub_right (Levels.sub_scr E.S (by simp only [oHs] at h; omega))).symm)
    (by simp only [oHs] at h; omega)

theorem dis_work {X : Region} (h : X.Disjoint ⟨E.S, 65536⟩) : X.Disjoint (workR E.S) :=
  h.sub_right (Levels.sub_scr E.S (by simp only [oHs]; omega))

theorem dis_scr {X : Region} (h : X.Disjoint ⟨E.S, 65536⟩) {o l : Nat} (hl : o + l ≤ 65536) :
    X.Disjoint ⟨at' E.S o, l⟩ :=
  h.sub_right (Levels.sub_scr E.S hl)

/-- A piece in `scratch`, apart from the working space. -/
theorem piece_scr {o l : Nat} (ho : o < 2 ^ 31) (hl : l < 2 ^ 31) (h₁ : oHs + 1152 ≤ o) (h₂ : o + l ≤ 65536) :
    E.Piece (.scr o) l (at' E.S o) :=
  ⟨ho, fun _ _ => rfl, hl, fun _ hc' => Covers.right (E.covers_scr hc' h₂),
    Levels.disj_scr E.S (by simp only [oHs] at h₁ ⊢; omega) h₂ (by simp only [oHs]; omega),
    E.stkScr.sub_right (Levels.sub_scr E.S h₂)⟩

theorem frame_sub {m m' : Mem} {rs rs' : List Region} (hf : Frame rs m m') (h : ∀ r ∈ rs, r ∈ rs') :
    Frame rs' m m' :=
  hf.sub fun r hr => ⟨r, h r hr, fun _ h => h⟩

include hS hWb hF in
/-- `hashR`: `R = HMAC-SHA-256(SK.prf, addrnd ‖ M′)`, the key `K` at
`oSkPrf`, `addrnd` (16 bytes at `RND`, the frame's slot 16), `M′` from the
frame's slots, to the 32 bytes at `R` (the frame's slot 24). -/
theorem hashR_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H)
    (hD : H.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {RND : Addr} (prnd : E.Piece (.slot Impl.SlhDsa.X86_64.Shake.fRnd) 16 RND)
    (srnd : Region.Disjoint ⟨RND, 16⟩ ⟨E.S, 65536⟩)
    (phdr : E.Piece .sp 2 E.SP) (shdr : Region.Disjoint ⟨E.SP, 2⟩ ⟨E.S, 65536⟩)
    (pctx : ∀ t, E.C t → Covers [⟨E.slot 40, (E.slot 32).toNat⟩] (t.rd ++ t.wr))
    (sctx : Region.Disjoint ⟨E.slot 40, (E.slot 32).toNat⟩ ⟨E.S, 65536⟩)
    (kctx : Region.Disjoint (below E.SP 16) ⟨E.slot 40, (E.slot 32).toNat⟩)
    (pmsg : ∀ t, E.C t → Covers [⟨E.slot 56, (E.slot 48).toNat⟩] (t.rd ++ t.wr))
    (smsg : Region.Disjoint ⟨E.slot 56, (E.slot 48).toNat⟩ ⟨E.S, 65536⟩)
    (kmsg : Region.Disjoint (below E.SP 16) ⟨E.slot 56, (E.slot 48).toNat⟩)
    (hlen : 82 + (E.slot 32).toNat + (E.slot 48).toNat < 2 ^ 64)
    {R : Addr} (hRv : ∀ t, E.C t → argW E.S E.SP t (.slot Impl.SlhDsa.X86_64.Shake.fSig) = R)
    (hRc : ∀ t, E.C t → Covers [⟨R, 32⟩] t.wr)
    (hRs : Region.Disjoint ⟨R, 32⟩ ⟨E.S, 65536⟩) (hRk : Region.Disjoint (below E.SP 16) ⟨R, 32⟩) (hRf : E.Free ⟨R, 32⟩)
    {t : State} (hc : E.C t) {K : List Byte} (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem R 32 = Spec.Hmac.hmac Spec.Hmac.sha256 K (bytesAt t.mem RND 16 ++
        bytesAt t.mem E.SP 2 ++ bytesAt t.mem (E.slot 40) (E.slot 32).toNat ++
        bytesAt t.mem (E.slot 56) (E.slot 48).toNat) →
      Frame [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16] t.mem t'.mem → MxEq t t' → Q t') :
    WP isa (Impl.SlhDsa.X86_64.Sha2.hashR p f) t Q := by
  have ok : oKp = 38016 := rfl
  have oi : oIh = 38080 := rfl
  have o1 : oHs = 36864 := rfl
  have hKl : K.length = 16 := by rw [← hK, bytesAt_length']
  have keepS : ∀ {X : Region}, X.Disjoint ⟨E.S, 65536⟩ → X.len ≤ 2 ^ 64 → ∀ {m m' : Mem} {o l : Nat},
      o + l ≤ 65536 → Frame [⟨at' E.S o, l⟩] m m' → bytesAt m' X.base X.len = bytesAt m X.base X.len :=
    fun hX hl _ _ o l h hf => bytesAt_frame hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact E.dis_scr hX h) hl
  unfold Impl.SlhDsa.X86_64.Sha2.hashR
  subst hf
  -- `K₀ ⊕ ipad`
  refine WP.seq (E.padKey_ok h16 (pad := 0x3636363636363636) (pb := Spec.Hmac.ipad) (by decide) hc hK
    fun t₁ c₁ cont₁ hf₁ mx₁ => ?_)
  have e : ([(Arg.scr oKp, 64), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, p.n)] : List (Arg × Nat)) =
      [(Arg.scr oKp, 64, at' E.S oKp), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, 16, RND)].map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  -- the inner hash
  refine WP.seq (E.hashM_ok hH hS hWb hF rfl hD hhash
    (qs := [(Arg.scr oKp, 64, at' E.S oKp), (Arg.slot Impl.SlhDsa.X86_64.Shake.fRnd, 16, RND)])
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact E.piece_scr (o := oKp) (l := 64) (by decide) (by decide) (by rw [ok, o1]) (by rw [ok]; decide)
      · exact prnd) (by simp) phdr pctx (E.dis_work sctx) kctx pmsg (E.dis_work smsg) kmsg
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (dst := .scr oIh) (D := at' E.S oIh) (show oIh < 2 ^ 31 by decide) (fun _ _ => rfl)
      (fun _ hc' => E.covers_scr hc' (by rw [oi]; decide))
      (Levels.disj_scr E.S (by rw [oi, o1]; omega) (by rw [oi]; decide) (by rw [o1]; omega))
      (E.stkScr.sub_right (Levels.sub_scr E.S (by rw [oi]; decide)))
      (E.workFree (by rw [oi, o1]; omega) (by rw [oi, o1]; omega)) c₁ fun t₂ c₂ hd₂ hf₂ mx₂ => ?_)
  -- `K₀ ⊕ opad`
  have hK₂ : bytesAt t₂.mem (at' E.S Layout.oSkPrf) 16 = K := by
    rw [E.keep_lo hf₂ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact .inl ⟨oHs, 1152, rfl, Nat.le_refl _, by rw [o1]; omega⟩
        · exact .inl ⟨oIh, 32, rfl, by rw [oi, o1]; omega, by rw [oi]; omega⟩
        · exact .inr rfl) (by simp only [Layout.oSkPrf, Layout.oKeys]; rw [o1]; omega),
      E.keep_lo hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact .inl ⟨oKp, 64, rfl, by rw [ok, o1]; omega, by rw [ok]; omega⟩)
        (by simp only [Layout.oSkPrf, Layout.oKeys]; rw [o1]; omega), hK]
  refine WP.seq (E.padKey_ok h16 (pad := 0x5c5c5c5c5c5c5c5c) (pb := Spec.Hmac.opad) (by decide) c₂ hK₂
    fun t₃ c₃ cont₃ hf₃ mx₃ => ?_)
  -- the outer hash
  refine WP.seq (E.init_ok hH hS c₃ fun t₄ c₄ hR₄ hf₄ mx₄ => ?_)
  refine WP.seq (E.upd_ok hH hS hWb (c := 0) (l := 64) (A := at' E.S oKp)
    (E.mv_arg (a := .imm 0) (show 0 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl)
    (E.mv_scr (show oKp < 2 ^ 31 by decide) (by decide))
    (E.mv_arg (a := .imm 64) (show 64 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl) (by decide)
    (E.piece_scr (o := oKp) (by decide) (by decide) (by rw [ok, o1]) (by rw [ok]; decide)).cov
    (E.piece_scr (o := oKp) (l := 64) (by decide) (by decide) (by rw [ok, o1]) (by rw [ok]; decide)).work
    (E.piece_scr (o := oKp) (l := 64) (by decide) (by decide) (by rw [ok, o1]) (by rw [ok]; decide)).stk
    c₄ hR₄ rfl fun t₅ c₅ hR₅ hf₅ mx₅ => ?_)
  refine WP.seq (E.upd_ok hH hS hWb (c := 64) (l := 32) (A := at' E.S oIh)
    (E.mv_arg (a := .imm 64) (show 64 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl)
    (E.mv_scr (show oIh < 2 ^ 31 by decide) (by decide))
    (E.mv_arg (a := .imm 32) (show 32 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl) (by decide)
    (E.piece_scr (o := oIh) (by decide) (by decide) (by rw [oi, o1]; omega) (by rw [oi]; decide)).cov
    (E.piece_scr (o := oIh) (l := 32) (by decide) (by decide) (by rw [oi, o1]; omega) (by rw [oi]; decide)).work
    (E.piece_scr (o := oIh) (l := 32) (by decide) (by decide) (by rw [oi, o1]; omega) (by rw [oi]; decide)).stk
    c₅ hR₅ (by rw [List.nil_append, bytesAt_length']) fun t₆ c₆ hR₆ hf₆ mx₆ => ?_)
  refine E.fin_ok hH hS hWb hF (c := 96)
    (E.mv_arg (a := .imm 96) (show 96 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl)
    (E.mv_arg (a := .slot Impl.SlhDsa.X86_64.Shake.fSig) (show 24 + 8 ≤ 72 by decide) (by decide) hRv)
    hRc (E.dis_work hRs) hRk hRf c₆ hR₆ (by rw [List.length_append, List.nil_append, bytesAt_length', bytesAt_length'])
    (by rw [List.length_append, List.nil_append, bytesAt_length', bytesAt_length']; decide)
    fun t' c' hd' hf' mx' => k t' c' ?_ ?_
      (mx₁.trans (mx₂.trans (mx₃.trans (mx₄.trans (mx₅.trans (mx₆.trans mx'))))))
  · -- the bytes the outer hash absorbed
    have kw : ∀ {o l : Nat}, oHs + 1152 ≤ o → o + l ≤ 65536 → ∀ {m m' : Mem},
        Frame [workR E.S, below E.SP 16] m m' → bytesAt m' (at' E.S o) l = bytesAt m (at' E.S o) l :=
      fun h₁ h₂ _ _ hf => E.keep (Levels.disj_scr E.S (by rw [o1] at h₁ ⊢; omega) h₂ (by rw [o1]; omega))
        (E.stkScr.sub_right (Levels.sub_scr E.S h₂)) (by omega) hf
    have hkp : bytesAt t₄.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad := by
      rw [kw (by rw [ok, o1]) (by rw [ok]; decide) hf₄, cont_bytesAt cont₃, xorPad_eq hKl]
    have hih : bytesAt t₅.mem (at' E.S oIh) 32 = bytesAt t₂.mem (at' E.S oIh) 32 := by
      rw [kw (by rw [oi, o1]; omega) (by rw [oi]; decide) hf₅, kw (by rw [oi, o1]; omega) (by rw [oi]; decide) hf₄]
      exact bytesAt_frame hf₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Levels.disj_scr E.S (by rw [oi, ok]; omega) (by rw [oi]; decide) (by rw [ok]; decide)) (by decide)
    have hx : ∀ {X : Region}, X.Disjoint ⟨E.S, 65536⟩ → X.len ≤ 2 ^ 64 →
        bytesAt t₁.mem X.base X.len = bytesAt t.mem X.base X.len := fun hX hl =>
      keepS hX hl (o := oKp) (l := 64) (by rw [ok]; decide) hf₁
    have hin : bytesAt t₁.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.ipad := by
      rw [cont_bytesAt cont₁, xorPad_eq hKl]
    rw [hD, List.take_of_length_le (by rw [bytesAt_length']), hhash, List.nil_append, hkp, hih, hd₂,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hin,
      hx (X := ⟨RND, 16⟩) srnd (show 16 ≤ 2 ^ 64 by decide), hx (X := ⟨E.SP, 2⟩) shdr (show 2 ≤ 2 ^ 64 by decide), hx sctx (Nat.le_of_lt (BitVec.isLt _)),
      hx smsg (Nat.le_of_lt (BitVec.isLt _))] at hd'
    rw [hd', hmac_eq hKl]
    simp only [List.append_assoc]
  · -- the frame
    have lift : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ r ∈ rs, ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub r q) →
        Frame [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16] m m' := fun hf h => hf.sub h
    have iW : ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub (workR E.S) q :=
      ⟨_, List.mem_cons_self .., fun _ h => h⟩
    have iK : ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub ⟨at' E.S oKp, 64⟩ q :=
      ⟨⟨at' E.S oKp, 96⟩, by simp, Offset.sub E.S (Nat.le_refl _) (by omega)⟩
    have iI : ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub ⟨at' E.S oIh, 32⟩ q :=
      ⟨⟨at' E.S oKp, 96⟩, by simp, Offset.sub E.S (by rw [oi, ok] <;> omega) (by rw [oi, ok] <;> omega)⟩
    have iR : ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub ⟨R, 32⟩ q :=
      ⟨_, by simp, fun _ h => h⟩
    have iB : ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub (below E.SP 16) q :=
      ⟨_, by simp, fun _ h => h⟩
    have l1 : ∀ r ∈ [(⟨at' E.S oKp, 64⟩ : Region)], ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16],
        Region.Sub r q := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact iK
    have l2 : ∀ r ∈ [workR E.S, ⟨at' E.S oIh, 32⟩, below E.SP 16],
        ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [iW, iI, iB]
    have l3 : ∀ r ∈ [workR E.S, below E.SP 16],
        ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [iW, iB]
    have l4 : ∀ r ∈ [workR E.S, ⟨R, 32⟩, below E.SP 16],
        ∃ q ∈ [workR E.S, ⟨at' E.S oKp, 96⟩, ⟨R, 32⟩, below E.SP 16], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [iW, iR, iB]
    exact (lift hf₁ l1).trans ((lift hf₂ l2).trans ((lift hf₃ l1).trans ((lift hf₄ l3).trans
      ((lift hf₅ l3).trans ((lift hf₆ l3).trans (lift hf' l4))))))

theorem getD_bytesAt (m : Mem) (a : Addr) {n j : Nat} (h : j < n) : (bytesAt m a n).getD j 0 = m (a + BitVec.ofNat 64 j) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, h]

theorem bytes_of_copy {s s' : State} {dst src : Addr} {len : Nat}
    (h : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) = s.mem (src + BitVec.ofNat 64 q)) :
    bytesAt s'.mem dst len = bytesAt s.mem src len :=
  List.map_congr_left fun q hq => h q (List.mem_range.mp hq)

theorem mgfPrep_eq {p : Spec.SlhDsa.Params} (h16 : p.n = 16) (fR : Nat) :
    Impl.SlhDsa.X86_64.Sha2.mgfPrep p fR = .mov .rsi (.mem (stk fR)) ::
      (Impl.SlhDsa.X86_64.copyWords .rbx oMb .rsi 0 2 ++
        (Impl.SlhDsa.X86_64.copyWords .rbx (oMb + 16) .rbx Layout.oPkSeed 2 ++
          ([.mov32 .rax (.imm 0), .store32 (Impl.Sha3.X86_64.at_ .rbx (oMb + 64)) .rax] : List Instr))) := by
  simp only [Impl.SlhDsa.X86_64.Sha2.mgfPrep, h16, List.cons_append, List.append_assoc, List.nil_append]

/-- MGF1's seed around the hash at `oMb + 32`: `R` (16 bytes at `RA`, the
frame's slot `fR`) and `PK.seed` before it, the counter 0 after it. -/
theorem mgf_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {fR : Nat} (hfR : fR + 8 ≤ 72) {RA : Addr}
    (hRv : ∀ t, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 fR) 64 = RA)
    (hRc : ∀ t, E.C t → Covers [⟨RA, 16⟩] (t.rd ++ t.wr)) (hRs : Region.Disjoint ⟨RA, 16⟩ ⟨E.S, 65536⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S oMb) 68 = bytesAt t.mem RA 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S (oMb + 32)) 32 ++ [0, 0, 0, 0] →
      Frame [⟨at' E.S oMb, 68⟩] t.mem t'.mem → MxEq t t' → Q t') :
    WP isa (.block (Impl.SlhDsa.X86_64.Sha2.mgfPrep p fR)) t Q := by
  have om : oMb = 38112 := rfl
  have oP : Layout.oPkSeed = 3232 := rfl
  have hw := E.wk hc
  have hb := E.rbx hc
  rw [mgfPrep_eq h16]
  refine WP.mono_mx (Q := fun t' => E.C t' ∧ bytesAt t'.mem (at' E.S oMb) 68 = bytesAt t.mem RA 16 ++
      bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S (oMb + 32)) 32 ++ [0, 0, 0, 0] ∧
      Frame [⟨at' E.S oMb, 68⟩] t.mem t'.mem)
    (by simp [Code.allInstrs_eq, instrs, Impl.SlhDsa.X86_64.copyWords, List.all_flatMap, loadsMxcsr])
    ?_ fun t' ⟨a, b, c⟩ hm => k t' a b c (MxEq.of_eq hm)
  refine wp_movm (a := E.SP + BitVec.ofNat 64 fR) (by rw [stk_ea, E.rsp hc]) (E.slotIn hc fR hfR) fun t₁ u₁ => ?_
  have hsi₁ : t₁.gpr .rsi = RA := by rw [u₁.gpr, hRv t hc]
  have hb₁ : t₁.gpr .rbx = E.S := by rw [u₁.other _ (by decide), hb]
  have hRc₁ := hRc t hc
  rw [← u₁.rd, ← u₁.wr] at hRc₁
  refine WP.block_append (WP.mono (copyWords_ok (s := t₁) (t := .rbx) (src := .rsi) (by decide) (by decide)
    (d₂ := oMb) (d₁ := 0) (w := 2)
    (fun j hj => by rw [hb₁, u₁.wr]; exact Levels.in_scr hw (by rw [om]; omega))
    (fun j hj => by
      rw [hsi₁]
      exact hRc₁ _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base RA (by omega) (by omega)⟩)
    (by rw [hb₁, hsi₁, BitVec.add_zero]
        exact (hRs.sub_right (Levels.sub_scr E.S (by rw [om]; omega))).symm) (by decide) (by rw [om]; decide))
    fun t₂ c₂ => ?_)
  have hb₂ : t₂.gpr .rbx = E.S := by rw [c₂.gpr _ (by decide), hb₁]
  refine WP.block_append (WP.mono (copyWords_ok (s := t₂) (t := .rbx) (src := .rbx) (by decide) (by decide)
    (d₂ := oMb + 16) (d₁ := Layout.oPkSeed) (w := 2)
    (fun j hj => by rw [hb₂, c₂.wr, u₁.wr]; exact Levels.in_scr hw (by rw [om]; omega))
    (fun j hj => by rw [hb₂, c₂.rd, c₂.wr, u₁.rd, u₁.wr]; exact Levels.in_scr' hw (by rw [oP]; omega))
    (by rw [hb₂]; exact Levels.disj_scr E.S (by rw [om, oP]; omega) (by rw [om]; omega) (by rw [oP]; omega))
    (by decide) (by rw [om]; decide)) fun t₃ c₃ => ?_)
  have hb₃ : t₃.gpr .rbx = E.S := by rw [c₃.gpr _ (by decide), hb₂]
  refine wp_mov32i fun t₄ u₄ => Thash4Sha2.wp_store32 (a := at' E.S (oMb + 64))
    (by rw [ea_at, u₄.other _ (by decide), hb₃])
    (by rw [u₄.wr, c₃.wr, c₂.wr, u₁.wr]; exact Levels.in_scr hw (by rw [om]; omega)) fun t₅ v₅ => WP.block_nil ?_
  have f₃ : Frame [⟨at' E.S (oMb + 16), 16⟩] t₂.mem t₃.mem := by
    have := c₃.frame; rw [hb₂] at this; exact this
  have f₂ : Frame [⟨at' E.S oMb, 16⟩] t₁.mem t₂.mem := by
    have := c₂.frame; rwa [hb₁] at this
  have m₅ : t₅.mem = t₃.mem.writeW (at' E.S (oMb + 64)) ((t₄.gpr .rax).setWidth 32) := by rw [v₅.mem, u₄.mem]
  have f₅ : Frame [⟨at' E.S (oMb + 64), 4⟩] t₃.mem t₅.mem := by
    rw [m₅]
    refine Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ ?_
    have := Offset.contains_base (at' E.S (oMb + 64)) (d := 0) (n := 4) (k := 4) (by omega) (by decide)
    rwa [BitVec.add_zero] at this
  have dis : ∀ {o l o' l' : Nat}, (o + l ≤ o' ∨ o' + l' ≤ o) → o + l ≤ 68 → o' + l' ≤ 68 →
      ∀ r ∈ [(⟨at' E.S (oMb + o'), l'⟩ : Region)], Region.Disjoint ⟨at' E.S (oMb + o), l⟩ r := by
    intro o l o' l' h h₁ h₂ r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact Levels.disj_scr E.S (by omega) (by rw [om]; omega) (by rw [om]; omega)
  have e0 : at' E.S oMb = at' E.S (oMb + 0) := rfl
  refine ⟨E.call hc (by rw [v₅.rd, u₄.rd, c₃.rd, c₂.rd, u₁.rd]) (by rw [v₅.wr, u₄.wr, c₃.wr, c₂.wr, u₁.wr])
      (fun r hr => by
        rw [v₅.gpr, u₄.other _ (by intro e; subst e; revert hr; decide), c₃.gpr _ (by intro e; subst e; revert hr; decide),
          c₂.gpr _ (by intro e; subst e; revert hr; decide), u₁.other _ (by intro e; subst e; revert hr; decide)])
      (rs := [⟨at' E.S oMb, 68⟩]) ?F (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact E.workFree (by rw [om]; decide) (by rw [om]; decide)),
    ?_, ?F⟩
  case F =>
    have sub : ∀ {o l : Nat}, o + l ≤ 68 → ∀ r ∈ [(⟨at' E.S (oMb + o), l⟩ : Region)],
        ∃ q ∈ [(⟨at' E.S oMb, 68⟩ : Region)], Region.Sub r q := fun h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub E.S (by omega) (by omega)⟩
    rw [← u₁.mem]
    exact ((f₂.sub (by rw [e0]; exact sub (o := 0) (by omega))).trans (f₃.sub (sub (by omega)))).trans
      (by rw [show t₃.mem = t₃.mem from rfl]; exact f₅.sub (sub (by omega)))
  -- the bytes, in four parts
  rw [show (68 : Nat) = 16 + (16 + (32 + 4)) from rfl, KeyGen.bytesAt_add, KeyGen.bytesAt_add, KeyGen.bytesAt_add,
    Thash4Sha2.add_ofNat, Thash4Sha2.add_ofNat, Thash4Sha2.add_ofNat]
  show bytesAt t₅.mem (at' E.S oMb) 16 ++ (bytesAt t₅.mem (at' E.S (oMb + 16)) 16 ++
    (bytesAt t₅.mem (at' E.S (oMb + 32)) 32 ++ bytesAt t₅.mem (at' E.S (oMb + 64)) 4)) = _
  have p1 : bytesAt t₅.mem (at' E.S oMb) 16 = bytesAt t.mem RA 16 := by
    rw [bytesAt_frame f₅ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide),
      bytes_of_copy (s := t₁) (src := RA) fun q hq => by
        have := c₂.bytes q hq; rwa [hb₁, hsi₁, BitVec.add_zero] at this, u₁.mem]
  have p2 : bytesAt t₅.mem (at' E.S (oMb + 16)) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 := by
    rw [bytesAt_frame f₅ (dis (by omega) (by omega) (by omega)) (by decide),
      bytes_of_copy (s := t₂) (src := at' E.S Layout.oPkSeed) fun q hq => by
        have := c₃.bytes q hq; rw [hb₂] at this; exact this,
      bytesAt_frame f₂ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Levels.disj_scr E.S (by rw [om, oP]; omega) (by rw [oP]; omega) (by rw [om]; omega)) (by decide),
      u₁.mem]
  have p3 : bytesAt t₅.mem (at' E.S (oMb + 32)) 32 = bytesAt t.mem (at' E.S (oMb + 32)) 32 := by
    rw [bytesAt_frame f₅ (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃ (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₂ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide), u₁.mem]
  have p4 : bytesAt t₅.mem (at' E.S (oMb + 64)) 4 = [0, 0, 0, 0] := by
    have c := Thash4Sha2.cont_writeW32 (m := t₃.mem) (B := at' E.S (oMb + 64)) (f := fun _ => 0) (o := 0) (k := 4)
      (v := (t₄.gpr .rax).setWidth 32) (Thash4Sha2.cont_zero _ _ _) (by omega) (by omega) (by decide)
      fun i hi _ => by
        rw [u₄.gpr]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    rw [BitVec.add_zero, ← m₅] at c
    rw [cont_bytesAt c]; rfl
  rw [p1, p2, p3, p4]
  simp only [List.append_assoc]

/-- A piece in `scratch` below the hashes' buffers. -/
theorem piece_lo {o l : Nat} (ho : o < 2 ^ 31) (hl : l < 2 ^ 31) (h : o + l ≤ oHs) :
    E.Piece (.scr o) l (at' E.S o) :=
  ⟨ho, fun _ _ => rfl, hl, fun _ hc' => Covers.right (E.covers_scr hc' (by simp only [oHs] at h; omega)),
    Levels.disj_scr E.S (by simp only [oHs] at h ⊢; omega) (by simp only [oHs] at h; omega) (by simp only [oHs]; omega),
    E.stkScr.sub_right (Levels.sub_scr E.S (by simp only [oHs] at h; omega))⟩

include hS hWb hF in
/-- `hashD`: the digest `SHA-256(R ‖ PK.seed ‖ D ‖ toByte(0, 4))`, `D` being
`SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, `R` the 16 bytes at `RA` (the
frame's slot `fR`), to `oDigest`. -/
theorem hashD_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86_64.Sha2.Fns} (hf : f.hs = H)
    (hD : H.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {fR : Nat} (hfR : fR + 8 ≤ 72) {RA : Addr} (pR : E.Piece (.slot fR) 16 RA)
    (hRv : ∀ t, E.C t → t.mem.readW (E.SP + BitVec.ofNat 64 fR) 64 = RA)
    (sR : Region.Disjoint ⟨RA, 16⟩ ⟨E.S, 65536⟩)
    (phdr : E.Piece .sp 2 E.SP)
    (pctx : ∀ t, E.C t → Covers [⟨E.slot 40, (E.slot 32).toNat⟩] (t.rd ++ t.wr))
    (sctx : Region.Disjoint ⟨E.slot 40, (E.slot 32).toNat⟩ ⟨E.S, 65536⟩)
    (kctx : Region.Disjoint (below E.SP 16) ⟨E.slot 40, (E.slot 32).toNat⟩)
    (pmsg : ∀ t, E.C t → Covers [⟨E.slot 56, (E.slot 48).toNat⟩] (t.rd ++ t.wr))
    (smsg : Region.Disjoint ⟨E.slot 56, (E.slot 48).toNat⟩ ⟨E.S, 65536⟩)
    (kmsg : Region.Disjoint (below E.SP 16) ⟨E.slot 56, (E.slot 48).toNat⟩)
    (hlen : 50 + (E.slot 32).toNat + (E.slot 48).toNat < 2 ^ 64)
    (hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S Layout.oDigest) 32 = Spec.Sha256.hash (bytesAt t.mem RA 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ Spec.Sha256.hash (bytesAt t.mem RA 16 ++
          bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S Layout.oPkRoot) 16 ++
          bytesAt t.mem E.SP 2 ++ bytesAt t.mem (E.slot 40) (E.slot 32).toNat ++
          bytesAt t.mem (E.slot 56) (E.slot 48).toNat) ++ [0, 0, 0, 0]) →
      Frame [workR E.S, ⟨at' E.S oMb, 68⟩, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16] t.mem t'.mem →
      MxEq t t' → Q t') :
    WP isa (Impl.SlhDsa.X86_64.Sha2.hashD p f fR) t Q := by
  have om : oMb = 38112 := rfl
  have o1 : oHs = 36864 := rfl
  have oP : Layout.oPkSeed = 3232 := rfl
  have oR : Layout.oPkRoot = 3264 := rfl
  have oD : Layout.oDigest = 30304 := rfl
  unfold Impl.SlhDsa.X86_64.Sha2.hashD
  subst hf
  have e : ([(Arg.slot fR, p.n), (Arg.scr Layout.oPkSeed, p.n), (Arg.scr Layout.oPkRoot, p.n)] : List (Arg × Nat)) =
      [(Arg.slot fR, 16, RA), (Arg.scr Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (Arg.scr Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)].map fun q => (q.1, q.2.1) := by simp [h16]
  rw [e, h16]
  -- the hash of the message
  refine WP.seq (E.hashM_ok hH hS hWb hF rfl hD hhash
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact pR
      · exact E.piece_lo (o := Layout.oPkSeed) (l := 16) (by rw [oP]; decide) (by decide) (by rw [oP, o1]; omega)
      · exact E.piece_lo (o := Layout.oPkRoot) (l := 16) (by rw [oR]; decide) (by decide) (by rw [oR, o1]; omega))
      (by simp) phdr pctx
      (E.dis_work sctx) kctx pmsg (E.dis_work smsg) kmsg (by simp; omega)
      (dst := .scr (oMb + 2 * 16)) (D := at' E.S (oMb + 32)) (show oMb + 2 * 16 < 2 ^ 31 by decide) (fun _ _ => rfl)
      (fun _ hc' => E.covers_scr hc' (by rw [om]; decide))
      (Levels.disj_scr E.S (by rw [om, o1]; omega) (by rw [om]; decide) (by rw [o1]; omega))
      (E.stkScr.sub_right (Levels.sub_scr E.S (by rw [om]; decide)))
      (E.workFree (by rw [om, o1]; omega) (by rw [om, o1]; omega)) hc fun t₁ c₁ hd₁ hf₁ mx₁ => ?_)
  -- MGF1's seed
  refine WP.seq (E.mgf_ok h16 hfR hRv pR.cov sR c₁ fun t₂ c₂ hb₂ hf₂ mx₂ => ?_)
  -- its hash
  refine WP.seq (E.init_ok hH hS c₂ fun t₃ c₃ hR₃ hf₃ mx₃ => ?_)
  refine WP.seq (E.upd_ok hH hS hWb (c := 0) (l := 2 * 16 + 36) (A := at' E.S oMb)
    (E.mv_arg (a := .imm 0) (show 0 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl)
    (E.mv_scr (show oMb < 2 ^ 31 by decide) (by decide))
    (E.mv_arg (a := .imm (2 * 16 + 36)) (show 2 * 16 + 36 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl)
    (by decide)
    (E.piece_scr (o := oMb) (l := 68) (by decide) (by decide) (by rw [om, o1]; omega) (by rw [om]; decide)).cov
    (E.piece_scr (o := oMb) (l := 68) (by decide) (by decide) (by rw [om, o1]; omega) (by rw [om]; decide)).work
    (E.piece_scr (o := oMb) (l := 68) (by decide) (by decide) (by rw [om, o1]; omega) (by rw [om]; decide)).stk
    c₃ hR₃ rfl fun t₄ c₄ hR₄ hf₄ mx₄ => ?_)
  refine E.fin_ok hH hS hWb hF (c := 2 * 16 + 36)
    (E.mv_arg (a := .imm (2 * 16 + 36)) (show 2 * 16 + 36 < 2 ^ 31 by decide) (by decide) fun _ _ => rfl)
    (E.mv_scr (show Layout.oDigest < 2 ^ 31 by decide) (by decide))
    (fun _ hc' => E.covers_scr hc' (by rw [oD]; decide))
    (Levels.disj_scr E.S (by rw [oD, o1]; omega) (by rw [oD]; decide) (by rw [o1]; omega))
    (E.stkScr.sub_right (Levels.sub_scr E.S (by rw [oD]; decide))) hDf c₄ hR₄
    (by rw [List.nil_append, bytesAt_length']) (by rw [List.nil_append, bytesAt_length']; decide)
    fun t' c' hd' hf' mx' => k t' c' ?_ ?_ (mx₁.trans (mx₂.trans (mx₃.trans (mx₄.trans mx'))))
  · -- the bytes
    have kw : ∀ {o l : Nat}, oHs + 1152 ≤ o → o + l ≤ 65536 → ∀ {m m' : Mem},
        Frame [workR E.S, below E.SP 16] m m' → bytesAt m' (at' E.S o) l = bytesAt m (at' E.S o) l :=
      fun h₁ h₂ _ _ hf => E.keep (Levels.disj_scr E.S (by rw [o1] at h₁ ⊢; omega) h₂ (by rw [o1]; omega))
        (E.stkScr.sub_right (Levels.sub_scr E.S h₂)) (by omega) hf
    have hmb : bytesAt t₃.mem (at' E.S oMb) 68 = bytesAt t₂.mem (at' E.S oMb) 68 :=
      kw (by rw [om, o1]; omega) (by rw [om]; decide) hf₃
    have hx : ∀ {X : Region}, X.Disjoint (workR E.S) → X.Disjoint ⟨at' E.S (oMb + 32), 32⟩ →
        (below E.SP 16).Disjoint X → X.len ≤ 2 ^ 64 →
        bytesAt t₁.mem X.base X.len = bytesAt t.mem X.base X.len := fun hw hd hk hl =>
      bytesAt_frame hf₁ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [hw, hd, hk.symm]) hl
    have hRt : bytesAt t₁.mem RA 16 = bytesAt t.mem RA 16 :=
      hx (X := ⟨RA, 16⟩) pR.work (E.dis_scr sR (by rw [om]; decide)) pR.stk (show 16 ≤ 2 ^ 64 by decide)
    have hPt : bytesAt t₁.mem (at' E.S Layout.oPkSeed) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 :=
      hx (X := ⟨at' E.S Layout.oPkSeed, 16⟩) (Levels.disj_scr E.S (by rw [oP, o1]; omega) (by rw [oP]; decide)
          (by rw [o1]; omega))
        (Levels.disj_scr E.S (by rw [oP, om]; omega) (by rw [oP]; decide) (by rw [om]; decide))
        (E.stkScr.sub_right (Levels.sub_scr E.S (by rw [oP]; decide))) (show 16 ≤ 2 ^ 64 by decide)
    rw [hD, List.take_of_length_le (by rw [bytesAt_length']), hhash, List.nil_append, hmb, hb₂, hRt, hPt, hd₁] at hd'
    rw [hd']
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · -- the frame
    have lift : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ r ∈ rs, ∃ q ∈ [workR E.S, ⟨at' E.S oMb, 68⟩, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16],
          Region.Sub r q) →
        Frame [workR E.S, ⟨at' E.S oMb, 68⟩, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16] m m' :=
      fun hf h => hf.sub h
    have mem : ∀ {r}, r ∈ [workR E.S, ⟨at' E.S oMb, 68⟩, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16] →
        ∃ q ∈ [workR E.S, ⟨at' E.S oMb, 68⟩, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16], Region.Sub r q :=
      fun h => ⟨_, h, fun _ h => h⟩
    have l3 : ∀ r ∈ [workR E.S, below E.SP 16],
        ∃ q ∈ [workR E.S, ⟨at' E.S oMb, 68⟩, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16], Region.Sub r q :=
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact mem (by simp)
    refine (lift hf₁ fun r hr => ?_).trans ((lift hf₂ fun r hr => mem (by simp at hr ⊢; simp [hr])).trans
      ((lift hf₃ l3).trans ((lift hf₄ l3).trans (lift hf' fun r hr => mem (by simp at hr ⊢; rcases hr with h | h | h <;> simp [h])))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact mem (by simp)
    · exact ⟨⟨at' E.S oMb, 68⟩, by simp, Offset.sub E.S (by omega) (by omega)⟩
    · exact mem (by simp)

end

end HEnv

end VG.Proof.SlhDsa.X86_64.Sha2Hash
