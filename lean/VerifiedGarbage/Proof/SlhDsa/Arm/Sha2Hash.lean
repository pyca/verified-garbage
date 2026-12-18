module

public import VerifiedGarbage.Proof.SlhDsa.Arm.TopLanes
public import VerifiedGarbage.Proof.Pbkdf2.Stream.Arm.Sha256
public import VerifiedGarbage.Impl.SlhDsa.Arm.Sha2
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Bytes
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHA2) on ARMv7: the hashes of the message

The code of `Impl.SlhDsa.Arm.Sha2` that hashes the message, for
SLH-DSA-SHA2-128s (`n = 16`), in any state that keeps what the bodies of
`sign` and `verify` keep (`HEnv`, as on AArch64,
`Proof/SlhDsa/AArch64/Sha2Hash.lean`).

It calls SHA-256's streaming functions (`vg_sha256_init_core`,
`vg_sha256_update_scratch`, `vg_sha256_finalize_scratch`, verified as
`Proof.Pbkdf2.Stream.Arm.sha256OK`): `init` (`init_ok`), and `update` and
`finalize` in a frame of 16 and 8 bytes (`Shake.callA`), which holds their
stack arguments, stored through `lr` and `r12` (`upd_ok`, `fin_ok`). The
frame's allocation zeroes `r12`, which the moves then set to the stack
pointer (`.addSp .r12 0`). Then SHA-256 of pieces and `M′` (`hashM_ok`), the
padded key (`padKey_ok`), `R` as HMAC-SHA-256 (`hashR_ok`), MGF1's seed
(`mgf_ok`) and the digest as the first block of MGF1 (`hashD_ok`). They
write only `scratch` from `oKp` on (`hashW`), their output (`sig`'s first 32
bytes, or the 32 bytes at `oDigest`) and the 16 bytes below the stack
pointer.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sha2Hash

open VG VG.Arm VG.Arm.Steps
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Impl.SlhDsa.Arm.Shake (Arg callA)
open VG.Impl.SlhDsa.Arm.Sha2 (oKp oIh oMb oHs oHw)
open VG.Proof.SlhDsa.Arm (at')
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.Pbkdf2.Stream.Arm (sha256H sha256OK updK finK count ce0 ce2 ce3 addr_sub)

theorem oKp_eq : oKp = 32192 := rfl
theorem oIh_eq : oIh = 32256 := rfl
theorem oMb_eq : oMb = 32288 := rfl
theorem oHs_eq : oHs = 32360 := rfl
theorem oHw_eq : oHw = 32456 := rfl

/-- `scratch`. -/
abbrev scrR (S : BitVec 32) : Region := ⟨State.addr S, 65536⟩
/-- The streaming state and the working space of its functions. -/
abbrev workR (S : BitVec 32) : Region := ⟨at' S oHs, 256⟩
/-- The 16 bytes below the stack pointer `SP`. -/
abbrev stk (SP : BitVec 32) : Region := ⟨State.addr SP - BitVec.ofNat 64 16, 16⟩

/-- The representation of SHA-256's streaming state. -/
abbrev Rp : Mem → Addr → List Byte → Prop := sha256OK.SH.Repr

/-! ## Arguments -/

/-- The value an argument gives its register, in `s`. -/
def argVal (s : State) : Arg → BitVec 32
  | .reg r => s.gpr r
  | .scr o => s.gpr .r4 + BitVec.ofNat 32 o
  | .imm v => BitVec.ofNat 32 v
  | .ret => s.gpr .r0
  | .regImm r v => s.gpr r + BitVec.ofNat 32 v
  | .sum a b v => s.gpr a + s.gpr b + BitVec.ofNat 32 v

/-- The registers the moves of a call's arguments write. -/
abbrev callRegs : List Reg := [.r0, .r1, .r2, .r3, .r12, .lr]

/-- An argument whose move reads no register the moves write, and whose
immediates are encodable where it adds them. -/
def ArgOk : Arg → Prop
  | .reg r => r ∉ callRegs
  | .scr _ => True
  | .imm _ => True
  | .ret => False
  | .regImm r v => r ∉ callRegs ∧ encodable (BitVec.ofNat 32 v) = true
  | .sum a b v => a ∉ callRegs ∧ b ∉ callRegs ∧ encodable (BitVec.ofNat 32 v) = true

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- The move of an argument into `d`. -/
theorem argMov_ok {d : Reg} (hd : d ≠ .r4) {a : Arg} (ha : ArgOk a)
    (k : ∀ s', Upd s s' d (argVal s a) → WP isa (.block is) s' Q) :
    WP isa (.block (a.mov d ++ is)) s Q := by
  cases a with
  | reg r => exact wp_movr k
  | scr o => exact lea_ok (.inl hd) k
  | imm v => exact movI_ok k
  | ret => exact ha.elim
  | regImm r v =>
    rw [show Arg.mov d (.regImm r v) = [.dp .add d r (.imm (BitVec.ofNat 32 v))] from rfl, List.singleton_append]
    exact wp_addi ha.2 k
  | sum a b v =>
    rw [show Arg.mov d (.sum a b v) = [.dp .add d a (.reg b), .dp .add d d (.imm (BitVec.ofNat 32 v))] from rfl,
      List.cons_append, List.singleton_append]
    refine wp_addr fun s₁ u₁ => wp_addi ha.2.2 fun s₂ u₂ => k s₂ (upd_congr (upd_trans u₁ u₂) ?_)
    simp only [argVal, u₁.gpr]

/-- An argument's value, past changes of the registers the moves write. -/
theorem argVal_of {s s' : State} (h : ∀ r, r ∉ callRegs → s'.gpr r = s.gpr r) {a : Arg} (ha : ArgOk a) :
    argVal s' a = argVal s a := by
  cases a with
  | reg r => exact h r ha
  | scr o => simp only [argVal, h .r4 (by decide)]
  | imm v => rfl
  | ret => exact ha.elim
  | regImm r v => simp only [argVal, h r ha.1]
  | sum a b v => simp only [argVal, h a ha.1, h b ha.2.1]

end

/-! ## The context -/

/-- What the hashes of the message need of the state they run in: where
`scratch` and the stack pointer are, a context `C` that calls (and moves)
changing only caller-saved registers (and `lr`) and `Free` regions keep,
and the registers `R` that hold the same values `val` in every state of
`C`. -/
structure HEnv where
  S : BitVec 32
  SP : BitVec 32
  C : State → Prop
  Free : Region → Prop
  R : List Reg
  val : Reg → BitVec 32
  sp : ∀ {t}, C t → t.sp = SP
  r4 : ∀ {t}, C t → t.gpr .r4 = S
  cst : ∀ {t}, C t → ∀ r ∈ R, t.gpr r = val r
  call : ∀ {t t' : State} {rs : List Region}, C t → t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp →
    (∀ r ∈ preserved, r ≠ .lr → t'.gpr r = t.gpr r) → Frame rs t.mem t'.mem → (∀ r ∈ rs, Free r) → C t'
  wk : ∀ {t}, C t → scrR S ∈ t.wr
  workFree : ∀ {o l}, oKp ≤ o → o + l ≤ oHs + 256 → Free ⟨at' S o, l⟩
  stkFree : Free (stk SP)
  stkScr : (stk SP).Disjoint (scrR S)
  sp16 : 16 ≤ SP.toNat
  nS : S.toNat + 65536 ≤ 2 ^ 32

namespace HEnv

variable (E : HEnv)

theorem sub_scr {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' E.S o, l⟩ (scrR E.S) :=
  Offset.sub_base _ h

theorem sub_work {o l : Nat} (h₁ : oHs ≤ o) (h₂ : o + l ≤ oHs + 256) : Region.Sub ⟨at' E.S o, l⟩ (workR E.S) :=
  Offset.sub _ h₁ h₂

theorem covers_scr {t : State} (hc : E.C t) {o l : Nat} (h : o + l ≤ 65536) :
    Covers [⟨at' E.S o, l⟩] t.wr :=
  Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, E.wk hc, o, rfl, h⟩

theorem in_scr {t : State} (hc : E.C t) {o l : Nat} (h : o + l ≤ 65536) : InRegions t.wr (at' E.S o) l :=
  E.covers_scr hc h _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

theorem disj_scr {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536) (h₂ : o' + l' ≤ 65536) :
    Region.Disjoint ⟨at' E.S o, l⟩ ⟨at' E.S o', l'⟩ :=
  Offset.disjoint _ h (by omega_using [h₁]) (by omega_using [h₂])

theorem stk_scr {o l : Nat} (h : o + l ≤ 65536) : (stk E.SP).Disjoint ⟨at' E.S o, l⟩ :=
  E.stkScr.sub_right (E.sub_scr h)

/-- `S + o`, as a move computes it. -/
theorem addr_scr {o : Nat} (h : o < 65536) : State.addr (E.S + BitVec.ofNat 32 o) = at' E.S o :=
  addr_at' (by have := E.nS; omega_using [this, h])

theorem toNat_scr {o : Nat} (h : o < 65536) : (E.S + BitVec.ofNat 32 o).toNat = E.S.toNat + o :=
  Top.toNat_lea (by have := E.nS; omega_using [this, h])

theorem argScr {t : State} (hc : E.C t) (o : Nat) : argVal t (.scr o) = E.S + BitVec.ofNat 32 o := by
  simp only [argVal, E.r4 hc]

theorem argReg {t : State} (hc : E.C t) {r : Reg} (hr : r ∈ E.R) : argVal t (.reg r) = E.val r :=
  E.cst hc r hr

/-- The frame of a call, as its allocation makes it. -/
theorem frame_eq {t : State} (hc : E.C t) :
    (⟨State.addr (t.sp - BitVec.ofNat 32 16), 16⟩ : Region) = stk E.SP := by
  rw [E.sp hc, addr_sub (by have := E.sp16; omega_using [this])]

end HEnv

/-! ## The frames of `update` and `finalize` -/

theorem sUpd_eq (cnt src len : Arg) : Impl.SlhDsa.Arm.Sha2.sUpd cnt src len =
    .frame (.alloc 16) (.seq (.block (cnt.mov .r2 ++ ((Arg.scr oHs).mov .r0 ++ ((Arg.imm 0).mov .r3 ++
      (src.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 0 :: (len.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 4 ::
        ((Arg.scr oHw).mov .lr ++ ([.addSp .r12 0, .str .lr .r12 8] : List Instr)))))))))) (.call sha256H.updN sha256H.updC))
      (.free 16) := by
  simp only [Impl.SlhDsa.Arm.Sha2.sUpd, callA, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil]
  rfl

theorem sFin_eq (cnt dst : Arg) : Impl.SlhDsa.Arm.Sha2.sFin cnt dst =
    .frame (.alloc 8) (.seq (.block (cnt.mov .r2 ++ ((Arg.scr oHs).mov .r0 ++ ((Arg.imm 0).mov .r3 ++
      (dst.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 0 :: ((Arg.scr oHw).mov .lr ++
        ([.addSp .r12 0, .str .lr .r12 4] : List Instr)))))))) (.call sha256H.finN sha256H.finC)) (.free 8) := by
  simp only [Impl.SlhDsa.Arm.Sha2.sFin, callA, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil]
  rfl

section
variable {is : List Instr} {Q : State → Prop}

/-- One stack argument: `a` to `lr`, then to the frame at `sp + o`, through `r12 ← sp`. -/
theorem store_ok {a : Arg} (ha : ArgOk a) {o n : Nat} (ho : o + 4 ≤ n) (hn : n ≤ 16) {s : State}
    (hF : (⟨State.addr s.sp, n⟩ : Region) ∈ s.wr) (hsp : s.sp.toNat + n ≤ 2 ^ 32)
    (k : ∀ s', (∀ r, r ≠ .lr → r ≠ .r12 → s'.gpr r = s.gpr r) → Keep s s' →
      s'.mem = s.mem.writeW (at' s.sp o) (argVal s a) → WP isa (.block is) s' Q) :
    WP isa (.block (a.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 o :: is))) s Q := by
  refine argMov_ok (by decide) ha fun s₁ u₁ => wp_addSp (by decide) fun s₂ u₂ => ?_
  have e12 : s₂.gpr .r12 = s.sp := by rw [u₂.gpr, u₁.sp]; exact BitVec.add_zero _
  refine wp_str' (by omega_using [ho, hn]) (by rw [e12]; omega_using [ho, hn, hsp])
    (by rw [e12, u₂.wr, u₁.wr]
        exact ⟨_, hF, Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho, hn])⟩) fun s₃ u₃ => k s₃ ?_ ?_ ?_
  · intro r h1 h2; rw [u₃.gpr, u₂.other r h2, u₁.other r h1]
  · exact (upd_keep u₁).trans ((upd_keep u₂).trans (mupd_keep u₃))
  · rw [u₃.mem, e12, u₂.other _ (by decide), u₁.gpr, u₂.mem, u₁.mem]

/-- What the moves of `update`'s arguments leave. -/
structure UpdMv (s : State) (cnt src len : Arg) (s' : State) : Prop where
  r0 : s'.gpr .r0 = argVal s (.scr oHs)
  r2 : s'.gpr .r2 = argVal s cnt
  r3 : s'.gpr .r3 = 0
  gpr : ∀ r, r ∉ callRegs → s'.gpr r = s.gpr r
  keep : Keep s s'
  mem : s'.mem = ((s.mem.writeW (at' s.sp 0) (argVal s src)).writeW (at' s.sp 4) (argVal s len)).writeW
    (at' s.sp 8) (argVal s (.scr oHw))

theorem nr {r : Reg} (h : r ∉ callRegs) (x : Reg) (hx : x ∈ callRegs := by decide) : r ≠ x :=
  fun e => h (e ▸ hx)

/-- The moves of `update`'s arguments, in its frame (at `sp`). -/
theorem updMoves_ok {cnt src len : Arg} (hc : ArgOk cnt) (hs : ArgOk src) (hl : ArgOk len) {s : State}
    (hF : (⟨State.addr s.sp, 16⟩ : Region) ∈ s.wr) (hsp : s.sp.toNat + 16 ≤ 2 ^ 32) :
    WP isa (.block (cnt.mov .r2 ++ ((Arg.scr oHs).mov .r0 ++ ((Arg.imm 0).mov .r3 ++
      (src.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 0 :: (len.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 4 ::
        ((Arg.scr oHw).mov .lr ++ ([.addSp .r12 0, .str .lr .r12 8] : List Instr)))))))))) s (UpdMv s cnt src len) := by
  refine argMov_ok (by decide) hc fun s₁ u₁ => argMov_ok (by decide) (a := .scr oHs) trivial fun s₂ u₂ =>
    argMov_ok (by decide) (a := .imm 0) trivial fun s₃ u₃ => ?_
  have g₃ : ∀ r, r ∉ callRegs → s₃.gpr r = s.gpr r := fun r hr => by
    rw [u₃.other r (nr hr .r3), u₂.other r (nr hr .r0), u₁.other r (nr hr .r2)]
  have k₃ : Keep s s₃ := (upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃))
  have sp₃ : s₃.sp = s.sp := k₃.sp
  have F₃ : (⟨State.addr s₃.sp, 16⟩ : Region) ∈ s₃.wr := by rw [sp₃, k₃.wr]; exact hF
  have hsp₃ : s₃.sp.toNat + 16 ≤ 2 ^ 32 := by rw [sp₃]; exact hsp
  refine store_ok hs (o := 0) (by decide) (by decide) F₃ hsp₃ fun s₄ g₄ k₄ m₄ => ?_
  have F₄ : (⟨State.addr s₄.sp, 16⟩ : Region) ∈ s₄.wr := by rw [k₄.sp, k₄.wr]; exact F₃
  refine store_ok hl (o := 4) (by decide) (by decide) F₄ (by rw [k₄.sp]; exact hsp₃) fun s₅ g₅ k₅ m₅ => ?_
  have F₅ : (⟨State.addr s₅.sp, 16⟩ : Region) ∈ s₅.wr := by rw [k₅.sp, k₅.wr]; exact F₄
  refine store_ok (a := .scr oHw) trivial (o := 8) (by decide) (by decide) F₅ (by rw [k₅.sp, k₄.sp]; exact hsp₃)
    fun s₆ g₆ k₆ m₆ => WP.block_nil ?_
  have g : ∀ r, r ∉ callRegs → s₆.gpr r = s.gpr r := fun r hr => by
    rw [g₆ r (nr hr .lr) (nr hr .r12), g₅ r (nr hr .lr) (nr hr .r12), g₄ r (nr hr .lr) (nr hr .r12), g₃ r hr]
  have v : ∀ {a : Arg}, ArgOk a → ∀ {t : State}, (∀ r, r ∉ callRegs → t.gpr r = s.gpr r) → argVal t a = argVal s a :=
    fun ha _ ht => argVal_of ht ha
  have g₅' : ∀ r, r ∉ callRegs → s₅.gpr r = s.gpr r := fun r hr => by
    rw [g₅ r (nr hr .lr) (nr hr .r12), g₄ r (nr hr .lr) (nr hr .r12), g₃ r hr]
  have g₄' : ∀ r, r ∉ callRegs → s₄.gpr r = s.gpr r := fun r hr => by
    rw [g₄ r (nr hr .lr) (nr hr .r12), g₃ r hr]
  refine ⟨?_, ?_, ?_, g, k₃.trans (k₄.trans (k₅.trans k₆)), ?_⟩
  · rw [g₆ _ (by decide) (by decide), g₅ _ (by decide) (by decide), g₄ _ (by decide) (by decide),
      u₃.other _ (by decide), u₂.gpr, argVal_of (fun r hr => u₁.other r (nr hr .r2)) (a := .scr oHs) trivial]
  · rw [g₆ _ (by decide) (by decide), g₅ _ (by decide) (by decide), g₄ _ (by decide) (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  · rw [g₆ _ (by decide) (by decide), g₅ _ (by decide) (by decide), g₄ _ (by decide) (by decide), u₃.gpr]; rfl
  · rw [m₆, m₅, m₄, k₅.sp, k₄.sp, sp₃, u₃.mem, u₂.mem, u₁.mem, v hs g₃ , v hl g₄', v (a := .scr oHw) trivial g₅']

/-- What the moves of `finalize`'s arguments leave. -/
structure FinMv (s : State) (cnt dst : Arg) (s' : State) : Prop where
  r0 : s'.gpr .r0 = argVal s (.scr oHs)
  r2 : s'.gpr .r2 = argVal s cnt
  r3 : s'.gpr .r3 = 0
  gpr : ∀ r, r ∉ callRegs → s'.gpr r = s.gpr r
  keep : Keep s s'
  mem : s'.mem = (s.mem.writeW (at' s.sp 0) (argVal s dst)).writeW (at' s.sp 4) (argVal s (.scr oHw))

/-- The moves of `finalize`'s arguments, in its frame (at `sp`). -/
theorem finMoves_ok {cnt dst : Arg} (hc : ArgOk cnt) (hd : ArgOk dst) {s : State}
    (hF : (⟨State.addr s.sp, 8⟩ : Region) ∈ s.wr) (hsp : s.sp.toNat + 8 ≤ 2 ^ 32) :
    WP isa (.block (cnt.mov .r2 ++ ((Arg.scr oHs).mov .r0 ++ ((Arg.imm 0).mov .r3 ++
      (dst.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 0 :: ((Arg.scr oHw).mov .lr ++
        ([.addSp .r12 0, .str .lr .r12 4] : List Instr)))))))) s (FinMv s cnt dst) := by
  refine argMov_ok (by decide) hc fun s₁ u₁ => argMov_ok (by decide) (a := .scr oHs) trivial fun s₂ u₂ =>
    argMov_ok (by decide) (a := .imm 0) trivial fun s₃ u₃ => ?_
  have g₃ : ∀ r, r ∉ callRegs → s₃.gpr r = s.gpr r := fun r hr => by
    rw [u₃.other r (nr hr .r3), u₂.other r (nr hr .r0), u₁.other r (nr hr .r2)]
  have k₃ : Keep s s₃ := (upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃))
  have sp₃ : s₃.sp = s.sp := k₃.sp
  have F₃ : (⟨State.addr s₃.sp, 8⟩ : Region) ∈ s₃.wr := by rw [sp₃, k₃.wr]; exact hF
  have hsp₃ : s₃.sp.toNat + 8 ≤ 2 ^ 32 := by rw [sp₃]; exact hsp
  refine store_ok hd (o := 0) (by decide) (by decide) F₃ hsp₃ fun s₄ g₄ k₄ m₄ => ?_
  have F₄ : (⟨State.addr s₄.sp, 8⟩ : Region) ∈ s₄.wr := by rw [k₄.sp, k₄.wr]; exact F₃
  refine store_ok (a := .scr oHw) trivial (o := 4) (by decide) (by decide) F₄ (by rw [k₄.sp]; exact hsp₃)
    fun s₅ g₅ k₅ m₅ => WP.block_nil ?_
  have g₄' : ∀ r, r ∉ callRegs → s₄.gpr r = s.gpr r := fun r hr => by
    rw [g₄ r (nr hr .lr) (nr hr .r12), g₃ r hr]
  have g : ∀ r, r ∉ callRegs → s₅.gpr r = s.gpr r := fun r hr => by
    rw [g₅ r (nr hr .lr) (nr hr .r12), g₄' r hr]
  refine ⟨?_, ?_, ?_, g, k₃.trans (k₄.trans k₅), ?_⟩
  · rw [g₅ _ (by decide) (by decide), g₄ _ (by decide) (by decide),
      u₃.other _ (by decide), u₂.gpr, argVal_of (fun r hr => u₁.other r (nr hr .r2)) (a := .scr oHs) trivial]
  · rw [g₅ _ (by decide) (by decide), g₄ _ (by decide) (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  · rw [g₅ _ (by decide) (by decide), g₄ _ (by decide) (by decide), u₃.gpr]; rfl
  · rw [m₅, m₄, k₄.sp, sp₃, u₃.mem, u₂.mem, u₁.mem, argVal_of g₃ hd, argVal_of g₄' (a := .scr oHw) trivial]

end

/-! ## The calls -/

/-- The 64-bit count `r3:r2`, from its low word. -/
theorem cnt_eq {c : Nat} (hc : c < 2 ^ 32) : (0 : BitVec 32) ++ BitVec.ofNat 32 c = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (by omega_using [hc])]
  simp

/-- The representation, through a frame apart from the state. -/
theorem repr_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 96⟩ r) {msg : List Byte} (h : Rp m p msg) : Rp m' p msg :=
  sha256OK.repr _ _ _ _ _ (fun _ hi => hf.bytes (R := ⟨p, 96⟩) hd (by show (96 : Nat) ≤ 2 ^ 64; decide) hi) h

theorem disj_one {R r : Region} (h : R.Disjoint r) : ∀ x ∈ [r], R.Disjoint x := fun x hx => by
  simp only [List.mem_singleton] at hx; subst hx; exact h

theorem toNat_sub32 {x : BitVec 32} {k : Nat} (h : k ≤ x.toNat) : (x - BitVec.ofNat 32 k).toNat = x.toNat - k := by
  have := x.isLt
  have hk : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega_using [this, h])
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hk]; omega_using [this, h]

@[simp] theorem stackArg_cw (s : State) (rd wr : List Region) (i : Nat) :
    stackArg (s.callEntry.withRegions rd wr) i = stackArg s i := rfl
@[simp] theorem stackArgAddr_cw (s : State) (rd wr : List Region) (i : Nat) :
    stackArgAddr (s.callEntry.withRegions rd wr) i = stackArgAddr s i := rfl

theorem cov_mono {rs a b : List Region} (h : Covers rs a) (hs : ∀ r ∈ a, r ∈ b) : Covers rs b :=
  h.trans (Covers.of_mem hs)

/-- A stack argument's address, in a frame at `P`. -/
theorem stackArgAddr_eq {s : State} {P : BitVec 32} (hs : s.sp = P) {i : Nat} (hP : P.toNat + 4 * i < 2 ^ 32) :
    stackArgAddr s i = at' P (4 * i) := by
  rw [stackArgAddr, hs]; exact addr_add hP

/-- Three words written in a frame at `P`. -/
theorem frame3 (m : Mem) (P : BitVec 32) (x y z : BitVec 32) :
    Frame [⟨State.addr P, 16⟩] m (((m.writeW (at' P 0) x).writeW (at' P 4) y).writeW (at' P 8) z) :=
  (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))).writeW
    (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))).writeW
    (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))

/-- Two words written in a frame at `P`. -/
theorem frame2 (m : Mem) (P : BitVec 32) (x y : BitVec 32) :
    Frame [⟨State.addr P, 8⟩] m ((m.writeW (at' P 0) x).writeW (at' P 4) y) :=
  ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))).writeW
    (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))

theorem rd3_0 (m : Mem) (P : BitVec 32) (x y z : BitVec 32) :
    (((m.writeW (at' P 0) x).writeW (at' P 4) y).writeW (at' P 8) z).readW (at' P (4 * 0)) 32 = x := by
  rw [Mem.readW_writeW_sep (Pbkdf2.Stream.Arm.sep_off _ (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_sep (Pbkdf2.Stream.Arm.sep_off _ (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_self32]

theorem rd3_1 (m : Mem) (P : BitVec 32) (x y z : BitVec 32) :
    (((m.writeW (at' P 0) x).writeW (at' P 4) y).writeW (at' P 8) z).readW (at' P (4 * 1)) 32 = y := by
  rw [Mem.readW_writeW_sep (Pbkdf2.Stream.Arm.sep_off _ (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_self32]

theorem rd3_2 (m : Mem) (P : BitVec 32) (x y z : BitVec 32) :
    (((m.writeW (at' P 0) x).writeW (at' P 4) y).writeW (at' P 8) z).readW (at' P (4 * 2)) 32 = z :=
  Mem.readW_writeW_self32 _ _ _

theorem rd2_0 (m : Mem) (P : BitVec 32) (x y : BitVec 32) :
    ((m.writeW (at' P 0) x).writeW (at' P 4) y).readW (at' P (4 * 0)) 32 = x := by
  rw [Mem.readW_writeW_sep (Pbkdf2.Stream.Arm.sep_off _ (by decide) (by decide) (by decide)) (by decide),
    Mem.readW_writeW_self32]

theorem rd2_1 (m : Mem) (P : BitVec 32) (x y : BitVec 32) :
    ((m.writeW (at' P 0) x).writeW (at' P 4) y).readW (at' P (4 * 1)) 32 = y :=
  Mem.readW_writeW_self32 _ _ _

namespace HEnv
variable (E : HEnv)

/-- A piece of a message: where it is, apart from the working space and the calls' stack. -/
structure Piece (A : BitVec 32) (l : Nat) : Prop where
  cov : ∀ t, E.C t → Covers [⟨State.addr A, l⟩] (t.rd ++ t.wr)
  work : Region.Disjoint ⟨State.addr A, l⟩ (workR E.S)
  stk : (stk E.SP).Disjoint ⟨State.addr A, l⟩
  fit : A.toNat + l ≤ 2 ^ 32
  len : l < 2 ^ 32

theorem allocated_val {t : State} {a : Arg} (ha : ArgOk a) (n : Nat) : argVal (allocated n t) a = argVal t a :=
  argVal_of (fun r hr => allocated_gpr n t (nr hr .r12)) ha

theorem st_work : Region.Sub ⟨at' E.S oHs, 96⟩ (workR E.S) := E.sub_work (Nat.le_refl _) (by decide)
theorem sc_work : Region.Sub ⟨at' E.S oHw, 160⟩ (workR E.S) := E.sub_work (by decide) (by decide)

/-- What a call leaves, from the state before its frame. -/
theorem after_call {t s₂ : State} (hc : E.C t) {n : Nat} {ws : List Region} (hws : ∀ r ∈ ws, E.Free r)
    (hrd : s₂.rd = t.rd) (hwr : s₂.wr = (allocated n t).wr) (hsp : s₂.sp = (allocated n t).sp)
    (hcs : ∀ r ∈ preserved, r ≠ .lr → s₂.gpr r = t.gpr r) (hfr : Frame (ws ++ [stk E.SP]) t.mem s₂.mem)
    {mm : Mem} {u : Nat → BitVec 32} (hl : Frame [stk E.SP] s₂.mem mm) :
    E.C { freed n s₂ with mem := mm, unknowns := u } :=
  E.call (rs := ws ++ [stk E.SP]) hc hrd (by show s₂.wr.tail = t.wr; rw [hwr]; rfl)
    (by show s₂.sp + BitVec.ofNat 32 n = t.sp; rw [hsp]; exact BitVec.sub_add_cancel _ _) hcs
    (hfr.trans (hl.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp))
    fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hws r hr
      · simp only [List.mem_singleton] at hr; subst hr; exact E.stkFree

/-- A move into a register the context lets change. -/
theorem ctx_upd {t t' : State} (hc : E.C t) {d : Reg} {v : BitVec 32} (u : Upd t t' d v) (hd : d ∉ preserved) :
    E.C t' :=
  E.call (rs := []) hc u.rd u.wr u.sp (fun r hr _ => u.other r fun e => hd (e ▸ hr))
    (by rw [u.mem]; exact Frame.refl _ _) fun _ h => absurd h List.not_mem_nil

/-- The call of `init`. -/
theorem init_ok {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → Rp t'.mem (at' E.S oHs) [] → Frame [workR E.S, stk E.SP] t.mem t'.mem → Q t') :
    WP isa Impl.SlhDsa.Arm.Sha2.sInit t Q := by
  unfold Impl.SlhDsa.Arm.Sha2.sInit
  rw [← List.append_nil (Impl.SlhDsa.Arm.lea .r0 .r4 oHs)]
  refine WP.seq (lea_ok (.inl (by decide)) fun t₁ u₁ => WP.block_nil ?_)
  have c₁ := E.ctx_upd hc u₁ (by decide)
  have e0 : t₁.gpr .r0 = E.S + BitVec.ofNat 32 oHs := by rw [u₁.gpr, E.r4 hc]
  have aSt : State.addr (E.S + BitVec.ofNat 32 oHs) = at' E.S oHs := E.addr_scr (by decide)
  refine Pbkdf2.Stream.Arm.init_call sha256OK e0 (by show _ + 96 ≤ _; rw [E.toNat_scr (by decide), oHs_eq]; have := E.nS; omega_using [this])
    (by rw [aSt]; exact E.covers_scr c₁ (by decide)) fun t' af hR => ?_
  rw [aSt] at af hR
  have eb : Pbkdf2.Stream.Arm.below t₁ = stk E.SP := by
    show (⟨State.addr t₁.sp - 16, 16⟩ : Region) = ⟨State.addr E.SP - BitVec.ofNat 64 16, 16⟩
    rw [u₁.sp, E.sp hc]; rfl
  have hf := af.frame
  rw [eb, u₁.mem] at hf
  refine k t' (E.call c₁ af.rd af.wr af.sp af.cs (by rw [u₁.mem]; exact hf) fun r hr => ?_) hR
    (hf.sub fun r hr => ?_)
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact E.workFree (by decide) (by decide)
    · exact E.stkFree
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., E.st_work⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩

/-- The regions `update` is given: the data, its stack arguments, the state and the working space. -/
abbrev updRd (A : BitVec 32) (l : Nat) : List Region :=
  [⟨State.addr A, l⟩, ⟨at' (E.SP - BitVec.ofNat 32 16) 0, 12⟩]
abbrev updWr : List Region := [⟨at' E.S oHs, 96⟩, ⟨at' E.S oHw, 160⟩]

/-- What the moves of `update`'s arguments leave, from `t`, in a frame of 16 bytes. -/
structure UpdAt (t s₁ : State) (A : BitVec 32) (l c : Nat) : Prop where
  pre : (updK sha256H.S sha256OK.Wb sha256OK.SH.Repr).pre (s₁.callEntry.withRegions (E.updRd A l) E.updWr)
  cov : Covers (E.updRd A l ++ E.updWr) (s₁.rd ++ s₁.wr)
  covW : Covers E.updWr s₁.wr
  r0 : s₁.gpr .r0 = E.S + BitVec.ofNat 32 oHs
  r2 : s₁.gpr .r2 = BitVec.ofNat 32 c
  r3 : s₁.gpr .r3 = 0
  sp : s₁.sp = E.SP - BitVec.ofNat 32 16
  a0 : stackArg s₁ 0 = A
  a1 : stackArg s₁ 1 = BitVec.ofNat 32 l
  a2 : stackArg s₁ 2 = E.S + BitVec.ofNat 32 oHw
  fr : Frame [stk E.SP] t.mem s₁.mem
  gpr : ∀ r ∈ preserved, r ≠ .lr → s₁.gpr r = t.gpr r
  rd : s₁.rd = t.rd
  wr : s₁.wr = (allocated 16 t).wr

theorem preserved_not_call {r : Reg} (hr : r ∈ preserved) (hl : r ≠ .lr) : r ∉ callRegs := fun h => by
  simp only [callRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hl rfl | revert hr; decide

theorem upd_at {cnt src len : Arg} (hcn : ArgOk cnt) (hsr : ArgOk src) (hln : ArgOk len) {c l : Nat}
    {A : BitVec 32} (vc : ∀ t, E.C t → argVal t cnt = BitVec.ofNat 32 c) (vs : ∀ t, E.C t → argVal t src = A)
    (vl : ∀ t, E.C t → argVal t len = BitVec.ofNat 32 l) (hp : E.Piece A l) {t s₁ : State} (hc : E.C t)
    (mv : UpdMv (allocated 16 t) cnt src len s₁) : E.UpdAt t s₁ A l c := by
  have h16 := E.sp16
  have hsp := E.sp hc
  have hSP := E.SP.isLt
  have hP : (E.SP - BitVec.ofNat 32 16).toNat + 16 ≤ 2 ^ 32 := by
    rw [toNat_sub32 h16]; omega_using [h16, hSP]
  have eF : (⟨State.addr (E.SP - BitVec.ofNat 32 16), 16⟩ : Region) = stk E.SP := by
    have := E.frame_eq hc; rwa [hsp] at this
  have e2 : s₁.gpr .r2 = BitVec.ofNat 32 c := by rw [mv.r2, allocated_val hcn, vc t hc]
  have e0 : s₁.gpr .r0 = E.S + BitVec.ofNat 32 oHs := by rw [mv.r0, allocated_val (a := .scr oHs) trivial, E.argScr hc]
  have sp₁ : s₁.sp = E.SP - BitVec.ofNat 32 16 := by rw [mv.keep.sp]; show t.sp - _ = _; rw [hsp]
  have m₁ : s₁.mem = ((t.mem.writeW (at' (E.SP - BitVec.ofNat 32 16) 0) A).writeW (at' (E.SP - BitVec.ofNat 32 16) 4)
      (BitVec.ofNat 32 l)).writeW (at' (E.SP - BitVec.ofNat 32 16) 8) (E.S + BitVec.ofNat 32 oHw) := by
    rw [mv.mem, allocated_val hsr, allocated_val hln, allocated_val (a := .scr oHw) trivial, vs t hc, vl t hc,
      E.argScr hc, show (allocated 16 t).sp = E.SP - BitVec.ofNat 32 16 by show t.sp - _ = _; rw [hsp]]; rfl
  have sa : ∀ {i : Nat}, 4 * i < 16 → stackArgAddr s₁ i = at' (E.SP - BitVec.ofNat 32 16) (4 * i) :=
    fun hi => stackArgAddr_eq sp₁ (by omega_using [hP, hi])
  have hl : (BitVec.ofNat 32 l).toNat = l := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len]
  have aSt : State.addr (E.S + BitVec.ofNat 32 oHs) = at' E.S oHs := E.addr_scr (by decide)
  have aSc : State.addr (E.S + BitVec.ofNat 32 oHw) = at' E.S oHw := E.addr_scr (by decide)
  have a0 : stackArg s₁ 0 = A := by rw [stackArg, sa (by decide), m₁, rd3_0]
  have a1 : stackArg s₁ 1 = BitVec.ofNat 32 l := by rw [stackArg, sa (by decide), m₁, rd3_1]
  have a2 : stackArg s₁ 2 = E.S + BitVec.ofNat 32 oHw := by rw [stackArg, sa (by decide), m₁, rd3_2]
  have stkA : Region.Sub ⟨at' (E.SP - BitVec.ofNat 32 16) 0, 12⟩ (stk E.SP) := by
    rw [← eF]; exact Offset.sub_base _ (by decide)
  have wr₁ : s₁.wr = ⟨State.addr (E.SP - BitVec.ofNat 32 16), 16⟩ :: t.wr := by
    rw [mv.keep.wr]; show ⟨State.addr (t.sp - _), 16⟩ :: t.wr = _; rw [hsp]
  refine ⟨?_, ?_, ?_, e0, e2, by rw [mv.r3], sp₁, a0, a1, a2, by rw [m₁, ← eF]; exact frame3 _ _ _ _ _,
    fun r hr hl => by rw [mv.gpr r (preserved_not_call hr hl), allocated_gpr_preserved _ _ hr], mv.keep.rd, mv.keep.wr⟩
  · simp only [updK, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr, ce0, stackArg_cw,
      stackArgAddr_cw, e0, a0, a1, a2, hl, aSt, aSc, sa (i := 0) (by decide)]
    refine ⟨by first | trivial | rfl, by first | trivial | rfl, E.disj_scr (.inl (by decide)) (by decide) (by decide),
      hp.work.sub_right E.st_work, hp.work.sub_right E.sc_work, (E.stk_scr (by decide)).sub_left stkA,
      (E.stk_scr (by decide)).sub_left stkA, ?_, hp.fit, ?_, ?_⟩
    · show _ + 96 ≤ _; rw [E.toNat_scr (by decide), oHs_eq]; have := E.nS; omega_using [this]
    · show _ + 160 ≤ _; rw [E.toNat_scr (by decide), oHw_eq]; have := E.nS; omega_using [this]
    · show s₁.sp.toNat + 12 ≤ _; rw [sp₁]; omega_using [hP]
  · rw [mv.keep.rd, wr₁]
    refine Covers.cons (cov_mono (hp.cov t hc) ?_) (Covers.cons ?_ (Covers.right (cov_mono (Covers.pair
      (E.covers_scr hc (by decide)) (E.covers_scr hc (by decide))) fun r hr => List.mem_cons_of_mem _ hr)))
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    · exact Covers.one ⟨_, List.mem_append_right _ (List.mem_cons_self ..),
        Offset.contains_base _ (by decide) (by decide)⟩
  · rw [wr₁]
    exact cov_mono (Covers.pair (E.covers_scr hc (by decide)) (E.covers_scr hc (by decide)))
      fun r hr => List.mem_cons_of_mem _ hr

/-- The moves and the frame of `update`, from a state of the context. -/
theorem upd_pre {cnt src len : Arg} (hcn : ArgOk cnt) (hsr : ArgOk src) (hln : ArgOk len) {t : State}
    (hc : E.C t) :
    WP isa (.block (cnt.mov .r2 ++ ((Arg.scr oHs).mov .r0 ++ ((Arg.imm 0).mov .r3 ++
      (src.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 0 :: (len.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 4 ::
        ((Arg.scr oHw).mov .lr ++ ([.addSp .r12 0, .str .lr .r12 8] : List Instr)))))))))) (allocated 16 t)
      (UpdMv (allocated 16 t) cnt src len) := by
  have h16 := E.sp16
  have hSP := E.SP.isLt
  refine updMoves_ok hcn hsr hln (List.mem_cons_self ..) ?_
  show (t.sp - _).toNat + 16 ≤ _
  rw [E.sp hc, toNat_sub32 h16]; omega_using [h16, hSP]

/-- A call of `update` with the count `c`, the `l` bytes at `A`. -/
theorem upd_ok {cnt src len : Arg} (hcn : ArgOk cnt) (hsr : ArgOk src) (hln : ArgOk len) {c l : Nat}
    {A : BitVec 32} (vc : ∀ t, E.C t → argVal t cnt = BitVec.ofNat 32 c) (vs : ∀ t, E.C t → argVal t src = A)
    (vl : ∀ t, E.C t → argVal t len = BitVec.ofNat 32 l) (hc32 : c < 2 ^ 32) (hp : E.Piece A l)
    {t : State} (hc : E.C t) {m : List Byte} (hR : Rp t.mem (at' E.S oHs) m) (hm : m.length = c)
    {Q : State → Prop}
    (k : ∀ t', E.C t' → Rp t'.mem (at' E.S oHs) (m ++ bytesAt t.mem (State.addr A) l) →
      Frame [workR E.S, stk E.SP] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.Arm.Sha2.sUpd cnt src len) t Q := by
  rw [sUpd_eq]
  refine WP.alloc (by decide) (by rw [E.sp hc]; exact E.sp16) ?_
  have eF := E.frame_eq hc
  refine WP.seq (WP.mono (E.upd_pre hcn hsr hln hc) fun s₁ mv => ?_)
  have U := E.upd_at hcn hsr hln vc vs vl hp hc mv
  have hl : (BitVec.ofNat 32 l).toNat = l := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len]
  have aSt : State.addr (E.S + BitVec.ofNat 32 oHs) = at' E.S oHs := E.addr_scr (by decide)
  refine WP.callCalls (k := updK sha256H.S sha256OK.Wb sha256OK.SH.Repr) sha256OK.upd.1 U.pre U.cov U.covW ?_
    sha256OK.updNF
  intro s₂ hrd hwr hsp₂ hf hcs _ hpost mm u hlo
  rw [eF] at hlo
  have hws : ∀ r ∈ [(⟨at' E.S oHs, 96⟩ : Region), ⟨at' E.S oHw, 160⟩], E.Free r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact E.workFree (by decide) (by decide)
    · exact E.workFree (by decide) (by decide)
  have fr₂ : Frame ([(⟨at' E.S oHs, 96⟩ : Region), ⟨at' E.S oHw, 160⟩] ++ [stk E.SP]) t.mem s₂.mem :=
    (U.fr.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp).trans
      (hf.mono fun r hr => List.mem_append_left _ hr)
  have hct := E.after_call hc (u := u) hws (hrd.trans U.rd) (hwr.trans U.wr) (hsp₂.trans mv.keep.sp)
    (fun r hr hlr => by rw [hcs r hr hlr, U.gpr r hr hlr]) fr₂ hlo
  have dSt : ∀ r ∈ [stk E.SP], Region.Disjoint ⟨at' E.S oHs, 96⟩ r :=
    disj_one (E.stk_scr (by decide)).symm
  have hR₁ : Rp s₁.mem (at' E.S oHs) m := repr_frame U.fr dSt hR
  simp only [updK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, ce0, stackArg_cw, U.r0, U.a0,
    U.a1, hl, aSt] at hpost
  have hcnt : count ((State.callEntry s₁).withRegions (E.updRd A l) E.updWr) = BitVec.ofNat 64 m.length := by
    simp only [count, State.withRegions_gpr, ce2, ce3, U.r3, U.r2, hm]; exact cnt_eq hc32
  have hb : bytesAt s₁.mem (State.addr A) l = bytesAt t.mem (State.addr A) l :=
    bytesAt_frame U.fr (disj_one hp.stk.symm) (by have := hp.len; omega_using [this])
  refine k _ hct ?_ ?_
  · have := hpost m hR₁ hcnt
    rw [show Spec.Sha256.bytesAt s₁.mem (State.addr A) l = bytesAt t.mem (State.addr A) l from hb] at this
    exact repr_frame hlo dSt this
  · refine (fr₂.sub fun r hr => ?_).trans (hlo.mono fun r hr => ?_)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl) | rfl
      · exact ⟨_, List.mem_cons_self .., E.st_work⟩
      · exact ⟨_, List.mem_cons_self .., E.sc_work⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr; simp

/-- The regions `finalize` is given: its stack arguments, the state, the output and the working space. -/
abbrev finRd : List Region := [⟨at' (E.SP - BitVec.ofNat 32 8) 0, 8⟩]
abbrev finWr (D : BitVec 32) : List Region := [⟨at' E.S oHs, 96⟩, ⟨State.addr D, 32⟩, ⟨at' E.S oHw, 160⟩]

/-- The 32 bytes at `D`, where `finalize` writes. -/
structure Out (D : BitVec 32) : Prop where
  cov : ∀ t, E.C t → Covers [⟨State.addr D, 32⟩] t.wr
  work : Region.Disjoint ⟨State.addr D, 32⟩ (workR E.S)
  stk : (stk E.SP).Disjoint ⟨State.addr D, 32⟩
  free : E.Free ⟨State.addr D, 32⟩
  fit : D.toNat + 32 ≤ 2 ^ 32

/-- What the moves of `finalize`'s arguments leave, from `t`, in a frame of 8 bytes. -/
structure FinAt (t s₁ : State) (D : BitVec 32) (c : Nat) : Prop where
  pre : (finK sha256H.S sha256OK.Wb sha256H.F sha256H.D sha256OK.SH.Repr sha256OK.SH.H.hash).pre
    (s₁.callEntry.withRegions E.finRd (E.finWr D))
  cov : Covers (E.finRd ++ E.finWr D) (s₁.rd ++ s₁.wr)
  covW : Covers (E.finWr D) s₁.wr
  r0 : s₁.gpr .r0 = E.S + BitVec.ofNat 32 oHs
  r2 : s₁.gpr .r2 = BitVec.ofNat 32 c
  r3 : s₁.gpr .r3 = 0
  sp : s₁.sp = E.SP - BitVec.ofNat 32 8
  a0 : stackArg s₁ 0 = D
  a1 : stackArg s₁ 1 = E.S + BitVec.ofNat 32 oHw
  fr : Frame [stk E.SP] t.mem s₁.mem
  gpr : ∀ r ∈ preserved, r ≠ .lr → s₁.gpr r = t.gpr r
  rd : s₁.rd = t.rd
  wr : s₁.wr = (allocated 8 t).wr

theorem fin_frame_sub : Region.Sub ⟨State.addr E.SP - BitVec.ofNat 64 8, 8⟩ (stk E.SP) :=
  Offset.sub_below _ (by decide) (by decide)

theorem fin_frame_eq {t : State} (hc : E.C t) :
    (⟨State.addr (t.sp - BitVec.ofNat 32 8), 8⟩ : Region) = ⟨State.addr E.SP - BitVec.ofNat 64 8, 8⟩ := by
  have := E.sp16
  rw [E.sp hc, addr_sub (by omega_using [this])]

theorem fin_at {cnt dst : Arg} (hcn : ArgOk cnt) (hds : ArgOk dst) {c : Nat} {D : BitVec 32}
    (vc : ∀ t, E.C t → argVal t cnt = BitVec.ofNat 32 c) (vd : ∀ t, E.C t → argVal t dst = D) (hD : E.Out D)
    {t s₁ : State} (hc : E.C t) (mv : FinMv (allocated 8 t) cnt dst s₁) : E.FinAt t s₁ D c := by
  have h16 := E.sp16
  have hsp := E.sp hc
  have hSP := E.SP.isLt
  have hP : (E.SP - BitVec.ofNat 32 8).toNat + 8 ≤ 2 ^ 32 := by
    rw [toNat_sub32 (by omega_using [h16])]; omega_using [h16, hSP]
  have eF : (⟨State.addr (E.SP - BitVec.ofNat 32 8), 8⟩ : Region) = ⟨State.addr E.SP - BitVec.ofNat 64 8, 8⟩ := by
    have := E.fin_frame_eq hc; rwa [hsp] at this
  have e2 : s₁.gpr .r2 = BitVec.ofNat 32 c := by rw [mv.r2, allocated_val hcn, vc t hc]
  have e0 : s₁.gpr .r0 = E.S + BitVec.ofNat 32 oHs := by rw [mv.r0, allocated_val (a := .scr oHs) trivial, E.argScr hc]
  have sp₁ : s₁.sp = E.SP - BitVec.ofNat 32 8 := by rw [mv.keep.sp]; show t.sp - _ = _; rw [hsp]
  have m₁ : s₁.mem = (t.mem.writeW (at' (E.SP - BitVec.ofNat 32 8) 0) D).writeW (at' (E.SP - BitVec.ofNat 32 8) 4)
      (E.S + BitVec.ofNat 32 oHw) := by
    rw [mv.mem, allocated_val hds, allocated_val (a := .scr oHw) trivial, vd t hc, E.argScr hc,
      show (allocated 8 t).sp = E.SP - BitVec.ofNat 32 8 by show t.sp - _ = _; rw [hsp]]; rfl
  have sa : ∀ {i : Nat}, 4 * i < 8 → stackArgAddr s₁ i = at' (E.SP - BitVec.ofNat 32 8) (4 * i) :=
    fun hi => stackArgAddr_eq sp₁ (by omega_using [hP, hi])
  have aSt : State.addr (E.S + BitVec.ofNat 32 oHs) = at' E.S oHs := E.addr_scr (by decide)
  have aSc : State.addr (E.S + BitVec.ofNat 32 oHw) = at' E.S oHw := E.addr_scr (by decide)
  have a0 : stackArg s₁ 0 = D := by rw [stackArg, sa (by decide), m₁, rd2_0]
  have a1 : stackArg s₁ 1 = E.S + BitVec.ofNat 32 oHw := by rw [stackArg, sa (by decide), m₁, rd2_1]
  have stkA : Region.Sub ⟨at' (E.SP - BitVec.ofNat 32 8) 0, 8⟩ (stk E.SP) := by
    rw [show (⟨at' (E.SP - BitVec.ofNat 32 8) 0, 8⟩ : Region) = ⟨State.addr (E.SP - BitVec.ofNat 32 8), 8⟩ from
      congrArg (Region.mk · 8) (BitVec.add_zero _), eF]
    exact E.fin_frame_sub
  have wr₁ : s₁.wr = ⟨State.addr (E.SP - BitVec.ofNat 32 8), 8⟩ :: t.wr := by
    rw [mv.keep.wr]; show ⟨State.addr (t.sp - _), 8⟩ :: t.wr = _; rw [hsp]
  refine ⟨?_, ?_, ?_, e0, e2, by rw [mv.r3], sp₁, a0, a1, ?_,
    fun r hr hl => by rw [mv.gpr r (preserved_not_call hr hl), allocated_gpr_preserved _ _ hr], mv.keep.rd, mv.keep.wr⟩
  · simp only [finK, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr, ce0, stackArg_cw,
      stackArgAddr_cw, e0, a0, a1, aSt, aSc, sa (i := 0) (by decide)]
    refine ⟨by first | trivial | rfl, by first | trivial | rfl, hD.work.symm.sub_left E.st_work,
      E.disj_scr (.inl (by decide)) (by decide) (by decide), hD.work.sub_right E.sc_work,
      (E.stk_scr (by decide)).sub_left stkA, hD.stk.sub_left stkA, (E.stk_scr (by decide)).sub_left stkA,
      ?_, hD.fit, ?_, ?_⟩
    · show _ + 96 ≤ _; rw [E.toNat_scr (by decide), oHs_eq]; have := E.nS; omega_using [this]
    · show _ + 160 ≤ _; rw [E.toNat_scr (by decide), oHw_eq]; have := E.nS; omega_using [this]
    · show s₁.sp.toNat + 8 ≤ _; rw [sp₁]; omega_using [hP]
  · rw [mv.keep.rd, wr₁]
    refine Covers.cons ?_ (Covers.right (cov_mono (Covers.cons (E.covers_scr hc (by decide))
      (Covers.pair (hD.cov t hc) (E.covers_scr hc (by decide)))) fun r hr => List.mem_cons_of_mem _ hr))
    exact Covers.one ⟨_, List.mem_append_right _ (List.mem_cons_self ..),
      Offset.contains_base _ (by decide) (by decide)⟩
  · rw [wr₁]
    exact cov_mono (Covers.cons (E.covers_scr hc (by decide)) (Covers.pair (hD.cov t hc) (E.covers_scr hc (by decide))))
      fun r hr => List.mem_cons_of_mem _ hr
  · rw [m₁]; exact (frame2 _ _ _ _).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [eF]; exact ⟨_, List.mem_singleton_self _, E.fin_frame_sub⟩

/-- The moves and the frame of `finalize`, from a state of the context. -/
theorem fin_pre {cnt dst : Arg} (hcn : ArgOk cnt) (hds : ArgOk dst) {t : State} (hc : E.C t) :
    WP isa (.block (cnt.mov .r2 ++ ((Arg.scr oHs).mov .r0 ++ ((Arg.imm 0).mov .r3 ++
      (dst.mov .lr ++ (.addSp .r12 0 :: .str .lr .r12 0 :: ((Arg.scr oHw).mov .lr ++
        ([.addSp .r12 0, .str .lr .r12 4] : List Instr)))))))) (allocated 8 t) (FinMv (allocated 8 t) cnt dst) := by
  have h16 := E.sp16
  have hSP := E.SP.isLt
  refine finMoves_ok hcn hds (List.mem_cons_self ..) ?_
  show (t.sp - _).toNat + 8 ≤ _
  rw [E.sp hc, toNat_sub32 (by omega_using [h16])]; omega_using [h16, hSP]

/-- A call of `finalize` with the count `c`, to the 32 bytes at `D`. -/
theorem fin_ok {cnt dst : Arg} (hcn : ArgOk cnt) (hds : ArgOk dst) {c : Nat} {D : BitVec 32}
    (vc : ∀ t, E.C t → argVal t cnt = BitVec.ofNat 32 c) (vd : ∀ t, E.C t → argVal t dst = D) (hc32 : c < 2 ^ 32)
    (hD : E.Out D) {t : State} (hc : E.C t) {m : List Byte} (hR : Rp t.mem (at' E.S oHs) m) (hm : m.length = c)
    {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (State.addr D) 32 = Spec.Sha256.hash m →
      Frame [workR E.S, ⟨State.addr D, 32⟩, stk E.SP] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.Arm.Sha2.sFin cnt dst) t Q := by
  rw [sFin_eq]
  refine WP.alloc (by decide) (by rw [E.sp hc]; have := E.sp16; omega_using [this]) ?_
  refine WP.seq (WP.mono (E.fin_pre hcn hds hc) fun s₁ mv => ?_)
  have U := E.fin_at hcn hds vc vd hD hc mv
  have aSt : State.addr (E.S + BitVec.ofNat 32 oHs) = at' E.S oHs := E.addr_scr (by decide)
  refine WP.callCalls (k := finK sha256H.S sha256OK.Wb sha256H.F sha256H.D sha256OK.SH.Repr sha256OK.SH.H.hash)
    sha256OK.fin.1 U.pre U.cov U.covW ?_ sha256OK.finNF
  intro s₂ hrd hwr hsp₂ hf hcs _ hpost mm u hlo
  have hlo' : Frame [stk E.SP] s₂.mem mm := hlo.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [E.fin_frame_eq hc]
    exact ⟨_, List.mem_singleton_self _, E.fin_frame_sub⟩
  have hws : ∀ r ∈ [(⟨at' E.S oHs, 96⟩ : Region), ⟨State.addr D, 32⟩, ⟨at' E.S oHw, 160⟩], E.Free r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact E.workFree (by decide) (by decide)
    · exact hD.free
    · exact E.workFree (by decide) (by decide)
  have fr₂ : Frame ([(⟨at' E.S oHs, 96⟩ : Region), ⟨State.addr D, 32⟩, ⟨at' E.S oHw, 160⟩] ++ [stk E.SP])
      t.mem s₂.mem :=
    (U.fr.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp).trans
      (hf.mono fun r hr => List.mem_append_left _ hr)
  have hct := E.after_call hc (u := u) hws (hrd.trans U.rd) (hwr.trans U.wr) (hsp₂.trans mv.keep.sp)
    (fun r hr hlr => by rw [hcs r hr hlr, U.gpr r hr hlr]) fr₂ hlo'
  have dSt : ∀ r ∈ [stk E.SP], Region.Disjoint ⟨at' E.S oHs, 96⟩ r :=
    disj_one (E.stk_scr (by decide)).symm
  have hR₁ : Rp s₁.mem (at' E.S oHs) m := repr_frame U.fr dSt hR
  simp only [finK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, ce0, stackArg_cw, U.r0, U.a0,
    aSt] at hpost
  have hcnt : count ((State.callEntry s₁).withRegions E.finRd (E.finWr D)) = BitVec.ofNat 64 m.length := by
    simp only [count, State.withRegions_gpr, ce2, ce3, U.r3, U.r2, hm]; exact cnt_eq hc32
  refine k _ hct ?_ ?_
  · have h1 := hpost m hR₁ (by omega_using [hm, hc32]) hcnt
    have h2 : bytesAt mm (State.addr D) 32 = bytesAt s₂.mem (State.addr D) 32 :=
      bytesAt_frame hlo' (disj_one hD.stk.symm) (by decide)
    show bytesAt mm (State.addr D) 32 = _
    rw [h2, ← List.take_of_length_le (l := bytesAt s₂.mem (State.addr D) 32) (i := 32) (by simp [bytesAt])]
    exact h1
  · refine (fr₂.sub fun r hr => ?_).trans (hlo'.mono fun r hr => ?_)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl) | rfl
      · exact ⟨_, List.mem_cons_self .., E.st_work⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩
      · exact ⟨_, List.mem_cons_self .., E.sc_work⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr; simp

/-! ## SHA-256 of pieces and `M′` -/

/-- A piece in `scratch`, below the working space. -/
theorem piece_scr {o l : Nat} (h : o + l ≤ oHs) : E.Piece (E.S + BitVec.ofNat 32 o) l := by
  have ho : o < 65536 := by rw [oHs_eq] at h; omega_using [h]
  rw [oHs_eq] at h
  refine ⟨fun _ hc => ?_, ?_, ?_, ?_, ?_⟩
  · rw [E.addr_scr ho]; exact Covers.right (E.covers_scr hc (by omega_using [h]))
  · rw [E.addr_scr ho]; exact E.disj_scr (.inl (by rw [oHs_eq]; omega_using [h])) (by omega_using [h]) (by decide)
  · rw [E.addr_scr ho]; exact E.stk_scr (by omega_using [h])
  · rw [E.toNat_scr ho]; have := E.nS; omega_using [this, h]
  · omega_using [h]

/-- The bytes of a piece, through the calls' writes. -/
theorem keep {A : BitVec 32} {l : Nat} (hp : E.Piece A l) {m m' : Mem} (hf : Frame [workR E.S, stk E.SP] m m') :
    bytesAt m' (State.addr A) l = bytesAt m (State.addr A) l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.work
    · exact hp.stk.symm) (by have := hp.len; omega_using [this])

theorem bytesAt_len (m : Mem) (a : Addr) (l : Nat) : (bytesAt m a l).length = l := by simp [bytesAt]

theorem length_pieces (m : Mem) (qs : List (Arg × Nat × BitVec 32)) :
    (qs.flatMap fun q => bytesAt m (State.addr q.2.2) q.2.1).length = (qs.map (·.2.1)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons, List.length_append, bytesAt_len, ih, List.map_cons, List.sum_cons]

/-- What a piece of a message needs: its argument, its address in every
state of the context, and where it is. -/
def PieceA (q : Arg × Nat × BitVec 32) : Prop :=
  ArgOk q.1 ∧ (∀ t, E.C t → argVal t q.1 = q.2.2) ∧ E.Piece q.2.2 q.2.1

/-- `update` with the pieces `qs`, each its argument, its length and its
address, the first after `c` bytes. -/
theorem pieces_ok (qs : List (Arg × Nat × BitVec 32)) :
    ∀ (c : Nat) {K : Prog isa} {t : State} {m : List Byte} {Q : State → Prop},
    (∀ q ∈ qs, E.PieceA q) → c + (qs.map (·.2.1)).sum < 2 ^ 32 → E.C t →
    Rp t.mem (at' E.S oHs) m → m.length = c →
    (∀ t', E.C t' → Rp t'.mem (at' E.S oHs) (m ++ qs.flatMap (fun q => bytesAt t.mem (State.addr q.2.2) q.2.1)) →
      Frame [workR E.S, stk E.SP] t.mem t'.mem → WP isa K t' Q) →
    WP isa (Impl.SlhDsa.Arm.Sha2.sPieces c (qs.map fun q => (q.1, q.2.1)) K) t Q := by
  induction qs with
  | nil =>
    intro c K t m Q _ _ hc hR _ k
    simp only [List.map_nil, Impl.SlhDsa.Arm.Sha2.sPieces]
    exact k t hc (by simpa using hR) (Frame.refl _ _)
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K t m Q hq hsum hc hR hm k
    obtain ⟨ha, hv, hp⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum
    simp only [List.map_cons, Impl.SlhDsa.Arm.Sha2.sPieces]
    refine WP.seq (E.upd_ok (cnt := .imm c) (len := .imm l) trivial ha trivial (fun _ _ => rfl) hv (fun _ _ => rfl)
      (by omega_using [hsum]) hp hc hR hm fun t₁ c₁ hR₁ hf₁ => ?_)
    refine ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega_using [hsum]) c₁ hR₁
      (by simp only [List.length_append, bytesAt_len, hm]) fun t' c' hR' hf' => k t' c' ?_ (hf₁.trans hf')
    have e : qs.flatMap (fun q => bytesAt t₁.mem (State.addr q.2.2) q.2.1) =
        qs.flatMap (fun q => bytesAt t.mem (State.addr q.2.2) q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => E.keep (hq q (List.mem_cons_of_mem _ hq')).2.2 hf₁)
    rw [e] at hR'
    simpa only [List.flatMap_cons, List.append_assoc] using hR'

/-- `M′`'s pieces, as the context holds them: `ctx` in `r7` and its length
in `r8`, `M` in `r5` and its length in `r6`. -/
structure MsgRegs : Prop where
  r5 : .r5 ∈ E.R
  r6 : .r6 ∈ E.R
  r7 : .r7 ∈ E.R
  r8 : .r8 ∈ E.R
  ctx : E.Piece (E.val .r7) (E.val .r8).toNat
  msg : E.Piece (E.val .r5) (E.val .r6).toNat

/-- `M′`: the two bytes at `oHdr`, `ctx` and `M`. -/
def mPrime (m : Mem) : List Byte :=
  bytesAt m (at' E.S Layout.oHdr) 2 ++ bytesAt m (State.addr (E.val .r7)) (E.val .r8).toNat ++
    bytesAt m (State.addr (E.val .r5)) (E.val .r6).toNat

/-- An output in `scratch`, apart from the working space. -/
theorem out_scr {o : Nat} (h₁ : oKp ≤ o) (h₂ : o + 32 ≤ oHs) : E.Out (E.S + BitVec.ofNat 32 o) := by
  have ho : o < 65536 := by rw [oHs_eq] at h₂; omega_using [h₂]
  rw [oHs_eq] at h₂
  refine ⟨fun _ hc => ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [E.addr_scr ho])
  · exact E.covers_scr hc (by omega_using [h₂])
  · exact E.disj_scr (.inl (by rw [oHs_eq]; omega_using [h₂])) (by omega_using [h₂]) (by decide)
  · exact E.stk_scr (by omega_using [h₂])
  · exact E.workFree h₁ (by rw [oHs_eq]; omega_using [h₂])
  · rw [E.toNat_scr ho]; have := E.nS; omega_using [this, h₂]

/-- `hashM`: SHA-256 of the pieces `qs`, then of `M′`, to the 32 bytes at `D`. -/
theorem hashM_ok (hM : E.MsgRegs) {qs : List (Arg × Nat × BitVec 32)} (hq : ∀ q ∈ qs, E.PieceA q)
    (henc : encodable (BitVec.ofNat 32 ((qs.map (·.2.1)).sum + 2)) = true)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32)
    {dst : Arg} {D : BitVec 32} (hds : ArgOk dst) (vd : ∀ t, E.C t → argVal t dst = D) (hD : E.Out D)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (State.addr D) 32 = Spec.Sha256.hash
        ((qs.flatMap fun q => bytesAt t.mem (State.addr q.2.2) q.2.1) ++ E.mPrime t.mem) →
      Frame [workR E.S, ⟨State.addr D, 32⟩, stk E.SP] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashM (qs.map fun q => (q.1, q.2.1)) dst) t Q := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (E.S + BitVec.ofNat 32 Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  have ehdr : State.addr (E.S + BitVec.ofNat 32 Layout.oHdr) = at' E.S Layout.oHdr := E.addr_scr (by decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at henc hlen
  have v8 := (E.val .r8).isLt
  have v6 := (E.val .r6).isLt
  unfold Impl.SlhDsa.Arm.Sha2.hashM
  simp only [es, hcs]
  refine WP.seq (E.init_ok hc fun t₀ c₀ hR₀ hf₀ => ?_)
  refine E.pieces_ok qs 0 hq (by omega_using [hcs, hlen]) c₀ hR₀ rfl fun t₁ c₁ hR₁ hf₁ => ?_
  have hm₁ : ([] ++ qs.flatMap fun (q : Arg × Nat × BitVec 32) => bytesAt t₀.mem (State.addr q.2.2) q.2.1).length = c := by
    rw [List.nil_append, length_pieces, hcs]
  -- the two bytes at `oHdr`
  refine WP.seq (E.upd_ok (cnt := .imm c) (src := .scr Layout.oHdr) (len := .imm 2) trivial trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) (by omega_using [hlen]) phdr c₁ hR₁ hm₁
    fun t₂ c₂ hR₂ hf₂ => ?_)
  -- `ctx`
  refine WP.seq (E.upd_ok (cnt := .imm (c + 2)) (src := .reg .r7) (len := .reg .r8) trivial
    (show Reg.r7 ∉ callRegs by decide) (show Reg.r8 ∉ callRegs by decide)
    (c := c + 2) (l := (E.val .r8).toNat) (A := E.val .r7)
    (fun _ _ => rfl) (fun _ hc' => E.argReg hc' hM.r7) (fun _ hc' => by rw [E.argReg hc' hM.r8]; simp)
    (by omega_using [hlen]) hM.ctx c₂ hR₂ (by rw [List.length_append, hm₁, bytesAt_len])
    fun t₃ c₃ hR₃ hf₃ => ?_)
  -- `M`
  refine WP.seq (E.upd_ok (cnt := .regImm .r8 (c + 2)) (src := .reg .r5) (len := .reg .r6)
    ⟨by decide, henc⟩ (show Reg.r5 ∉ callRegs by decide) (show Reg.r6 ∉ callRegs by decide)
    (c := c + 2 + (E.val .r8).toNat) (l := (E.val .r6).toNat) (A := E.val .r5)
    (fun _ hc' => by
      show _ + _ = _
      rw [E.cst hc' _ hM.r8]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_using [hlen, v8])
    (fun _ hc' => E.argReg hc' hM.r5) (fun _ hc' => by rw [E.argReg hc' hM.r6]; simp)
    (by omega_using [hlen]) hM.msg c₃ hR₃ (by rw [List.length_append, List.length_append, hm₁, bytesAt_len, bytesAt_len])
    fun t₄ c₄ hR₄ hf₄ => ?_)
  -- `finalize`
  refine E.fin_ok (cnt := .sum .r8 .r6 (c + 2)) ⟨by decide, by decide, henc⟩ hds
    (c := c + 2 + (E.val .r8).toNat + (E.val .r6).toNat)
    (fun _ hc' => by
      show _ + _ + _ = _
      rw [E.cst hc' _ hM.r8, E.cst hc' _ hM.r6]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_using [hlen, v8, v6])
    vd (by omega_using [hlen]) hD c₄ hR₄
    (by rw [List.length_append, List.length_append, List.length_append, hm₁, bytesAt_len, bytesAt_len,
      bytesAt_len]) fun t' c' hd' hf' => k t' c' ?_ ?_
  · have e0 : qs.flatMap (fun q => bytesAt t₀.mem (State.addr q.2.2) q.2.1) =
        qs.flatMap (fun q => bytesAt t.mem (State.addr q.2.2) q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => E.keep (hq q hq').2.2 hf₀)
    have f01 := hf₀.trans hf₁
    have f02 := f01.trans hf₂
    have f03 := f02.trans hf₃
    rw [E.keep phdr f01, E.keep hM.ctx f02, E.keep hM.msg f03, e0, List.nil_append, ehdr] at hd'
    rw [hd', mPrime]
    simp only [List.append_assoc]
  · refine ((((hf₀.trans hf₁).trans hf₂).trans hf₃).trans hf₄).sub (fun r hr => ?_) |>.trans hf'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨stk E.SP, by simp, fun _ h => h⟩

end HEnv


/-- What the hashes of the message write in `scratch`: the padded key, the
inner hash, MGF1's seed, the streaming state and its working space. -/
abbrev hashW (S : BitVec 32) : Region := ⟨at' S oKp, 424⟩

/-! ## The padded key -/

/-- Byte `q` of the padded key: the key's byte, or zero, XORed with `pb`. -/
def padByte (m : Mem) (K : Addr) (pb : Byte) (q : Nat) : Byte := if q < 16 then m (K + BitVec.ofNat 64 q) ^^^ pb else pb

theorem padBytes_eq {m : Mem} {K : Addr} {k : List Byte} (hK : bytesAt m K 16 = k) (pb : Byte) :
    (List.range 64).map (padByte m K pb) = Spec.Hmac.xorPad (k ++ List.replicate 48 0) pb := by
  subst hK
  apply List.ext_getElem (by simp [Spec.Hmac.xorPad, bytesAt])
  intro i h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_range, Spec.Hmac.xorPad, padByte]
  by_cases hi : i < 16
  · rw [List.getElem_append_left (by simp [bytesAt]; omega_using [hi])]
    simp [bytesAt, hi]
  · rw [List.getElem_append_right (by simp [bytesAt]; omega_using [hi]), List.getElem_replicate]
    simp [hi]

theorem pad_ipad : ∀ q < 4, (BitVec.ofNat 32 (0x36 * 0x01010101)).extractLsb' (8 * q) 8 = Spec.Hmac.ipad := by
  decide
theorem pad_opad : ∀ q < 4, (BitVec.ofNat 32 (0x5c * 0x01010101)).extractLsb' (8 * q) 8 = Spec.Hmac.opad := by
  decide

namespace HEnv
variable (E : HEnv)

/-- `padKey` for `n = 16`: the key (`SK.prf`, at `oSkPrf`), padded to a
block and XORed with the byte `pb` of which `pad` is four times, at `oKp`. -/
theorem padKey_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {pad : Nat} {pb : Byte}
    (hpb : ∀ q < 4, (BitVec.ofNat 32 (pad * 0x01010101)).extractLsb' (8 * q) 8 = pb)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S oKp) 64 = (List.range 64).map (padByte t.mem (at' E.S Layout.oSkPrf) pb) →
      Frame [⟨at' E.S oKp, 64⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.Arm.Sha2.padKey p pad)) t Q := by
  have nS := E.nS
  have h4 := E.r4 hc
  have aK : State.addr (E.S + BitVec.ofNat 32 oKp) = at' E.S oKp := E.addr_scr (by decide)
  have e : Impl.SlhDsa.Arm.Sha2.padKey p pad = Impl.SlhDsa.Arm.movI .r1 (pad * 0x01010101) ++
      (Impl.SlhDsa.Arm.lea .r2 .r4 oKp ++ ((List.range 4).flatMap (fun i =>
        [.ldr .r0 .r4 (Layout.oSkPrf + 4 * i), .dp .eor .r0 .r0 (.reg .r1), .str .r0 .r2 (4 * i)]) ++
      (List.range 12).flatMap (fun i => [.str .r1 .r2 (16 + 4 * i)]))) := by
    simp only [Impl.SlhDsa.Arm.Sha2.padKey, h16, List.append_assoc]
    rfl
  rw [e]
  refine movI_ok fun s₁ u₁ => lea_ok (.inl (by decide)) fun s₂ u₂ => ?_
  have r2 : s₂.gpr .r2 = E.S + BitVec.ofNat 32 oKp := by rw [u₂.gpr, u₁.other _ (by decide), h4]
  have r1 : s₂.gpr .r1 = BitVec.ofNat 32 (pad * 0x01010101) := by rw [u₂.other _ (by decide), u₁.gpr]
  have r4 : s₂.gpr .r4 = E.S := by rw [u₂.other _ (by decide), u₁.other _ (by decide), h4]
  have m₂ : s₂.mem = t.mem := by rw [u₂.mem, u₁.mem]
  have w₂ : s₂.wr = t.wr := by rw [u₂.wr, u₁.wr]
  have rd₂ : s₂.rd = t.rd := by rw [u₂.rd, u₁.rd]
  -- the key's words
  refine WP.block_append (WP.mono (words_ok (s := s₂) (t := .r0) (D := (State.addr (E.S + BitVec.ofNat 32 oKp))) (F := (padByte t.mem (at' E.S Layout.oSkPrf) pb)) (I := fun _ => True) 4
    (by decide) trivial fun j hj u c _ => ?_) fun u ⟨c₁, _⟩ => ?_)
  · have ur4 : u.gpr .r4 = E.S := by rw [c.gpr _ (by decide) (by decide), r4]
    have ur1 : u.gpr .r1 = BitVec.ofNat 32 (pad * 0x01010101) := by rw [c.gpr _ (by decide) (by decide), r1]
    have ur2 : u.gpr .r2 = E.S + BitVec.ofNat 32 oKp := by rw [c.gpr _ (by decide) (by decide), r2]
    refine wp_ldr' (by simp only [Layout.oSkPrf, Layout.oKeys]; omega_using [hj])
      (by rw [ur4]; simp only [Layout.oSkPrf, Layout.oKeys]; omega_using [hj, nS])
      (by rw [ur4, c.keep.rd, c.keep.wr, w₂, rd₂]
          exact inRegions_wr (E.in_scr hc (o := Layout.oSkPrf + 4 * j) (l := 4)
            (by simp only [Layout.oSkPrf, Layout.oKeys]; omega_using [hj])))
      fun u₁ v₁ => wp_dp (eval_reg _ _) fun u₂ v₂ => ?_
    have e2 : u₂.gpr .r2 = E.S + BitVec.ofNat 32 oKp := by rw [v₂.other _ (by decide), v₁.other _ (by decide), ur2]
    refine wp_str' (by omega_using [hj]) (by rw [e2, E.toNat_scr (by decide), oKp_eq]; omega_using [hj, nS])
      (by rw [e2, v₂.wr, v₁.wr, c.keep.wr, w₂, Top.at'_lea (by rw [oKp_eq]; omega_using [nS])]
          exact E.in_scr hc (by rw [oKp_eq]; omega_using [hj])) fun u₃ v₃ => WP.block_nil ⟨?_, trivial⟩
    refine ⟨fun r h h' => by rw [v₃.gpr, v₂.other r h', v₁.other r h'],
      (upd_keep v₁).trans ((upd_keep v₂).trans (mupd_keep v₃)), fun q hq => ?_, ?_⟩
    · have ekey : u.mem (at' E.S (Layout.oSkPrf + 4 * j) + BitVec.ofNat 64 q) =
          t.mem (at' E.S Layout.oSkPrf + BitVec.ofNat 64 (4 * j + q)) := by
        rw [at'_add, ofNat_add', ← m₂]
        refine c.frame.bytes (R := ⟨at' E.S Layout.oSkPrf, 16⟩) (fun r hr => ?_) (by show (16 : Nat) ≤ 2 ^ 64; decide)
          (by show 4 * j + q < 16; omega_using [hj, hq])
        simp only [List.mem_singleton] at hr; subst hr
        rw [aK]
        exact E.disj_scr (.inl (by simp only [Layout.oSkPrf, Layout.oKeys]; rw [oKp_eq]; omega_using [hj]))
          (by decide) (by rw [oKp_eq]; omega_using [hj])
      rw [v₃.mem, e2, v₂.mem, v₁.mem, show at' (E.S + BitVec.ofNat 32 oKp) (4 * j) = (State.addr (E.S + BitVec.ofNat 32 oKp)) + BitVec.ofNat 64 (4 * j) from rfl,
        st_byte _ _ _ hq, v₂.gpr, v₁.gpr, v₁.other _ (by decide), ur4, ur1]
      simp only [dpAp]
      rw [BitVec.extractLsb'_xor, hpb q hq, ← Mem.readW_byte _ _ hq, ekey, padByte]
      split
      · rfl
      · rename_i hn; exact absurd (show 4 * j + q < 16 by omega_using [hj, hq]) hn
    · rw [v₃.mem, e2, v₂.mem, v₁.mem]; exact frame_writeW32 _ _ _
  -- the pad's words
  have u4 : u.gpr .r2 = E.S + BitVec.ofNat 32 oKp := by rw [c₁.gpr _ (by decide) (by decide), r2]
  have u1 : u.gpr .r1 = BitVec.ofNat 32 (pad * 0x01010101) := by rw [c₁.gpr _ (by decide) (by decide), r1]
  refine WP.mono (words_ok (s := u) (t := .r0) (D := (State.addr (E.S + BitVec.ofNat 32 oKp)) + BitVec.ofNat 64 (4 * 4))
    (F := fun q => (padByte t.mem (at' E.S Layout.oSkPrf) pb) (4 * 4 + q)) (I := fun _ => True) 12 (by decide) trivial fun j hj v c _ => ?_)
    fun v ⟨c₂, _⟩ => ?_
  · have v2 : v.gpr .r2 = E.S + BitVec.ofNat 32 oKp := by rw [c.gpr _ (by decide) (by decide), u4]
    have v1 : v.gpr .r1 = BitVec.ofNat 32 (pad * 0x01010101) := by rw [c.gpr _ (by decide) (by decide), u1]
    refine wp_str' (by omega_using [hj]) (by rw [v2, E.toNat_scr (by decide), oKp_eq]; omega_using [hj, nS])
      (by rw [v2, c.keep.wr, c₁.keep.wr, w₂, Top.at'_lea (by rw [oKp_eq]; omega_using [nS])]
          exact E.in_scr hc (by rw [oKp_eq]; omega_using [hj])) fun v₃ w₃ => WP.block_nil ⟨?_, trivial⟩
    refine ⟨fun r _ _ => by rw [w₃.gpr], mupd_keep w₃, fun q hq => ?_, ?_⟩
    · rw [w₃.mem, v2, show at' (E.S + BitVec.ofNat 32 oKp) (16 + 4 * j) = (State.addr (E.S + BitVec.ofNat 32 oKp)) + BitVec.ofNat 64 (4 * 4) +
          BitVec.ofNat 64 (4 * j) by rw [ofNat_add'], st_byte _ _ _ hq, v1, hpb q hq, padByte]
      split
      · rename_i hn; exact absurd hn (by omega_using [])
      · rfl
    · rw [w₃.mem, v2, show at' (E.S + BitVec.ofNat 32 oKp) (16 + 4 * j) = (State.addr (E.S + BitVec.ofNat 32 oKp)) + BitVec.ofNat 64 (4 * 4) +
          BitVec.ofNat 64 (4 * j) by rw [ofNat_add']]
      exact frame_writeW32 _ _ _
  · have cw := c₁.trans c₂ (by decide)
    refine k v (E.call (rs := [⟨at' E.S oKp, 64⟩]) hc (by rw [c₂.keep.rd, c₁.keep.rd, rd₂])
      (by rw [c₂.keep.wr, c₁.keep.wr, w₂]) (by rw [c₂.keep.sp, c₁.keep.sp, u₂.sp, u₁.sp])
      (fun r hr _ => ?_) ?_ fun r hr => ?_) ?_ ?_
    · rw [cw.gpr r (fun e => by subst e; revert hr; decide) (fun e => by subst e; revert hr; decide),
        u₂.other r (fun e => by subst e; revert hr; decide), u₁.other r (fun e => by subst e; revert hr; decide)]
    · rw [← m₂, ← aK]; exact cw.frame
    · simp only [List.mem_singleton] at hr; subst hr; exact E.workFree (Nat.le_refl _) (by decide)
    · rw [← aK]; simp only [bytesAt]; exact List.map_congr_left fun i hi => cw.bytes i (List.mem_range.mp hi)
    · rw [← m₂, ← aK]; exact cw.frame

end HEnv

/-! ## `R` -/

theorem hmac_eq {K : List Byte} (hK : K.length = 16) (text : List Byte) :
    Spec.Hmac.hmac Spec.Hmac.sha256 K text =
      Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad ++
        Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.ipad ++ text)) := by
  simp only [Spec.Hmac.hmac, Spec.Hmac.hmacBlockKey, Spec.Hmac.blockKey, Spec.Hmac.sha256, hK,
    show ¬ (64 < 16) by decide, ite_false]

namespace HEnv
variable (E : HEnv)

theorem sub_hashW {o l : Nat} (h₁ : oKp ≤ o) (h₂ : o + l ≤ oKp + 424) : Region.Sub ⟨at' E.S o, l⟩ (hashW E.S) :=
  Offset.sub _ h₁ h₂

theorem work_hashW : Region.Sub (workR E.S) (hashW E.S) := E.sub_hashW (by decide) (by decide)

/-- Bytes apart from what the hashes write, through their writes. -/
theorem keepW {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = stk E.SP) {X : Region} (hX : X.Disjoint (hashW E.S))
    (hXs : (stk E.SP).Disjoint X) (hl : X.len ≤ 2 ^ 64) : bytesAt m' X.base X.len = bytesAt m X.base X.len :=
  bytesAt_frame hf (fun r hr => by
    rcases hrs r hr with h | rfl
    · exact hX.sub_right h
    · exact hXs.symm) hl

/-- Bytes of `scratch` below `oKp`, through the hashes' writes. -/
theorem keep_lo {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = stk E.SP) {o l : Nat} (h : o + l ≤ oKp) :
    bytesAt m' (at' E.S o) l = bytesAt m (at' E.S o) l :=
  E.keepW (X := ⟨at' E.S o, l⟩) hf hrs
    ((E.disj_scr (o' := oKp) (l' := 424) (.inl h) (by rw [oKp_eq] at h; omega_using [h]) (by decide)))
    (E.stk_scr (by rw [oKp_eq] at h; omega_using [h])) (by rw [oKp_eq] at h; show l ≤ 2 ^ 64; omega_using [h])

/-- A region apart from `scratch` and the stack. -/
structure Ext (X : Region) : Prop where
  scr : X.Disjoint (scrR E.S)
  stk : (stk E.SP).Disjoint X
  len : X.len ≤ 2 ^ 64

theorem keep_ext {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = stk E.SP) {X : Region} (h : E.Ext X) :
    bytesAt m' X.base X.len = bytesAt m X.base X.len :=
  E.keepW hf hrs (h.scr.sub_right (E.sub_scr (by decide))) h.stk h.len

theorem mPrime_keep (hx : E.Ext ⟨State.addr (E.val .r7), (E.val .r8).toNat⟩)
    (hm : E.Ext ⟨State.addr (E.val .r5), (E.val .r6).toNat⟩) {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = stk E.SP) : E.mPrime m' = E.mPrime m := by
  rw [mPrime, mPrime, E.keep_lo hf hrs (by decide), E.keep_ext hf hrs hx, E.keep_ext hf hrs hm]

theorem lift {rs : List Region} {m m' : Mem} (hf : Frame rs m m') (qs : List Region)
    (h : ∀ r ∈ rs, ∃ q ∈ qs, Region.Sub r q) : Frame qs m m' := hf.sub h

/-- `hashR`: `R = HMAC-SHA-256(SK.prf, addrnd ‖ M′)`, the key at `oSkPrf`,
`addrnd` (16 bytes at `r9`), `M′` (`mPrime`), to the 32 bytes at `r10`. -/
theorem hashR_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) (hM : E.MsgRegs) (r9 : .r9 ∈ E.R) (r10 : .r10 ∈ E.R)
    (prnd : E.Piece (E.val .r9) 16) (xrnd : E.Ext ⟨State.addr (E.val .r9), 16⟩)
    (xctx : E.Ext ⟨State.addr (E.val .r7), (E.val .r8).toNat⟩) (xmsg : E.Ext ⟨State.addr (E.val .r5), (E.val .r6).toNat⟩)
    (hlen : 82 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32)
    (hR : E.Out (E.val .r10))
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (State.addr (E.val .r10)) 32 =
        Spec.Hmac.hmac Spec.Hmac.sha256 (bytesAt t.mem (at' E.S Layout.oSkPrf) 16)
          (bytesAt t.mem (State.addr (E.val .r9)) 16 ++ E.mPrime t.mem) →
      Frame [hashW E.S, ⟨State.addr (E.val .r10), 32⟩, stk E.SP] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashR p) t Q := by
  have aKp : State.addr (E.S + BitVec.ofNat 32 oKp) = at' E.S oKp := E.addr_scr (by decide)
  have aIh : State.addr (E.S + BitVec.ofNat 32 oIh) = at' E.S oIh := E.addr_scr (by decide)
  have oKp64 : ∀ r ∈ [(⟨at' E.S oKp, 64⟩ : Region)], Region.Sub r (hashW E.S) ∨ r = stk E.SP := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact .inl (E.sub_hashW (Nat.le_refl _) (by decide))
  have wS : ∀ r ∈ [workR E.S, stk E.SP], Region.Sub r (hashW E.S) ∨ r = stk E.SP := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl E.work_hashW
    · exact .inr rfl
  unfold Impl.SlhDsa.Arm.Sha2.hashR
  -- `K₀ ⊕ ipad`
  refine WP.seq (E.padKey_ok h16 pad_ipad hc fun t₁ c₁ b₁ f₁ => ?_)
  have e : ([(.scr oKp, 64), (.reg .r9, p.n)] : List (Arg × Nat)) =
      ([(.scr oKp, 64, E.S + BitVec.ofNat 32 oKp), (.reg .r9, 16, E.val .r9)] : List (Arg × Nat × BitVec 32)).map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  -- the inner hash
  refine WP.seq (E.hashM_ok hM
    (qs := [(.scr oKp, 64, E.S + BitVec.ofNat 32 oKp), (.reg .r9, 16, E.val .r9)])
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨trivial, fun _ hc' => E.argScr hc' _, E.piece_scr (by show oKp + 64 ≤ oHs; decide)⟩
      · exact ⟨show Reg.r9 ∉ callRegs by decide, fun _ hc' => E.argReg hc' r9, prnd⟩)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; decide) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_using [hlen])
    (dst := .scr oIh) trivial (fun _ hc' => E.argScr hc' _) (E.out_scr (by decide) (by decide)) c₁
    fun t₂ c₂ b₂ f₂ => ?_)
  rw [aIh] at b₂ f₂
  have hrs₂ : ∀ r ∈ [workR E.S, ⟨at' E.S oIh, 32⟩, stk E.SP], Region.Sub r (hashW E.S) ∨ r = stk E.SP :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inl E.work_hashW
      · exact .inl (E.sub_hashW (by decide) (by decide))
      · exact .inr rfl
  -- `K₀ ⊕ opad`
  refine WP.seq (E.padKey_ok h16 pad_opad c₂ fun t₃ c₃ b₃ f₃ => ?_)
  have hK₂ : bytesAt t₂.mem (at' E.S Layout.oSkPrf) 16 = bytesAt t.mem (at' E.S Layout.oSkPrf) 16 := by
    rw [E.keep_lo f₂ hrs₂ (by decide), E.keep_lo f₁ oKp64 (by decide)]
  -- the outer hash
  refine WP.seq (E.init_ok c₃ fun t₄ c₄ hR₄ f₄ => ?_)
  refine WP.seq (E.upd_ok (cnt := .imm 0) (src := .scr oKp) (len := .imm 64) trivial trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) (by decide) (E.piece_scr (by decide)) c₄ hR₄ rfl
    fun t₅ c₅ hR₅ f₅ => ?_)
  refine WP.seq (E.upd_ok (cnt := .imm 64) (src := .scr oIh) (len := .imm 32) trivial trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) (by decide) (E.piece_scr (by decide)) c₅ hR₅
    (by rw [List.nil_append, bytesAt_len]) fun t₆ c₆ hR₆ f₆ => ?_)
  refine E.fin_ok (cnt := .imm 96) (dst := .reg .r10) trivial (show Reg.r10 ∉ callRegs by decide)
    (fun _ _ => rfl) (fun _ hc' => E.argReg hc' r10) (by decide) hR c₆ hR₆
    (by rw [List.length_append, List.nil_append, bytesAt_len, bytesAt_len]) fun t' c' hd' f' => k t' c' ?_ ?_
  · -- the bytes the outer hash absorbed
    rw [aKp, aIh] at hd'
    have hkp : bytesAt t₄.mem (at' E.S oKp) 64 =
        Spec.Hmac.xorPad (bytesAt t.mem (at' E.S Layout.oSkPrf) 16 ++ List.replicate 48 0) Spec.Hmac.opad := by
      rw [bytesAt_frame f₄ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact E.disj_scr (.inl (by decide)) (by decide) (by decide)
          · exact (E.stk_scr (by decide)).symm) (by decide),
        b₃, padBytes_eq hK₂]
    have hih : bytesAt t₅.mem (at' E.S oIh) 32 = bytesAt t₂.mem (at' E.S oIh) 32 := by
      have dI : ∀ r ∈ [workR E.S, stk E.SP], Region.Disjoint ⟨at' E.S oIh, 32⟩ r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact E.disj_scr (.inl (by decide)) (by decide) (by decide)
        · exact (E.stk_scr (by decide)).symm
      rw [bytesAt_frame f₅ dI (by decide), bytesAt_frame f₄ dI (by decide),
        bytesAt_frame f₃ (disj_one (E.disj_scr (.inr (by decide)) (by decide) (by decide))) (by decide)]
    have hin : bytesAt t₁.mem (at' E.S oKp) 64 =
        Spec.Hmac.xorPad (bytesAt t.mem (at' E.S Layout.oSkPrf) 16 ++ List.replicate 48 0) Spec.Hmac.ipad := by
      rw [b₁, padBytes_eq rfl]
    have hrnd : bytesAt t₁.mem (State.addr (E.val .r9)) 16 = bytesAt t.mem (State.addr (E.val .r9)) 16 :=
      E.keep_ext f₁ oKp64 xrnd
    rw [List.nil_append, hkp, hih, b₂, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, aKp,
      hin, hrnd, E.mPrime_keep xctx xmsg f₁ oKp64] at hd'
    rw [hd', hmac_eq (bytesAt_len _ _ _)]
    simp only [List.append_assoc]
  · -- the frame
    have G : ∀ {rs : List Region}, (∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = stk E.SP) →
        ∀ r ∈ rs, ∃ q ∈ [hashW E.S, ⟨State.addr (E.val .r10), 32⟩, stk E.SP], Region.Sub r q := fun h r hr => by
      rcases h r hr with h' | rfl
      · exact ⟨_, List.mem_cons_self .., h'⟩
      · exact ⟨_, by simp, fun _ h => h⟩
    refine (f₁.sub (G oKp64)).trans ((f₂.sub (G hrs₂)).trans ((f₃.sub (G (by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact .inl (E.sub_hashW (Nat.le_refl _) (by decide))))).trans ((f₄.sub (G wS)).trans
      ((f₅.sub (G wS)).trans ((f₆.sub (G wS)).trans (f'.sub fun r hr => ?_))))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., E.work_hashW⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩

end HEnv

/-! ## The digest -/

theorem at'_zero (x : BitVec 32) : at' x 0 = State.addr x := BitVec.add_zero _

namespace HEnv
variable (E : HEnv)

/-- MGF1's seed around the hash at `oMb + 32`: `R` (16 bytes at `r`) and
`PK.seed` before it, the counter 0 after it. -/
theorem mgf_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {r : Reg} (hr : r ∈ E.R) (hr0 : r ≠ .r0)
    (hr12 : r ≠ .r12) (pR : E.Piece (E.val r) 16) (xR : E.Ext ⟨State.addr (E.val r), 16⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S oMb) 68 = bytesAt t.mem (State.addr (E.val r)) 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S (oMb + 32)) 32 ++ [0, 0, 0, 0] →
      Frame [⟨at' E.S oMb, 68⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.Arm.Sha2.mgfPrep p r)) t Q := by
  have nS := E.nS
  have h4 := E.r4 hc
  have hR := E.cst hc r hr
  have hRn := pR.fit
  have lMb : ∀ d, at' (E.S + BitVec.ofNat 32 oMb) d = at' E.S (oMb + d) :=
    Top.at'_lea (by rw [oMb_eq]; omega_using [nS])
  have e : Impl.SlhDsa.Arm.Sha2.mgfPrep p r = Impl.SlhDsa.Arm.lea .r0 .r4 oMb ++
      (Impl.SlhDsa.Arm.copyWords .r0 0 r 0 4 ++ (Impl.SlhDsa.Arm.copyWords .r0 16 .r4 Layout.oPkSeed 4 ++
        [.mov .r12 (.imm 0), .str .r12 .r0 64])) := by
    simp only [Impl.SlhDsa.Arm.Sha2.mgfPrep, h16, List.append_assoc]
  rw [e]
  refine lea_ok (.inl (by decide)) fun s₁ u₁ => ?_
  have r0₁ : s₁.gpr .r0 = E.S + BitVec.ofNat 32 oMb := by rw [u₁.gpr, h4]
  have rr₁ : s₁.gpr r = E.val r := by rw [u₁.other _ hr0, hR]
  refine WP.block_append (WP.mono (copyWords_ok (s := s₁) (t := .r0) (sr := r) (d₁ := 0) (d₂ := 0) (w := 4)
    (by decide) hr12 (by decide) (by decide) (by rw [rr₁]; omega_using [hRn])
    (by rw [r0₁, E.toNat_scr (by decide), oMb_eq]; omega_using [nS])
    (by rw [rr₁, at'_zero, u₁.rd, u₁.wr]; exact pR.cov t hc _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)
    (by rw [r0₁, lMb, u₁.wr]; exact E.in_scr hc (by decide))
    (by rw [r0₁, lMb, rr₁, at'_zero]; exact (xR.scr.sub_right (E.sub_scr (by decide))).symm)) fun s₂ c₂ => ?_)
  rw [r0₁, rr₁, lMb, at'_zero] at c₂
  have r0₂ : s₂.gpr .r0 = E.S + BitVec.ofNat 32 oMb := by rw [c₂.gpr _ (by decide) (by decide), r0₁]
  have r4₂ : s₂.gpr .r4 = E.S := by rw [c₂.gpr _ (by decide) (by decide), u₁.other _ (by decide), h4]
  have w₂ : s₂.wr = t.wr := by rw [c₂.keep.wr, u₁.wr]
  have rd₂ : s₂.rd = t.rd := by rw [c₂.keep.rd, u₁.rd]
  refine WP.block_append (WP.mono (copyWords_ok (s := s₂) (t := .r0) (sr := .r4) (d₁ := Layout.oPkSeed) (d₂ := 16)
    (w := 4) (by decide) (by decide) (by decide) (by decide)
    (by rw [r4₂]; simp only [Layout.oPkSeed, Layout.oKeys]; omega_using [nS])
    (by rw [r0₂, E.toNat_scr (by decide), oMb_eq]; omega_using [nS])
    (by rw [r4₂, rd₂, w₂]; exact inRegions_wr (E.in_scr hc (by decide)))
    (by rw [r0₂, lMb, w₂]; exact E.in_scr hc (by decide))
    (by rw [r0₂, lMb, r4₂]; exact E.disj_scr (.inr (by decide)) (by decide) (by decide))) fun s₃ c₃ => ?_)
  rw [r0₂, r4₂, lMb] at c₃
  have r0₃ : s₃.gpr .r0 = E.S + BitVec.ofNat 32 oMb := by rw [c₃.gpr _ (by decide) (by decide), r0₂]
  refine wp_movi (by decide) fun s₄ u₄ => ?_
  have r0₄ : s₄.gpr .r0 = E.S + BitVec.ofNat 32 oMb := by rw [u₄.other _ (by decide), r0₃]
  refine wp_str' (by decide) (by rw [r0₄, E.toNat_scr (by decide), oMb_eq]; omega_using [nS])
    (by rw [r0₄, lMb, u₄.wr, c₃.keep.wr, w₂]; exact E.in_scr hc (by decide)) fun s₅ u₅ => WP.block_nil ?_
  rw [r0₄, lMb, u₄.gpr, u₄.mem] at u₅
  have m₅ : s₅.mem = s₃.mem.writeW (at' E.S (oMb + 64)) 0 := u₅.mem
  have f₅ : Frame [⟨at' E.S (oMb + 64), 4⟩] s₃.mem s₅.mem := by rw [m₅]; exact frame_writeW32 _ _ _
  have sub68 : ∀ {d l : Nat}, d + l ≤ 68 → ∀ q ∈ [(⟨at' E.S (oMb + d), l⟩ : Region)],
      ∃ q' ∈ [(⟨at' E.S oMb, 68⟩ : Region)], Region.Sub q q' := fun h q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by omega_using []) (by omega_using [h])⟩
  have F : Frame [⟨at' E.S oMb, 68⟩] t.mem s₅.mem := by
    rw [← u₁.mem]
    exact ((c₂.frame.sub (sub68 (d := 0) (by decide))).trans (c₃.frame.sub (sub68 (by decide)))).trans
      (f₅.sub (sub68 (by decide)))
  refine k s₅ (E.call (rs := [⟨at' E.S oMb, 68⟩]) hc (by rw [u₅.rd, u₄.rd, c₃.keep.rd, rd₂])
    (by rw [u₅.wr, u₄.wr, c₃.keep.wr, w₂]) (by rw [u₅.sp, u₄.sp, c₃.keep.sp, c₂.keep.sp, u₁.sp]) (fun q hq _ => ?_) F
    fun q hq => ?_) ?_ F
  · have n0 : q ≠ .r0 := by intro e; subst e; revert hq; decide
    have n12 : q ≠ .r12 := by intro e; subst e; revert hq; decide
    rw [u₅.gpr, u₄.other _ n12, c₃.gpr _ n12 n12, c₂.gpr _ n12 n12, u₁.other _ n0]
  · simp only [List.mem_singleton] at hq; subst hq; exact E.workFree (by decide) (by decide)
  -- the bytes, in four parts
  have dis : ∀ {d l d' l' : Nat}, (d + l ≤ d' ∨ d' + l' ≤ d) → d + l ≤ 68 → d' + l' ≤ 68 →
      ∀ q ∈ [(⟨at' E.S (oMb + d'), l'⟩ : Region)], Region.Disjoint ⟨at' E.S (oMb + d), l⟩ q := by
    intro d l d' l' h h₁ h₂ q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact E.disj_scr (by omega_using [h]) (by rw [oMb_eq]; omega_using [h₁]) (by rw [oMb_eq]; omega_using [h₂])
  rw [show (68 : Nat) = 16 + (16 + (32 + 4)) from rfl, Top.bytesAt_add, Top.bytesAt_add, Top.bytesAt_add,
    ← at'_add, ← at'_add, ← at'_add]
  have p1 : bytesAt s₅.mem (at' E.S oMb) 16 = bytesAt t.mem (State.addr (E.val r)) 16 := by
    rw [show at' E.S oMb = at' E.S (oMb + 0) from rfl,
      bytesAt_frame f₅ (dis (by decide) (by decide) (by decide)) (by decide),
      bytesAt_frame c₃.frame (dis (by decide) (by decide) (by decide)) (by decide), Top.copy_bytesAt c₂, u₁.mem]
  have p2 : bytesAt s₅.mem (at' E.S (oMb + 16)) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 := by
    rw [bytesAt_frame f₅ (dis (by decide) (by decide) (by decide)) (by decide), Top.copy_bytesAt c₃,
      bytesAt_frame c₂.frame (disj_one (E.disj_scr (.inl (by decide)) (by decide) (by decide))) (by decide), u₁.mem]
  have p3 : bytesAt s₅.mem (at' E.S (oMb + (16 + 16))) 32 = bytesAt t.mem (at' E.S (oMb + 32)) 32 := by
    rw [bytesAt_frame f₅ (dis (by decide) (by decide) (by decide)) (by decide),
      bytesAt_frame c₃.frame (dis (by decide) (by decide) (by decide)) (by decide),
      bytesAt_frame c₂.frame (dis (by decide) (by decide) (by decide)) (by decide), u₁.mem]
  have p4 : bytesAt s₅.mem (at' E.S (oMb + (16 + (16 + 32)))) 4 = [0, 0, 0, 0] := by
    rw [m₅, bytesAt_writeW32]; decide
  rw [p1, p2, p3, p4]
  simp only [List.append_assoc]

/-- The 32 bytes at `oDigest`, where the digest goes. -/
theorem out_digest (hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩) : E.Out (E.S + BitVec.ofNat 32 Layout.oDigest) := by
  have ho : Layout.oDigest < 65536 := by decide
  refine ⟨fun _ hc => ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [E.addr_scr ho])
  · exact E.covers_scr hc (by decide)
  · exact E.disj_scr (.inl (by decide)) (by decide) (by decide)
  · exact E.stk_scr (by decide)
  · exact hDf
  · rw [E.toNat_scr ho]; have := E.nS; simp only [Layout.oDigest]; omega_using [this]

/-- `hashD`: the digest `SHA-256(R ‖ PK.seed ‖ D ‖ toByte(0, 4))`, `D` being
`SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, `R` the 16 bytes at `r`, to `oDigest`. -/
theorem hashD_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) (hM : E.MsgRegs) {r : Reg} (hr : r ∈ E.R)
    (hrc : r ∉ callRegs) (pR : E.Piece (E.val r) 16) (xR : E.Ext ⟨State.addr (E.val r), 16⟩)
    (hlen : 50 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32) (hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S Layout.oDigest) 32 =
        Spec.Sha256.hash (bytesAt t.mem (State.addr (E.val r)) 16 ++ bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++
          Spec.Sha256.hash (bytesAt t.mem (State.addr (E.val r)) 16 ++ bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++
            bytesAt t.mem (at' E.S Layout.oPkRoot) 16 ++ E.mPrime t.mem) ++ [0, 0, 0, 0]) →
      Frame [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, stk E.SP] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashD p r) t Q := by
  have aP : State.addr (E.S + BitVec.ofNat 32 Layout.oPkSeed) = at' E.S Layout.oPkSeed := E.addr_scr (by decide)
  have aR : State.addr (E.S + BitVec.ofNat 32 Layout.oPkRoot) = at' E.S Layout.oPkRoot := E.addr_scr (by decide)
  have aM : State.addr (E.S + BitVec.ofNat 32 (oMb + 32)) = at' E.S (oMb + 32) := E.addr_scr (by decide)
  have aB : State.addr (E.S + BitVec.ofNat 32 oMb) = at' E.S oMb := E.addr_scr (by decide)
  have aD : State.addr (E.S + BitVec.ofNat 32 Layout.oDigest) = at' E.S Layout.oDigest := E.addr_scr (by decide)
  have wS : ∀ r ∈ [workR E.S, stk E.SP], Region.Sub r (hashW E.S) ∨ r = stk E.SP := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl E.work_hashW
    · exact .inr rfl
  unfold Impl.SlhDsa.Arm.Sha2.hashD
  have e : ([(.reg r, p.n), (.scr Layout.oPkSeed, p.n), (.scr Layout.oPkRoot, p.n)] : List (Arg × Nat)) =
      ([(.reg r, 16, E.val r), (.scr Layout.oPkSeed, 16, E.S + BitVec.ofNat 32 Layout.oPkSeed),
        (.scr Layout.oPkRoot, 16, E.S + BitVec.ofNat 32 Layout.oPkRoot)] : List (Arg × Nat × BitVec 32)).map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e, h16]
  -- the hash of the message
  refine WP.seq (E.hashM_ok hM
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨hrc, fun _ hc' => E.argReg hc' hr, pR⟩
      · exact ⟨trivial, fun _ hc' => E.argScr hc' _, E.piece_scr (by show Layout.oPkSeed + 16 ≤ oHs; decide)⟩
      · exact ⟨trivial, fun _ hc' => E.argScr hc' _, E.piece_scr (by show Layout.oPkRoot + 16 ≤ oHs; decide)⟩)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; decide)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_using [hlen])
    (dst := .scr (oMb + 2 * 16)) trivial (fun _ hc' => E.argScr hc' _) (E.out_scr (by decide) (by decide)) hc
    fun t₁ c₁ b₁ f₁ => ?_)
  rw [aM] at b₁ f₁
  have hrs₁ : ∀ r ∈ [workR E.S, ⟨at' E.S (oMb + 32), 32⟩, stk E.SP], Region.Sub r (hashW E.S) ∨ r = stk E.SP :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inl E.work_hashW
      · exact .inl (E.sub_hashW (by decide) (by decide))
      · exact .inr rfl
  -- MGF1's seed
  refine WP.seq (E.mgf_ok h16 hr (nr hrc .r0) (nr hrc .r12) pR xR c₁ fun t₂ c₂ b₂ f₂ => ?_)
  refine WP.seq (E.init_ok c₂ fun t₃ c₃ hR₃ f₃ => ?_)
  refine WP.seq (E.upd_ok (cnt := .imm 0) (src := .scr oMb) (len := .imm (2 * 16 + 36)) trivial trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) (by decide) (E.piece_scr (by decide)) c₃ hR₃ rfl
    fun t₄ c₄ hR₄ f₄ => ?_)
  refine E.fin_ok (cnt := .imm (2 * 16 + 36)) (dst := .scr Layout.oDigest) trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (by decide) (E.out_digest hDf) c₄ hR₄
    (by rw [List.nil_append, bytesAt_len]) fun t' c' hd' f' => k t' c' ?_ ?_
  · rw [aD] at hd'
    rw [hd', List.nil_append, aB]
    have hb : bytesAt t₃.mem (at' E.S oMb) 68 = bytesAt t₂.mem (at' E.S oMb) 68 :=
      bytesAt_frame f₃ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact E.disj_scr (.inl (by decide)) (by decide) (by decide)
        · exact (E.stk_scr (by decide)).symm) (by decide)
    have hRk : bytesAt t₁.mem (State.addr (E.val r)) 16 = bytesAt t.mem (State.addr (E.val r)) 16 :=
      E.keep_ext f₁ hrs₁ xR
    have hPk : bytesAt t₁.mem (at' E.S Layout.oPkSeed) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 :=
      E.keep_lo f₁ hrs₁ (by decide)
    rw [hb, b₂, hRk, hPk, b₁]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, aP, aR, List.append_assoc]
  · -- the frame
    have G : ∀ {rs : List Region}, (∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = stk E.SP) →
        ∀ r ∈ rs, ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, stk E.SP], Region.Sub r q := fun h r hr => by
      rcases h r hr with h' | rfl
      · exact ⟨_, List.mem_cons_self .., h'⟩
      · exact ⟨_, by simp, fun _ h => h⟩
    rw [aD] at f'
    refine (f₁.sub (G hrs₁)).trans ((f₂.sub (G (by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact .inl (E.sub_hashW (by decide) (by decide))))).trans ((f₃.sub (G wS)).trans
      ((f₄.sub (G wS)).trans (f'.sub fun r hr => ?_))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., E.work_hashW⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩

end HEnv


/-! ## The specification's hashes -/

theorem prfMsg_sha2 {p : Spec.SlhDsa.Params} (hf : p.family = .sha2) (hc : p.category = 1) (K rnd M : List Byte) :
    Spec.SlhDsa.prfMsg p K rnd M = (Spec.Hmac.hmac Spec.Hmac.sha256 K (rnd ++ M)).take p.n := by
  simp only [Spec.SlhDsa.prfMsg, hf, hc, ite_true]

theorem hMsg_sha2 {p : Spec.SlhDsa.Params} (hf : p.family = .sha2) (hc : p.category = 1) (hm : 0 < p.m ∧ p.m ≤ 32)
    (R PK ROOT M : List Byte) :
    Spec.SlhDsa.hMsg p R PK ROOT M =
      (Spec.Sha256.hash (R ++ PK ++ Spec.Sha256.hash (R ++ PK ++ ROOT ++ M) ++ [0, 0, 0, 0])).take p.m := by
  simp only [Spec.SlhDsa.hMsg, hf, hc, ite_true, Spec.Mgf1.mgf1, Spec.Mgf1.sha256]
  rw [show (p.m + 32 - 1) / 32 = 1 by omega_using [hm]]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

end VG.Proof.SlhDsa.Arm.Sha2Hash
