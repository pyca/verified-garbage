module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.TopShared
public import VerifiedGarbage.Proof.MlKem.AArch64.KeccakCall
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Backend
public import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Backend
public import VerifiedGarbage.Proof.Framework.AArch64.RelCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.TreeBase
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.TreeBase
public meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
public meta import VerifiedGarbage.Impl.SlhDsa.AArch64.Shake
import VerifiedGarbage.Proof.Framework.RelSteps
import VerifiedGarbage.Proof.Sha3.AArch64.Stream.Absorb
import VerifiedGarbage.Proof.Sha3.AArch64.Stream.Pad
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.SlhDsa.Shake
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHAKE) on AArch64: `H_msg` and `PRF_msg`

`Shake.hashM' p f xs dst len` (`Impl/SlhDsa/AArch64/Shake.lean`) copies the
strings `xs` of `n` bytes each to a buffer in `scratch`, and calls `msgHash`,
which zeroes the Keccak state at `oStream`, absorbs the buffer, then
`M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its header at `oHdr`, `ctx` and its length in
`x22` and `x23`, `M` and its length in `x20` and `x21`), and pads
(`msgHash_ok`). The state's first bytes, copied to `dst`, are
`SHAKE256(x₁ ‖ … ‖ M′, len)` (`hashM_ok`). It changes only the Keccak state,
its working space and the buffer, the words of `dst` and the 64 bytes below
the stack pointer, and registers that are not callee-saved (or `x30`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64

open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Only Keep Kept stk wp_nil wp_x wp_movz wp_addImm absorb_callWith pad_callWith)
open VG.Spec.Sha3 (bytesAt Repr stateAt absorb pad rates)
open VG.Impl.SlhDsa.AArch64
open VG.Impl.SlhDsa.AArch64.Shake (Arg Fns)

/-- The single-state Keccak of the variant, as a proven permutation. -/
def kperm (sha3 : Bool) : Proof.Sha3.AArch64.Permutation :=
  if sha3 then Proof.Sha3.AArch64.Sha3.Vector.backend else Proof.Sha3.AArch64.Scalar.backend

theorem kperm_callee (sha3 : Bool) : (kperm sha3).callee = Shake.keccakOf sha3 := by
  cases sha3 <;> rfl

/-! ## Arguments -/

/-- The value an argument gives its register, in `s`. -/
def argVal (s : State) : Arg → BitVec 64
  | .reg r => s.gpr r
  | .scr o => s.gpr .x19 + BitVec.ofNat 64 o
  | .imm v => BitVec.ofNat 64 v
  | .ret => s.gpr .x0

/-- An argument the moves of a call can set: a register none of them writes,
an offset or an immediate that fits. -/
def ArgOk : Arg → Prop
  | .reg r => r ∉ [.x0, .x1, .x2, .x3, .x4, .x5]
  | .scr o => o < 4096
  | .imm v => v < 2 ^ 64
  | .ret => True

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem argMov_ok {d : Reg} {a : Arg} (ha : ArgOk a)
    (k : ∀ s', Only [d] s s' → s'.gpr d = argVal s a → WP isa (.block is) s' Q) :
    WP isa (.block (a.mov d ++ is)) s Q := by
  cases a with
  | reg r => exact MlKem.AArch64.wp_addImm (by decide) fun s' o e => k s' o (by rw [e]; exact BitVec.add_zero _)
  | scr o => exact lea_ok (.inl ha) (Nat.lt_trans ha (by decide)) k
  | imm v => exact movV_ok ha k
  | ret => exact MlKem.AArch64.wp_addImm (by decide) fun s' o e => k s' o (by rw [e]; exact BitVec.add_zero _)

theorem argVal_of_only {rs : List Reg} {s s' : State} (h : Only rs s s') {a : Arg} (ha : ArgOk a)
    (hr : ∀ r ∈ rs, r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5]) (h19 : .x19 ∉ rs) (hret : a ≠ .ret) :
    argVal s' a = argVal s a := by
  cases a with
  | reg r => exact h.gpr r fun hm => ha (hr r hm)
  | scr o => simp only [argVal, h.gpr .x19 h19]
  | imm v => rfl
  | ret => exact absurd rfl hret

end

/-! ## The calls of the sponge functions -/

/-- The Keccak state and its working space, in `scratch` at `S`. -/
abbrev stR (S : Addr) : Region := ⟨at' S Layout.oStream, 200⟩
abbrev wkR (S : Addr) : Region := ⟨at' S (Layout.oStream + 200), 640⟩

/-- Where `hashM'` puts the strings before `M′`, and `msgHash` its return address. -/
abbrev bfR (S : Addr) : Region := ⟨at' S Shake.oBuf, 112⟩

theorem bf_st (S : Addr) : (bfR S).Disjoint (stR S) := by
  have eb : Shake.oBuf = 3216 := rfl
  have es : Layout.oStream = 2368 := rfl
  exact Offset.disjoint S (d := Shake.oBuf) (n := 112) (e := Layout.oStream) (k := 200) (by omega) (by omega) (by omega)

theorem bf_wk (S : Addr) : (bfR S).Disjoint (wkR S) := by
  have eb : Shake.oBuf = 3216 := rfl
  have es : Layout.oStream = 2368 := rfl
  exact Offset.disjoint S (d := Shake.oBuf) (n := 112) (e := (Layout.oStream + 200)) (k := 640) (by omega) (by omega) (by omega)

theorem st_wk (S : Addr) : (stR S).Disjoint (wkR S) :=
  Offset.disjoint S (by simp only [Layout.oStream]; omega) (by simp only [Layout.oStream]; omega)
    (by simp only [Layout.oStream]; omega)

/-- What the sponge functions' calls need of the state `s`, with `scratch` at `S`. -/
structure KS (s : State) (S : Addr) : Prop where
  x19 : s.gpr .x19 = S
  sp64 : 64 ≤ s.sp.toNat
  kst : (stk s).Disjoint (stR S)
  kwk : (stk s).Disjoint (wkR S)
  cov : Covers [stR S, wkR S] s.wr
  kbf : (stk s).Disjoint (bfR S)
  cbf : Covers [bfR S] s.wr

theorem KS.kept {s s' : State} {S : Addr} {rs : List Region} (h : KS s S) (hk : Kept rs s s') : KS s' S :=
  ⟨by rw [hk.cs .x19 (by decide) (by decide), h.x19], by rw [hk.sp]; exact h.sp64,
    by rw [show stk s' = stk s by simp only [stk, hk.sp]]; exact h.kst,
    by rw [show stk s' = stk s by simp only [stk, hk.sp]]; exact h.kwk, by rw [hk.wr]; exact h.cov,
    by rw [show stk s' = stk s by simp only [stk, hk.sp]]; exact h.kbf, by rw [hk.wr]; exact h.cbf⟩

theorem KS.keep {s s' : State} {S : Addr} {rs : List Reg} (h : KS s S) (hk : Keep rs s s')
    (h19 : Reg.x19 ∉ rs) : KS s' S :=
  ⟨by rw [hk.gpr .x19 h19, h.x19], by rw [hk.sp]; exact h.sp64,
    by rw [show stk s' = stk s by simp only [stk, hk.sp]]; exact h.kst,
    by rw [show stk s' = stk s by simp only [stk, hk.sp]]; exact h.kwk, by rw [hk.wr]; exact h.cov,
    by rw [show stk s' = stk s by simp only [stk, hk.sp]]; exact h.kbf, by rw [hk.wr]; exact h.cbf⟩

theorem toNat_136 : (BitVec.ofNat 64 136).toNat = 136 := rfl

theorem rate136 : (136 : Nat) ∈ rates := by simp [rates]

/-- A piece the sponge reads, at `s`. -/
structure PieceIn (s : State) (S : Addr) (a : Addr) (l : Nat) : Prop where
  dst : Region.Disjoint ⟨a, l⟩ (stR S)
  dwk : Region.Disjoint ⟨a, l⟩ (wkR S)
  stk : (stk s).Disjoint ⟨a, l⟩
  cov : Covers [⟨a, l⟩] (s.rd ++ s.wr)

/-- A call of `vg_keccak_absorb_scratch`: the `l` bytes at `src` absorbed
from the position `pos`. -/
theorem kabs_ok (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {src len pos : Arg}
    (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret) (hlr : len ≠ .ret)
    {s : State} {S : Addr} (H : KS s S) {msg : List Byte} (hr : Repr s.mem (at' S Layout.oStream) 136 msg)
    (hq : (argVal s pos).toNat = msg.length % 136)
    (hpc : PieceIn s S (argVal s src) (argVal s len).toNat) :
    WP isa (Shake.kabs f src len pos) s fun s' => Kept [stR S, wkR S, below s.sp 64] s s' ∧
      Repr s'.mem (at' S Layout.oStream) 136 (msg ++ bytesAt s.mem (argVal s src) (argVal s len).toNat) ∧
      (s'.gpr .x0).toNat = (msg.length + (argVal s len).toNat) % 136 := by
  unfold Shake.kabs Shake.callA
  simp only [hv]
  refine WP.seq ?_
  refine argMov_ok (d := .x2) hp fun s₁ o₁ e₁ =>
    argMov_ok (d := .x0) (a := .scr Layout.oStream) (show Layout.oStream < 4096 by decide) fun s₂ o₂ e₂ =>
    argMov_ok (d := .x1) (a := .imm 136) (show 136 < 2 ^ 64 by decide) fun s₃ o₃ e₃ =>
    argMov_ok (d := .x3) hs fun s₄ o₄ e₄ => argMov_ok (d := .x4) hl fun s₅ o₅ e₅ =>
    argMov_ok (d := .x5) (a := .scr (Layout.oStream + 200)) (show Layout.oStream + 200 < 4096 by decide)
      fun s₆ o₆ e₆ => wp_nil ?_
  have O := ((((o₁.trans o₂).trans o₃).trans o₄).trans o₅).trans o₆
  have v₂ : argVal s₁ (.scr Layout.oStream) = at' S Layout.oStream := by
    simp only [argVal, o₁.get .x19 (by simp), H.x19]
  have v₆ : argVal s₅ (.scr (Layout.oStream + 200)) = at' S (Layout.oStream + 200) := by
    simp only [argVal, o₅.get .x19 (by simp), o₄.get .x19 (by simp), o₃.get .x19 (by simp), o₂.get .x19 (by simp),
      o₁.get .x19 (by simp), H.x19]
  have v₄ : argVal s₃ src = argVal s src :=
    argVal_of_only ((o₁.trans o₂).trans o₃) hs (by decide) (by decide) hsr
  have v₅ : argVal s₄ len = argVal s len :=
    argVal_of_only (((o₁.trans o₂).trans o₃).trans o₄) hl (by decide) (by decide) hlr
  have k₆ := O.keep
  refine absorb_callWith v (st := at' S Layout.oStream) (dt := argVal s src) (sc := at' S (Layout.oStream + 200))
    (rate := 136) (pos := msg.length % 136) (len := (argVal s len).toNat)
    (by rw [o₆.get .x0, o₅.get .x0, o₄.get .x0, o₃.get .x0, e₂, v₂])
    (by rw [o₆.get .x1, o₅.get .x1, o₄.get .x1, e₃]; rfl)
    (by rw [o₆.get .x2, o₅.get .x2, o₄.get .x2, o₃.get .x2, o₂.get .x2, e₁, hq])
    (by rw [o₆.get .x3, o₅.get .x3, e₄, v₄])
    (by rw [o₆.get .x4, e₅, v₅])
    (by rw [e₆, v₆]) rate136 (Nat.mod_lt _ (by decide)) (st_wk S) hpc.dst hpc.dwk
    (by rw [k₆.sp]; exact H.sp64) (by rw [show stk s₆ = stk s by simp only [stk, k₆.sp]]; exact H.kst)
    (by rw [show stk s₆ = stk s by simp only [stk, k₆.sp]]; exact hpc.stk)
    (by rw [show stk s₆ = stk s by simp only [stk, k₆.sp]]; exact H.kwk)
    (by rw [k₆.rd, k₆.wr]; exact Covers.cons (MlKem.AArch64.Covers.head hpc.cov) (Covers.right H.cov))
    (by rw [k₆.wr]; exact H.cov) fun s' kp rp xp => ?_
  have m₆ : s₆.mem = s.mem := by rw [O.mem]
  have kk : Kept [stR S, wkR S, below s.sp 64] s s' := by
    have k0 : Kept [] s s₆ := MlKem.AArch64.Kept.of_keep k₆ m₆ (by decide)
    rw [show below s₆.sp 64 = below s.sp 64 by rw [k₆.sp]] at kp
    exact (k0.mono (by simp)).trans kp
  refine ⟨kk, ?_, ?_⟩
  · have := rp msg (by rw [m₆]; exact hr) rfl
    rwa [m₆] at this
  · rw [xp]; omega_using []

/-- A call of `vg_keccak_pad_scratch`, with SHAKE's suffix, from the position `pos`. -/
theorem kpad_ok (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {pos : Arg}
    (hp : ArgOk pos) {s : State} {S : Addr} (H : KS s S) {msg : List Byte}
    (hr : Repr s.mem (at' S Layout.oStream) 136 msg) (hq : (argVal s pos).toNat = msg.length % 136) :
    WP isa (Shake.kpad f pos) s fun s' => Kept [stR S, wkR S, below s.sp 64] s s' ∧
      stateAt s'.mem (at' S Layout.oStream) = absorb 136 (pad 136 Spec.Sha3.shakeSuffix msg) := by
  unfold Shake.kpad Shake.callA
  simp only [hv]
  refine WP.seq ?_
  refine argMov_ok (d := .x2) hp fun s₁ o₁ e₁ =>
    argMov_ok (d := .x0) (a := .scr Layout.oStream) (show Layout.oStream < 4096 by decide) fun s₂ o₂ e₂ =>
    argMov_ok (d := .x1) (a := .imm 136) (show 136 < 2 ^ 64 by decide) fun s₃ o₃ e₃ =>
    argMov_ok (d := .x3) (a := .imm 0x1f) (show 0x1f < 2 ^ 64 by decide) fun s₄ o₄ e₄ =>
    argMov_ok (d := .x4) (a := .scr (Layout.oStream + 200)) (show Layout.oStream + 200 < 4096 by decide)
      fun s₅ o₅ e₅ => wp_nil ?_
  have O := (((o₁.trans o₂).trans o₃).trans o₄).trans o₅
  have v₂ : argVal s₁ (.scr Layout.oStream) = at' S Layout.oStream := by
    simp only [argVal, o₁.get .x19 (by simp), H.x19]
  have v₅ : argVal s₄ (.scr (Layout.oStream + 200)) = at' S (Layout.oStream + 200) := by
    simp only [argVal, o₄.get .x19 (by simp), o₃.get .x19 (by simp), o₂.get .x19 (by simp),
      o₁.get .x19 (by simp), H.x19]
  have k₅ := O.keep
  refine pad_callWith v (st := at' S Layout.oStream) (sc := at' S (Layout.oStream + 200))
    (rate := 136) (pos := msg.length % 136)
    (by rw [o₅.get .x0, o₄.get .x0, o₃.get .x0, e₂, v₂])
    (by rw [o₅.get .x1, o₄.get .x1, e₃]; rfl)
    (by rw [o₅.get .x2, o₄.get .x2, o₃.get .x2, o₂.get .x2, e₁, hq])
    (by rw [e₅, v₅]) rate136 (Nat.mod_lt _ (by decide)) (st_wk S)
    (by rw [k₅.sp]; exact H.sp64) (by rw [show stk s₅ = stk s by simp only [stk, k₅.sp]]; exact H.kst)
    (by rw [show stk s₅ = stk s by simp only [stk, k₅.sp]]; exact H.kwk)
    (by rw [k₅.rd, k₅.wr]; exact Covers.right H.cov)
    (by rw [k₅.wr]; exact H.cov) fun s' kp rp => ?_
  have m₅ : s₅.mem = s.mem := by rw [O.mem]
  have kk : Kept [stR S, wkR S, below s.sp 64] s s' := by
    have k0 : Kept [] s s₅ := MlKem.AArch64.Kept.of_keep k₅ m₅ (by decide)
    rw [show below s₅.sp 64 = below s.sp 64 by rw [k₅.sp]] at kp
    exact (k0.mono (by simp)).trans kp
  refine ⟨kk, ?_⟩
  have := rp msg (by rw [m₅]; exact hr) rfl
  rw [this, o₅.get .x3, e₄]
  rfl

/-- A piece the sponge writes, at `s`. -/
structure PieceOut (s : State) (S : Addr) (a : Addr) (l : Nat) : Prop where
  dst : Region.Disjoint (stR S) ⟨a, l⟩
  dwk : Region.Disjoint ⟨a, l⟩ (wkR S)
  stk : (stk s).Disjoint ⟨a, l⟩
  cov : Covers [⟨a, l⟩] s.wr

/-! ## `hashM'` -/

/-- An argument naming a piece of memory: a callee-saved register (not
`x30`), which the calls keep, or an offset of `scratch`. -/
def PieceArg : Arg → Prop
  | .reg r => r ∈ preserved ∧ r ≠ .x30 ∧ r ∉ [.x0, .x1, .x2, .x3, .x4, .x5]
  | .scr o => o < 4096
  | _ => False

theorem PieceArg.ok {a : Arg} (h : PieceArg a) : ArgOk a := by
  cases a with
  | reg r => exact h.2.2
  | scr o => exact h
  | imm _ => exact absurd h id
  | ret => exact absurd h id

theorem PieceArg.ne {a : Arg} (h : PieceArg a) : a ≠ .ret := by
  cases a <;> first | exact absurd h id | simp

theorem argVal_kept {rs : List Region} {s s' : State} (hk : Kept rs s s') {a : Arg} (h : PieceArg a) :
    argVal s' a = argVal s a := by
  cases a with
  | reg r => exact hk.cs r h.1 h.2.1
  | scr o => simp only [argVal, hk.cs .x19 (by decide) (by decide)]
  | imm _ => exact absurd h id
  | ret => exact absurd h id

/-- What `msgHash` needs, at its entry state `s`. -/
structure TailIn (s : State) (S : Addr) : Prop where
  ks : KS s S
  hdr : PieceIn s S (at' S Layout.oHdr) 2
  ctx : PieceIn s S (s.gpr .x22) (s.gpr .x23).toNat
  msg : PieceIn s S (s.gpr .x20) (s.gpr .x21).toNat
  hdrB : Region.Disjoint ⟨at' S Layout.oHdr, 2⟩ (bfR S)
  ctxB : Region.Disjoint ⟨s.gpr .x22, (s.gpr .x23).toNat⟩ (bfR S)
  msgB : Region.Disjoint ⟨s.gpr .x20, (s.gpr .x21).toNat⟩ (bfR S)

/-- A string of `n` bytes that `hashM'` copies. -/
structure StrIn (n : Nat) (s : State) (S : Addr) (x : Arg) : Prop where
  arg : PieceArg x
  al : x.loc.2 % 8 = 0
  far : Region.Disjoint ⟨argVal s x, n⟩ (bfR S)
  cov : Covers [⟨argVal s x, n⟩] (s.rd ++ s.wr)

/-- What the hash needs, at its entry state `s`. -/
structure HashIn (n : Nat) (s : State) (S : Addr) (xs : List Arg) (dst : Arg) (len : Nat) : Prop where
  tail : TailIn s S
  strs : ∀ x ∈ xs, StrIn n s S x
  n8 : n % 8 = 0
  strsLen : n * xs.length ≤ 96
  dstA : PieceArg dst
  dstL : dst.loc.2 % 8 = 0
  dst : PieceOut s S (argVal s dst) (8 * ((len + 7) / 8))
  len : len ≤ 128

/-- The regions the calls of the sponge change, and those the hash does besides `dst`. -/
abbrev callR (s : State) (S : Addr) : List Region := [stR S, wkR S, below s.sp 64]
abbrev hashR (s : State) (S : Addr) : List Region := [stR S, wkR S, bfR S, below s.sp 64]

theorem PieceIn.kept {s s' : State} {S a : Addr} {l : Nat} {rs : List Region} (h : PieceIn s S a l)
    (hk : Kept rs s s') : PieceIn s' S a l :=
  ⟨h.dst, h.dwk, (show MlKem.AArch64.stk s' = MlKem.AArch64.stk s by simp only [MlKem.AArch64.stk, hk.sp]) ▸ h.stk,
    by rw [hk.rd, hk.wr]; exact h.cov⟩

/-- A piece's bytes, past changes to the hash's regions. -/
theorem PieceIn.bytes {s s' : State} {S a : Addr} {l : Nat} (h : PieceIn s S a l)
    (hf : Frame (callR s S) s.mem s'.mem) (hl : l ≤ 2 ^ 64) : bytesAt s'.mem a l = bytesAt s.mem a l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.dst
    · exact h.dwk
    · exact h.stk.symm) hl

theorem PieceOut.kept {s s' : State} {S a : Addr} {l : Nat} {rs : List Region} (h : PieceOut s S a l)
    (hk : Kept rs s s') : PieceOut s' S a l :=
  ⟨h.dst, h.dwk, (show MlKem.AArch64.stk s' = MlKem.AArch64.stk s by simp only [MlKem.AArch64.stk, hk.sp]) ▸ h.stk,
    by rw [hk.wr]; exact h.cov⟩

theorem kept_trans {s t u : State} {S : Addr} (h₁ : Kept (hashR s S) s t) (h₂ : Kept (hashR t S) t u) :
    Kept (hashR s S) s u := by
  have e : hashR t S = hashR s S := by simp only [hashR, h₁.sp]
  rw [e] at h₂; exact h₁.trans h₂

theorem call_trans {s t u : State} {S : Addr} (h₁ : Kept (callR s S) s t) (h₂ : Kept (callR t S) t u) :
    Kept (callR s S) s u := by
  have e : callR t S = callR s S := by simp only [callR, h₁.sp]
  rw [e] at h₂; exact h₁.trans h₂

theorem call_hash {s t : State} {S : Addr} (h : Kept (callR s S) s t) : Kept (hashR s S) s t :=
  h.mono fun r hr => by
    simp only [callR, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h <;> simp [h]

theorem bytesAt_length (m : Mem) (a : Addr) (l : Nat) : (bytesAt m a l).length = l := by simp [bytesAt]

private theorem bytesAt_split (m : Mem) (a : Addr) (k l : Nat) :
    bytesAt m a (k + l) = bytesAt m a k ++ bytesAt m (a + BitVec.ofNat 64 k) l := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, addr_add]

theorem InRegions.sub0 {rs : List Region} {a : Addr} {n m : Nat} (h : InRegions rs a n) (hk : m ≤ n) :
    InRegions rs a m := by
  have := InRegions.sub (k := 0) (n := n) (m := m) h (by omega_using [hk])
  rwa [BitVec.add_zero] at this

theorem inR {rs : List Region} {a : Addr} {n : Nat} (h : Covers [⟨a, n⟩] rs) : InRegions rs a n :=
  h _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

/-- The address an argument names, from its register and offset. -/
theorem loc_val {s : State} {a : Arg} (h : PieceArg a) :
    s.gpr a.loc.1 + BitVec.ofNat 64 a.loc.2 = argVal s a := by
  cases a with
  | reg r => exact BitVec.add_zero _
  | scr o => rfl
  | imm _ => exact absurd h id
  | ret => exact absurd h id

theorem loc_ne {a : Arg} (h : PieceArg a) : a.loc.1 ≠ .x14 ∧ a.loc.1 ≠ .x10 ∧ a.loc.2 < 4096 := by
  cases a with
  | reg r =>
    refine ⟨?_, ?_, show 0 < 4096 by decide⟩ <;> · intro e; simp only [Arg.loc] at e; subst e; exact absurd h.1 (by decide)
  | scr o => exact ⟨show Reg.x19 ≠ .x14 by decide, show Reg.x19 ≠ .x10 by decide, h⟩
  | imm _ => exact absurd h id
  | ret => exact absurd h id

/-- The copies of the strings `ys` to the buffer, the first at `n j`. -/
private theorem strs_ok {n : Nat} (h8 : n % 8 = 0) {s : State} {S : Addr} (h19 : s.gpr .x19 = S)
    (hc : Covers [bfR S] s.wr) {is : List Instr} {Q : State → Prop} :
    ∀ (ys : List Arg) (j : Nat) (st : State) (msg : List Byte), n * (j + ys.length) ≤ 96 →
      (∀ y ∈ ys, StrIn n s S y) → Kept [bfR S] s st → bytesAt st.mem (at' S Shake.oBuf) (n * j) = msg →
      (∀ st', Kept [bfR S] s st' → bytesAt st'.mem (at' S Shake.oBuf) (n * (j + ys.length)) =
          msg ++ (ys.map fun y => bytesAt s.mem (argVal s y) n).flatten → WP isa (.block is) st' Q) →
      WP isa (.block ((ys.zipIdx j).flatMap (fun (x, i) =>
        copyWords .x19 (Shake.oBuf + n * i) x.loc.1 x.loc.2 (n / 8)) ++ is)) st Q
  | [], j, st, msg, _, _, hk, hm, k => by
    simpa using k st hk (by simpa using hm)
  | y :: ys, j, st, msg, hb, hy, hk, hm, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.append_assoc]
    have Y := hy y List.mem_cons_self
    obtain ⟨w, hw⟩ : ∃ w, n = 8 * w := ⟨n / 8, by omega_using [h8]⟩
    have e8 : n / 8 = w := by omega_using [hw]
    have hb' : n * (j + 1) + n * ys.length ≤ 96 := by
      rw [← Nat.mul_add]; simp only [List.length_cons] at hb
      rw [show j + 1 + ys.length = j + (ys.length + 1) by omega_using []]; exact hb
    have hnj : n * (j + 1) = n * j + n := Nat.mul_succ _ _
    have eb : Shake.oBuf = 3216 := rfl
    have e19 : st.gpr .x19 = S := by rw [hk.cs .x19 (by decide) (by decide), h19]
    have ey : st.gpr y.loc.1 + BitVec.ofNat 64 y.loc.2 = argVal s y := by rw [loc_val Y.arg, argVal_kept hk Y.arg]
    obtain ⟨y14, _, y4⟩ := loc_ne Y.arg
    have dsub : Region.Sub ⟨S + BitVec.ofNat 64 (Shake.oBuf + n * j), n⟩ (bfR S) :=
      Offset.sub S (Nat.le_add_right _ _) (by omega_using [hb', hnj])
    refine copyWords_ok (w := n / 8) ⟨by decide, y14, ⟨Y.al, by omega_using [y4, e8, hw, hb', hnj]⟩,
      ⟨by rw [hw, Nat.mul_assoc]; omega_using [eb], by omega_using [eb, e8, hw, hb', hnj]⟩, ?_, ?_, ?_⟩
      fun st' k' f' b' => ?_
    · rw [ey, hk.rd, hk.wr, e8, ← hw]; exact inR Y.cov
    · rw [e19, hk.wr, e8, ← hw]
      exact inR (Covers.trans (Covers.of_sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, n * j, (addr_add _ _ _).symm, by simp only; omega_using [hb', hnj]⟩) hc)
    · rw [ey, e19, e8, ← hw]; exact (Y.far.sub_right dsub).symm
    · rw [e19, e8, ← hw] at f' b'
      rw [ey] at b'
      have kk : Kept [bfR S] s st' := hk.trans
        ⟨fun r hr _ => k'.gpr r (by revert r; decide), k'.sp, k'.rd, k'.wr,
          f'.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, dsub⟩,
          k'.vcs⟩
      refine strs_ok h8 h19 hc ys (j + 1) st' (msg ++ bytesAt s.mem (argVal s y) n)
        (by rw [Nat.mul_add]; exact hb') (fun z hz => hy z (List.mem_cons_of_mem _ hz)) kk ?_ fun st'' k'' b'' =>
          k st'' k'' ?_
      · rw [hnj, bytesAt_split]
        refine congr (congrArg _ ?_) ?_
        · rw [← hm]
          refine bytesAt_frame f' (fun r hr => ?_) (by omega_using [hb', hnj])
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint S (by omega_using []) (by omega_using [hb', hnj, eb]) (by omega_using [hb', hnj, eb])
        · rw [show at' S Shake.oBuf + BitVec.ofNat 64 (n * j) = S + BitVec.ofNat 64 (Shake.oBuf + n * j) from
            addr_add _ _ _, b']
          refine bytesAt_frame hk.frame (fun r hr => ?_) (by omega_using [hb', hnj])
          simp only [List.mem_singleton] at hr; subst hr
          exact Y.far
      · rw [show j + (y :: ys).length = j + 1 + ys.length by simp only [List.length_cons]; omega_using []]
        simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using b''

theorem readW_zero {m : Mem} {a : Addr} (h : ∀ i < 8, m (a + BitVec.ofNat 64 i) = 0) : m.readW a 64 = 0 := by
  simp only [Mem.readW]
  rw [Mem.read_eq_of_bytes (v := 0) fun i hi => by rw [h i hi]; apply BitVec.eq_of_toNat_eq; simp]
  rfl

/-- `zeroState`: the Keccak state zeroed. -/
theorem zeroState_ok {s : State} {S : Addr} (H : KS s S) :
    WP isa (.block Shake.zeroState) s fun s' => Kept (callR s S) s s' ∧
      s'.gpr .x10 = s.gpr .x10 ∧ stateAt s'.mem (at' S Layout.oStream) = Spec.Sha3.zero := by
  have hin : InRegions s.wr (at' S Layout.oStream) 200 :=
    MlKem.AArch64.Covers.head H.cov _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  rw [Shake.zeroState, ← List.append_nil (zeroWords .x9 0 25), List.singleton_append]
  refine MlKem.AArch64.wp_addImm (by decide) fun s₁ o₁ e₁ => ?_
  have e9 : s₁.gpr .x9 + BitVec.ofNat 64 0 = at' S Layout.oStream := by rw [e₁, H.x19, BitVec.add_zero]
  refine zeroWords_ok (t := .x9) (d := 0) (w := 25) (by decide) ⟨by decide, by decide⟩
    (by rw [e9, o₁.wr]; exact hin) fun s₂ k₂ f₂ b₂ => wp_nil ⟨?_, ?_, ?_⟩
  · rw [e9] at f₂
    have k : Keep [.x9, .x14] s s₂ := (o₁.keep.trans k₂).mono (by simp)
    refine ⟨fun r hr h30 => k.gpr r (by revert r; decide), k.sp, k.rd, k.wr, ?_, k.vcs⟩
    rw [o₁.mem] at f₂
    exact f₂.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp
  · rw [k₂.gpr .x10 (by decide), o₁.get .x10 (by simp)]
  · rw [e9] at b₂
    refine Vector.ext fun i hi => ?_
    simp only [stateAt, Spec.Sha3.zero, Vector.getElem_ofFn, Vector.getElem_replicate]
    refine readW_zero fun j hj => ?_
    have := congrArg (fun l => l.getD (8 * i + j) 0) b₂
    simp only [bytesAt_getD _ _ (show 8 * i + j < 8 * 25 by omega_using [hi, hj])] at this
    rw [addr_add, this]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (show 8 * i + j < 8 * 25 by omega_using [hi, hj])]
    rfl

/-- `M′ = 0 ‖ ctx_len ‖ ctx ‖ M`, where `msgHash` reads it. -/
def mMsg (s : State) (S : Addr) : List Byte :=
  bytesAt s.mem (at' S Layout.oHdr) 2 ++ bytesAt s.mem (s.gpr .x22) (s.gpr .x23).toNat ++
    bytesAt s.mem (s.gpr .x20) (s.gpr .x21).toNat

theorem TailIn.kept {s s' : State} {S : Addr} {rs : List Region} (h : TailIn s S) (hk : Kept rs s s') : TailIn s' S := by
  have g : ∀ r ∈ [Reg.x20, .x21, .x22, .x23], s'.gpr r = s.gpr r := fun r hr =>
    hk.cs r (by revert r; decide) (by revert r; decide)
  refine ⟨h.ks.kept hk, h.hdr.kept hk, ?_, ?_, h.hdrB, ?_, ?_⟩
  · rw [g .x22 (by decide), g .x23 (by decide)]; exact h.ctx.kept hk
  · rw [g .x20 (by decide), g .x21 (by decide)]; exact h.msg.kept hk
  · rw [g .x22 (by decide), g .x23 (by decide)]; exact h.ctxB
  · rw [g .x20 (by decide), g .x21 (by decide)]; exact h.msgB

/-- Changes to the buffer leave `M′`. -/
theorem TailIn.mMsg_eq {s s' : State} {S : Addr} (h : TailIn s S) (hk : Kept [bfR S] s s') : mMsg s' S = mMsg s S := by
  have g : ∀ r ∈ [Reg.x20, .x21, .x22, .x23], s'.gpr r = s.gpr r := fun r hr =>
    hk.cs r (by revert r; decide) (by revert r; decide)
  have b : ∀ {a : Addr} {l : Nat}, Region.Disjoint ⟨a, l⟩ (bfR S) → l ≤ 2 ^ 64 →
      bytesAt s'.mem a l = bytesAt s.mem a l := fun hd hl =>
    bytesAt_frame hk.frame (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd) hl
  rw [mMsg, mMsg, g .x22 (by decide), g .x23 (by decide), g .x20 (by decide), g .x21 (by decide),
    b h.hdrB (by decide), b h.ctxB (Nat.le_of_lt (s.gpr .x23).isLt), b h.msgB (Nat.le_of_lt (s.gpr .x21).isLt)]

/-- The store of the return address, then the state zeroed. -/
theorem entry_ok {s : State} {S : Addr} (H : KS s S) {L : Nat} (hL : L ≤ 96) :
    WP isa (.block (.str .x .x30 .x19 Shake.oLr :: Shake.zeroState)) s fun s₂ => ∃ s₁, Kept [bfR S] s s₁ ∧
      s₁.mem.readW (at' S Shake.oLr) 64 = s.gpr .x30 ∧
      bytesAt s₁.mem (at' S Shake.oBuf) L = bytesAt s.mem (at' S Shake.oBuf) L ∧ Kept (callR s₁ S) s₁ s₂ ∧
      s₂.gpr .x10 = s.gpr .x10 ∧ stateAt s₂.mem (at' S Layout.oStream) = Spec.Sha3.zero := by
  have eS : Region.Sub ⟨at' S Shake.oLr, 8⟩ (bfR S) := Offset.sub S (by simp only [Shake.oLr]; omega) (by simp only [Shake.oLr]; omega)
  refine MlKem.AArch64.wp_strx (a := at' S Shake.oLr) (by decide) (by rw [H.x19]) (inR (Covers.trans (Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, 96, (addr_add _ _ _).symm, by simp only; omega⟩) H.cbf)) fun s₁ m₁ => ?_
  have k₁ : Kept [bfR S] s s₁ := by
    refine ⟨fun r _ _ => m₁.keep.gpr r (by simp), m₁.keep.sp, m₁.keep.rd, m₁.keep.wr, ?_, m₁.keep.vcs⟩
    rw [m₁.mem]
    exact (frame_writeW64 _ _ _).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, eS⟩
  refine WP.mono (zeroState_ok (H.kept k₁)) fun s₂ ⟨k₂, x₂, z₂⟩ => ⟨s₁, k₁, ?_, ?_, k₂, ?_, z₂⟩
  · rw [m₁.mem, Mem.readW_writeW_self64]
  · rw [m₁.mem]
    refine bytesAt_frame (frame_writeW64 _ _ _) (fun r hr => ?_) (by omega_using [hL])
    simp only [List.mem_singleton] at hr; subst hr
    have eb : Shake.oBuf = 3216 := rfl
    have el : Shake.oLr = 3312 := rfl
    exact Offset.disjoint S (by omega_using [hL, eb, el]) (by omega_using [hL, eb]) (by omega_using [el])
  · rw [x₂, m₁.keep.gpr .x10 (by simp)]

/-- The buffer, as a piece of `l ≤ 96` bytes. -/
theorem KS.buf {s : State} {S : Addr} (H : KS s S) {l : Nat} (hl : l ≤ 96) : PieceIn s S (at' S Shake.oBuf) l := by
  have hs : Region.Sub ⟨at' S Shake.oBuf, l⟩ (bfR S) := Region.sub_prefix (by omega_using [hl])
  exact ⟨(bf_st S).sub_left hs, (bf_wk S).sub_left hs, H.kbf.sub_right hs,
    Covers.right (Covers.trans (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, 0, by simp, by simp only; omega_using [hl]⟩) H.cbf)⟩

/-- `msgHash`: the state of `SHAKE256(B ‖ M′)`, for the `x10` bytes `B` of the buffer. -/
theorem msgHash_ok (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {s : State} {S : Addr}
    (H : TailIn s S) {L : Nat} (hL : L ≤ 96) (h10 : s.gpr .x10 = BitVec.ofNat 64 L) :
    WP isa (Shake.msgHash f) s fun s' => (Kept (hashR s S) s s' ∧
      stateAt s'.mem (at' S Layout.oStream) = absorb 136 (pad 136 Spec.Sha3.shakeSuffix
        (bytesAt s.mem (at' S Shake.oBuf) L ++ mMsg s S))) ∧ s'.gpr .x30 = s.gpr .x30 := by
  unfold Shake.msgHash
  refine WP.seq (WP.mono (entry_ok H.ks hL) fun s₂ ⟨s₁, k₁, l₁, b₁, k₂, x₂, z₂⟩ => ?_)
  have H₁ := H.kept k₁
  rw [← H.mMsg_eq k₁]
  have hb : bytesAt s₂.mem (at' S Shake.oBuf) L = bytesAt s.mem (at' S Shake.oBuf) L := by
    rw [(H₁.ks.buf hL).bytes k₂.frame (by omega_using [hL]), b₁]
  have g19 : ∀ {t : State} {rs : List Region}, Kept rs s₁ t → t.gpr .x19 = S := fun hk =>
    by rw [hk.cs .x19 (by decide) (by decide), H₁.ks.x19]
  -- the strings
  have v10 : argVal s₂ (.reg .x10) = BitVec.ofNat 64 L := x₂.trans h10
  have n10 : (argVal s₂ (.reg .x10)).toNat = L := by
    rw [v10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hL])]
  have vb : argVal s₂ (.scr Shake.oBuf) = at' S Shake.oBuf := by simp only [argVal, g19 k₂]
  refine WP.seq (WP.mono (kabs_ok v hv (src := .scr Shake.oBuf) (len := .reg .x10) (pos := .imm 0)
    (show Shake.oBuf < 4096 by decide) (show Reg.x10 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide)
    (show 0 < 2 ^ 64 by decide) (by simp) (by simp) (H₁.ks.kept k₂) (MlKem.repr_nil z₂) rfl
    (by rw [vb, n10]; exact (H₁.ks.kept k₂).buf hL)) fun s₃ ⟨k₃, r₃, x₃⟩ => ?_)
  rw [vb, n10, hb, List.nil_append] at r₃
  rw [n10, List.length_nil, Nat.zero_add] at x₃
  have K₃ := call_trans k₂ k₃
  generalize hB : bytesAt s.mem (at' S Shake.oBuf) L = B at r₃ ⊢
  have lB : B.length = L := by rw [← hB, bytesAt_length]
  -- the header
  refine WP.seq (WP.mono (kabs_ok v hv (src := .scr Layout.oHdr) (len := .imm 2) (pos := .ret)
    (show Layout.oHdr < 4096 by decide) (show 2 < 2 ^ 64 by decide) trivial (by simp) (by simp) (H₁.ks.kept K₃) r₃
    (by show (s₃.gpr .x0).toNat = _; rw [x₃, lB])
    (by rw [show argVal s₃ (.scr Layout.oHdr) = at' S Layout.oHdr by simp only [argVal, g19 K₃]]
        exact H₁.hdr.kept K₃)) fun s₄ ⟨k₄, r₄, x₄⟩ => ?_)
  rw [show argVal s₃ (.scr Layout.oHdr) = at' S Layout.oHdr by simp only [argVal, g19 K₃],
    show (argVal s₃ (.imm 2)).toNat = 2 from rfl, H₁.hdr.bytes K₃.frame (by decide)] at r₄
  rw [show (argVal s₃ (.imm 2)).toNat = 2 from rfl] at x₄
  have K₄ := call_trans K₃ k₄
  -- `ctx`
  have e22 : s₄.gpr .x22 = s₁.gpr .x22 := K₄.cs .x22 (by decide) (by decide)
  have e23 : s₄.gpr .x23 = s₁.gpr .x23 := K₄.cs .x23 (by decide) (by decide)
  refine WP.seq (WP.mono (kabs_ok v hv (src := .reg .x22) (len := .reg .x23) (pos := .ret)
    (show Reg.x22 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide)
    (show Reg.x23 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide) trivial (by simp) (by simp) (H₁.ks.kept K₄) r₄
    (by show (s₄.gpr .x0).toNat = _; simp only [x₄, List.length_append, bytesAt_length])
    (by show PieceIn s₄ S (s₄.gpr .x22) (s₄.gpr .x23).toNat
        rw [e22, e23]; exact H₁.ctx.kept K₄)) fun s₅ ⟨k₅, r₅, x₅⟩ => ?_)
  rw [show argVal s₄ (.reg .x22) = s₁.gpr .x22 from e22, show argVal s₄ (.reg .x23) = s₁.gpr .x23 from e23,
    H₁.ctx.bytes K₄.frame (Nat.le_of_lt (s₁.gpr .x23).isLt)] at r₅
  rw [show argVal s₄ (.reg .x23) = s₁.gpr .x23 from e23] at x₅
  have K₅ := call_trans K₄ k₅
  -- `M`
  have e20 : s₅.gpr .x20 = s₁.gpr .x20 := K₅.cs .x20 (by decide) (by decide)
  have e21 : s₅.gpr .x21 = s₁.gpr .x21 := K₅.cs .x21 (by decide) (by decide)
  refine WP.seq (WP.mono (kabs_ok v hv (src := .reg .x20) (len := .reg .x21) (pos := .ret)
    (show Reg.x20 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide)
    (show Reg.x21 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide) trivial (by simp) (by simp) (H₁.ks.kept K₅) r₅
    (by show (s₅.gpr .x0).toNat = _; simp only [x₅, List.length_append, bytesAt_length])
    (by show PieceIn s₅ S (s₅.gpr .x20) (s₅.gpr .x21).toNat
        rw [e20, e21]; exact H₁.msg.kept K₅)) fun s₆ ⟨k₆, r₆, x₆⟩ => ?_)
  rw [show argVal s₅ (.reg .x20) = s₁.gpr .x20 from e20, show argVal s₅ (.reg .x21) = s₁.gpr .x21 from e21,
    H₁.msg.bytes K₅.frame (Nat.le_of_lt (s₁.gpr .x21).isLt)] at r₆
  rw [show argVal s₅ (.reg .x21) = s₁.gpr .x21 from e21] at x₆
  have K₆ := call_trans K₅ k₆
  -- the padding
  refine WP.seq (WP.mono (kpad_ok v hv (pos := .ret) trivial (H₁.ks.kept K₆) r₆
    (by show (s₆.gpr .x0).toNat = _; simp only [x₆, List.length_append, bytesAt_length])) fun s₇ ⟨k₇, z₇⟩ => ?_)
  have K₇ := call_trans K₆ k₇
  -- the return address
  have lsub : Region.Sub ⟨at' S Shake.oLr, 8⟩ (bfR S) :=
    Offset.sub S (by simp only [Shake.oLr]; omega) (by simp only [Shake.oLr]; omega)
  have l₇ : s₇.mem.readW (at' S Shake.oLr) 64 = s.gpr .x30 := by
    rw [← l₁]
    refine TreeBase.readW_frame K₇.frame fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (bf_st S).sub_left lsub
    · exact (bf_wk S).sub_left lsub
    · exact (H₁.ks.kbf.sub_right lsub).symm
  refine MlKem.AArch64.wp_ldrx (a := at' S Shake.oLr) (by decide) (by rw [g19 K₇]) (InRegions.rdwr (inR (Covers.trans
    (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, 96, (addr_add _ _ _).symm, by simp only; omega⟩) (H₁.ks.kept K₇).cbf)))
    fun s₈ o₈ e₈ => wp_nil ⟨⟨?_, ?_⟩, e₈.trans l₇⟩
  · have k₀ : Kept (hashR s S) s s₁ := k₁.mono (by simp)
    refine (kept_trans k₀ (call_hash K₇)).trans ⟨fun r _ h => o₈.gpr r (by simpa using h), o₈.sp, o₈.rd, o₈.wr, ?_, o₈.vcs⟩
    rw [o₈.mem]; exact Frame.refl _ _
  · rw [o₈.mem, z₇]
    simp only [mMsg, List.append_assoc]

/-- A call of code that keeps `x30`, from its execution. -/
theorem callKeeps {name : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun u => Q u ∧ u.gpr .x30 = s.callEntry.gpr .x30) : WP isa (.call name c) s Q := by
  obtain ⟨t, u, e, q, g⟩ := h
  have ret : isa.ret s.callEntry u = some u := by simp only [isa, VG.AArch64.ret, g, ↓reduceIte]
  exact ⟨_, u, Exec.call (call_callEntry s) e ret, q⟩

theorem entry_kept (s : State) (rs : List Region) : Kept rs s s.callEntry :=
  ⟨fun r hr h => State.callEntry_gpr s (by revert r; decide), rfl, rfl, rfl, Frame.refl _ _, fun _ _ => rfl⟩

/-- `msgHash`, called. -/
theorem msgCall_ok (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {name : String} {s : State}
    {S : Addr} (H : TailIn s S) {L : Nat} (hL : L ≤ 96) (h10 : s.gpr .x10 = BitVec.ofNat 64 L) :
    WP isa (.call name (Shake.msgHash f)) s fun s' => Kept (hashR s S) s s' ∧
      stateAt s'.mem (at' S Layout.oStream) = absorb 136 (pad 136 Spec.Sha3.shakeSuffix
        (bytesAt s.mem (at' S Shake.oBuf) L ++ mMsg s S)) := by
  have k₀ := entry_kept s [bfR S]
  refine callKeeps (WP.mono (msgHash_ok v hv (H.kept k₀) hL ((State.callEntry_gpr s (by decide)).trans h10))
    fun u ⟨⟨k, z⟩, g⟩ => ⟨⟨(entry_kept s _).trans k, ?_⟩, g⟩)
  rw [z, H.mMsg_eq k₀]; rfl

/-- The message `hashM'` hashes: the strings `xs` (`n` bytes each), then `M′`. -/
def hashMsg (n : Nat) (s : State) (S : Addr) (xs : List Arg) : List Byte :=
  (xs.map fun x => bytesAt s.mem (argVal s x) n).flatten ++ mMsg s S

/-- The strings copied and their length in `x10`. -/
theorem hashPre_ok {n : Nat} {xs : List Arg} {dst : Arg} {len : Nat} {s : State} {S : Addr}
    (H : HashIn n s S xs dst len) :
    WP isa (.block (xs.zipIdx.flatMap (fun (x, i) =>
        copyWords .x19 (Shake.oBuf + n * i) x.loc.1 x.loc.2 (n / 8)) ++ movV .x10 (n * xs.length))) s fun t =>
      Kept [bfR S] s t ∧ t.gpr .x10 = BitVec.ofNat 64 (n * xs.length) ∧
        bytesAt t.mem (at' S Shake.oBuf) (n * xs.length) =
          (xs.map fun x => bytesAt s.mem (argVal s x) n).flatten := by
  refine strs_ok H.n8 H.tail.ks.x19 H.tail.ks.cbf xs 0 s [] (by rw [Nat.zero_add]; exact H.strsLen) H.strs
    (MlKem.AArch64.Kept.refl _ _) rfl fun t kt bt => ?_
  rw [Nat.zero_add, List.nil_append] at bt
  rw [← List.append_nil (movV _ _)]
  refine movV_ok (by have := H.strsLen; omega_using [this]) fun t' o e => wp_nil ⟨kt.trans
    (MlKem.AArch64.Kept.of_keep o.keep o.mem (by decide)), e, by rw [o.mem]; exact bt⟩

/-- The copy of the output. -/
theorem hashOut_ok {dst : Arg} (hd : PieceArg dst) (h8 : dst.loc.2 % 8 = 0) {w : Nat} (hw : w ≤ 16) {s : State} {S : Addr}
    (K : KS s S) (O : PieceOut s S (argVal s dst) (8 * w)) :
    WP isa (.block (copyWords dst.loc.1 dst.loc.2 .x19 Layout.oStream w)) s fun t =>
      Kept [⟨argVal s dst, 8 * w⟩] s t ∧
        bytesAt t.mem (argVal s dst) (8 * w) = bytesAt s.mem (at' S Layout.oStream) (8 * w) := by
  obtain ⟨d14, _, d4⟩ := loc_ne hd
  have ssub : Region.Sub ⟨at' S Layout.oStream, 8 * w⟩ (stR S) := Region.sub_prefix (by omega_using [hw])
  rw [← List.append_nil (copyWords _ _ _ _ _)]
  refine copyWords_ok ⟨d14, by decide, ⟨by decide, by simp only [Layout.oStream]; omega_using [hw]⟩,
    ⟨h8, by omega_using [d4, hw]⟩, ?_, ?_, ?_⟩ fun t k f b => wp_nil ⟨?_, ?_⟩
  · rw [K.x19]
    exact InRegions.rdwr (InRegions.sub0 (MlKem.AArch64.Covers.head K.cov _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩) (by omega_using [hw]))
  · rw [loc_val hd]; exact inR O.cov
  · rw [loc_val hd, K.x19]; exact (O.dst.sub_left ssub).symm
  · rw [loc_val hd] at f
    exact ⟨fun r hr _ => k.gpr r (by revert r; decide), k.sp, k.rd, k.wr, f, k.vcs⟩
  · rw [loc_val hd, K.x19] at b; exact b

/-- The first bytes of the state are the hash. -/
theorem out_bytes {m m' : Mem} {st D : Addr} {M : List Byte} {len w : Nat} (hl : len ≤ 128) (hw : len ≤ 8 * w)
    (z : stateAt m st = absorb 136 (pad 136 Spec.Sha3.shakeSuffix M))
    (b : bytesAt m' D (8 * w) = bytesAt m st (8 * w)) : bytesAt m' D len = Spec.Sha3.shake256 M len := by
  have zf : stateAt m st = Proof.SlhDsa.finalState M := by
    rw [z, show Spec.Sha3.shakeSuffix = 0x1f from rfl, Proof.Sha3.absorb_pad (by decide) (by decide)]; rfl
  refine Proof.SlhDsa.shake256_ext (by omega_using [hl]) (bytesAt_length _ _ _) fun j hj => ?_
  have e := congrArg (fun l => l.getD j 0) b
  rw [bytesAt_getD _ _ (show j < 8 * w by omega_using [hj, hw]), bytesAt_getD _ _ (show j < 8 * w by omega_using [hj, hw])] at e
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [e, ← zf, show j = 8 * (j / 8) + j % 8 by omega_using [],
    Proof.Sha3.byteOf_eq _ (show j / 8 < 25 by omega_using [hj, hl]) (Nat.mod_lt _ (by decide))]
  simp only [stateAt, Vector.getElem_ofFn, Mem.readW]
  rw [← addr_add, ← Mem.extractLsb'_read m _ (n := 8) (Nat.mod_lt j (by decide))]
  rfl

/-- `hashM' p f xs dst len`: `SHAKE256(x₁ ‖ … ‖ M′, len)` to `dst`. -/
theorem hashM_ok (p : Spec.SlhDsa.Params) (v : Proof.Sha3.AArch64.Permutation) {f : Fns}
    (hv : f.keccak = v.callee) {xs : List Arg} {dst : Arg} {len : Nat} {s : State} {S : Addr}
    (H : HashIn p.n s S xs dst len) :
    WP isa (Shake.hashM' p f xs dst len) s fun s' =>
      Kept (hashR s S ++ [⟨argVal s dst, 8 * ((len + 7) / 8)⟩]) s s' ∧
      bytesAt s'.mem (argVal s dst) len = Spec.Sha3.shake256 (hashMsg p.n s S xs) len := by
  unfold Shake.hashM'
  refine WP.seq (WP.mono (hashPre_ok H) fun s₁ ⟨k₁, x₁, b₁⟩ => ?_)
  have H₁ := H.tail.kept k₁
  refine WP.seq (WP.mono (msgCall_ok v hv H₁ H.strsLen x₁) fun s₂ ⟨k₂, z₂⟩ => ?_)
  rw [b₁, H.tail.mMsg_eq k₁] at z₂
  have K₂ : Kept (hashR s S) s s₂ := kept_trans (k₁.mono (by simp)) k₂
  have ed : argVal s₂ dst = argVal s dst := argVal_kept K₂ H.dstA
  have hl := H.len
  refine WP.mono (hashOut_ok H.dstA H.dstL (by omega_using [hl]) (H.tail.ks.kept K₂)
    (by rw [ed]; exact H.dst.kept K₂)) fun s' ⟨k', b'⟩ => ?_
  rw [ed] at k' b'
  exact ⟨(K₂.mono fun r hr => List.mem_append_left _ hr).trans (k'.mono fun r hr => List.mem_append_right _ hr),
    out_bytes hl (by omega_using []) z₂ b'⟩

/-! ## Constant time

The moves of a call's arguments access no memory, so leak nothing; a call
of a sponge function leaks the same in two runs whose arguments agree. -/

/-- The instructions the moves of arguments are made of. -/
def moveInstr : Instr → Bool
  | .addImm .x _ _ _ | .movz .x _ _ _ | .movk .x _ _ _ | .add .x _ _ _ => true
  | _ => false

theorem moveInstr_addrs {i : Instr} (h : moveInstr i = true) (s : State) : isa.addrs i s = [] := by
  cases i <;> first | rfl | simp [moveInstr] at h

theorem movV_moves (d : Reg) (v : Nat) : (movV d v).all moveInstr = true := by
  unfold movV
  rw [List.all_cons]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, List.all_eq_true.mpr fun i hi => ?_⟩
  obtain ⟨h, _, e⟩ := List.mem_filterMap.mp hi
  split at e <;> cases e; rfl

theorem argMov_moves (d : Reg) (a : Arg) : (a.mov d).all moveInstr = true := by
  cases a with
  | reg r => rfl
  | scr o =>
    simp only [Arg.mov, lea]
    split
    · rfl
    · rw [List.all_append, movV_moves]; rfl
  | imm v => exact movV_moves d v
  | ret => rfl

/-- A block of moves leaks nothing. -/
theorem moves_ct {is : List Instr} (h : is.all moveInstr = true) {P : State → State → Prop} :
    RelCT isa P (.block is) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  exact ⟨(execBlock_rel (M := isa) (R := fun _ _ => True) (p := moveInstr)
    (fun i hi _ _ _ _ _ _ _ => ⟨trivial, by rw [moveInstr_addrs hi, moveInstr_addrs hi]⟩) is h _ _ _ _ _ _ trivial
    e₁ e₂).2, trivial⟩

/-- The moves of the arguments `as` (none `ret`, into distinct registers of
`x0`–`x5`). -/
theorem moves_ok {is : List Instr} {Q : State → Prop} :
    ∀ (as : List (Reg × Arg)) (s : State), (∀ a ∈ as, ArgOk a.2 ∧ a.2 ≠ .ret ∧ a.1 ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5]) →
      (as.map (·.1)).Nodup →
      (∀ s', Only (as.map (·.1)) s s' → (∀ a ∈ as, s'.gpr a.1 = argVal s a.2) → WP isa (.block is) s' Q) →
      WP isa (.block (as.flatMap (fun (d, a) => a.mov d) ++ is)) s Q
  | [], s, _, _, k => k s (Only.refl _ _) fun _ h => absurd h List.not_mem_nil
  | (d, a) :: as, s, h, hnd, k => by
    simp only [List.flatMap_cons, List.append_assoc]
    obtain ⟨ha, har, hd⟩ := h (d, a) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine argMov_ok (d := d) ha fun s₁ o₁ e₁ => moves_ok as s₁ (fun x hx => h x (List.mem_cons_of_mem _ hx)) hnd.2
      fun s' o' v' => k s' ((o₁.trans o').mono (by simp)) fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [o'.get _ hnd.1, e₁]
    · obtain ⟨hxa, hxr, hxd⟩ := h x (List.mem_cons_of_mem _ hx)
      rw [v' x hx]
      exact argVal_of_only o₁ hxa (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
        (fun e => by simp only [List.mem_singleton] at e; rw [← e] at hd; simp at hd) hxr

/-- What the moves of an absorb's arguments leave. -/
structure AbsArgs (s : State) (S : Addr) (src len pos : Arg) (s' : State) : Prop where
  only : Only [.x2, .x0, .x1, .x3, .x4, .x5] s s'
  x0 : s'.gpr .x0 = at' S Layout.oStream
  x1 : s'.gpr .x1 = BitVec.ofNat 64 136
  x2 : s'.gpr .x2 = argVal s pos
  x3 : s'.gpr .x3 = argVal s src
  x4 : s'.gpr .x4 = argVal s len
  x5 : s'.gpr .x5 = at' S (Layout.oStream + 200)

theorem absArgs_ok {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret)
    (hlr : len ≠ .ret) {s : State} {S : Addr} (h19 : s.gpr .x19 = S) :
    WP isa (.block (pos.mov .x2 ++ [(Reg.x0, Arg.scr Layout.oStream), (.x1, .imm 136), (.x3, src), (.x4, len),
      (.x5, .scr (Layout.oStream + 200))].flatMap fun (d, a) => a.mov d)) s (AbsArgs s S src len pos) := by
  rw [← List.append_nil (List.flatMap _ _), ← List.append_assoc]
  rw [List.append_assoc]
  refine argMov_ok (d := .x2) hp fun s₁ o₁ e₁ => moves_ok _ s₁ ?_ (by simp) fun s' o' v' => wp_nil ?_
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨show Layout.oStream < 4096 by decide, by simp, by decide⟩
    · exact ⟨show 136 < 2 ^ 64 by decide, by simp, by decide⟩
    · exact ⟨hs, hsr, by simp⟩
    · exact ⟨hl, hlr, by simp⟩
    · exact ⟨show Layout.oStream + 200 < 4096 by decide, by simp, by decide⟩
  have g19 : s₁.gpr .x19 = S := by rw [o₁.get .x19 (by simp), h19]
  refine ⟨(o₁.trans o').mono (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v' (.x0, .scr Layout.oStream) (by simp)]; simp only [argVal, g19]
  · exact v' (.x1, .imm 136) (by simp)
  · rw [o'.get .x2 (by simp), e₁]
  · rw [v' (.x3, src) (by simp)]
    exact argVal_of_only o₁ hs (by decide) (by decide) hsr
  · rw [v' (.x4, len) (by simp)]
    exact argVal_of_only o₁ hl (by decide) (by decide) hlr
  · rw [v' (.x5, .scr (Layout.oStream + 200)) (by simp)]; simp only [argVal, g19]

/-- What two runs of an absorb need: each its own setup, and the arguments agree. -/
structure AbsTwo (S : Addr) (src len pos : Arg) (a b : State) : Prop where
  ka : KS a S
  kb : KS b S
  pa : PieceIn a S (argVal a src) (argVal a len).toNat
  pb : PieceIn b S (argVal b src) (argVal b len).toNat
  qa : (argVal a pos).toNat < 136
  src : argVal a src = argVal b src
  len : argVal a len = argVal b len
  pos : argVal a pos = argVal b pos
  sp : a.sp = b.sp

theorem entry_gpr (s : State) {r : Reg} (h : r ∉ linkRegs := by decide) : s.callEntry.gpr r = s.gpr r :=
  State.callEntry_gpr s h

theorem kabs_ct (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {src len pos : Arg}
    (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret) (hlr : len ≠ .ret) {S : Addr}
    {P : State → State → Prop} (hP : ∀ a b, P a b → AbsTwo S src len pos a b) :
    RelCT isa P (Shake.kabs f src len pos) fun _ _ => True := by
  unfold Shake.kabs Shake.callA
  simp only [hv]
  refine RelCT.seq (RelCT.wpDep (moves_ct (by
      rw [List.all_append, argMov_moves]
      simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, argMov_moves, Bool.true_and]
      rfl))
    fun a b h => ⟨absArgs_ok hs hl hp hsr hlr (hP a b h).ka.x19, absArgs_ok hs hl hp hsr hlr (hP a b h).kb.x19⟩) ?_
  refine RelCT.callEx (Proof.Sha3.AArch64.Stream.Absorb.absorb_correct v) (Proof.Sha3.AArch64.Stream.Absorb.absorb_ct v)
    fun a1 b1 ⟨_, a, b, h, m₁, m₂⟩ => ?_
  obtain ⟨ka, kb, pa, pb, qa, esrc, elen, epos, esp⟩ := hP a b h
  have pre : ∀ {t t1 : State}, KS t S → PieceIn t S (argVal t src) (argVal t len).toNat → (argVal t pos).toNat < 136 →
      AbsArgs t S src len pos t1 → Proof.Sha3.absorbAArch64.pre (t1.callEntry.withRegions
        [⟨argVal t src, (argVal t len).toNat⟩] [stR S, wkR S]) := by
    intro t t1 kt pt qt mt
    have k := mt.only.keep
    have c0 : t1.callEntry.gpr .x0 = at' S Layout.oStream := (entry_gpr t1).trans mt.x0
    have c1 : t1.callEntry.gpr .x1 = BitVec.ofNat 64 136 := (entry_gpr t1).trans mt.x1
    have c2 : t1.callEntry.gpr .x2 = argVal t pos := (entry_gpr t1).trans mt.x2
    have c3 : t1.callEntry.gpr .x3 = argVal t src := (entry_gpr t1).trans mt.x3
    have c4 : t1.callEntry.gpr .x4 = argVal t len := (entry_gpr t1).trans mt.x4
    have c5 : t1.callEntry.gpr .x5 = at' S (Layout.oStream + 200) := (entry_gpr t1).trans mt.x5
    simp only [Proof.Sha3.absorbAArch64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
      State.withRegions_sp, State.callEntry_sp, c0, c1, c2, c3, c4, c5, k.sp]
    exact ⟨trivial, trivial, st_wk S, pt.dst, pt.dwk, kt.sp64, kt.kst, pt.stk, kt.kwk, rate136, by rw [toNat_136]; exact qt⟩
  have cov : ∀ {t t1 : State}, KS t S → PieceIn t S (argVal t src) (argVal t len).toNat →
      AbsArgs t S src len pos t1 → Covers ([⟨argVal t src, (argVal t len).toNat⟩] ++ [stR S, wkR S]) (t1.rd ++ t1.wr) ∧
        Covers [stR S, wkR S] t1.wr := fun kt pt mt => by
    rw [mt.only.rd, mt.only.wr]
    exact ⟨Covers.cons (MlKem.AArch64.Covers.head pt.cov) (Covers.right kt.cov), kt.cov⟩
  refine ⟨_, _, _, _, pre ka pa qa m₁, pre kb pb (by rw [← epos]; exact qa) m₂, ?_,
    (cov ka pa m₁).1, (cov ka pa m₁).2, (cov kb pb m₂).1, (cov kb pb m₂).2⟩
  simp only [Proof.Sha3.absorbAArch64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp]
  rw [entry_gpr a1, entry_gpr b1, entry_gpr a1 (r := .x1), entry_gpr b1 (r := .x1), entry_gpr a1 (r := .x2),
    entry_gpr b1 (r := .x2), entry_gpr a1 (r := .x3), entry_gpr b1 (r := .x3), entry_gpr a1 (r := .x4),
    entry_gpr b1 (r := .x4), entry_gpr a1 (r := .x5), entry_gpr b1 (r := .x5), m₁.x0, m₂.x0, m₁.x1, m₂.x1,
    m₁.x2, m₂.x2, m₁.x3, m₂.x3, m₁.x4, m₂.x4, m₁.x5, m₂.x5, m₁.only.sp, m₂.only.sp]
  exact ⟨rfl, rfl, epos, esrc, elen, rfl, esp⟩

/-- What the moves of the padding's arguments leave. -/
structure PadArgs (s : State) (S : Addr) (pos : Arg) (s' : State) : Prop where
  only : Only [.x2, .x0, .x1, .x3, .x4] s s'
  x0 : s'.gpr .x0 = at' S Layout.oStream
  x1 : s'.gpr .x1 = BitVec.ofNat 64 136
  x2 : s'.gpr .x2 = argVal s pos
  x4 : s'.gpr .x4 = at' S (Layout.oStream + 200)

theorem padArgs_ok {pos : Arg} (hp : ArgOk pos) {s : State} {S : Addr} (h19 : s.gpr .x19 = S) :
    WP isa (.block (pos.mov .x2 ++ [(Reg.x0, Arg.scr Layout.oStream), (.x1, .imm 136), (.x3, .imm 0x1f),
      (.x4, .scr (Layout.oStream + 200))].flatMap fun (d, a) => a.mov d)) s (PadArgs s S pos) := by
  rw [← List.append_nil (List.flatMap _ _), ← List.append_assoc, List.append_assoc]
  refine argMov_ok (d := .x2) hp fun s₁ o₁ e₁ => moves_ok _ s₁ ?_ (by simp) fun s' o' v' => wp_nil ?_
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨show Layout.oStream < 4096 by decide, by simp, by decide⟩
    · exact ⟨show 136 < 2 ^ 64 by decide, by simp, by decide⟩
    · exact ⟨show 0x1f < 2 ^ 64 by decide, by simp, by decide⟩
    · exact ⟨show Layout.oStream + 200 < 4096 by decide, by simp, by decide⟩
  have g19 : s₁.gpr .x19 = S := by rw [o₁.get .x19 (by simp), h19]
  refine ⟨(o₁.trans o').mono (by simp), ?_, ?_, ?_, ?_⟩
  · rw [v' (.x0, .scr Layout.oStream) (by simp)]; simp only [argVal, g19]
  · exact v' (.x1, .imm 136) (by simp)
  · rw [o'.get .x2 (by simp), e₁]
  · rw [v' (.x4, .scr (Layout.oStream + 200)) (by simp)]; simp only [argVal, g19]

theorem kpad_ct (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {pos : Arg}
    (hp : ArgOk pos) {S : Addr} {P : State → State → Prop}
    (hP : ∀ a b, P a b → KS a S ∧ KS b S ∧ (argVal a pos).toNat < 136 ∧ argVal a pos = argVal b pos ∧ a.sp = b.sp) :
    RelCT isa P (Shake.kpad f pos) fun _ _ => True := by
  unfold Shake.kpad Shake.callA
  simp only [hv]
  refine RelCT.seq (RelCT.wpDep (moves_ct (by
      rw [List.all_append, argMov_moves]
      simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, argMov_moves, Bool.true_and]
      rfl))
    fun a b h => ⟨padArgs_ok hp (hP a b h).1.x19, padArgs_ok hp (hP a b h).2.1.x19⟩) ?_
  refine RelCT.callEx (Proof.Sha3.AArch64.Stream.Pad.pad_correct v) (Proof.Sha3.AArch64.Stream.Pad.pad_ct v)
    fun a1 b1 ⟨_, a, b, h, m₁, m₂⟩ => ?_
  obtain ⟨ka, kb, qa, epos, esp⟩ := hP a b h
  have pre : ∀ {t t1 : State}, KS t S → (argVal t pos).toNat < 136 →
      PadArgs t S pos t1 → Proof.Sha3.padAArch64.pre (t1.callEntry.withRegions [] [stR S, wkR S]) := by
    intro t t1 kt qt mt
    have k := mt.only.keep
    have c0 : t1.callEntry.gpr .x0 = at' S Layout.oStream := (entry_gpr t1).trans mt.x0
    have c1 : t1.callEntry.gpr .x1 = BitVec.ofNat 64 136 := (entry_gpr t1).trans mt.x1
    have c2 : t1.callEntry.gpr .x2 = argVal t pos := (entry_gpr t1).trans mt.x2
    have c4 : t1.callEntry.gpr .x4 = at' S (Layout.oStream + 200) := (entry_gpr t1).trans mt.x4
    simp only [Proof.Sha3.padAArch64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
      State.withRegions_sp, State.callEntry_sp, c0, c1, c2, c4, k.sp]
    exact ⟨trivial, trivial, st_wk S, kt.sp64, kt.kst, kt.kwk, rate136, by rw [toNat_136]; exact qt⟩
  have cov : ∀ {t t1 : State}, KS t S → PadArgs t S pos t1 →
      Covers ([] ++ [stR S, wkR S]) (t1.rd ++ t1.wr) ∧ Covers [stR S, wkR S] t1.wr := fun kt mt => by
    rw [mt.only.rd, mt.only.wr]
    exact ⟨Covers.right kt.cov, kt.cov⟩
  refine ⟨_, _, _, _, pre ka qa m₁, pre kb (by rw [← epos]; exact qa) m₂, ?_,
    (cov ka m₁).1, (cov ka m₁).2, (cov kb m₂).1, (cov kb m₂).2⟩
  simp only [Proof.Sha3.padAArch64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp]
  rw [entry_gpr a1, entry_gpr b1, entry_gpr a1 (r := .x1), entry_gpr b1 (r := .x1), entry_gpr a1 (r := .x2),
    entry_gpr b1 (r := .x2), entry_gpr a1 (r := .x4), entry_gpr b1 (r := .x4), m₁.x0, m₂.x0, m₁.x1, m₂.x1,
    m₁.x2, m₂.x2, m₁.x4, m₂.x4, m₁.only.sp, m₂.only.sp]
  exact ⟨rfl, rfl, epos, rfl, esp⟩

/-- What two runs of `msgHash` agree on: their pointers and lengths. -/
structure TailPub (a b : State) : Prop where
  sp : a.sp = b.sp
  x20 : a.gpr .x20 = b.gpr .x20
  x21 : a.gpr .x21 = b.gpr .x21
  x22 : a.gpr .x22 = b.gpr .x22
  x23 : a.gpr .x23 = b.gpr .x23

/-- What two runs of the hash agree on: their pointers and lengths. -/
structure HashPub (a b : State) (xs : List Arg) (dst : Arg) : Prop extends TailPub a b where
  pieces : ∀ x ∈ xs, argVal a x = argVal b x
  dst : argVal a dst = argVal b dst

/-- A run of the hash from `σ`, after absorbing `L` bytes (`x0` their
number mod the rate, if `c`). -/
def HI (σ : State) (S : Addr) (L : Nat) (c : Bool) (a : State) : Prop :=
  Kept (hashR σ S) σ a ∧ (∃ msg, Repr a.mem (at' S Layout.oStream) 136 msg ∧ msg.length = L) ∧
    (c = true → (a.gpr .x0).toNat = L % 136)

/-- One absorb, in two runs from `σ₁` and `σ₂`, then `rest`. -/
theorem kabs_two (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {src len pos : Arg}
    (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret) (hlr : len ≠ .ret)
    {σ₁ σ₂ : State} {S : Addr} (K₁ : KS σ₁ S) (K₂ : KS σ₂ S) (esp : σ₁.sp = σ₂.sp) {L : Nat} {c : Bool} {l : Nat}
    (A₁ : PieceIn σ₁ S (argVal σ₁ src) l) (A₂ : PieceIn σ₂ S (argVal σ₂ src) l)
    (hsrc : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a → argVal a src = argVal σ src)
    (hlen : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a → argVal a len = BitVec.ofNat 64 l)
    (hpos : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → HI σ S L c a → argVal a pos = BitVec.ofNat 64 (L % 136))
    (hl64 : l < 2 ^ 64) (esrc : argVal σ₁ src = argVal σ₂ src) {rest : Prog isa} {Q : State → State → Prop}
    (hr : RelCT isa (fun a b => HI σ₁ S (L + l) true a ∧ HI σ₂ S (L + l) true b) rest Q) :
    RelCT isa (fun a b => HI σ₁ S L c a ∧ HI σ₂ S L c b) (.seq (Shake.kabs f src len pos) rest) Q := by
  have lt : L % 136 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have wp : ∀ {σ : State}, (σ = σ₁ ∨ σ = σ₂) → KS σ S → PieceIn σ S (argVal σ src) l → ∀ a, HI σ S L c a →
      WP isa (Shake.kabs f src len pos) a (HI σ S (L + l) true) := by
    intro σ hσ Kσ Aσ a ⟨ka, ⟨msg, rm, lm⟩, _⟩
    have h := (hlen hσ ka)
    refine WP.mono (kabs_ok v hv hs hl hp hsr hlr (Kσ.kept ka) rm (by rw [hpos hσ ⟨ka, ⟨msg, rm, lm⟩, ‹_›⟩,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, lm])
      (by rw [hsrc hσ ka, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; exact Aσ.kept ka)) fun a' ⟨k', r', x'⟩ => ?_
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64] at r' x'
    exact ⟨kept_trans ka (call_hash k'), ⟨_, r', by rw [List.length_append, bytesAt_length, lm]⟩, fun _ => by rw [x', lm]⟩
  refine TreeBase.relSeq (kabs_ct v hv hs hl hp hsr hlr (S := S) fun a b ⟨ha, hb⟩ => ?_) (wp (.inl rfl) K₁ A₁) (wp (.inr rfl) K₂ A₂) hr
  have e₁ := hsrc (.inl rfl) ha.1
  have e₂ := hsrc (.inr rfl) hb.1
  refine ⟨K₁.kept ha.1, K₂.kept hb.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁, hlen (.inl rfl) ha.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; exact A₁.kept ha.1
  · rw [e₂, hlen (.inr rfl) hb.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; exact A₂.kept hb.1
  · rw [hpos (.inl rfl) ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact Nat.mod_lt _ (by decide)
  · rw [e₁, e₂, esrc]
  · rw [hlen (.inl rfl) ha.1, hlen (.inr rfl) hb.1]
  · rw [hpos (.inl rfl) ha, hpos (.inr rfl) hb]
  · rw [ha.1.sp, hb.1.sp, esp]

/-- `msgHash` in two runs whose pointers and lengths agree. -/
theorem msgHash_ct (v : Proof.Sha3.AArch64.Permutation) {f : Fns} (hv : f.keccak = v.callee) {S : Addr} {L : Nat}
    (hL : L ≤ 96) {P : State → State → Prop}
    (hP : ∀ a b, P a b → TailIn a S ∧ TailIn b S ∧ TailPub a b ∧ a.gpr .x10 = BitVec.ofNat 64 L ∧
      b.gpr .x10 = BitVec.ofNat 64 L) :
    RelCT isa P (Shake.msgHash f) fun _ _ => True := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨H₁, H₂, Hp, x₁, x₂⟩ := hP _ _ hp
  suffices R : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Shake.msgHash f) fun _ _ => True from
    R _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  have K₁ := H₁.ks
  have K₂ := H₂.ks
  have esp := Hp.sp
  unfold Shake.msgHash
  have ent : ∀ {σ : State}, KS σ S → σ.gpr .x10 = BitVec.ofNat 64 L → ∀ a, a = σ →
      WP isa (.block (.str .x .x30 .x19 Shake.oLr :: Shake.zeroState)) a fun t =>
        HI σ S 0 false t ∧ t.gpr .x10 = BitVec.ofNat 64 L := fun {σ} K x a h => by
    subst h
    refine WP.mono (entry_ok K hL) fun t ⟨u, ku, _, _, kt, xt, zt⟩ => ⟨⟨?_, ⟨[], MlKem.repr_nil zt, rfl⟩, nofun⟩, xt.trans x⟩
    exact kept_trans (ku.mono (by simp)) (call_hash kt)
  refine TreeBase.relSeq
    (TreeBase.taintR [.x19] (fun a b ⟨ha, hb⟩ => ⟨by rw [ha, hb, esp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha, hb, K₁.x19, K₂.x19]⟩) (by taint_decide))
    (ent K₁ x₁) (ent K₂ x₂) ?_
  have pcs : ∀ {o : Nat}, o < 4096 → PieceArg (.scr o) := fun h => h
  have sA : ∀ {σ a : State} {o : Nat}, KS σ S → Kept (hashR σ S) σ a → argVal a (.scr o) = at' S o := fun K k => by
    simp only [argVal, k.cs .x19 (by decide) (by decide), K.x19]
  -- the strings, whose length is in `x10`
  have wb : ∀ {σ : State}, KS σ S → ∀ a, HI σ S 0 false a ∧ a.gpr .x10 = BitVec.ofNat 64 L →
      WP isa (Shake.kabs f (.scr Shake.oBuf) (.reg .x10) (.imm 0)) a (HI σ S L true) := by
    intro σ K a ⟨⟨ka, ⟨msg, rm, lm⟩, _⟩, xa⟩
    have n10 : (argVal a (.reg .x10)).toNat = L := by
      rw [show argVal a (.reg .x10) = _ from xa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hL])]
    refine WP.mono (kabs_ok v hv (src := .scr Shake.oBuf) (len := .reg .x10) (pos := .imm 0) (show Shake.oBuf < 4096 by decide)
      (show Reg.x10 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide) (show 0 < 2 ^ 64 by decide) (by simp) (by simp)
      (K.kept ka) rm (by rw [lm]; rfl) (by rw [sA K ka, n10]; exact (K.kept ka).buf hL)) fun a' ⟨k', r', x'⟩ => ?_
    rw [n10] at r' x'
    exact ⟨kept_trans ka (call_hash k'), ⟨_, r', by rw [List.length_append, bytesAt_length, lm, Nat.zero_add]⟩,
      fun _ => by rw [x', lm, Nat.zero_add]⟩
  refine TreeBase.relSeq (kabs_ct v hv (src := .scr Shake.oBuf) (len := .reg .x10) (pos := .imm 0) (show Shake.oBuf < 4096 by decide)
      (show Reg.x10 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide) (show 0 < 2 ^ 64 by decide) (by simp) (by simp)
      (S := S) fun a b ⟨⟨ha, xa⟩, ⟨hb, xb⟩⟩ => ?_) (wb K₁) (wb K₂) ?_
  · have na : (argVal a (.reg .x10)).toNat = L := by
      rw [show argVal a (.reg .x10) = _ from xa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hL])]
    have nb : (argVal b (.reg .x10)).toNat = L := by
      rw [show argVal b (.reg .x10) = _ from xb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hL])]
    exact ⟨K₁.kept ha.1, K₂.kept hb.1, by rw [sA K₁ ha.1, na]; exact (K₁.kept ha.1).buf hL,
      by rw [sA K₂ hb.1, nb]; exact (K₂.kept hb.1).buf hL, (show 0 < 136 by decide), by rw [sA K₁ ha.1, sA K₂ hb.1],
      xa.trans xb.symm, rfl, by rw [ha.1.sp, hb.1.sp, esp]⟩
  have hdrA : ∀ σ : State, KS σ S → argVal σ (.scr Layout.oHdr) = at' S Layout.oHdr := fun σ K => by
    simp only [argVal, K.x19]
  have hdrP : PieceArg (.scr Layout.oHdr) := show Layout.oHdr < 4096 by decide
  have hret : ∀ {L : Nat} {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → HI σ S L true a →
      argVal a .ret = BitVec.ofNat 64 (L % 136) := fun _ h => ofNat_of_toNat (h.2.2 rfl)
  -- the header
  refine kabs_two v hv (src := .scr Layout.oHdr) (len := .imm 2) (pos := .ret) hdrP.ok
    (show 2 < 2 ^ 64 by decide) trivial hdrP.ne (by simp) K₁ K₂ esp
    (by rw [hdrA σ₁ K₁]; exact H₁.hdr) (by rw [hdrA σ₂ K₂]; exact H₂.hdr) (fun _ hk' => argVal_kept hk' hdrP)
    (fun _ _ => rfl) hret (by decide) (by rw [hdrA σ₁ K₁, hdrA σ₂ K₂]) ?_
  -- `ctx`
  have hx22 : PieceArg (.reg .x22) := ⟨by decide, by decide, by decide⟩
  have hx23 : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a →
      argVal a (.reg .x23) = BitVec.ofNat 64 (σ₁.gpr .x23).toNat := fun {σ a} hσ hk' => by
    show a.gpr .x23 = _
    rw [hk'.cs .x23 (by decide) (by decide), ← ofNat_of_toNat rfl]
    rcases hσ with rfl | rfl
    · rfl
    · exact Hp.x23.symm
  refine kabs_two v hv (src := .reg .x22) (len := .reg .x23) (pos := .ret) hx22.ok (show Reg.x23 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide) trivial hx22.ne (by simp)
    K₁ K₂ esp H₁.ctx (by rw [Hp.x23]; exact H₂.ctx) (fun _ hk' => argVal_kept hk' hx22) hx23 hret
    (σ₁.gpr .x23).isLt Hp.x22 ?_
  -- `M`
  have hx20 : PieceArg (.reg .x20) := ⟨by decide, by decide, by decide⟩
  have hx21 : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kept (hashR σ S) σ a →
      argVal a (.reg .x21) = BitVec.ofNat 64 (σ₁.gpr .x21).toNat := fun {σ a} hσ hk' => by
    show a.gpr .x21 = _
    rw [hk'.cs .x21 (by decide) (by decide), ← ofNat_of_toNat rfl]
    rcases hσ with rfl | rfl
    · rfl
    · exact Hp.x21.symm
  refine kabs_two v hv (src := .reg .x20) (len := .reg .x21) (pos := .ret) hx20.ok (show Reg.x21 ∉ [Reg.x0, .x1, .x2, .x3, .x4, .x5] by decide) trivial hx20.ne (by simp)
    K₁ K₂ esp H₁.msg (by rw [Hp.x21]; exact H₂.msg) (fun _ hk' => argVal_kept hk' hx20) hx21 hret
    (σ₁.gpr .x21).isLt Hp.x20 ?_
  -- the padding and the return address
  generalize L + 2 + (σ₁.gpr .x23).toNat + (σ₁.gpr .x21).toNat = N
  have wpad : ∀ {σ : State}, KS σ S → ∀ a, HI σ S N true a →
      WP isa (Shake.kpad f .ret) a (fun a' => Kept (hashR σ S) σ a') := fun K a ⟨ka, ⟨msg, rm, lm⟩, xa⟩ =>
    WP.mono (kpad_ok v hv (pos := .ret) trivial (K.kept ka) rm (by show (a.gpr .x0).toNat = _; rw [xa rfl, lm]))
      fun a' ⟨k', _⟩ => kept_trans ka (call_hash k')
  refine TreeBase.relSeq (kpad_ct v hv (pos := .ret) trivial (S := S) fun a b ⟨ha, hb⟩ =>
      ⟨K₁.kept ha.1, K₂.kept hb.1, (by rw [hret (.inl rfl) ha, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))),
        by rw [hret (.inl rfl) ha, hret (.inr rfl) hb], by rw [ha.1.sp, hb.1.sp, esp]⟩)
    (wpad K₁) (wpad K₂) ?_
  exact TreeBase.taintR [.x19] (fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp, esp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [(K₁.kept ha).x19, (K₂.kept hb).x19]⟩) (by taint_decide)

/-- A call leaks what its body does. -/
theorem callBody_ct {name : String} {c : Prog isa} {P : State → State → Prop}
    (h : RelCT isa (fun a b => ∃ s t, P s t ∧ a = s.callEntry ∧ b = t.callEntry) c fun _ _ => True) :
    RelCT isa P (.call name c) fun _ _ => True := by
  intro s t ts tt s' t' hp es et
  cases es with
  | call cs bs rs =>
    cases et with
    | call ct bt rt =>
      have hs := Option.some.inj ((call_callEntry s).symm.trans cs)
      have ht := Option.some.inj ((call_callEntry t).symm.trans ct)
      subst hs ht
      have hb := (h _ _ _ _ _ _ ⟨s, t, hp, rfl, rfl⟩ bs bt).1
      exact ⟨by rw [hb], trivial⟩

/-- An instruction of the copies: a load to a register that is no pointer, a
store, or a constant, with the pointers in `bs`. -/
def copyInstr (bs : List Reg) : Instr → Bool
  | .ldr .x t n _ => t == .x14 && bs.contains n
  | .str .x _ n _ | .ldrq _ n _ | .strq _ n _ => bs.contains n
  | .movz .x d _ _ | .movk .x d _ _ => d == .x10
  | _ => false

/-- A block of copies leaks its pointers. -/
theorem copy_ct {is : List Instr} {bs : List Reg} (h : is.all (copyInstr bs) = true) (h14 : Reg.x14 ∉ bs)
    (h10 : Reg.x10 ∉ bs) {P : State → State → Prop} (hP : ∀ a b, P a b → ∀ r ∈ bs, a.gpr r = b.gpr r) :
    RelCT isa P (.block is) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  refine ⟨(execBlock_rel (M := isa) (R := fun a b => ∀ r ∈ bs, a.gpr r = b.gpr r) (p := copyInstr bs)
    (fun i hi a b a' b' hr ea eb => ?_) is h _ _ _ _ _ _ (hP _ _ hp) e₁ e₂).2, trivial⟩
  have g : ∀ r ∈ bs, clobbers i r = false := by
    intro r hr
    have r14 : r ≠ .x14 := fun e => h14 (e ▸ hr)
    have r10 : r ≠ .x10 := fun e => h10 (e ▸ hr)
    unfold copyInstr at hi
    split at hi <;> first
      | exact absurd hi (by decide)
      | (simp only [Bool.and_eq_true, beq_iff_eq] at hi; simp [clobbers, dstOf, hi, r14.symm]; done)
      | (simp only [beq_iff_eq] at hi; simp [clobbers, dstOf, hi, r10.symm]; done)
            | (simp [clobbers, dstOf]; done)
  refine ⟨fun r hr' => ?_, ?_⟩
  · rw [exec_gpr (g r hr') ea, exec_gpr (g r hr') eb, hr r hr']
  · unfold copyInstr at hi
    split at hi <;> first
      | exact absurd hi (by decide)
      | rfl
      | (simp only [Bool.and_eq_true, List.contains_iff_mem] at hi; simp only [addrs, hr _ hi.2])
      | (simp only [List.contains_iff_mem] at hi; simp only [addrs, hr _ hi])

theorem copyWords_go_all {bs : List Reg} {t sr : Reg} (ht : t ∈ bs) (hs : sr ∈ bs) (d₂ d₁ : Nat) :
    ∀ m i, (copyWords.go t d₂ sr d₁ m i).all (copyInstr bs) = true := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro i
  match m, ih with
  | 0, _ => rw [copyWords.go]; rfl
  | 1, _ => rw [copyWords.go]; simp [copyInstr, ht, hs]
  | m + 2, ih =>
    rw [copyWords.go]
    split
    · rw [List.all_append, ih m (by omega_using []) (i + 2)]; simp [copyInstr, ht, hs]
    · rw [List.all_append, ih (m + 1) (by omega_using []) (i + 1)]; simp [copyInstr, ht, hs]

theorem movV10_all (bs : List Reg) (v : Nat) : (movV .x10 v).all (copyInstr bs) = true := by
  unfold movV
  rw [List.all_cons]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, List.all_eq_true.mpr fun i hi => ?_⟩
  obtain ⟨h, _, e⟩ := List.mem_filterMap.mp hi
  split at e <;> cases e; rfl

/-- `hashM'` in two runs whose pointers and lengths agree. -/
theorem hashM_ct (p : Spec.SlhDsa.Params) (v : Proof.Sha3.AArch64.Permutation) {f : Fns}
    (hv : f.keccak = v.callee) {xs : List Arg} {dst : Arg} {len : Nat} {S : Addr} {P : State → State → Prop}
    (hP : ∀ a b, P a b → HashIn p.n a S xs dst len ∧ HashIn p.n b S xs dst len ∧ HashPub a b xs dst) :
    RelCT isa P (Shake.hashM' p f xs dst len) fun _ _ => True := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨H₁, H₂, Hp⟩ := hP _ _ hp
  suffices R : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Shake.hashM' p f xs dst len) fun _ _ => True from
    R _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  have K₁ := H₁.tail.ks
  have K₂ := H₂.tail.ks
  have loc : ∀ {x : Arg}, PieceArg x → argVal σ₁ x = argVal σ₂ x → σ₁.gpr x.loc.1 = σ₂.gpr x.loc.1 := fun {x} hx e => by
    rw [← loc_val hx, ← loc_val hx] at e
    exact (BitVec.add_left_inj _).mp e
  unfold Shake.hashM'
  refine TreeBase.relSeq (copy_ct (bs := .x19 :: xs.map fun x => x.loc.1) ?_ ?_ ?_ fun a b ⟨ha, hb⟩ r hr => ?_)
    (fun a h => by subst h; exact hashPre_ok H₁) (fun b h => by subst h; exact hashPre_ok H₂) ?_
  · rw [List.all_append, movV10_all, Bool.and_true, List.all_flatMap, List.all_eq_true]
    intro ⟨x, i⟩ hx
    exact copyWords_go_all (t := .x19) (sr := x.loc.1) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x : Arg => x.loc.1) (List.fst_mem_of_mem_zipIdx hx))) _ _ _ _
  · intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp h; exact (loc_ne (H₁.strs x hx).arg).1 e
  · intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp h; exact (loc_ne (H₁.strs x hx).arg).2.1 e
  · subst ha hb
    rcases List.mem_cons.mp hr with rfl | h
    · rw [K₁.x19, K₂.x19]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact loc (H₁.strs x hx).arg (Hp.pieces x hx)
  have wc : ∀ {σ : State}, HashIn p.n σ S xs dst len → ∀ a, (Kept [bfR S] σ a ∧ a.gpr .x10 = BitVec.ofNat 64 (p.n * xs.length) ∧
      bytesAt a.mem (at' S Shake.oBuf) (p.n * xs.length) =
        (xs.map fun x => bytesAt σ.mem (argVal σ x) p.n).flatten) →
      WP isa (.call "vg_slhdsa_shake_msg_shared" (Shake.msgHash f)) a fun t => Kept (hashR σ S) σ t := fun H a ⟨k, x, _⟩ =>
    WP.mono (msgCall_ok v hv (H.tail.kept k) H.strsLen x) fun t ⟨k', _⟩ => kept_trans (k.mono (by simp)) k'
  refine TreeBase.relSeq (callBody_ct (msgHash_ct v hv (S := S) H₁.strsLen fun a b ⟨s, t, ⟨⟨ks, xs, _⟩, ⟨kt, xt, _⟩⟩, ha, hb⟩ => ?_))
    (wc H₁) (wc H₂) ?_
  · subst ha hb
    have k₁ := ks.trans (entry_kept s _)
    have k₂ := kt.trans (entry_kept t _)
    have g : ∀ r ∈ [Reg.x20, .x21, .x22, .x23], σ₁.gpr r = σ₂.gpr r → s.callEntry.gpr r = t.callEntry.gpr r :=
      fun r hr e => by
        have hp : r ∈ preserved ∧ r ≠ .x30 := by clear e; revert r; decide
        rw [k₁.cs r hp.1 hp.2, k₂.cs r hp.1 hp.2, e]
    exact ⟨H₁.tail.kept k₁, H₂.tail.kept k₂,
      ⟨by rw [k₁.sp, k₂.sp, Hp.sp], g _ (by decide) Hp.x20, g _ (by decide) Hp.x21, g _ (by decide) Hp.x22,
        g _ (by decide) Hp.x23⟩, (State.callEntry_gpr s (by decide)).trans xs, (State.callEntry_gpr t (by decide)).trans xt⟩
  · refine copy_ct (bs := [dst.loc.1, .x19]) (copyWords_go_all (by simp) (by simp) _ _ _ _) ?_ ?_ fun a b ⟨ha, hb⟩ r hr => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(loc_ne H₁.dstA).1.symm, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(loc_ne H₁.dstA).2.1.symm, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have e := Hp.dst
        rw [← argVal_kept ha H₁.dstA, ← argVal_kept hb H₁.dstA, ← loc_val H₁.dstA, ← loc_val H₁.dstA] at e
        exact (BitVec.add_left_inj _).mp e
      · rw [(K₁.kept ha).x19, (K₂.kept hb).x19]

end VG.Proof.SlhDsa.AArch64
