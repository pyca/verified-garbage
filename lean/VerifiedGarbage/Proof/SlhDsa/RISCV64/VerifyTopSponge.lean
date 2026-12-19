module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake
public import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.CallsCT
public import VerifiedGarbage.Proof.Framework.RISCV64.RelBlock
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on RISC-V: the hashes of `M′` through the sponge

`Shake.hashM' p xs dst len` (`Impl/SlhDsa/RISCV64/Shake.lean`) zeroes the
Keccak state at `oStream`, absorbs the strings `xs` of `n` bytes each, then
`M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (its header at `oHdr`, `ctx` and its length in
`s5` and `s6`, `M` and its length in `s3` and `s4`), pads and squeezes `len`
bytes to `dst` (`hashM_ok`): `SHAKE256(x₁ ‖ … ‖ M′, len)`, as on AArch64
(`Proof/SlhDsa/AArch64/TopHash.lean`), through the calls of
`vg_keccak_absorb`, `_pad` and `_squeeze` (`Proof/Sha3/RISCV64/Stream`). It
changes only the Keccak state, `dst` and the 1168 bytes below the stack
pointer (the sponge functions' frames), and registers that are not
callee-saved. In two runs whose pointers and lengths agree, it leaks the
same (`hashM_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sponge

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.Sha3 (bytesAt Repr stateAt absorb pad squeezeFrom rates)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (Arg)
open VG.Proof.Sha3.RISCV64.Stream (AbsorbArgs PadArgs SqueezeArgs absorb_call pad_call squeeze_call)

/-! ## Arguments -/

/-- The value an argument gives its register, in `s`. -/
def argVal (s : State) : Arg → BitVec 64
  | .reg r => s.gpr r
  | .scr o => s.gpr .s2 + BitVec.ofNat 64 o
  | .imm v => BitVec.ofNat 64 v
  | .ret => s.gpr .a0

/-- The registers the moves of a call's arguments set. -/
abbrev argDst : List Reg := [.a0, .a1, .a2, .a3, .a4]

/-- An argument the moves of a call can set: a register none of them
writes, an offset or an immediate that fits. -/
def ArgOk : Arg → Prop
  | .reg r => r ∉ argDst
  | .scr o => o < 2 ^ 31
  | .imm v => v < 2 ^ 31
  | .ret => True

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem argMov_ok {d : Reg} (hd : d ∈ argDst) {a : Arg} (ha : ArgOk a)
    (k : ∀ s', Only [d] s s' → s'.gpr d = argVal s a → WP isa (.block is) s' Q) :
    WP isa (.block (a.mov d ++ is)) s Q := by
  cases a with
  | reg r => exact wp_mv fun s' u => k s' (upd_only u) u.gpr
  | scr o => exact lea_ok (.inr (by rintro rfl; revert hd; decide)) ha k
  | imm v => exact movV_ok ha k
  | ret => exact wp_mv fun s' u => k s' (upd_only u) u.gpr

theorem argVal_of_only {rs : List Reg} {s s' : State} (h : Only rs s s') {a : Arg} (ha : ArgOk a)
    (hr : ∀ r ∈ rs, r ∈ argDst) (hret : a ≠ .ret) : argVal s' a = argVal s a := by
  cases a with
  | reg r => exact h.gpr r fun hm => ha (hr r hm)
  | scr o => simp only [argVal, h.gpr .s2 fun hm => absurd (hr _ hm) (by decide)]
  | imm v => rfl
  | ret => exact absurd rfl hret

end

/-! ## The sponge's state and what the calls keep -/

/-- The Keccak state, in `scratch` at `S`. -/
abbrev stR (S : Addr) : Region := ⟨at' S Layout.oStream, 200⟩

/-- What the sponge functions' calls need of the state `s`, with `scratch` at `S`. -/
structure SS (s : State) (S : Addr) : Prop where
  s2 : s.gpr .s2 = S
  fit : S.toNat + 65536 ≤ 2 ^ 64
  al8 : S.toNat % 8 = 0
  al : s.sp.toNat % 16 = 0
  sp : 1168 ≤ s.sp.toNat
  kst : (below s.sp 1168).Disjoint (stR S)
  cov : Covers [stR S] s.wr

/-- `s'` is `s` but for the regions `rs` and registers that are not callee-saved. -/
structure Kp (rs : List Region) (s s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  cs : ∀ r ∈ preserved, s'.gpr r = s.gpr r
  frame : Frame rs s.mem s'.mem

theorem Kp.trans {rs : List Region} {s t u : State} (h₁ : Kp rs s t) (h₂ : Kp rs t u) : Kp rs s u :=
  ⟨by rw [h₂.rd, h₁.rd], by rw [h₂.wr, h₁.wr], by rw [h₂.sp, h₁.sp], fun r hr => by rw [h₂.cs r hr, h₁.cs r hr],
    h₁.frame.trans h₂.frame⟩

theorem Kp.mono {rs rs' : List Region} {s t : State} (h : Kp rs s t) (hs : ∀ r ∈ rs, r ∈ rs') : Kp rs' s t :=
  ⟨h.rd, h.wr, h.sp, h.cs, h.frame.mono hs⟩

theorem Kp.of_only {rs : List Reg} {s t : State} (h : Only rs s t) (hr : ∀ r ∈ preserved, r ∉ rs) : Kp [] s t :=
  ⟨h.rd, h.wr, h.sp, fun r hm => h.gpr r (hr r hm), by rw [h.mem]; exact Frame.refl _ _⟩

/-- The regions the hash changes but its output. -/
abbrev hashR (s : State) (S : Addr) : List Region := [stR S, below s.sp 1168]

theorem SS.kept {s s' : State} {S : Addr} {rs : List Region} (h : SS s S) (hk : Kp rs s s') : SS s' S :=
  ⟨by rw [hk.cs .s2 (by decide), h.s2], h.fit, h.al8, by rw [hk.sp]; exact h.al, by rw [hk.sp]; exact h.sp,
    by rw [hk.sp]; exact h.kst, by rw [hk.wr]; exact h.cov⟩

/-- A piece the sponge reads, at `s`. -/
structure PieceIn (s : State) (S : Addr) (a : Addr) (l : Nat) : Prop where
  dst : Region.Disjoint ⟨a, l⟩ (stR S)
  stk : (below s.sp 1168).Disjoint ⟨a, l⟩
  cov : Covers [⟨a, l⟩] (s.rd ++ s.wr)

/-- A piece the sponge writes, at `s`. -/
structure PieceOut (s : State) (S : Addr) (a : Addr) (l : Nat) : Prop where
  dst : Region.Disjoint (stR S) ⟨a, l⟩
  stk : (below s.sp 1168).Disjoint ⟨a, l⟩
  cov : Covers [⟨a, l⟩] s.wr

theorem PieceIn.kept {s s' : State} {S a : Addr} {l : Nat} {rs : List Region} (h : PieceIn s S a l)
    (hk : Kp rs s s') : PieceIn s' S a l :=
  ⟨h.dst, by rw [hk.sp]; exact h.stk, by rw [hk.rd, hk.wr]; exact h.cov⟩

theorem PieceOut.kept {s s' : State} {S a : Addr} {l : Nat} {rs : List Region} (h : PieceOut s S a l)
    (hk : Kp rs s s') : PieceOut s' S a l :=
  ⟨h.dst, by rw [hk.sp]; exact h.stk, by rw [hk.wr]; exact h.cov⟩

/-- A piece's bytes, past changes to the hash's regions. -/
theorem PieceIn.bytes {s s' : State} {S a : Addr} {l : Nat} (h : PieceIn s S a l)
    (hf : Frame (hashR s S) s.mem s'.mem) (hl : l ≤ 2 ^ 64) : bytesAt s'.mem a l = bytesAt s.mem a l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.dst
    · exact h.stk.symm) hl

theorem kp_trans {s t u : State} {S : Addr} (h₁ : Kp (hashR s S) s t) (h₂ : Kp (hashR t S) t u) :
    Kp (hashR s S) s u := by
  have e : hashR t S = hashR s S := by simp only [hashR, h₁.sp]
  rw [e] at h₂; exact h₁.trans h₂

theorem rate136 : (136 : Nat) ∈ rates := by simp [rates]

theorem moves_preserved : ∀ r ∈ preserved, r ∉ ([.a2, .a0, .a1, .a3, .a4] : List Reg) := by decide

/-! ## The calls of the sponge functions -/

/-- A call of `vg_keccak_absorb`: the `l` bytes at `src` absorbed from the
position `pos`. -/
theorem kabs_ok {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret)
    (hlr : len ≠ .ret) {s : State} {S : Addr} (H : SS s S) {msg : List Byte}
    (hr : Repr s.mem (at' S Layout.oStream) 136 msg) (hq : (argVal s pos).toNat = msg.length % 136)
    (hpc : PieceIn s S (argVal s src) (argVal s len).toNat) :
    WP isa (Shake.kabs src len pos) s fun s' => Kp (hashR s S) s s' ∧
      Repr s'.mem (at' S Layout.oStream) 136 (msg ++ bytesAt s.mem (argVal s src) (argVal s len).toNat) ∧
      (s'.gpr .a0).toNat = (msg.length + (argVal s len).toNat) % 136 := by
  unfold Shake.kabs Shake.callA
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine WP.seq ?_
  rw [← List.append_nil (Arg.mov .a4 len)]
  refine argMov_ok (d := .a2) (by decide) hp fun s₁ o₁ e₁ =>
    argMov_ok (d := .a0) (a := .scr Layout.oStream) (by decide) (show Layout.oStream < 2 ^ 31 by decide)
      fun s₂ o₂ e₂ =>
    argMov_ok (d := .a1) (a := .imm 136) (by decide) (show 136 < 2 ^ 31 by decide) fun s₃ o₃ e₃ =>
    argMov_ok (d := .a3) (by decide) hs fun s₄ o₄ e₄ => argMov_ok (d := .a4) (by decide) hl fun s₅ o₅ e₅ =>
      WP.block_nil ?_
  have O : Only [.a2, .a0, .a1, .a3, .a4] s s₅ := ((((o₁.trans o₂).trans o₃).trans o₄).trans o₅).mono (by simp)
  have v₂ : argVal s₁ (.scr Layout.oStream) = at' S Layout.oStream := by
    show s₁.gpr .s2 + _ = _
    rw [o₁.get .s2 (by decide), H.s2]
  have v₄ : argVal s₃ src = argVal s src :=
    argVal_of_only (((o₁.trans o₂).trans o₃).mono (by simp) : Only [.a2, .a0, .a1] s s₃) hs (by decide) hsr
  have v₅ : argVal s₄ len = argVal s len :=
    argVal_of_only ((((o₁.trans o₂).trans o₃).trans o₄).mono (by simp) : Only [.a2, .a0, .a1, .a3] s s₄) hl
      (by decide) hlr
  have hpos : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  have A : AbsorbArgs s₅ (at' S Layout.oStream) (argVal s src) 136 (msg.length % 136) (argVal s len).toNat :=
    ⟨by rw [o₅.get .a0 (by decide), o₄.get .a0 (by decide), o₃.get .a0 (by decide), e₂, v₂],
      by rw [o₅.get .a1 (by decide), o₄.get .a1 (by decide), e₃]; rfl,
      by rw [o₅.get .a2 (by decide), o₄.get .a2 (by decide), o₃.get .a2 (by decide), o₂.get .a2 (by decide), e₁]
         exact BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := msg.length % 136) (by omega_using [hpos])]),
      by rw [o₅.get .a3 (by decide), e₄, v₄],
      by rw [e₅, v₅]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]),
      rate136, hpos, BitVec.isLt _, by rw [O.sp]; exact H.al, by rw [O.sp]; exact H.sp, hpc.dst,
      by rw [O.sp]; exact H.kst, by rw [O.sp]; exact hpc.stk⟩
  refine absorb_call A (by rw [O.rd, O.wr]; exact Covers.cons hpc.cov (Covers.right H.cov)) (by rw [O.wr]; exact H.cov)
    fun s' hrd hwr hsp hcs hf hrep hpos' => ⟨⟨by rw [hrd, O.rd], by rw [hwr, O.wr], by rw [hsp, O.sp],
      fun r hr => by rw [hcs r hr, O.get r (moves_preserved r hr)], by rw [O.sp, O.mem] at hf; exact hf⟩, ?_, ?_⟩
  · have := hrep msg (by rw [O.mem]; exact hr) rfl
    rwa [O.mem] at this
  · rw [hpos', Nat.mod_add_mod]

/-- A call of `vg_keccak_pad`, with SHAKE's suffix, from the position `pos`. -/
theorem kpad_ok {pos : Arg} (hp : ArgOk pos) {s : State} {S : Addr} (H : SS s S) {msg : List Byte}
    (hr : Repr s.mem (at' S Layout.oStream) 136 msg) (hq : (argVal s pos).toNat = msg.length % 136) :
    WP isa (Shake.kpad pos) s fun s' => Kp (hashR s S) s s' ∧
      stateAt s'.mem (at' S Layout.oStream) = absorb 136 (pad 136 Spec.Sha3.shakeSuffix msg) := by
  unfold Shake.kpad Shake.callA
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine WP.seq ?_
  rw [← List.append_nil (Arg.mov .a3 (.imm 0x1f))]
  refine argMov_ok (d := .a2) (by decide) hp fun s₁ o₁ e₁ =>
    argMov_ok (d := .a0) (a := .scr Layout.oStream) (by decide) (show Layout.oStream < 2 ^ 31 by decide)
      fun s₂ o₂ e₂ =>
    argMov_ok (d := .a1) (a := .imm 136) (by decide) (show 136 < 2 ^ 31 by decide) fun s₃ o₃ e₃ =>
    argMov_ok (d := .a3) (a := .imm 0x1f) (by decide) (show 0x1f < 2 ^ 31 by decide) fun s₄ o₄ e₄ =>
      WP.block_nil ?_
  have O : Only [.a2, .a0, .a1, .a3, .a4] s s₄ := (((o₁.trans o₂).trans o₃).trans o₄).mono (by simp)
  have v₂ : argVal s₁ (.scr Layout.oStream) = at' S Layout.oStream := by
    show s₁.gpr .s2 + _ = _
    rw [o₁.get .s2 (by decide), H.s2]
  have hpos : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  have A : PadArgs s₄ (at' S Layout.oStream) 136 (msg.length % 136) :=
    ⟨by rw [o₄.get .a0 (by decide), o₃.get .a0 (by decide), e₂, v₂],
      by rw [o₄.get .a1 (by decide), e₃]; rfl,
      by rw [o₄.get .a2 (by decide), o₃.get .a2 (by decide), o₂.get .a2 (by decide), e₁]
         exact BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := msg.length % 136) (by omega_using [hpos])]),
      rate136, hpos, by rw [O.sp]; exact H.al, by rw [O.sp]; exact H.sp, by rw [O.sp]; exact H.kst⟩
  refine pad_call A (by rw [O.rd, O.wr]; exact Covers.right H.cov) (by rw [O.wr]; exact H.cov)
    fun s' hrd hwr hsp hcs hf hst => ⟨⟨by rw [hrd, O.rd], by rw [hwr, O.wr], by rw [hsp, O.sp],
      fun r hr => by rw [hcs r hr, O.get r (moves_preserved r hr)], by rw [O.sp, O.mem] at hf; exact hf⟩, ?_⟩
  rw [hst msg (by rw [O.mem]; exact hr) rfl, e₄]
  rfl

/-- A call of `vg_keccak_squeeze`: `len` bytes from position 0 to `dst`. -/
theorem ksqz_ok {dst : Arg} {len : Nat} (hd : ArgOk dst) (hdr : dst ≠ .ret) (hl : len < 2 ^ 31) {s : State}
    {S : Addr} (H : SS s S) (hpc : PieceOut s S (argVal s dst) len) :
    WP isa (Shake.ksqz dst len) s fun s' =>
      Kp (hashR s S ++ [⟨argVal s dst, len⟩]) s s' ∧
      bytesAt s'.mem (argVal s dst) len = squeezeFrom 136 (stateAt s.mem (at' S Layout.oStream)) 0 len := by
  unfold Shake.ksqz Shake.callA
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine WP.seq ?_
  rw [← List.append_nil (Arg.mov .a4 (.imm len))]
  refine argMov_ok (d := .a2) (a := .imm 0) (by decide) (show 0 < 2 ^ 31 by decide) fun s₁ o₁ e₁ =>
    argMov_ok (d := .a0) (a := .scr Layout.oStream) (by decide) (show Layout.oStream < 2 ^ 31 by decide)
      fun s₂ o₂ e₂ =>
    argMov_ok (d := .a1) (a := .imm 136) (by decide) (show 136 < 2 ^ 31 by decide) fun s₃ o₃ e₃ =>
    argMov_ok (d := .a3) (by decide) hd fun s₄ o₄ e₄ =>
    argMov_ok (d := .a4) (a := .imm len) (by decide) hl fun s₅ o₅ e₅ => WP.block_nil ?_
  have O : Only [.a2, .a0, .a1, .a3, .a4] s s₅ := ((((o₁.trans o₂).trans o₃).trans o₄).trans o₅).mono (by simp)
  have v₂ : argVal s₁ (.scr Layout.oStream) = at' S Layout.oStream := by
    show s₁.gpr .s2 + _ = _
    rw [o₁.get .s2 (by decide), H.s2]
  have v₄ : argVal s₃ dst = argVal s dst :=
    argVal_of_only (((o₁.trans o₂).trans o₃).mono (by simp) : Only [.a2, .a0, .a1] s s₃) hd (by decide) hdr
  have A : SqueezeArgs s₅ (at' S Layout.oStream) (argVal s dst) 136 0 len :=
    ⟨by rw [o₅.get .a0 (by decide), o₄.get .a0 (by decide), o₃.get .a0 (by decide), e₂, v₂],
      by rw [o₅.get .a1 (by decide), o₄.get .a1 (by decide), e₃]; rfl,
      by rw [o₅.get .a2 (by decide), o₄.get .a2 (by decide), o₃.get .a2 (by decide), o₂.get .a2 (by decide), e₁]; rfl,
      by rw [o₅.get .a3 (by decide), e₄, v₄], by rw [e₅]; rfl,
      rate136, by decide, by omega_using [hl], by rw [O.sp]; exact H.al, by rw [O.sp]; exact H.sp, hpc.dst,
      by rw [O.sp]; exact H.kst, by rw [O.sp]; exact hpc.stk⟩
  have hcov : Covers [stR S, ⟨argVal s dst, len⟩] s.wr := Covers.cons H.cov hpc.cov
  refine squeeze_call A (by rw [O.rd, O.wr, List.nil_append]; exact Covers.right hcov) (by rw [O.wr]; exact hcov)
    fun s' hrd hwr hsp hcs hf hb _ _ => ⟨⟨by rw [hrd, O.rd], by rw [hwr, O.wr], by rw [hsp, O.sp],
      fun r hr => by rw [hcs r hr, O.get r (moves_preserved r hr)], ?_⟩, ?_⟩
  · rw [O.sp, O.mem] at hf
    exact hf.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · rw [hb, O.mem]

/-! ## `hashM'` -/

/-- An argument naming a piece of memory: a callee-saved register, which
the calls keep, or an offset of `scratch`. -/
def PieceArg : Arg → Prop
  | .reg r => r ∈ preserved
  | .scr o => o < 2 ^ 31
  | _ => False

theorem PieceArg.ok {a : Arg} (h : PieceArg a) : ArgOk a := by
  cases a with
  | reg r =>
    have e : ∀ r : Reg, r ∈ argDst → r ∉ preserved := by decide
    exact fun hm => e r hm h
  | scr o => exact h
  | imm _ => exact absurd h id
  | ret => exact absurd h id

theorem PieceArg.ne {a : Arg} (h : PieceArg a) : a ≠ .ret := by
  cases a <;> first | exact absurd h id | simp

theorem argVal_kept {rs : List Region} {s s' : State} (hk : Kp rs s s') {a : Arg} (h : PieceArg a) :
    argVal s' a = argVal s a := by
  cases a with
  | reg r => exact hk.cs r h
  | scr o => simp only [argVal, hk.cs .s2 (by decide)]
  | imm _ => exact absurd h id
  | ret => exact absurd h id

/-- What the hash needs, at its entry state `s`. -/
structure HashIn (n : Nat) (s : State) (S : Addr) (xs : List Arg) (dst : Arg) (len : Nat) : Prop where
  ss : SS s S
  pieces : ∀ x ∈ xs, PieceArg x ∧ PieceIn s S (argVal s x) n
  piecesLen : n * xs.length < 136
  hdr : PieceIn s S (at' S Layout.oHdr) 2
  ctx : PieceIn s S (s.gpr .s5) (s.gpr .s6).toNat
  msg : PieceIn s S (s.gpr .s3) (s.gpr .s4).toNat
  dstA : PieceArg dst
  dst : PieceOut s S (argVal s dst) len
  len : len < 2 ^ 31

/-- The absorbs of the strings `ys`, the first at position `n j`. -/
theorem pieces_ok {n : Nat} (hn : n ≤ 32) {s : State} {S : Addr} {rest : Prog isa} {Q : State → Prop} :
    ∀ (ys : List Arg) (j : Nat) (st : State) (msg : List Byte), n * (j + ys.length) < 136 →
      (∀ y ∈ ys, PieceArg y ∧ PieceIn s S (argVal s y) n) → SS s S → Kp (hashR s S) s st →
      Repr st.mem (at' S Layout.oStream) 136 msg → msg.length = n * j →
      (∀ st', Kp (hashR s S) s st' →
        Repr st'.mem (at' S Layout.oStream) 136 (msg ++ (ys.map fun y => bytesAt s.mem (argVal s y) n).flatten) →
        WP isa rest st' Q) →
      WP isa ((ys.zipIdx j).foldr (fun (x, i) c => .seq (Shake.kabs x (.imm n) (.imm (n * i))) c) rest) st Q
  | [], j, st, msg, _, _, _, hk, hr, _, k => by
    simpa using k st hk (by simpa using hr)
  | y :: ys, j, st, msg, hb, hy, H, hk, hr, hl, k => by
    rw [List.zipIdx_cons, List.foldr_cons]
    obtain ⟨ya, yp⟩ := hy y List.mem_cons_self
    have Hs := H.kept hk
    have hj : n * j < 136 := by
      have := Nat.mul_le_mul_left n (show j ≤ j + (y :: ys).length by omega_using [])
      omega_using [hb, this]
    refine WP.seq (WP.mono (kabs_ok (src := y) (len := .imm n) (pos := .imm (n * j)) ya.ok
      (show n < 2 ^ 31 by omega_using [hn]) (show n * j < 2 ^ 31 by omega_using [hj]) ya.ne (by simp) Hs hr
      (by simp only [argVal, BitVec.toNat_ofNat]; omega_using [hj, hl])
      (by rw [argVal_kept hk ya]; simpa [argVal, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega_using [hn])] using
        yp.kept hk)) fun st' ⟨k', r', _⟩ => ?_)
    have hk' := kp_trans hk k'
    rw [show argVal st (.imm n) = BitVec.ofNat 64 n from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega_using [hn]), argVal_kept hk ya,
      yp.bytes hk.frame (by omega_using [hn])] at r'
    refine pieces_ok hn ys (j + 1) st' _ (by
        simp only [List.length_cons] at hb; rw [show j + 1 + ys.length = j + (ys.length + 1) by omega_using []]; exact hb)
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) H hk' r'
      (by rw [List.length_append, hl, bytesAt_length, Nat.mul_succ]) fun st'' k'' r'' => k st'' k'' ?_
    simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using r''

theorem readW_zero {m : Mem} {a : Addr} (h : ∀ i < 8, m (a + BitVec.ofNat 64 i) = 0) : m.readW a 64 = 0 := by
  simp only [Mem.readW]
  rw [Mem.read_eq_of_bytes (v := 0) fun i hi => by rw [h i hi]; apply BitVec.eq_of_toNat_eq; simp]
  rfl

/-- `zeroState`: the Keccak state zeroed. -/
theorem zeroState_ok {s : State} {S : Addr} (H : SS s S) :
    WP isa Shake.zeroState s fun s' => Kp (hashR s S) s s' ∧
      stateAt s'.mem (at' S Layout.oStream) = Spec.Sha3.zero := by
  have hin : InRegions s.wr (at' S Layout.oStream) 200 :=
    H.cov _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  have hfit := H.fit
  have eS : Layout.oStream = 1824 := rfl
  refine WP.seq (wp_addi (imm := Layout.oStream) (by decide) fun s₁ u₁ =>
    wp_addi (imm := Layout.oStream + 200) (by decide) fun s₂ u₂ => WP.block_nil ?_)
  have O₂ : Only [.t1, .t2] s s₂ := ((upd_only u₁).trans (upd_only u₂)).mono (by decide)
  refine wpLoop (I := fun m u => 0 < m ∧ m ≤ 5 ∧ Keep [.t1, .t2, .t6] s u ∧
      Frame [stR S] s.mem u.mem ∧ u.gpr .t1 = at' S (Layout.oStream + 40 * (5 - m)) ∧
      u.gpr .t2 = at' S (Layout.oStream + 200) ∧
      ∀ q < 40 * (5 - m), u.mem (at' S Layout.oStream + BitVec.ofNat 64 q) = 0)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m u ⟨hm0, hm5, K, F, h1, h2, hz⟩ => ?_) 5
    ⟨by decide, by decide, O₂.keep.mono (by decide), by rw [O₂.mem]; exact Frame.refl _ _,
      by rw [u₂.other _ (by decide), u₁.gpr, H.s2]; rfl, by rw [u₂.gpr, u₁.other _ (by decide), H.s2],
      fun q hq => absurd hq (by omega_using [])⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 5 - m := ⟨_, rfl⟩
  have hj5 : j < 5 := by omega_using [hj, hm0, hm5]
  have hT : u.gpr .t1 + BitVec.ofNat 64 0 = at' S (Layout.oStream + 40 * j) := by rw [h1, BitVec.add_zero, hj]
  refine zeroWords_ok (t := .t1) (d := 0) (w := 5) (by decide) (by decide)
    (by rw [hT]; exact al_at H.al8 (by rw [eS]; omega_using [hfit, hj5]) (by rw [eS]; omega_using []))
    (by decide) (by rw [hT, K.wr, ← at_add]; exact InRegions.sub hin (by omega_using [hj5])) fun u₁ k₁ f₁ b₁ => ?_
  refine wp_addi (imm := 40) (by decide) fun u₂ e₂ => WP.block_nil ?_
  rw [hT] at f₁ b₁
  have K' : Keep [.t1, .t2, .t6] s u₂ := ((K.trans k₁).trans (upd_only e₂).keep).mono (by decide)
  have g1 : u₂.gpr .t1 = at' S (Layout.oStream + 40 * (j + 1)) := by
    rw [e₂.gpr, k₁.gpr _ (by decide), h1, ← hj, at_add, Nat.mul_succ, Nat.add_assoc]
  have g2 : u₂.gpr .t2 = at' S (Layout.oStream + 200) := by
    rw [e₂.other _ (by decide), k₁.gpr _ (by decide), h2]
  have F' : Frame [stR S] s.mem u₂.mem := by
    rw [e₂.mem]
    exact F.trans (f₁.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega_using []) (by omega_using [hj5])⟩)
  have hz' : ∀ q < 40 * (j + 1), u₂.mem (at' S Layout.oStream + BitVec.ofNat 64 q) = 0 := fun q hq => by
    rw [e₂.mem]
    by_cases c : q < 40 * j
    · rw [at_add, byte_frame f₁ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (.inl (by omega_using [c])) (by rw [eS]; omega_using [hq, hj5])
          (by rw [eS]; omega_using [hj5]), ← at_add]
      exact hz q (by omega_using [c, hj])
    · have := congrArg (fun l => l.getD (q - 40 * j) 0) b₁
      simp only [bytesAt_getD _ _ (show q - 40 * j < 8 * 5 by omega_using [hq, c])] at this
      rw [at_add, show Layout.oStream + 40 * j + (q - 40 * j) = Layout.oStream + q by omega_using [c],
        ← at_add] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        ite_eq_left (show q - 40 * j < 8 * 5 by omega_using [hq, c])]; rfl
  have hc : (u₂.gpr .t1 != u₂.gpr .t2) = !decide (m = 1) := by
    rw [g1, g2]
    by_cases e : m = 1
    · subst e; rw [show j + 1 = 5 by omega_using [hj]]; simp
    · have := Offset.add_ofNat_ne S (a := Layout.oStream + 40 * (j + 1)) (b := Layout.oStream + 200)
        (by rw [eS]; omega_using [hj5]) (by rw [eS]; decide) (by omega_using [hj, hm0, e])
      simp [at', this, e]
  refine ⟨congrArg some hc, fun hc' => ⟨⟨K'.rd, K'.wr, K'.sp, fun r hr => K'.gpr r (by revert hr; revert r; decide),
      F'.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp⟩, ?_⟩,
    fun hc' => ⟨by omega_using [hm0], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc'
    have e1 : j + 1 = 5 := by omega_using [hj, hm]
    rw [e1] at hz'
    refine Vector.ext fun i hi => ?_
    simp only [stateAt, Spec.Sha3.zero, Vector.getElem_ofFn, Vector.getElem_replicate]
    refine readW_zero fun j' hj' => ?_
    rw [addr_add]
    exact hz' _ (by omega_using [hi, hj'])
  · have hm : m ≠ 1 := by simpa using hc'
    have e' : 5 - (m - 1) = j + 1 := by omega_using [hj, hm0, hm5, hm]
    exact ⟨by omega_using [hm0, hm], by omega_using [hm5], K', F', by rw [e', g1], g2, by rw [e']; exact hz'⟩

/-- The message `hashM'` hashes: the strings `xs` (`n` bytes each), then
`M′ = 0 ‖ ctx_len ‖ ctx ‖ M`. -/
def hashMsg (n : Nat) (s : State) (S : Addr) (xs : List Arg) : List Byte :=
  (xs.map fun x => bytesAt s.mem (argVal s x) n).flatten ++ bytesAt s.mem (at' S Layout.oHdr) 2 ++
    bytesAt s.mem (s.gpr .s5) (s.gpr .s6).toNat ++ bytesAt s.mem (s.gpr .s3) (s.gpr .s4).toNat

/-- `hashM' p xs dst len`: `SHAKE256(x₁ ‖ … ‖ M′, len)` to `dst`. -/
theorem hashM_ok (p : Spec.SlhDsa.Params) (hn : p.n ≤ 32) {xs : List Arg} {dst : Arg} {len : Nat} {s : State}
    {S : Addr} (H : HashIn p.n s S xs dst len) :
    WP isa (Shake.hashM' p xs dst len) s fun s' =>
      Kp (hashR s S ++ [⟨argVal s dst, len⟩]) s s' ∧
      bytesAt s'.mem (argVal s dst) len = Spec.Sha3.shake256 (hashMsg p.n s S xs) len := by
  unfold Shake.hashM'
  simp only []
  refine WP.seq (WP.mono (zeroState_ok H.ss) fun s₁ ⟨k₁, z₁⟩ => ?_)
  refine pieces_ok (rest := .seq _ _) hn xs 0 s₁ [] (by simpa using H.piecesLen) H.pieces H.ss k₁
    (MlKem.repr_nil z₁) rfl fun s₂ k₂ r₂ => ?_
  rw [List.nil_append] at r₂
  have L₂ : ∀ (ys : List Arg), ((ys.map fun x => bytesAt s.mem (argVal s x) p.n).flatten).length =
      p.n * ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.flatten_cons, List.length_append, bytesAt_length, ih,
        List.length_cons, Nat.mul_succ]; omega_using []
  have hk := H.piecesLen
  have g2 : ∀ {t : State} {rs : List Region}, Kp rs s t → t.gpr .s2 = S := fun hk =>
    by rw [hk.cs .s2 (by decide), H.ss.s2]
  -- the header
  refine WP.seq (WP.mono (kabs_ok (src := .scr Layout.oHdr) (len := .imm 2) (pos := .imm (p.n * xs.length))
    (show Layout.oHdr < 2 ^ 31 by decide) (show 2 < 2 ^ 31 by decide)
    (show p.n * xs.length < 2 ^ 31 by omega_using [hk]) (by simp) (by simp) (H.ss.kept k₂) r₂
    (by rw [show argVal s₂ (.imm (p.n * xs.length)) = BitVec.ofNat 64 (p.n * xs.length) from rfl, BitVec.toNat_ofNat,
      L₂, Nat.mod_eq_of_lt (show p.n * xs.length < 2 ^ 64 by omega_using [hk]), Nat.mod_eq_of_lt hk])
    (by rw [show argVal s₂ (.scr Layout.oHdr) = at' S Layout.oHdr by simp only [argVal, g2 k₂]]
        exact H.hdr.kept k₂)) fun s₃ ⟨k₃, r₃, x₃⟩ => ?_)
  rw [show argVal s₂ (.scr Layout.oHdr) = at' S Layout.oHdr by simp only [argVal, g2 k₂],
    show (argVal s₂ (.imm 2)).toNat = 2 from rfl, H.hdr.bytes k₂.frame (by decide)] at r₃
  rw [show (argVal s₂ (.imm 2)).toNat = 2 from rfl] at x₃
  have K₃ := kp_trans k₂ k₃
  -- `ctx`
  have e5 : s₃.gpr .s5 = s.gpr .s5 := K₃.cs .s5 (by decide)
  have e6 : s₃.gpr .s6 = s.gpr .s6 := K₃.cs .s6 (by decide)
  refine WP.seq (WP.mono (kabs_ok (src := .reg .s5) (len := .reg .s6) (pos := .ret)
    (show Reg.s5 ∉ argDst by decide) (show Reg.s6 ∉ argDst by decide) trivial (by simp) (by simp) (H.ss.kept K₃) r₃
    (by show (s₃.gpr .a0).toNat = _; simp only [x₃, List.length_append, bytesAt_length])
    (by show PieceIn s₃ S (s₃.gpr .s5) (s₃.gpr .s6).toNat
        rw [e5, e6]; exact H.ctx.kept K₃)) fun s₄ ⟨k₄, r₄, x₄⟩ => ?_)
  rw [show argVal s₃ (.reg .s5) = s.gpr .s5 from e5, show argVal s₃ (.reg .s6) = s.gpr .s6 from e6,
    H.ctx.bytes K₃.frame (by have := (s.gpr .s6).isLt; omega_using [this])] at r₄
  rw [show argVal s₃ (.reg .s6) = s.gpr .s6 from e6] at x₄
  have K₄ := kp_trans K₃ k₄
  -- `M`
  have e3 : s₄.gpr .s3 = s.gpr .s3 := K₄.cs .s3 (by decide)
  have e4 : s₄.gpr .s4 = s.gpr .s4 := K₄.cs .s4 (by decide)
  refine WP.seq (WP.mono (kabs_ok (src := .reg .s3) (len := .reg .s4) (pos := .ret)
    (show Reg.s3 ∉ argDst by decide) (show Reg.s4 ∉ argDst by decide) trivial (by simp) (by simp) (H.ss.kept K₄) r₄
    (by show (s₄.gpr .a0).toNat = _; simp only [x₄, List.length_append, bytesAt_length])
    (by show PieceIn s₄ S (s₄.gpr .s3) (s₄.gpr .s4).toNat
        rw [e3, e4]; exact H.msg.kept K₄)) fun s₅ ⟨k₅, r₅, x₅⟩ => ?_)
  rw [show argVal s₄ (.reg .s3) = s.gpr .s3 from e3, show argVal s₄ (.reg .s4) = s.gpr .s4 from e4,
    H.msg.bytes K₄.frame (by have := (s.gpr .s4).isLt; omega_using [this])] at r₅
  rw [show argVal s₄ (.reg .s4) = s.gpr .s4 from e4] at x₅
  have K₅ := kp_trans K₄ k₅
  -- the padding
  refine WP.seq (WP.mono (kpad_ok (pos := .ret) trivial (H.ss.kept K₅) r₅
    (by show (s₅.gpr .a0).toNat = _; simp only [x₅, List.length_append, bytesAt_length])) fun s₆ ⟨k₆, z₆⟩ => ?_)
  have K₆ := kp_trans K₅ k₆
  -- the squeeze
  have ed : argVal s₆ dst = argVal s dst := argVal_kept K₆ H.dstA
  refine WP.mono (ksqz_ok (dst := dst) (len := len) H.dstA.ok H.dstA.ne H.len (H.ss.kept K₆)
    (by rw [ed]; exact H.dst.kept K₆)) fun s' ⟨k', b'⟩ => ⟨?_, ?_⟩
  · have e : hashR s₆ S = hashR s S := by simp only [hashR, K₆.sp]
    rw [ed, e] at k'
    refine (K₆.mono fun r hr => List.mem_append_left _ hr).trans (k'.mono fun r hr => ?_)
    exact hr
  · rw [← ed, b', z₆, ← MlKem.shake256_eq]
    simp only [hashMsg, List.append_assoc]

/-! ## Constant time

The moves of a call's arguments access no memory, so leak nothing; a call
of a sponge function leaks the same in two runs whose arguments agree. -/

theorem argMov_noMem (d : Reg) (a : Arg) : (a.mov d).all noMem = true := by
  cases a with
  | reg r => rfl
  | scr o =>
    simp only [Arg.mov, lea, movV]
    split <;> simp [Impl.Words.RISCV64.li32, noMem]
  | imm v =>
    simp only [Arg.mov, movV]
    split <;> simp [Impl.Words.RISCV64.li32, noMem]
  | ret => rfl

theorem moves_noMem (pos : Arg) (as : List (Reg × Arg)) :
    (pos.mov .a2 ++ as.flatMap fun (d, a) => a.mov d).all noMem = true := by
  rw [List.all_append, argMov_noMem, Bool.true_and, List.all_flatMap]
  exact List.all_eq_true.mpr fun x _ => argMov_noMem _ _

/-- The moves of the arguments `as`, each to a register of its own. -/
theorem moves_ok {is : List Instr} {Q : State → Prop} :
    ∀ (as : List (Reg × Arg)) (s : State), (∀ x ∈ as, ArgOk x.2 ∧ x.2 ≠ .ret ∧ x.1 ∈ argDst) →
      (as.map (·.1)).Nodup →
      (∀ s', Only (as.map (·.1)) s s' → (∀ x ∈ as, s'.gpr x.1 = argVal s x.2) → WP isa (.block is) s' Q) →
      WP isa (.block ((as.flatMap fun (d, a) => a.mov d) ++ is)) s Q
  | [], s, _, _, k => k s (Only.refl _ _) fun _ h => absurd h List.not_mem_nil
  | (d, a) :: as, s, h, hnd, k => by
    simp only [List.flatMap_cons, List.append_assoc]
    obtain ⟨ha, har, hd⟩ := h (d, a) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine argMov_ok (d := d) hd ha fun s₁ o₁ e₁ => moves_ok as s₁ (fun x hx => h x (List.mem_cons_of_mem _ hx)) hnd.2
      fun s' o' v' => k s' ((o₁.trans o').mono (by simp)) fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [o'.get _ hnd.1, e₁]
    · obtain ⟨hxa, hxr, hxd⟩ := h x (List.mem_cons_of_mem _ hx)
      rw [v' x hx]
      exact argVal_of_only o₁ hxa (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd) hxr

/-- What the moves of a call's arguments leave. -/
structure Moved (s : State) (pos : Arg) (as : List (Reg × Arg)) (s' : State) : Prop where
  only : Only argDst s s'
  a2 : s'.gpr .a2 = argVal s pos
  args : ∀ x ∈ as, s'.gpr x.1 = argVal s x.2

/-- What a call of `callA` needs of its arguments. -/
def ArgsOk (pos : Arg) (as : List (Reg × Arg)) : Prop :=
  ArgOk pos ∧ (∀ x ∈ as, ArgOk x.2 ∧ x.2 ≠ .ret ∧ x.1 ∈ argDst ∧ x.1 ≠ .a2) ∧ (as.map (·.1)).Nodup

theorem moved_ok {pos : Arg} {as : List (Reg × Arg)} (h : ArgsOk pos as) (s : State) :
    WP isa (.block (pos.mov .a2 ++ as.flatMap fun (d, a) => a.mov d)) s (Moved s pos as) := by
  obtain ⟨hp, has, hnd⟩ := h
  rw [← List.append_nil (pos.mov .a2 ++ _), List.append_assoc]
  refine argMov_ok (d := .a2) (by decide) hp fun s₁ o₁ e₁ => moves_ok as s₁
    (fun x hx => ⟨(has x hx).1, (has x hx).2.1, (has x hx).2.2.1⟩) hnd fun s' o' v' => WP.block_nil ⟨?_, ?_, ?_⟩
  · exact (o₁.trans o').mono fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_singleton] at hr; subst hr; decide
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact (has x hx).2.2.1
  · rw [o'.get _ fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm; exact (has x hx).2.2.2 e, e₁]
  · intro x hx
    rw [v' x hx]
    exact argVal_of_only o₁ (has x hx).1 (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; decide)
      (has x hx).2.1

/-- A call through `callA` in two runs whose moved arguments the call's
relation `R` relates. -/
theorem callA_ct {n : String} {c : Prog isa} {pos : Arg} {as : List (Reg × Arg)} (h : ArgsOk pos as)
    {P R : State → State → Prop} (hc : RelCT isa R (.call n c) fun _ _ => True)
    (hR : ∀ a b, P a b → ∀ a' b', Moved a pos as a' → Moved b pos as b' → R a' b') :
    RelCT isa P (Shake.callA n c pos as) fun _ _ => True := by
  unfold Shake.callA
  refine RelCT.seq (RelCT.mono (RelCT.wpDep (F := fun a a' => Moved a pos as a') (relct_noMem (moves_noMem pos as))
    fun a b _ => ⟨moved_ok h a, moved_ok h b⟩) (fun _ _ h => h) fun a' b' ⟨_, σ₁, σ₂, hp, h₁, h₂⟩ =>
      hR σ₁ σ₂ hp a' b' h₁ h₂) hc

theorem absArgs (src len pos : Arg) (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret)
    (hlr : len ≠ .ret) :
    ArgsOk pos [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, src), (.a4, len)] := by
  refine ⟨hp, fun x hx => ?_, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨show Layout.oStream < 2 ^ 31 by decide, by simp, by decide, by decide⟩
  · exact ⟨show 136 < 2 ^ 31 by decide, by simp, by decide, by decide⟩
  · exact ⟨hs, hsr, show Reg.a3 ∈ argDst by decide, show Reg.a3 ≠ .a2 by decide⟩
  · exact ⟨hl, hlr, show Reg.a4 ∈ argDst by decide, show Reg.a4 ≠ .a2 by decide⟩

/-- Both runs absorb the same `pl` bytes at `pa` from the position `ps`. -/
theorem kabs_ct {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret)
    (hlr : len ≠ .ret) {S pa : Addr} {pl ps : Nat} {P : State → State → Prop}
    (hP : ∀ a b, P a b → a.sp = b.sp ∧ SS a S ∧ SS b S ∧ PieceIn a S pa pl ∧ PieceIn b S pa pl ∧
      argVal a src = pa ∧ argVal b src = pa ∧ argVal a len = BitVec.ofNat 64 pl ∧ argVal b len = BitVec.ofNat 64 pl ∧
      argVal a pos = BitVec.ofNat 64 ps ∧ argVal b pos = BitVec.ofNat 64 ps ∧ ps < 136 ∧ pl < 2 ^ 64) :
    RelCT isa P (Shake.kabs src len pos) fun _ _ => True := by
  refine callA_ct (absArgs src len pos hs hl hp hsr hlr)
    (Proof.Sha3.RISCV64.Stream.absorbCall_ct (st := at' S Layout.oStream) (pa := pa) (rate := 136) (pos := ps)
      (pl := pl) (P := fun a b => a.sp = b.sp ∧ ∀ x ∈ [a, b], AbsorbArgs x (at' S Layout.oStream) pa 136 ps pl ∧
        Covers ([⟨pa, pl⟩] ++ [⟨at' S Layout.oStream, 200⟩]) (x.rd ++ x.wr) ∧ Covers [⟨at' S Layout.oStream, 200⟩] x.wr)
      fun a b ⟨e, h⟩ => ⟨e, (h a (by simp)).1, (h b (by simp)).1, (h a (by simp)).2.1, (h a (by simp)).2.2,
        (h b (by simp)).2.1, (h b (by simp)).2.2⟩) fun a b hab a' b' ma mb => ?_
  obtain ⟨esp, Ha, Hb, Ia, Ib, sa, sb, la, lb, pa', pb', hps, hpl⟩ := hP a b hab
  have one : ∀ {x x' : State}, SS x S → PieceIn x S pa pl → argVal x src = pa → argVal x len = BitVec.ofNat 64 pl →
      argVal x pos = BitVec.ofNat 64 ps → Moved x pos [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, src),
        (.a4, len)] x' →
      AbsorbArgs x' (at' S Layout.oStream) pa 136 ps pl ∧
        Covers ([⟨pa, pl⟩] ++ [⟨at' S Layout.oStream, 200⟩]) (x'.rd ++ x'.wr) ∧
        Covers [⟨at' S Layout.oStream, 200⟩] x'.wr := fun {x x'} H I es el ep m => by
    have g : ∀ r a, (r, a) ∈ ([(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, src), (.a4, len)] : List (Reg × Arg)) →
        x'.gpr r = argVal x a := fun r a h => m.args (r, a) h
    refine ⟨⟨by rw [g .a0 (.scr Layout.oStream) (by simp)]; simp only [argVal, H.s2],
      by rw [g .a1 (.imm 136) (by simp)]; rfl,
      by rw [m.a2, ep], by rw [g .a3 src (by simp), es], by rw [g .a4 len (by simp), el], rate136, hps, hpl,
      by rw [m.only.sp]; exact H.al, by rw [m.only.sp]; exact H.sp, I.dst, by rw [m.only.sp]; exact H.kst,
      by rw [m.only.sp]; exact I.stk⟩, by rw [m.only.rd, m.only.wr]; exact Covers.cons I.cov (Covers.right H.cov),
      by rw [m.only.wr]; exact H.cov⟩
  refine ⟨by rw [ma.only.sp, mb.only.sp, esp], fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact one Ha Ia sa la pa' ma
  · exact one Hb Ib sb lb pb' mb

/-- Both runs pad from the same position `ps`. -/
theorem kpad_ct {pos : Arg} (hp : ArgOk pos) {S : Addr} {ps : Nat} {P : State → State → Prop}
    (hP : ∀ a b, P a b → a.sp = b.sp ∧ SS a S ∧ SS b S ∧ argVal a pos = BitVec.ofNat 64 ps ∧
      argVal b pos = BitVec.ofNat 64 ps ∧ ps < 136) :
    RelCT isa P (Shake.kpad pos) fun _ _ => True := by
  have hA : ArgsOk pos [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, .imm 0x1f)] := by
    refine ⟨hp, fun x hx => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨show Layout.oStream < 2 ^ 31 by decide, by simp, by decide, by decide⟩
    · exact ⟨show 136 < 2 ^ 31 by decide, by simp, by decide, by decide⟩
    · exact ⟨show 0x1f < 2 ^ 31 by decide, by simp, by decide, by decide⟩
  refine callA_ct hA (Proof.Sha3.RISCV64.Stream.padCall_ct (st := at' S Layout.oStream) (rate := 136) (pos := ps)
      (P := fun a b => a.sp = b.sp ∧ ∀ x ∈ [a, b], PadArgs x (at' S Layout.oStream) 136 ps ∧
        Covers ([] ++ [⟨at' S Layout.oStream, 200⟩]) (x.rd ++ x.wr) ∧ Covers [⟨at' S Layout.oStream, 200⟩] x.wr)
      fun a b ⟨e, h⟩ => ⟨e, (h a (by simp)).1, (h b (by simp)).1, (h a (by simp)).2.1, (h a (by simp)).2.2,
        (h b (by simp)).2.1, (h b (by simp)).2.2⟩) fun a b hab a' b' ma mb => ?_
  obtain ⟨esp, Ha, Hb, pa', pb', hps⟩ := hP a b hab
  have one : ∀ {x x' : State}, SS x S → argVal x pos = BitVec.ofNat 64 ps →
      Moved x pos [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, .imm 0x1f)] x' →
      PadArgs x' (at' S Layout.oStream) 136 ps ∧ Covers ([] ++ [⟨at' S Layout.oStream, 200⟩]) (x'.rd ++ x'.wr) ∧
        Covers [⟨at' S Layout.oStream, 200⟩] x'.wr := fun {x x'} H ep m =>
    ⟨⟨by rw [m.args (.a0, .scr Layout.oStream) (by simp)]; simp only [argVal, H.s2], by rw [m.args (.a1, .imm 136) (by simp)]; rfl,
      by rw [m.a2, ep], rate136, hps, by rw [m.only.sp]; exact H.al, by rw [m.only.sp]; exact H.sp,
      by rw [m.only.sp]; exact H.kst⟩, by rw [m.only.rd, m.only.wr]; exact Covers.right H.cov,
      by rw [m.only.wr]; exact H.cov⟩
  refine ⟨by rw [ma.only.sp, mb.only.sp, esp], fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact one Ha pa' ma
  · exact one Hb pb' mb

/-- Both runs squeeze `len` bytes to the same `dst`. -/
theorem ksqz_ct {dst : Arg} {len : Nat} (hd : ArgOk dst) (hdr : dst ≠ .ret) (hl : len < 2 ^ 31) {S oa : Addr}
    {P : State → State → Prop}
    (hP : ∀ a b, P a b → a.sp = b.sp ∧ SS a S ∧ SS b S ∧ PieceOut a S oa len ∧ PieceOut b S oa len ∧
      argVal a dst = oa ∧ argVal b dst = oa) :
    RelCT isa P (Shake.ksqz dst len) fun _ _ => True := by
  have hA : ArgsOk (.imm 0) [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, dst), (.a4, .imm len)] :=
    absArgs _ _ _ hd hl (show 0 < 2 ^ 31 by decide) hdr (by simp)
  refine callA_ct hA (Proof.Sha3.RISCV64.Stream.squeezeCall_ct (st := at' S Layout.oStream) (pa := oa) (rate := 136)
      (pos := 0) (pl := len)
      (P := fun a b => a.sp = b.sp ∧ ∀ x ∈ [a, b], SqueezeArgs x (at' S Layout.oStream) oa 136 0 len ∧
        Covers ([] ++ [⟨at' S Layout.oStream, 200⟩, ⟨oa, len⟩]) (x.rd ++ x.wr) ∧
        Covers [⟨at' S Layout.oStream, 200⟩, ⟨oa, len⟩] x.wr)
      fun a b ⟨e, h⟩ => ⟨e, (h a (by simp)).1, (h b (by simp)).1, (h a (by simp)).2.1, (h a (by simp)).2.2,
        (h b (by simp)).2.1, (h b (by simp)).2.2⟩) fun a b hab a' b' ma mb => ?_
  obtain ⟨esp, Ha, Hb, Oa, Ob, da, db⟩ := hP a b hab
  have one : ∀ {x x' : State}, SS x S → PieceOut x S oa len → argVal x dst = oa →
      Moved x (.imm 0) [(.a0, .scr Layout.oStream), (.a1, .imm 136), (.a3, dst), (.a4, .imm len)] x' →
      SqueezeArgs x' (at' S Layout.oStream) oa 136 0 len ∧
        Covers ([] ++ [⟨at' S Layout.oStream, 200⟩, ⟨oa, len⟩]) (x'.rd ++ x'.wr) ∧
        Covers [⟨at' S Layout.oStream, 200⟩, ⟨oa, len⟩] x'.wr := fun {x x'} H O ed m => by
    have hcov : Covers [stR S, ⟨oa, len⟩] x.wr := Covers.cons H.cov O.cov
    exact ⟨⟨by rw [m.args (.a0, .scr Layout.oStream) (by simp)]; simp only [argVal, H.s2], by rw [m.args (.a1, .imm 136) (by simp)]; rfl,
      by rw [m.a2]; rfl, by rw [m.args (.a3, dst) (by simp), ed], by rw [m.args (.a4, .imm len) (by simp)]; rfl,
      rate136, by decide, by omega_using [hl], by rw [m.only.sp]; exact H.al, by rw [m.only.sp]; exact H.sp, O.dst,
      by rw [m.only.sp]; exact H.kst, by rw [m.only.sp]; exact O.stk⟩,
      by rw [m.only.rd, m.only.wr, List.nil_append]; exact Covers.right hcov, by rw [m.only.wr]; exact hcov⟩
  refine ⟨by rw [ma.only.sp, mb.only.sp, esp], fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact one Ha Oa da ma
  · exact one Hb Ob db mb

/-! ## `hashM'` in two runs -/

/-- What two runs of the hash agree on: their pointers and lengths. -/
structure HashPub (a b : State) (xs : List Arg) (dst : Arg) : Prop where
  sp : a.sp = b.sp
  s3 : a.gpr .s3 = b.gpr .s3
  s4 : a.gpr .s4 = b.gpr .s4
  s5 : a.gpr .s5 = b.gpr .s5
  s6 : a.gpr .s6 = b.gpr .s6
  pieces : ∀ x ∈ xs, argVal a x = argVal b x
  dst : argVal a dst = argVal b dst

/-- A run of the hash from `σ`, after absorbing `L` bytes (`a0` their
number mod the rate, if `c`). -/
def HI (σ : State) (S : Addr) (L : Nat) (c : Bool) (a : State) : Prop :=
  Kp (hashR σ S) σ a ∧ (∃ msg, Repr a.mem (at' S Layout.oStream) 136 msg ∧ msg.length = L) ∧
    (c = true → (a.gpr .a0).toNat = L % 136)

theorem zeroState_ct {P : State → State → Prop} (hP : ∀ a b, P a b → a.sp = b.sp ∧ a.gpr .s2 = b.gpr .s2) :
    RelCT isa P Shake.zeroState fun _ _ => True :=
  taintR [.s2] (fun a b h => ⟨(hP a b h).1, fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hP a b h).2⟩) (by taint_decide)

/-- One absorb, in two runs from `σ₁` and `σ₂`, then `rest`. -/
theorem kabs_two {src len pos : Arg} (hs : ArgOk src) (hl : ArgOk len) (hp : ArgOk pos) (hsr : src ≠ .ret)
    (hlr : len ≠ .ret) {σ₁ σ₂ : State} {S : Addr} (K₁ : SS σ₁ S) (K₂ : SS σ₂ S) (esp : σ₁.sp = σ₂.sp)
    {L : Nat} {c : Bool} {l : Nat}
    (A₁ : PieceIn σ₁ S (argVal σ₁ src) l) (A₂ : PieceIn σ₂ S (argVal σ₂ src) l)
    (hsrc : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kp (hashR σ S) σ a → argVal a src = argVal σ src)
    (hlen : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kp (hashR σ S) σ a → argVal a len = BitVec.ofNat 64 l)
    (hpos : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → HI σ S L c a → argVal a pos = BitVec.ofNat 64 (L % 136))
    (hl64 : l < 2 ^ 64) (esrc : argVal σ₁ src = argVal σ₂ src) {rest : Prog isa} {Q : State → State → Prop}
    (hr : RelCT isa (fun a b => HI σ₁ S (L + l) true a ∧ HI σ₂ S (L + l) true b) rest Q) :
    RelCT isa (fun a b => HI σ₁ S L c a ∧ HI σ₂ S L c b) (.seq (Shake.kabs src len pos) rest) Q := by
  have lt : L % 136 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have wp : ∀ {σ : State}, (σ = σ₁ ∨ σ = σ₂) → SS σ S → PieceIn σ S (argVal σ src) l → ∀ a, HI σ S L c a →
      WP isa (Shake.kabs src len pos) a (HI σ S (L + l) true) := by
    intro σ hσ Kσ Aσ a ⟨ka, ⟨msg, rm, lm⟩, xa⟩
    have h := hlen hσ ka
    refine WP.mono (kabs_ok hs hl hp hsr hlr (Kσ.kept ka) rm (by rw [hpos hσ ⟨ka, ⟨msg, rm, lm⟩, xa⟩,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, lm])
      (by rw [hsrc hσ ka, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; exact Aσ.kept ka)) fun a' ⟨k', r', x'⟩ => ?_
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64] at r' x'
    exact ⟨kp_trans ka k', ⟨_, r', by rw [List.length_append, bytesAt_length, lm]⟩, fun _ => by rw [x', lm]⟩
  refine relSeq (kabs_ct hs hl hp hsr hlr (S := S) (pa := argVal σ₁ src) (pl := l) (ps := L % 136)
    fun a b ⟨ha, hb⟩ => ?_) (wp (.inl rfl) K₁ A₁) (wp (.inr rfl) K₂ A₂) hr
  have e₁ := hsrc (.inl rfl) ha.1
  have e₂ := hsrc (.inr rfl) hb.1
  exact ⟨by rw [ha.1.sp, hb.1.sp, esp], K₁.kept ha.1, K₂.kept hb.1, A₁.kept ha.1, by rw [esrc]; exact A₂.kept hb.1,
    e₁, by rw [e₂, esrc], hlen (.inl rfl) ha.1, hlen (.inr rfl) hb.1, hpos (.inl rfl) ha, hpos (.inr rfl) hb,
    Nat.mod_lt _ (by decide), hl64⟩

/-- The absorbs of the strings `ys` in two runs, the first at position `n j`. -/
theorem pieces_ct {n : Nat} (hn : n ≤ 32) {σ₁ σ₂ : State} {S : Addr} (K₁ : SS σ₁ S) (K₂ : SS σ₂ S)
    (esp : σ₁.sp = σ₂.sp) {rest : Prog isa} {Q : State → State → Prop} :
    ∀ (ys : List Arg) (j : Nat) (c : Bool), n * (j + ys.length) < 136 →
      (∀ y ∈ ys, PieceArg y ∧ PieceIn σ₁ S (argVal σ₁ y) n ∧ PieceIn σ₂ S (argVal σ₂ y) n ∧
        argVal σ₁ y = argVal σ₂ y) →
      (∀ c', RelCT isa (fun a b => HI σ₁ S (n * (j + ys.length)) c' a ∧ HI σ₂ S (n * (j + ys.length)) c' b) rest Q) →
      RelCT isa (fun a b => HI σ₁ S (n * j) c a ∧ HI σ₂ S (n * j) c b)
        ((ys.zipIdx j).foldr (fun (x, i) c => .seq (Shake.kabs x (.imm n) (.imm (n * i))) c) rest) Q
  | [], j, c, _, _, hr => by simpa using hr c
  | y :: ys, j, c, hb, hy, hr => by
    rw [List.zipIdx_cons, List.foldr_cons]
    obtain ⟨ya, y₁, y₂, ey⟩ := hy y List.mem_cons_self
    have hj : n * j < 136 := by
      have := Nat.mul_le_mul_left n (show j ≤ j + (y :: ys).length by omega_using [])
      omega_using [hb, this]
    have hn64 : n < 2 ^ 64 := by omega_using [hn]
    refine kabs_two (len := .imm n) (pos := .imm (n * j)) ya.ok (show n < 2 ^ 31 by omega_using [hn])
      (show n * j < 2 ^ 31 by omega_using [hj]) ya.ne (by simp)
      K₁ K₂ esp y₁ y₂ (fun _ hk => argVal_kept hk ya) (fun _ _ => rfl)
      (fun _ _ => by simp only [argVal, Nat.mod_eq_of_lt hj]) hn64 ey ?_
    have e : n * j + n = n * (j + 1) := by rw [Nat.mul_succ]
    rw [e]
    refine pieces_ct hn K₁ K₂ esp ys (j + 1) true (by
        simp only [List.length_cons] at hb; rw [show j + 1 + ys.length = j + (ys.length + 1) by omega_using []]; exact hb)
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) fun c' => ?_
    rw [show j + 1 + ys.length = j + (y :: ys).length by simp only [List.length_cons]; omega_using []]
    exact hr c'

/-- `hashM'` in two runs whose pointers and lengths agree. -/
theorem hashM_ct (p : Spec.SlhDsa.Params) (hn : p.n ≤ 32) {xs : List Arg} {dst : Arg} {len : Nat} {S : Addr}
    {P : State → State → Prop}
    (hP : ∀ a b, P a b → HashIn p.n a S xs dst len ∧ HashIn p.n b S xs dst len ∧ HashPub a b xs dst) :
    RelCT isa P (Shake.hashM' p xs dst len) fun _ _ => True := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨H₁, H₂, Hp⟩ := hP _ _ hp
  suffices R : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Shake.hashM' p xs dst len) fun _ _ => True from
    R _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  have K₁ := H₁.ss
  have K₂ := H₂.ss
  have esp := Hp.sp
  have hk := H₁.piecesLen
  unfold Shake.hashM'
  simp only []
  refine relSeq (B₁ := fun a => Kp (hashR σ₁ S) σ₁ a ∧ stateAt a.mem (at' S Layout.oStream) = Spec.Sha3.zero)
    (B₂ := fun a => Kp (hashR σ₂ S) σ₂ a ∧ stateAt a.mem (at' S Layout.oStream) = Spec.Sha3.zero)
    (zeroState_ct fun a b ⟨ha, hb⟩ => by subst ha hb; exact ⟨esp, by rw [K₁.s2, K₂.s2]⟩)
    (fun a h => by subst h; exact zeroState_ok K₁) (fun b h => by subst h; exact zeroState_ok K₂) ?_
  have hb0 : p.n * (0 + xs.length) < 136 := by rw [Nat.zero_add]; exact hk
  have hpc : ∀ y ∈ xs, PieceArg y ∧ PieceIn σ₁ S (argVal σ₁ y) p.n ∧ PieceIn σ₂ S (argVal σ₂ y) p.n ∧
      argVal σ₁ y = argVal σ₂ y := fun y hy =>
    ⟨(H₁.pieces y hy).1, (H₁.pieces y hy).2, (H₂.pieces y hy).2, Hp.pieces y hy⟩
  have init : ∀ {σ a : State}, Kp (hashR σ S) σ a ∧ stateAt a.mem (at' S Layout.oStream) = Spec.Sha3.zero →
      HI σ S (p.n * 0) false a := fun ⟨k, z⟩ => ⟨k, ⟨[], MlKem.repr_nil z, by simp⟩, nofun⟩
  refine RelCT.mono (pieces_ct hn K₁ K₂ esp xs 0 false hb0 hpc fun c' => ?_)
    (fun a b h => ⟨init h.1, init h.2⟩) fun _ _ h => h
  rw [Nat.zero_add]
  have hdrA : ∀ σ : State, SS σ S → argVal σ (.scr Layout.oHdr) = at' S Layout.oHdr := fun σ K => by
    simp only [argVal, K.s2]
  have hdrP : PieceArg (.scr Layout.oHdr) := show Layout.oHdr < 2 ^ 31 by decide
  -- the header
  refine kabs_two (src := .scr Layout.oHdr) (len := .imm 2) (pos := .imm (p.n * xs.length)) hdrP.ok
    (show 2 < 2 ^ 31 by decide) (show p.n * xs.length < 2 ^ 31 by omega_using [hk]) hdrP.ne (by simp) K₁ K₂ esp
    (by rw [hdrA σ₁ K₁]; exact H₁.hdr) (by rw [hdrA σ₂ K₂]; exact H₂.hdr) (fun _ hk' => argVal_kept hk' hdrP)
    (fun _ _ => rfl) (fun _ _ => by simp only [argVal, Nat.mod_eq_of_lt hk]) (by decide)
    (by rw [hdrA σ₁ K₁, hdrA σ₂ K₂]) ?_
  -- `ctx`
  have hs5 : PieceArg (.reg .s5) := show Reg.s5 ∈ preserved by decide
  have hs6 : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kp (hashR σ S) σ a →
      argVal a (.reg .s6) = BitVec.ofNat 64 (σ₁.gpr .s6).toNat := fun {σ a} hσ hk' => by
    show a.gpr .s6 = _
    rw [hk'.cs .s6 (by decide), ← ofNat_of_toNat rfl]
    rcases hσ with rfl | rfl
    · rfl
    · exact Hp.s6.symm
  have hret : ∀ {L : Nat} {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → HI σ S L true a →
      argVal a .ret = BitVec.ofNat 64 (L % 136) := fun _ h => ofNat_of_toNat (h.2.2 rfl)
  refine kabs_two (src := .reg .s5) (len := .reg .s6) (pos := .ret) hs5.ok (show Reg.s6 ∉ argDst by decide) trivial
    hs5.ne (by simp) K₁ K₂ esp H₁.ctx (by rw [Hp.s6]; exact H₂.ctx) (fun _ hk' => argVal_kept hk' hs5) hs6 hret
    (σ₁.gpr .s6).isLt Hp.s5 ?_
  -- `M`
  have hs3 : PieceArg (.reg .s3) := show Reg.s3 ∈ preserved by decide
  have hs4 : ∀ {σ a : State}, (σ = σ₁ ∨ σ = σ₂) → Kp (hashR σ S) σ a →
      argVal a (.reg .s4) = BitVec.ofNat 64 (σ₁.gpr .s4).toNat := fun {σ a} hσ hk' => by
    show a.gpr .s4 = _
    rw [hk'.cs .s4 (by decide), ← ofNat_of_toNat rfl]
    rcases hσ with rfl | rfl
    · rfl
    · exact Hp.s4.symm
  refine kabs_two (src := .reg .s3) (len := .reg .s4) (pos := .ret) hs3.ok (show Reg.s4 ∉ argDst by decide) trivial
    hs3.ne (by simp) K₁ K₂ esp H₁.msg (by rw [Hp.s4]; exact H₂.msg) (fun _ hk' => argVal_kept hk' hs3) hs4 hret
    (σ₁.gpr .s4).isLt Hp.s3 ?_
  -- the padding and the squeeze
  generalize p.n * xs.length + 2 + (σ₁.gpr .s6).toNat + (σ₁.gpr .s4).toNat = L
  have wpad : ∀ {σ : State}, (σ = σ₁ ∨ σ = σ₂) → SS σ S → ∀ a, HI σ S L true a →
      WP isa (Shake.kpad .ret) a (fun a' => Kp (hashR σ S) σ a') := fun hσ K a ⟨ka, ⟨msg, rm, lm⟩, xa⟩ =>
    WP.mono (kpad_ok (pos := .ret) trivial (K.kept ka) rm (by show (a.gpr .a0).toNat = _; rw [xa rfl, lm]))
      fun a' ⟨k', _⟩ => kp_trans ka k'
  refine relSeq (kpad_ct (pos := .ret) trivial (S := S) (ps := L % 136) fun a b ⟨ha, hb⟩ =>
      ⟨by rw [ha.1.sp, hb.1.sp, esp], K₁.kept ha.1, K₂.kept hb.1, hret (.inl rfl) ha, hret (.inr rfl) hb,
        Nat.mod_lt _ (by decide)⟩)
    (wpad (.inl rfl) K₁) (wpad (.inr rfl) K₂) ?_
  refine ksqz_ct H₁.dstA.ok H₁.dstA.ne H₁.len (S := S) (oa := argVal σ₁ dst) fun a b ⟨ha, hb⟩ => ?_
  rw [argVal_kept ha H₁.dstA, argVal_kept hb H₁.dstA]
  exact ⟨by rw [ha.sp, hb.sp, esp], K₁.kept ha, K₂.kept hb, H₁.dst.kept ha, by rw [Hp.dst]; exact H₂.dst.kept hb,
    rfl, Hp.dst.symm⟩

end VG.Proof.SlhDsa.RISCV64.Sponge
