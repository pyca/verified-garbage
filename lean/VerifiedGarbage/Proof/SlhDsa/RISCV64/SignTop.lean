module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.KeyGen
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sz
public import VerifiedGarbage.Proof.SlhDsa.SignTopSpec
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval

/-!
# SLH-DSA on RISC-V, `sign`: the contract, the branch and the prologue

`sign(sk = a0, msg = a1, msg_len = a2, ctx = a3, ctx_len = a4, addrnd = a5,
sig = a6, scratch = a7)` (`Impl.SlhDsa.RISCV64.Shake.signWith`), as on
AArch64 (`Proof/SlhDsa/AArch64/SignTop.lean`, `SignCtx.lean`,
`SignPro.lean`): `ctx_len ≫ 8`; if it is not zero, 2; otherwise the body,
which writes `slh_sign_internal` of the formatted message to `sig` and
returns 1 (`BodyPost`): `signWith_wp`, against `sgK`, the contract with `W`
bytes of stack spelled out a fact at a time (`sg_implies`).

What every state of the body keeps from the entry state `σ` (`Ctx`):
`scratch` in `s2` and `sig` in `s8`, the callee-saved registers the code
never writes, the caller's registers at `oTop`, the header `0 ‖ ctx_len` of
`M′` at `oHdr` and the four keys at `oKeys` (`PROT`, which no function the
body calls changes), and its memory but in `scratch`, `sig` and the `W`
bytes below the stack pointer. Until the hashes, the message, the context
string and `addrnd` are in `s3`–`s7` too (`HRegs`). The prologue
establishes both (`pro_ok`); a change of what `Free` allows keeps `Ctx`
(`Ctx.of_frame`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (topSaved)

/-! ## The contract, as the proof uses it -/

/-- `signContract`'s precondition with `W` bytes of stack, a fact at a time. -/
structure SG (p : Params) (W : Nat) (s : State) : Prop where
  sp_al : s.sp.toNat % 16 = 0
  sp : W ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .a0, p.skLen⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat⟩, ⟨s.gpr .a3, (s.gpr .a4).toNat⟩,
    ⟨s.gpr .a5, p.n⟩]
  wr : s.wr = [⟨s.gpr .a6, p.sigLen⟩, ⟨s.gpr .a7, 65536⟩]
  sk_sig : Region.Disjoint ⟨s.gpr .a0, p.skLen⟩ ⟨s.gpr .a6, p.sigLen⟩
  sk_scr : Region.Disjoint ⟨s.gpr .a0, p.skLen⟩ ⟨s.gpr .a7, 65536⟩
  msg_sig : Region.Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩ ⟨s.gpr .a6, p.sigLen⟩
  msg_scr : Region.Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩ ⟨s.gpr .a7, 65536⟩
  ctx_sig : Region.Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩ ⟨s.gpr .a6, p.sigLen⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩ ⟨s.gpr .a7, 65536⟩
  rnd_sig : Region.Disjoint ⟨s.gpr .a5, p.n⟩ ⟨s.gpr .a6, p.sigLen⟩
  rnd_scr : Region.Disjoint ⟨s.gpr .a5, p.n⟩ ⟨s.gpr .a7, 65536⟩
  sig_scr : Region.Disjoint ⟨s.gpr .a6, p.sigLen⟩ ⟨s.gpr .a7, 65536⟩
  stk_sk : (below s.sp W).Disjoint ⟨s.gpr .a0, p.skLen⟩
  stk_msg : (below s.sp W).Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩
  stk_ctx : (below s.sp W).Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩
  stk_rnd : (below s.sp W).Disjoint ⟨s.gpr .a5, p.n⟩
  stk_sig : (below s.sp W).Disjoint ⟨s.gpr .a6, p.sigLen⟩
  stk_scr : (below s.sp W).Disjoint ⟨s.gpr .a7, 65536⟩
  f_sk : (s.gpr .a0).toNat + p.skLen ≤ 2 ^ 64
  f_msg : (s.gpr .a1).toNat + (s.gpr .a2).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .a3).toNat + (s.gpr .a4).toNat ≤ 2 ^ 64
  f_rnd : (s.gpr .a5).toNat + p.n ≤ 2 ^ 64
  f_sig : (s.gpr .a6).toNat + p.sigLen ≤ 2 ^ 64
  f_scr : (s.gpr .a7).toNat + 65536 ≤ 2 ^ 64
  al_scr : (s.gpr .a7).toNat % 8 = 0

/-- What `sign` returns and writes, from the entry state `s`. -/
def sgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (s.gpr .a3) (s.gpr .a4).toNat) (bytesAt s.mem (s.gpr .a1) (s.gpr .a2).toNat) with
  | none => r = 2 ∧ bytesAt m' (s.gpr .a6) p.sigLen = bytesAt s.mem (s.gpr .a6) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (s.gpr .a6) p.sigLen = signInternal p M' (bytesAt s.mem (s.gpr .a0) p.skLen)
      (bytesAt s.mem (s.gpr .a5) p.n)

def sgK (p : Params) (W : Nat) : Contract isa where
  pre s := SG p W s
  post s s' := sgOut p s s'.mem ((s'.gpr .a0).setWidth 32)
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
    s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.gpr .a4 = s₂.gpr .a4 ∧ s₁.gpr .a5 = s₂.gpr .a5 ∧ s₁.gpr .a6 = s₂.gpr .a6 ∧
    s₁.gpr .a7 = s₂.gpr .a7 ∧ s₁.sp = s₂.sp

/-- A state of the precondition. -/
def sgSat (p : Params) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a3 => 0x3000 | .a5 => 0x4000 | .a6 => 0x100000 | .a7 => 0x100000000
    | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, p.n⟩]
  wr := [⟨0x100000, p.sigLen⟩, ⟨0x100000000, scratchWords * 8⟩]

theorem sg_implies1168 {p : Params} (hsat : ∃ s, (signContract p RISCV64.abi 1168).pre s) :
    (sgK p 1168).Implies (signContract p RISCV64.abi 1168) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, hsat⟩
  · sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
      a23, a24, h⟩
  · sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    obtain ⟨hsp, -, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsp⟩

theorem sg_implies608 {p : Params} (hsat : ∃ s, (signContract p RISCV64.abi 608).pre s) :
    (sgK p 608).Implies (signContract p RISCV64.abi 608) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, hsat⟩
  · sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
      a23, a24, h⟩
  · sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    obtain ⟨hsp, -, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsp⟩

theorem sg_sat1168 {p : Params} (hz : Sz p) (hsl : p.sigLen < 2 ^ 20) :
    ∃ s, (signContract p RISCV64.abi 1168).pre s := by
  have hn := hz.n32
  have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
  refine ⟨sgSat p, ?_⟩
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs, sgSat]
  sig_and_intros
  all_goals first
    | rfl
    | omega
    | (simp only [BitVec.reduceToNat]; omega)
    | (simp only [scratchWords, BitVec.reduceToNat]; omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
        BitVec.reduceToNat] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)

theorem sg_sat608 {p : Params} (hz : Sz p) (hsl : p.sigLen < 2 ^ 20) :
    ∃ s, (signContract p RISCV64.abi 608).pre s := by
  have hn := hz.n32
  have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
  refine ⟨sgSat p, ?_⟩
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs, sgSat]
  sig_and_intros
  all_goals first
    | rfl
    | omega
    | (simp only [BitVec.reduceToNat]; omega)
    | (simp only [scratchWords, BitVec.reduceToNat]; omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
        BitVec.reduceToNat] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)

/-- The formatted message `M′` of the entry state `σ`, for `ctx_len < 256`. -/
abbrev mPrime (σ : State) : List Byte :=
  [0, BitVec.ofNat 8 (σ.gpr .a4).toNat] ++ bytesAt σ.mem (σ.gpr .a3) (σ.gpr .a4).toNat ++
    bytesAt σ.mem (σ.gpr .a1) (σ.gpr .a2).toNat

/-- What the body does, from the entry state `σ`. -/
structure BodyPost (p : Params) (σ s' : State) : Prop where
  abi : abiPreserved σ s'
  ret : (s'.gpr .a0).setWidth 32 = 1
  sig : bytesAt s'.mem (σ.gpr .a6) p.sigLen =
    signInternal p (mPrime σ) (bytesAt σ.mem (σ.gpr .a0) p.skLen) (bytesAt σ.mem (σ.gpr .a5) p.n)

/-! ## The branch on `ctx_len` -/

theorem fmt_some {ctx M : List Byte} (h : ctx.length ≤ 255) :
    formatMessage ctx M = some ([0, BitVec.ofNat 8 ctx.length] ++ ctx ++ M) := by
  simp only [formatMessage, show ¬ ctx.length > 255 by omega, ite_false]
  simp [toByte]

theorem fmt_none {ctx M : List Byte} (h : 255 < ctx.length) : formatMessage ctx M = none := by
  simp only [formatMessage, h, ite_true]

theorem srl8_eq (x : BitVec 64) : (x >>> 8 != 0) = decide (256 ≤ x.toNat) := by
  have h : (x >>> 8).toNat = x.toNat / 256 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hx : 256 ≤ x.toNat
  · have : x >>> 8 ≠ 0 := fun e => by rw [e] at h; simp at h; omega
    simp [hx]; exact this
  · have : x >>> 8 = 0 := BitVec.eq_of_toNat_eq (by rw [h]; simp; omega)
    simp [this, hx]

/-- `sign` with the body `b`, from `sgK`'s precondition: its postcondition
and the calling convention, given the body's. -/
theorem signWith_wp {p : Params} {W : Nat} {b : Prog isa}
    (hbody : ∀ σ s, SG p W σ → (σ.gpr .a4).toNat < 256 → Only [.t0] σ s → WP isa b s (BodyPost p σ))
    {σ : State} (hK : SG p W σ) :
    WP isa (Shake.signWith b) σ fun s' => abiPreserved σ s' ∧ (sgK p W).post σ s' := by
  unfold Shake.signWith
  refine WP.seq (wp_srl (by decide) fun s₁ u₁ => WP.block_nil ?_)
  have hl : (bytesAt σ.mem (σ.gpr .a3) (σ.gpr .a4).toNat).length = (σ.gpr .a4).toNat := bytesAt_length _ _ _
  refine WP.ite _ (eval_nonzero s₁ .t0) (fun hc => ?_) (fun hc => ?_)
  · -- `ctx_len ≥ 256`
    rw [u₁.gpr, srl8_eq, decide_eq_true_eq] at hc
    refine wp_li (imm := 2) (by decide) fun s₂ u₂ => WP.block_nil ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · rw [u₂.other r (by revert r; decide), u₁.other r (by revert r; decide)]
    · rw [u₂.sp, u₁.sp]
    · rw [u₂.other _ (by decide), u₁.other _ (by decide)]
    · show sgOut p σ s₂.mem ((s₂.gpr .a0).setWidth 32)
      simp only [sgOut]
      rw [fmt_none (by rw [hl]; omega), u₂.mem, u₁.mem, u₂.gpr]
      exact ⟨rfl, rfl⟩
  · -- `ctx_len < 256`: the body
    rw [u₁.gpr, srl8_eq, decide_eq_false_iff_not] at hc
    refine WP.mono (hbody σ s₁ hK (by omega) (upd_only u₁)) fun s' h => ⟨h.abi, ?_⟩
    show sgOut p σ s'.mem ((s'.gpr .a0).setWidth 32)
    simp only [sgOut]
    rw [fmt_some (by rw [hl]; omega), hl]
    exact ⟨h.ret, h.sig⟩

/-! ## What the body keeps -/

/-- The callee-saved registers `sign` never writes. -/
abbrev kept : List Reg := [.s0, .s1, .s9, .s10, .s11]

/-- The callee-saved registers `Ctx` holds. -/
abbrev ctxRegs : List Reg := [.s0, .s1, .s2, .s8, .s9, .s10, .s11]

/-- `scratch` of the entry state `σ`, and the part of it the body's calls
never change: the caller's registers, the header and the keys. -/
abbrev SC (σ : State) : Addr := σ.gpr .a7
abbrev PROT (σ : State) : Region := ⟨at' (σ.gpr .a7) Layout.oTop, 256⟩

/-- A region a step of the body may change: apart from `PROT`, in
`scratch`, in `sig` or in the `W` bytes below the stack pointer. -/
def Free (p : Params) (W : Nat) (σ : State) (r : Region) : Prop :=
  Region.Disjoint (PROT σ) r ∧
    (Region.Sub r ⟨σ.gpr .a7, 65536⟩ ∨ Region.Sub r ⟨σ.gpr .a6, p.sigLen⟩ ∨ Region.Sub r (below σ.sp W))

/-- The private key and the randomness of the entry state `σ`. -/
abbrev skB (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .a0) p.skLen
abbrev rndB (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .a5) p.n

/-- What every state `u` of the body keeps from the entry state `σ`. -/
structure Ctx (p : Params) (W : Nat) (σ u : State) : Prop where
  s2 : u.gpr .s2 = σ.gpr .a7
  s8 : u.gpr .s8 = σ.gpr .a6
  keep : ∀ r ∈ kept, u.gpr r = σ.gpr r
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  saved : ∀ i (h : i < topSaved.length), u.mem.readW (at' (σ.gpr .a7) (Layout.oTop + 8 * i)) 64 = σ.gpr topSaved[i]
  hdr : bytesAt u.mem (at' (σ.gpr .a7) Layout.oHdr) 2 = [0, BitVec.ofNat 8 (σ.gpr .a4).toNat]
  keys : ∀ c < 4, bytesAt u.mem (at' (σ.gpr .a7) (Layout.oKeys + 32 * c)) p.n =
    bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * c)) p.n
  fr : Frame [⟨σ.gpr .a7, 65536⟩, ⟨σ.gpr .a6, p.sigLen⟩, below σ.sp W] σ.mem u.mem

/-- The registers the hashes read: `msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`. -/
structure HRegs (σ t : State) : Prop where
  s3 : t.gpr .s3 = σ.gpr .a1
  s4 : t.gpr .s4 = σ.gpr .a2
  s5 : t.gpr .s5 = σ.gpr .a3
  s6 : t.gpr .s6 = σ.gpr .a4
  s7 : t.gpr .s7 = σ.gpr .a5

section
variable {p : Params} {W : Nat} {σ : State}

theorem Ctx.of_frame (hn : p.n ≤ 32) {u t : State} (h : Ctx p W σ u) (hrd : t.rd = u.rd) (hwr : t.wr = u.wr)
    (hsp : t.sp = u.sp) (hg : ∀ r ∈ ctxRegs, t.gpr r = u.gpr r) {rs : List Region} (hf : Frame rs u.mem t.mem)
    (hd : ∀ r ∈ rs, Free p W σ r) : Ctx p W σ t := by
  have eT : Layout.oTop = 512 := rfl
  have eH : Layout.oHdr = 608 := rfl
  have eK : Layout.oKeys = 640 := rfl
  have hlen : topSaved.length = 8 := rfl
  have hD : ∀ r ∈ rs, Region.Disjoint (PROT σ) r := fun r hr => (hd r hr).1
  refine ⟨by rw [hg _ (by decide), h.s2], by rw [hg _ (by decide), h.s8],
    fun r hr => by rw [hg r (by revert hr; revert r; decide), h.keep r hr], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], fun i hi => ?_, ?_, fun c hc => ?_, ?_⟩
  · rw [readW_frame hf (fun r hr => (hD r hr).sub_left
      (Offset.sub _ (by rw [eT]; omega_using []) (by rw [eT]; rw [hlen] at hi; omega_using [hi])))]
    exact h.saved i hi
  · rw [bytesAt_frame hf (fun r hr => (hD r hr).sub_left
      (Offset.sub _ (by rw [eT, eH]; omega_using []) (by rw [eT, eH]; omega_using []))) (by decide)]
    exact h.hdr
  · rw [bytesAt_frame hf (fun r hr => (hD r hr).sub_left
      (Offset.sub _ (by rw [eT, eK]; omega_using []) (by rw [eT, eK]; omega_using [hc, hn]))) (by omega_using [hn])]
    exact h.keys c hc
  · exact h.fr.trans (hf.sub fun r hr => by
      rcases (hd r hr).2 with h' | h' | h'
      · exact ⟨_, List.mem_cons_self .., h'⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h'⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), h'⟩)

/-- An input of `σ`, apart from `scratch`, `sig` and the stack, is unchanged in `u`. -/
theorem Ctx.bytes_in {u : State} (h : Ctx p W σ u) {a : Addr} {l : Nat} (hl : l ≤ 2 ^ 64)
    (h1 : Region.Disjoint ⟨a, l⟩ ⟨σ.gpr .a7, 65536⟩) (h2 : Region.Disjoint ⟨a, l⟩ ⟨σ.gpr .a6, p.sigLen⟩)
    (h3 : Region.Disjoint ⟨a, l⟩ (below σ.sp W)) : bytesAt u.mem a l = bytesAt σ.mem a l :=
  bytesAt_frame h.fr (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3) hl

theorem HRegs.of_keep {t u : State} (h : HRegs σ t) (hg : ∀ r ∈ preserved, u.gpr r = t.gpr r) : HRegs σ u :=
  ⟨by rw [hg _ (by decide), h.s3], by rw [hg _ (by decide), h.s4], by rw [hg _ (by decide), h.s5],
    by rw [hg _ (by decide), h.s6], by rw [hg _ (by decide), h.s7]⟩

/-- A part of `scratch` apart from `PROT` is free. -/
theorem free_scr (σ : State) {o l : Nat} (h₁ : o + l ≤ 65536) (h₂ : o + l ≤ Layout.oTop ∨ Layout.oTop + 256 ≤ o)
    (hfit : (σ.gpr .a7).toNat + 65536 ≤ 2 ^ 64) : Free p W σ ⟨at' (σ.gpr .a7) o, l⟩ :=
  ⟨Offset.disjoint _ (by simp only [Layout.oTop] at h₂ ⊢; omega_using [h₂]) (by simp only [Layout.oTop]; omega_using [hfit])
    (by omega_using [h₁, hfit]), .inl (Offset.sub_base _ h₁)⟩

end

/-- String `c` of the private key. -/
theorem key_chunk (p : Params) (σ : State) {c : Nat} (hc : c < 4) :
    bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * c)) p.n = chunk (skB p σ) p.n c := by
  rw [skB, show p.skLen = 4 * p.n from rfl, KeyGen.chunk_bytesAt _ _ hc]

/-- `R` and the digest of the entry state `σ`. -/
abbrev Rv (p : Params) (σ : State) : List Byte := prfMsg p (chunk (skB p σ) p.n 1) (rndB p σ) (mPrime σ)
abbrev Dv (p : Params) (σ : State) : List Byte :=
  hMsg p (Rv p σ) (chunk (skB p σ) p.n 2) (chunk (skB p σ) p.n 3) (mPrime σ)

theorem n_le_sig (p : Params) : p.n ≤ p.sigLen := by
  simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega)

/-! ## The prologue -/

theorem writeB_self (m : Mem) (a : Addr) (v : BitVec 8) : (m.writeW a v) a = v := by
  simp only [Mem.writeW, Mem.write, BitVec.sub_self, BitVec.toNat_zero]
  simp

/-- The prologue's code. -/
abbrev proCode (p : Params) : List Instr :=
  saveRegsAt Layout.oTop .a7 topSaved ++
    ([Thash4.mov .s2 .a7, Thash4.mov .s3 .a1, Thash4.mov .s4 .a2, Thash4.mov .s5 .a3, Thash4.mov .s6 .a4,
      Thash4.mov .s7 .a5, Thash4.mov .s8 .a6, .li .t0 0, .store .b .t0 .s2 Layout.oHdr,
      .store .b .s6 .s2 (Layout.oHdr + 1)] : List Instr) ++
    (List.range 4).flatMap (fun c => copyWordsU .s2 (Layout.oKeys + 32 * c) .a0 (p.n * c) (p.n / 8))

/-- The prologue, after `t0 ← ctx_len ≫ 8`: the caller's registers to
`oTop`, the arguments to `s2`–`s8`, the header, the keys to `oKeys`. -/
theorem pro_ok {p : Params} (hz : Sz p) {W : Nat} {σ s : State} (hK : SG p W σ) (hs : Only [.t0] σ s) :
    WP isa (.block (proCode p)) s fun t => Ctx p W σ t ∧ HRegs σ t := by
  have hn32 := hz.n32
  have g : ∀ r, r ≠ .t0 → s.gpr r = σ.gpr r := fun r h => hs.get r (by simpa using h)
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .a7 = S := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, σ.gpr .a0 = X := ⟨_, rfl⟩
  have hS' : s.gpr .a7 = S := by rw [g _ (by decide), hS]
  have hw : (⟨S, 65536⟩ : Region) ∈ s.wr := by rw [hs.wr, hK.wr, hS]; simp
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have dXS : Region.Disjoint ⟨S, 65536⟩ ⟨X, 4 * p.n⟩ := by
    rw [← hX, ← hS]; exact hK.sk_scr.symm
  have eT : Layout.oTop = 512 := rfl
  have eH : Layout.oHdr = 608 := rfl
  have eK : Layout.oKeys = 640 := rfl
  have hlen : topSaved.length = 8 := rfl
  unfold proCode
  rw [List.append_assoc]
  refine saveRegsAt_ok (by rw [eT, hlen]; decide) (by rw [hS']; exact al_at hal (by omega_using [hfit, eT]) (by decide))
    (by rw [hS', hlen]; exact in_scr hw (by rw [eT]; decide)) fun s₀ k₀ v₀ f₀ => ?_
  rw [hS'] at v₀ f₀
  have g₀ : ∀ r, r ≠ .t0 → s₀.gpr r = σ.gpr r := fun r h => by rw [k₀.get _ (by simp), g r h]
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₁ u₁ => wp_mv fun s₂ u₂ => wp_mv fun s₃ u₃ => wp_mv fun s₄ u₄ => wp_mv fun s₅ u₅ =>
    wp_mv fun s₆ u₆ => wp_mv fun s₇ u₇ => wp_li (imm := 0) (by decide) fun s₈ u₈ => ?_
  have o₈ : Only [.s2, .s3, .s4, .s5, .s6, .s7, .s8, .t0] s₀ s₈ :=
    (((((((upd_only u₁).trans (upd_only u₂)).trans (upd_only u₃)).trans (upd_only u₄)).trans (upd_only u₅)).trans
      (upd_only u₆)).trans (upd_only u₇)).trans (upd_only u₈) |>.mono (by simp)
  have a₀ : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], s₈.gpr r = σ.gpr r := fun r hr => by
    rw [o₈.get r (by revert hr; revert r; decide), g₀ r (by revert hr; revert r; decide)]
  have g2 : s₈.gpr .s2 = S := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, g₀ _ (by decide), hS]
  have g3 : s₈.gpr .s3 = σ.gpr .a1 := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), g₀ _ (by decide)]
  have g4 : s₈.gpr .s4 = σ.gpr .a2 := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), g₀ _ (by decide)]
  have g5 : s₈.gpr .s5 = σ.gpr .a3 := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g₀ _ (by decide)]
  have g6 : s₈.gpr .s6 = σ.gpr .a4 := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr,
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      g₀ _ (by decide)]
  have g7 : s₈.gpr .s7 = σ.gpr .a5 := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      g₀ _ (by decide)]
  have g8 : s₈.gpr .s8 = σ.gpr .a6 := by
    rw [u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
      g₀ _ (by decide)]
  have hw₈ : (⟨S, 65536⟩ : Region) ∈ s₈.wr := by rw [o₈.wr, k₀.wr]; exact hw
  refine wp_sb (a := at' S Layout.oHdr) (by decide) (by rw [g2]) (in_scr hw₈ (by rw [eH]; decide)) fun s₉ u₉ => ?_
  refine wp_sb (a := at' S (Layout.oHdr + 1)) (by decide) (by rw [u₉.gpr, g2])
    (by rw [u₉.wr]; exact in_scr hw₈ (by rw [eH]; decide)) fun s₁₀ u₁₀ => ?_
  have k₁₀ : Keep [.s2, .s3, .s4, .s5, .s6, .s7, .s8, .t0] s s₁₀ :=
    ((k₀.trans o₈.keep).trans (mupd_keep u₉)).trans (mupd_keep u₁₀) |>.mono (by simp)
  have f₁₀ : Frame [⟨at' S Layout.oHdr, 2⟩] s₈.mem s₁₀.mem := by
    rw [u₁₀.mem, u₉.mem]
    refine ((frame_writeW _ _ _).sub fun r hr => ?_).trans ((frame_writeW _ _ _).sub fun r hr => ?_) <;>
      simp only [List.mem_singleton] at hr <;> subst hr <;> refine ⟨_, List.mem_singleton_self _, ?_⟩
    · exact Offset.sub S (by omega_using []) (by omega_using [])
    · exact Offset.sub S (by omega_using []) (by omega_using [])
  have hdr : bytesAt s₁₀.mem (at' S Layout.oHdr) 2 = [0, BitVec.ofNat 8 (σ.gpr .a4).toNat] := by
    have e1 : at' S Layout.oHdr + BitVec.ofNat 64 1 = at' S (Layout.oHdr + 1) := at_add S _ _
    rw [show bytesAt s₁₀.mem (at' S Layout.oHdr) 2 = [s₁₀.mem (at' S Layout.oHdr + BitVec.ofNat 64 0),
      s₁₀.mem (at' S Layout.oHdr + BitVec.ofNat 64 1)] from rfl, BitVec.add_zero, e1]
    rw [u₁₀.mem, writeB_self, u₉.gpr, g6, byte_frame (frame_writeW _ _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by omega_using []) (by omega_using [hfit, eH]) (by omega_using [hfit, eH])),
      u₉.mem, writeB_self, u₈.gpr]
    simp only [List.cons.injEq, and_true]
    exact ⟨rfl, BitVec.eq_of_toNat_eq (by simp)⟩
  rw [← List.append_nil ((List.range 4).flatMap _)]
  have hXr : (⟨X, 4 * p.n⟩ : Region) ∈ s₁₀.rd := by rw [k₁₀.rd, hs.rd, hK.rd, hX]; simp [Params.skLen]
  refine copyIn_ok hz.nv (K := 4) (by decide) (by rw [u₁₀.gpr, u₉.gpr, g2])
    (by rw [u₁₀.gpr, u₉.gpr, a₀ .a0 (by decide), hX]) (by rw [k₁₀.wr]; exact hw) hfit hal hXr dXS
    fun t kt ft bt => WP.block_nil ?_
  have gt : ∀ r, r ∉ tmpU → t.gpr r = s₈.gpr r := fun r hr => by rw [kt.get r hr, u₁₀.gpr, u₉.gpr]
  have hsrc : ∀ c < 4, bytesAt s₁₀.mem (X + BitVec.ofNat 64 (p.n * c)) p.n =
      bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * c)) p.n := fun c hc => by
    have hnc : p.n * c + p.n ≤ 4 * p.n :=
      calc p.n * c + p.n = p.n * (c + 1) := (Nat.mul_succ _ _).symm
        _ ≤ p.n * 4 := Nat.mul_le_mul_left _ hc
        _ = 4 * p.n := Nat.mul_comm _ _
    have hd : Region.Disjoint ⟨X + BitVec.ofNat 64 (p.n * c), p.n⟩ ⟨S, 65536⟩ :=
      dXS.symm.sub_left (Offset.sub_base X hnc)
    rw [bytesAt_frame f₁₀ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.sub_right (Offset.sub_base S (by rw [eH]; decide))) (by omega_using [hn32]),
      o₈.mem, bytesAt_frame f₀ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.sub_right (Offset.sub_base S (by rw [eT, hlen]; decide))) (by omega_using [hn32]), hs.mem]
  have hf : Frame [⟨σ.gpr .a7, 65536⟩, ⟨σ.gpr .a6, p.sigLen⟩, below σ.sp W] σ.mem t.mem := by
    rw [← hs.mem, hS]
    refine (f₀.sub ?_).trans (?_ : Frame _ s₀.mem t.mem)
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Offset.sub_base S (by rw [eT, hlen]; decide)⟩
    · rw [show s₀.mem = s₈.mem from o₈.mem.symm]
      refine (f₁₀.sub ?_).trans (ft.sub ?_) <;> intro r hr <;> simp only [List.mem_singleton] at hr <;> subst hr <;>
        refine ⟨_, List.mem_cons_self .., Offset.sub_base S ?_⟩
      · rw [eH]; decide
      · rw [eK]; decide
  refine ⟨⟨by rw [gt _ (by decide), g2, hS], by rw [gt _ (by decide), g8], fun r hr => ?_, by rw [kt.sp, k₁₀.sp, hs.sp],
    by rw [kt.rd, k₁₀.rd, hs.rd], by rw [kt.wr, k₁₀.wr, hs.wr], fun i hi => ?_, ?_, fun c hc => ?_, hf⟩,
    ⟨by rw [gt _ (by decide), g3], by rw [gt _ (by decide), g4], by rw [gt _ (by decide), g5],
      by rw [gt _ (by decide), g6], by rw [gt _ (by decide), g7]⟩⟩
  · rw [gt r (by revert hr; revert r; decide), o₈.get r (by revert hr; revert r; decide),
      g₀ r (by revert hr; revert r; decide)]
  · rw [hS, readW_frame ft (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by rw [eT, eK]; rw [hlen] at hi; omega_using [hi]) (by omega_using [hfit, eT, hi, hlen])
          (by omega_using [hfit, eK])),
      readW_frame f₁₀ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by rw [eT, eH]; rw [hlen] at hi; omega_using [hi]) (by omega_using [hfit, eT, hi, hlen])
          (by omega_using [hfit, eH])), o₈.mem, v₀ i hi]
    obtain ⟨r, hr⟩ : ∃ r, topSaved[i] = r := ⟨_, rfl⟩
    have hr0 : r ≠ .t0 := by subst hr; exact (show ∀ q ∈ topSaved, q ≠ .t0 by decide) _ (List.getElem_mem _)
    rw [hr, g r hr0]
  · rw [hS, bytesAt_frame ft (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint S (by rw [eH, eK]; omega_using []) (by omega_using [hfit, eH])
        (by omega_using [hfit, eK])) (by decide)]
    exact hdr
  · rw [hS, hX, bt c hc, hsrc c hc]

end VG.Proof.SlhDsa.RISCV64.Sign
