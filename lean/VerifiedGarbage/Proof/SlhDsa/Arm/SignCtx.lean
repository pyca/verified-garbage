module

public import VerifiedGarbage.Proof.SlhDsa.Arm.TopLanes
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.MlKem.Arm.Keccak
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `sign`: the contract, and what holds in the body

`sign(sk = r0, msg = r1, msg_len = r2, ctx = r3, ctx_len = [sp],
addrnd = [sp, #4], sig = [sp, #8], scratch = [sp, #12])`
(`Impl.SlhDsa.Arm.Shake.signWith`): its contract a fact at a time (`SG`,
`sgK`, with the 16 bytes below the stack pointer that the frames of the
hash functions' calls use), and what holds in the body (`signBodyWith`)
after its first block, which saved the caller's registers at `oTop`, wrote
the formatted message's header at `oHdr` and copied the private key to
`oKeys` (`Ctx`): the permissions and `sp`, `r4 = scratch`, the saved
registers, the header and the keys, and that memory changed only in
`scratch`, `sig` and the 16 bytes below `sp`. Writes in `scratch` outside
`PROT` (`oTop` to `oDigest`), in `sig` or below `sp` keep it
(`Ctx.of_frame`). The hashes read the arguments from `r5`–`r10` (`HRegs`).
As AArch64's (`Proof/SlhDsa/AArch64/SignTop.lean`, `SignCtx.lean`), for the
SHAKE and SHA2 parameter sets alike.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks (bytesAt_frame)
open VG.Proof.MlKem.Arm (below)

/-! ## The arguments of the entry state -/

/-- `sk`, `msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`, `sig` and `scratch`
of the entry state `σ` (the last four on the stack). -/
abbrev skA (σ : State) : Addr := State.addr (σ.gpr .r0)
abbrev msgA (σ : State) : Addr := State.addr (σ.gpr .r1)
abbrev msgL (σ : State) : Nat := (σ.gpr .r2).toNat
abbrev ctxA (σ : State) : Addr := State.addr (σ.gpr .r3)
abbrev ctxL (σ : State) : Nat := (stackArg σ 0).toNat
abbrev rndA (σ : State) : Addr := State.addr (stackArg σ 1)
abbrev sigB (σ : State) : BitVec 32 := stackArg σ 2
abbrev scrB (σ : State) : BitVec 32 := stackArg σ 3

/-- The regions of `scratch`, `sig`, the stack arguments and the 16 bytes
below the stack pointer. -/
abbrev SCR (σ : State) : Region := ⟨State.addr (scrB σ), scratchLen⟩
abbrev SIG (p : Params) (σ : State) : Region := ⟨State.addr (sigB σ), p.sigLen⟩
abbrev ARGS (σ : State) : Region := ⟨stackArgAddr σ 0, 16⟩
abbrev STK (σ : State) : Region := below σ 16

/-! ## The contract, as the proofs use it -/

/-- `signContract`'s precondition with 16 bytes of stack, a fact at a time. -/
structure SG (p : Params) (s : State) : Prop where
  sp : 16 ≤ s.sp.toNat
  spf : s.sp.toNat + 16 ≤ 2 ^ 32
  rd : s.rd = [⟨skA s, p.skLen⟩, ⟨msgA s, msgL s⟩, ⟨ctxA s, ctxL s⟩, ⟨rndA s, p.n⟩, ARGS s]
  wr : s.wr = [SIG p s, SCR s]
  sk_sig : Region.Disjoint ⟨skA s, p.skLen⟩ (SIG p s)
  sk_scr : Region.Disjoint ⟨skA s, p.skLen⟩ (SCR s)
  msg_sig : Region.Disjoint ⟨msgA s, msgL s⟩ (SIG p s)
  msg_scr : Region.Disjoint ⟨msgA s, msgL s⟩ (SCR s)
  ctx_sig : Region.Disjoint ⟨ctxA s, ctxL s⟩ (SIG p s)
  ctx_scr : Region.Disjoint ⟨ctxA s, ctxL s⟩ (SCR s)
  rnd_sig : Region.Disjoint ⟨rndA s, p.n⟩ (SIG p s)
  rnd_scr : Region.Disjoint ⟨rndA s, p.n⟩ (SCR s)
  sig_scr : Region.Disjoint (SIG p s) (SCR s)
  sig_args : Region.Disjoint (SIG p s) (ARGS s)
  scr_args : Region.Disjoint (SCR s) (ARGS s)
  stk_sk : (STK s).Disjoint ⟨skA s, p.skLen⟩
  stk_msg : (STK s).Disjoint ⟨msgA s, msgL s⟩
  stk_ctx : (STK s).Disjoint ⟨ctxA s, ctxL s⟩
  stk_rnd : (STK s).Disjoint ⟨rndA s, p.n⟩
  stk_sig : (STK s).Disjoint (SIG p s)
  stk_scr : (STK s).Disjoint (SCR s)
  stk_args : (STK s).Disjoint (ARGS s)
  f_sk : (s.gpr .r0).toNat + p.skLen ≤ 2 ^ 32
  f_msg : (s.gpr .r1).toNat + msgL s ≤ 2 ^ 32
  f_ctx : (s.gpr .r3).toNat + ctxL s ≤ 2 ^ 32
  f_rnd : (stackArg s 1).toNat + p.n ≤ 2 ^ 32
  f_sig : (sigB s).toNat + p.sigLen ≤ 2 ^ 32
  f_scr : (scrB s).toNat + scratchLen ≤ 2 ^ 32

/-- The formatted message `M′` of the entry state `σ`, for `ctx_len < 256`. -/
abbrev mPrime (σ : State) : List Byte :=
  [0, BitVec.ofNat 8 (ctxL σ)] ++ bytesAt σ.mem (ctxA σ) (ctxL σ) ++ bytesAt σ.mem (msgA σ) (msgL σ)

/-- The private key and the randomness of the entry state `σ`. -/
abbrev skB (p : Params) (σ : State) : List Byte := bytesAt σ.mem (skA σ) p.skLen
abbrev rndB (p : Params) (σ : State) : List Byte := bytesAt σ.mem (rndA σ) p.n

/-- What `sign` returns and writes, from the entry state `s`. -/
def sgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (ctxA s) (ctxL s)) (bytesAt s.mem (msgA s) (msgL s)) with
  | none => r = 2 ∧ bytesAt m' (State.addr (sigB s)) p.sigLen = bytesAt s.mem (State.addr (sigB s)) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (State.addr (sigB s)) p.sigLen = signInternal p M' (skB p s) (rndB p s)

/-- The result of a state. -/
abbrev ret32 (s : State) : BitVec 32 := BitVec.setWidth 32 (s.gpr .r1 ++ s.gpr .r0)

theorem ret32_eq (s : State) : ret32 s = s.gpr .r0 := BitVec.setWidth_append_eq_right

/-- What two runs share: the pointers and lengths, and `sp`. -/
structure PubE (σ₁ σ₂ : State) : Prop where
  sp : σ₁.sp = σ₂.sp
  r0 : σ₁.gpr .r0 = σ₂.gpr .r0
  r1 : σ₁.gpr .r1 = σ₂.gpr .r1
  r2 : σ₁.gpr .r2 = σ₂.gpr .r2
  r3 : σ₁.gpr .r3 = σ₂.gpr .r3
  a0 : stackArg σ₁ 0 = stackArg σ₂ 0
  a1 : stackArg σ₁ 1 = stackArg σ₂ 1
  a2 : stackArg σ₁ 2 = stackArg σ₂ 2
  a3 : stackArg σ₁ 3 = stackArg σ₂ 3

def sgK (p : Params) : Contract isa where
  pre s := SG p s
  post s s' := sgOut p s s'.mem (ret32 s')
  pub s₁ s₂ := PubE s₁ s₂

/-- What the body does, from the entry state `σ`. -/
structure BodyPost (p : Params) (σ s' : State) : Prop where
  abi : abiPreserved σ s'
  ret : s'.gpr .r0 = 1
  sig : bytesAt s'.mem (State.addr (sigB σ)) p.sigLen = signInternal p (mPrime σ) (skB p σ) (rndB p σ)

/-- The state the body starts in, from the entry state `σ`: `r12` and the
flags changed. -/
structure Only12 (σ s : State) : Prop where
  gpr : ∀ r, r ≠ .r12 → s.gpr r = σ.gpr r
  sp : s.sp = σ.sp
  mem : s.mem = σ.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem Only12.stackArg {σ s : State} (h : Only12 σ s) (i : Nat) : stackArg s i = stackArg σ i := by
  simp only [VG.Arm.stackArg, stackArgAddr, h.sp, h.mem]

/-! ## In the body -/

/-- The part of `scratch` `Ctx` keeps: the saved registers, the header and the keys. -/
abbrev PROT (σ : State) : Region := ⟨at' (scrB σ) Layout.oTop, 192⟩

/-- In the body, after its first block. -/
structure Ctx (p : Params) (σ t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  r4 : t.gpr .r4 = scrB σ
  r11 : t.gpr .r11 = σ.gpr .r11
  saved : TopSaved t.mem (scrB σ) σ
  hdr : bytesAt t.mem (at' (scrB σ) Layout.oHdr) 2 = [0, BitVec.ofNat 8 (ctxL σ)]
  keys : ∀ c < 4, bytesAt t.mem (at' (scrB σ) (Layout.oKeys + 32 * c)) p.n = chunk (skB p σ) p.n c
  frame : Frame [SCR σ, SIG p σ, STK σ] σ.mem t.mem

/-- A region the body may write without breaking `Ctx`. -/
def Free (p : Params) (σ : State) (r : Region) : Prop :=
  (Region.Sub r (SCR σ) ∧ r.Disjoint (PROT σ)) ∨ Region.Sub r (SIG p σ) ∨ Region.Sub r (STK σ)

theorem frame_free {p : Params} {σ : State} {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (h : ∀ r ∈ rs, Free p σ r) : Frame [SCR σ, SIG p σ, STK σ] m m' :=
  hf.sub fun r hr => by
    rcases h r hr with ⟨h1, -⟩ | h1 | h1
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h1⟩

theorem prot_scr (σ : State) : Region.Sub (PROT σ) (SCR σ) :=
  Offset.sub_base _ (by rw [oTop_eq, scratchLen_eq]; omega_using [])

/-- Bytes of `PROT` are kept by writes in free regions. -/
theorem prot_keep {p : Params} {σ : State} (hK : SG p σ) {rs : List Region}
    (h : ∀ r ∈ rs, Free p σ r) {a : Addr} {n : Nat} (ha : Region.Sub ⟨a, n⟩ (PROT σ)) :
    ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r := fun r hr => by
  have hs : Region.Sub ⟨a, n⟩ (SCR σ) := fun x hx => prot_scr σ x (ha x hx)
  rcases h r hr with ⟨-, h1⟩ | h1 | h1
  · exact h1.symm.sub_left ha
  · exact (hK.sig_scr.symm.sub_left hs).sub_right h1
  · exact (hK.stk_scr.symm.sub_left hs).sub_right h1

theorem prot_sub (σ : State) {o l : Nat} (h₁ : Layout.oTop ≤ o) (h₂ : o + l ≤ Layout.oTop + 192) :
    Region.Sub ⟨at' (scrB σ) o, l⟩ (PROT σ) := Offset.sub _ h₁ h₂

/-- `TopSaved` past writes of free regions. -/
theorem saved_keep {p : Params} {σ : State} (hK : SG p σ) {rs : List Region} (h : ∀ r ∈ rs, Free p σ r)
    {m m' : Mem} (hf : Frame rs m m') (hs : TopSaved m (scrB σ) σ) : TopSaved m' (scrB σ) σ :=
  hs.frame hf (prot_keep hK h (prot_sub σ (Nat.le_refl _) (by omega_using [])))

theorem Ctx.of_frame {p : Params} (hn : p.n ≤ 32) {σ t t' : State} (hK : SG p σ) (hc : Ctx p σ t) (hrd : t'.rd = t.rd)
    (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (h4 : t'.gpr .r4 = t.gpr .r4) (h11 : t'.gpr .r11 = t.gpr .r11)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hfr : ∀ r ∈ rs, Free p σ r) : Ctx p σ t' := by
  refine ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.sp, h4.trans hc.r4, h11.trans hc.r11,
    saved_keep hK hfr hf hc.saved, ?_, fun c hc' => ?_, hc.frame.trans (frame_free hf hfr)⟩
  · rw [bytesAt_frame hf (prot_keep hK hfr (prot_sub σ (by simp only [Layout.oHdr]; omega_using [])
      (by simp only [Layout.oHdr, Layout.oTop]; omega_using []))) (by decide)]
    exact hc.hdr
  · rw [bytesAt_frame hf (prot_keep hK hfr (prot_sub σ (by rw [oKeys_eq, oTop_eq]; omega_using [])
      (by rw [oKeys_eq, oTop_eq]; omega_using [hc', hn]))) (by omega_using [hn])]
    exact hc.keys c hc'

/-- Ctx across code that changes nothing but registers other than `r4` and `r11`. -/
theorem Ctx.of_regs {p : Params} {σ t t' : State} (hc : Ctx p σ t) (hrd : t'.rd = t.rd)
    (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (h4 : t'.gpr .r4 = t.gpr .r4) (h11 : t'.gpr .r11 = t.gpr .r11)
    (hm : t'.mem = t.mem) : Ctx p σ t' :=
  ⟨hrd.trans hc.rd, hwr.trans hc.wr, hsp.trans hc.sp, h4.trans hc.r4, h11.trans hc.r11, hm ▸ hc.saved,
    by rw [hm]; exact hc.hdr, fun c h => by rw [hm]; exact hc.keys c h, by rw [hm]; exact hc.frame⟩

/-- `scratch`, in `r4`, in a state of `Ctx`. -/
theorem Ctx.scr {p : Params} {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) : Scr t (scrB σ) :=
  ⟨hc.r4, by rw [hc.wr, hK.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), hK.f_scr⟩

/-- What lies apart from `scratch`, `sig` and the stack keeps its bytes. -/
theorem Ctx.bytes_out {p : Params} {σ t : State} (hc : Ctx p σ t) {a : Addr} {l : Nat} (hl : l ≤ 2 ^ 64)
    (h1 : Region.Disjoint ⟨a, l⟩ (SCR σ)) (h2 : Region.Disjoint ⟨a, l⟩ (SIG p σ))
    (h3 : Region.Disjoint ⟨a, l⟩ (STK σ)) : bytesAt t.mem a l = bytesAt σ.mem a l :=
  bytesAt_frame hc.frame (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3) hl

/-- The registers the hashes read: `msg`, `msg_len`, `ctx`, `ctx_len`,
`addrnd`, `sig`. -/
structure HRegs (σ t : State) : Prop where
  r5 : t.gpr .r5 = σ.gpr .r1
  r6 : t.gpr .r6 = σ.gpr .r2
  r7 : t.gpr .r7 = σ.gpr .r3
  r8 : t.gpr .r8 = stackArg σ 0
  r9 : t.gpr .r9 = stackArg σ 1
  r10 : t.gpr .r10 = sigB σ

theorem HRegs.of {σ t t' : State} (h : HRegs σ t) (hg : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r9, .r10], t'.gpr r = t.gpr r) :
    HRegs σ t' :=
  ⟨(hg .r5 (by decide)).trans h.r5, (hg .r6 (by decide)).trans h.r6, (hg .r7 (by decide)).trans h.r7,
    (hg .r8 (by decide)).trans h.r8, (hg .r9 (by decide)).trans h.r9, (hg .r10 (by decide)).trans h.r10⟩

theorem n_sig (p : Params) : p.n ≤ p.sigLen := by
  simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega_using [])

/-- `R` and the digest of the entry state `σ`. -/
abbrev Rv (p : Params) (σ : State) : List Byte := prfMsg p (chunk (skB p σ) p.n 1) (rndB p σ) (mPrime σ)
abbrev Dv (p : Params) (σ : State) : List Byte :=
  hMsg p (Rv p σ) (chunk (skB p σ) p.n 2) (chunk (skB p σ) p.n 3) (mPrime σ)

end VG.Proof.SlhDsa.Arm.Sign
