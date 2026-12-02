module
public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract


/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: the functions called

Untrusted: everything here is checked by Lean. `vg_aes_gcm_seal_gather`
calls `vg_aes_gcm_stream_init`, `vg_aes_gcm_stream_aad`,
`vg_aes_gcm_stream_encrypt_to` and `vg_aes_gcm_stream_finish` as artifacts,
each with its working space in a frame of its own, so what the proof needs
of each is its shared contract (`Spec/Gcm/Contract.lean`,
`Spec/Gcm/OutOfPlace.lean`), in the terms of this target: a contract whose
precondition is the layout the call gives it (`initK`, `aadK`, `toK`,
`finK`), which implies the shared one's, and whose postcondition is the
shared one's (`CallFn.ofSpec`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64
open VG.Impl.AesGcm.X86_64 (Fn)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm (arg args ret rounds)

/-- An implementation of a function, by the contract `k`, that writes `rsp`
only in its frames, uses at most `d` bytes of stack and loads no `mxcsr`. -/
structure CallFn (k : Contract isa) (d : Nat) where
  fn : Fn
  ok : ∀ s, k.pre s → ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ k.post s s'
  ct : ConstantTime isa k.pre k.pub fn.code
  sp : SpSafe fn.code
  xd : fn.code.x86_64Depth ≤ d
  mx : fn.code.allInstrs (fun i => !loadsMxcsr i) = true
  spAll : fn.code.all (fun i => !X86_64.isa.writesSp i) = true

/-! ## `vg_aes_gcm_stream_init(ctx = rdi, nonce = rsi, nonce_len = rdx, state = rcx)` -/

def initPre (s : State) : Prop :=
  let ctx : Region := ⟨s.gpr .rdi, 256⟩
  let nonce : Region := ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩
  let st : Region := ⟨s.gpr .rcx, 80⟩
  let stk : Region := below (s.gpr .rsp) 2576
  s.rd = [ctx, nonce] ∧ s.wr = [st] ∧ ctx.Disjoint st ∧ nonce.Disjoint st ∧
    (ret s).Disjoint ctx ∧ (ret s).Disjoint nonce ∧ (ret s).Disjoint st ∧
    stk.Disjoint ctx ∧ stk.Disjoint nonce ∧ stk.Disjoint st ∧
    (s.gpr .rdi).toNat + 256 ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + (s.gpr .rdx).toNat ≤ 2 ^ 64 ∧
    (s.gpr .rcx).toNat + 80 ≤ 2 ^ 64 ∧ 2576 ≤ (s.gpr .rsp).toNat ∧ (s.gpr .rsp).toNat + 8 ≤ 2 ^ 64

def initPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.mxcsr = s₂.mxcsr

def initK : Contract isa where
  pre := initPre
  post := Proof.AesGcm.streamInitX86_64.post
  pub := initPub

/-! ## `vg_aes_gcm_stream_aad(ctx = rdi, state = rsi, aad_len = rdx, data = rcx, len = r8)` -/

def aadPre (s : State) : Prop :=
  let ctx : Region := ⟨s.gpr .rdi, 256⟩
  let st : Region := ⟨s.gpr .rsi, 80⟩
  let data : Region := ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩
  let stk : Region := below (s.gpr .rsp) 2576
  s.rd = [ctx, data] ∧ s.wr = [st] ∧ ctx.Disjoint st ∧ st.Disjoint data ∧
    (ret s).Disjoint ctx ∧ (ret s).Disjoint st ∧ (ret s).Disjoint data ∧
    stk.Disjoint ctx ∧ stk.Disjoint st ∧ stk.Disjoint data ∧
    (s.gpr .rdi).toNat + 256 ≤ 2 ^ 64 ∧ (s.gpr .rsi).toNat + 80 ≤ 2 ^ 64 ∧
    (s.gpr .rcx).toNat + (s.gpr .r8).toNat ≤ 2 ^ 64 ∧ 2576 ≤ (s.gpr .rsp).toNat ∧ (s.gpr .rsp).toNat + 8 ≤ 2 ^ 64

def aadPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.mxcsr = s₂.mxcsr

def aadK : Contract isa where
  pre := aadPre
  post := Proof.AesGcm.streamAadX86_64.post
  pub := aadPub

/-! ## `vg_aes_gcm_stream_finish(ctx = rdi, rounds = rsi, state = rdx, aad_len = rcx, text_len = r8, tag = r9)` -/

def finPre (s : State) : Prop :=
  let ctx : Region := ⟨s.gpr .rdi, 256⟩
  let st : Region := ⟨s.gpr .rdx, 80⟩
  let tag : Region := ⟨s.gpr .r9, 16⟩
  let stk : Region := below (s.gpr .rsp) 2584
  s.rd = [ctx] ∧ s.wr = [st, tag] ∧ ctx.Disjoint st ∧ ctx.Disjoint tag ∧ st.Disjoint tag ∧
    (ret s).Disjoint ctx ∧ (ret s).Disjoint st ∧ (ret s).Disjoint tag ∧
    stk.Disjoint ctx ∧ stk.Disjoint st ∧ stk.Disjoint tag ∧
    (s.gpr .rdi).toNat + 256 ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 80 ≤ 2 ^ 64 ∧ (s.gpr .r9).toNat + 16 ≤ 2 ^ 64 ∧
    2584 ≤ (s.gpr .rsp).toNat ∧ (s.gpr .rsp).toNat + 8 ≤ 2 ^ 64 ∧ rounds s

def finPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.mxcsr = s₂.mxcsr

def finK : Contract isa where
  pre := finPre
  post := Proof.AesGcm.streamFinishX86_64.post
  pub := finPub

/-! ## `vg_aes_gcm_stream_encrypt_to(ctx = rdi, rounds = rsi, state = rdx, aad_len = rcx,
text_len = r8, src = r9, len = [rsp + 8], dst = [rsp + 16], dst_len = [rsp + 24])` -/

/-- What a call of `vg_aes_gcm_stream_encrypt_to` needs, for a key context
of kind `M`: the layout of its shared contract with 4856 bytes of stack. -/
def toPre (M : CtxMode) (s : State) : Prop :=
  let ctx : Region := ⟨s.gpr .rdi, M.len⟩
  let st : Region := ⟨s.gpr .rdx, 80⟩
  let src : Region := ⟨s.gpr .r9, (arg s 0).toNat⟩
  let dst : Region := ⟨arg s 1, (arg s 2).toNat⟩
  let stk : Region := below (s.gpr .rsp) 4856
  s.rd = [ctx, src, args s 3] ∧ s.wr = [st, dst] ∧ arg s 2 = arg s 0 ∧
    ctx.Disjoint st ∧ ctx.Disjoint dst ∧ st.Disjoint src ∧ st.Disjoint dst ∧ st.Disjoint (args s 3) ∧
    src.Disjoint dst ∧ dst.Disjoint (args s 3) ∧
    (ret s).Disjoint ctx ∧ (ret s).Disjoint st ∧ (ret s).Disjoint src ∧ (ret s).Disjoint dst ∧
    (ret s).Disjoint (args s 3) ∧
    stk.Disjoint ctx ∧ stk.Disjoint st ∧ stk.Disjoint src ∧ stk.Disjoint dst ∧ stk.Disjoint (args s 3) ∧
    (s.gpr .rdi).toNat + M.len ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + 80 ≤ 2 ^ 64 ∧
    (s.gpr .r9).toNat + (arg s 0).toNat ≤ 2 ^ 64 ∧ (arg s 1).toNat + (arg s 2).toNat ≤ 2 ^ 64 ∧
    4856 ≤ (s.gpr .rsp).toNat ∧ (s.gpr .rsp).toNat + 32 ≤ 2 ^ 64 ∧ rounds s ∧ M.ok s.mem (s.gpr .rdi)

def toPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ arg s₁ 0 = arg s₂ 0 ∧ arg s₁ 1 = arg s₂ 1 ∧ arg s₁ 2 = arg s₂ 2 ∧ s₁.mxcsr = s₂.mxcsr

def toK (M : CtxMode) : Contract isa where
  pre := toPre M
  post := Proof.AesGcm.streamToPost
  pub := toPub

/-! ## The functions called -/

abbrev InitFn := CallFn initK 2576
abbrev AadFn := CallFn aadK 2576
abbrev FinFn := CallFn finK 2584
abbrev ToFn (M : CtxMode) := CallFn (toK M) 4856

end VG.Proof.AesGcm.X86_64.Gather
