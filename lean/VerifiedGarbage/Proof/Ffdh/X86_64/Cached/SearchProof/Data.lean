module

public import VerifiedGarbage.Proof.Ffdh.GenerationSearch
public import VerifiedGarbage.Proof.Ffdh.X86_64.Front
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
public import VerifiedGarbage.Spec.Ffdh.KeyGeneration
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Ffdh.X86_64.Generation.ControlMemory
import VerifiedGarbage.Proof.Ffdh.X86_64.Generation.InitValues
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Spec.Ffdh
import VerifiedGarbage.Spec.Ffdh.Contract
import VerifiedGarbage.TCB.X86_64.Isa
import VerifiedGarbage.TCB.X86_64.State
import VerifiedGarbage.TCB.X86_64.Target


/-! # The key-generation controller's contract in terms of the machine

`vg_ffdh_generate_key_search_cached(x, x_len, y, y_len, used, domain |
domain_len, p_len, rand, rand_len, scratch, scratch_len, state, ctx, ctx_len)`:
six arguments in registers and nine on the stack. The controller uses 72
octets of stack: its attempt's frame of 56, the call's return address and the
callee's own 8.
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Spec.Ffdh
open VG.Spec.Rsa (bytesAt wordsAt i2osp powMod)

/-- The stack the controller uses below its return address. -/
abbrev stackUse : Nat := 72

def inX (s : State) : Region := ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩
def inY (s : State) : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩
def inUsed (s : State) : Region := ⟨s.gpr .r8, 8⟩
def inDom (s : State) : Region := ⟨s.gpr .r9, (stackArg s 0).toNat⟩
def inRand (s : State) : Region := ⟨stackArg s 2, (stackArg s 3).toNat⟩
def inScr (s : State) : Region := ⟨stackArg s 4, (stackArg s 5).toNat * 8⟩
def inCtl (s : State) : Region := ⟨stackArg s 6, 128⟩
def inContext (s : State) : Region := ⟨stackArg s 7, (stackArg s 8).toNat * 8⟩
def inArgs (s : State) : Region := ⟨stackArgAddr s 0, 72⟩

/-- The buffers the controller writes, and those it only reads. -/
def inWrites (s : State) : List Region := [inX s, inY s, inUsed s, inScr s, inCtl s]
def inReads (s : State) : List Region := [inDom s, inRand s, inContext s, inArgs s]

/-- The width, the domain and the random octets on entry. -/
abbrev keyLen (s : State) : Nat := (stackArg s 1).toNat
abbrev keyDom (s : State) : List Byte := bytesAt s.mem (s.gpr .r9) (stackArg s 0).toNat
abbrev keyRand (s : State) : List Byte := bytesAt s.mem (stackArg s 2) (stackArg s 3).toNat
abbrev keyA (s : State) : Parameters := domainOf (keyLen s) (keyDom s)
abbrev keyRetries (s : State) : KeyRetries :=
  ⟨(s.mem.readW (stackArg s 6) 64).toNat, (s.mem.readW (stackArg s 6 + 8) 64).toNat⟩

def keyPre (s : State) : Prop :=
  (s.gpr .rsp).toNat + 80 ≤ 2 ^ 64 ∧ stackUse ≤ (s.gpr .rsp).toNat ∧
    s.rd = inReads s ∧ s.wr = inWrites s ∧
    (∀ r ∈ inWrites s ++ inReads s, r.base.toNat + r.len ≤ 2 ^ 64) ∧
    (inWrites s).Pairwise Region.Disjoint ∧
    (∀ w ∈ inWrites s, ∀ r ∈ inReads s, w.Disjoint r) ∧
    (∀ r ∈ inWrites s ++ inReads s, (⟨s.gpr .rsp, 8⟩ : Region).Disjoint r ∧
      (below (s.gpr .rsp) stackUse).Disjoint r) ∧
    pLenValid (keyLen s) ∧ domainLenValid (keyLen s) (stackArg s 0).toNat ∧
    (s.gpr .rsi).toNat = keyLen s ∧ (s.gpr .rcx).toNat = keyLen s ∧
    Spec.Rsa.scratchWords (keyLen s) ≤ (stackArg s 5).toNat ∧
    domainValid (keyLen s) (keyDom s) ∧
    (s.mem.readW (stackArg s 6) 64).toNat ≤ 128 ∧
    (s.mem.readW (stackArg s 6 + 8) 64).toNat ≤ 128 ∧
    s.mem.readW (stackArg s 6 + 16) 64 = BitVec.ofNat 64 (keyLen s) ∧
    (stackArg s 8).toNat = Spec.Ffdh.generationPrecomputedWords (keyLen s) ∧
    Spec.Ffdh.generationPrecompute (keyLen s) (keyDom s) = some (wordsAt s.mem (stackArg s 7) (stackArg s 8).toNat)

def keyResult (s : State) : KeySearchResult :=
  vettedKeySearch (keyA s) (keyLen s) (keyRetries s) (keyRand s)

def keyPost (s t : State) : Prop :=
  ((t.gpr .rax).setWidth 32).toNat = (keyResult s).status ∧
    (match (keyResult s).outcome with
      | .accepted sx sy => bytesAt t.mem (s.gpr .rdi) (keyLen s) = i2osp sx (keyLen s) ∧
          bytesAt t.mem (s.gpr .rdx) (keyLen s) = i2osp sy (keyLen s)
      | _ => bytesAt t.mem (s.gpr .rdi) (keyLen s) = List.replicate (keyLen s) 0 ∧
          bytesAt t.mem (s.gpr .rdx) (keyLen s) = List.replicate (keyLen s) 0) ∧
    wordsAt t.mem (stackArg s 6) 4 = [BitVec.ofNat 64 (keyResult s).retries.keys,
      BitVec.ofNat 64 (keyResult s).retries.scalars, BitVec.ofNat 64 (keyLen s),
      BitVec.ofNat 64 (if (keyResult s).status = 0 then keyLen s else 0)] ∧
    wordsAt t.mem (s.gpr .r8) 1 = [BitVec.ofNat 64 (keyResult s).used]

/-- What timing may depend on: the arguments but the random octets, the
domain, the controller's public words and the attempts' statuses. -/
def keyPub (s t : State) : Prop :=
  s.gpr .rsp = t.gpr .rsp ∧
    s.gpr .rdi = t.gpr .rdi ∧ s.gpr .rsi = t.gpr .rsi ∧ s.gpr .rdx = t.gpr .rdx ∧
    s.gpr .rcx = t.gpr .rcx ∧ s.gpr .r8 = t.gpr .r8 ∧ s.gpr .r9 = t.gpr .r9 ∧
    (∀ j < 9, stackArg s j = stackArg t j) ∧
    keyDom s = keyDom t ∧ wordsAt s.mem (stackArg s 6) 4 = wordsAt t.mem (stackArg t 6) 4 ∧
    (keyResult s).statuses = (keyResult t).statuses

def keyContract : Contract isa where
  pre := keyPre
  post := keyPost
  pub := keyPub

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

/-! # The key-generation controller's public data and loop states

`KeyPublic` is everything two constant-time runs share: the arguments but
the random octets' values, the domain and the initial budgets. A loop
state (`KeyLive`) is at an offset into the tape with budgets left; the
search from there (`keyTail`) is what the controller returns.
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Spec.Ffdh
open VG.Proof.Ffdh.GenerationSearch
open VG.Proof.Ffdh.X86_64.Generation (writeController)
open VG.Proof.Ffdh.X86_64 (Slots)

structure KeyPublic where
  xp : Addr
  yp : Addr
  up : Addr
  dp : Addr
  rp : Addr
  B : Addr
  control : Addr
  sp : Addr
  ctx : Addr
  ctxLen : Nat
  len : Nat
  dlen : Nat
  randLen : Nat
  Z : Nat
  keys : Nat
  scalars : Nat
  dom : List Byte

def keyOfState (s : State) : KeyPublic where
  xp := s.gpr .rdi
  yp := s.gpr .rdx
  up := s.gpr .r8
  dp := s.gpr .r9
  rp := stackArg s 2
  B := stackArg s 4
  control := stackArg s 6
  sp := s.gpr .rsp
  ctx := stackArg s 7
  ctxLen := (stackArg s 8).toNat
  len := keyLen s
  dlen := (stackArg s 0).toNat
  randLen := (stackArg s 3).toNat
  Z := (stackArg s 5).toNat * 8
  keys := (keyRetries s).keys
  scalars := (keyRetries s).scalars
  dom := keyDom s

/-- The domain's parameters. -/
abbrev KeyPublic.a (p : KeyPublic) : Parameters := domainOf p.len p.dom

def KeyInput (p : KeyPublic) (s : State) : Prop := keyPre s ∧ keyOfState s = p

/-- The search from octet `used` of `rand`, with `keys` and `scalars` left. -/
abbrev KeyPublic.tail (p : KeyPublic) (rand : List Byte) (used keys scalars : Nat) : KeySearchResult :=
  keyTail .cached p.a p.len rand used keys scalars

/-- The controller's words while it searches. -/
def KeyPublic.headers (p : KeyPublic) (used keys scalars : Nat) : List (Nat × BitVec 64) :=
  [(0, BitVec.ofNat 64 keys), (1, BitVec.ofNat 64 scalars), (2, BitVec.ofNat 64 p.len),
    (5, p.xp), (6, p.yp), (7, p.dp), (8, BitVec.ofNat 64 p.dlen),
    (9, p.rp + BitVec.ofNat 64 used), (10, BitVec.ofNat 64 (p.randLen - used)),
    (11, BitVec.ofNat 64 used), (12, p.B), (13, BitVec.ofNat 64 (p.Z / 8)), (15, p.up)]

theorem KeyPublic.headers_bound (p : KeyPublic) (used keys scalars : Nat) :
    ∀ e ∈ p.headers used keys scalars, e.1 < 16 := by
  simp only [KeyPublic.headers, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    dsimp only <;> decide

/-- A state of the loop: `used` octets consumed, `keys` and `scalars` left.
The entry state is functional-proof data only: its callee-saved registers
may hold secrets, and its tape is secret. -/
structure KeyLive (p : KeyPublic) (original : State) (used keys scalars : Nat) (s : State) : Prop where
  input : KeyInput p original
  used_le : used ≤ p.randLen
  keys_le : keys ≤ 128
  scalars_le : scalars ≤ 128
  rd : s.rd = original.rd
  wr : s.wr = original.wr
  rsp : s.gpr .rsp = p.sp
  r12 : s.gpr .r12 = p.control
  saved : ∀ r ∈ calleeSaved, r ≠ .r12 → s.gpr r = original.gpr r
  savedR12 : word s.mem p.control 32 = original.gpr .r12
  random : Spec.Rsa.bytesAt s.mem p.rp p.randLen = keyRand original
  domain : Spec.Rsa.bytesAt s.mem p.dp p.dlen = p.dom
  context : Spec.Rsa.wordsAt s.mem p.ctx p.ctxLen = Spec.Rsa.wordsAt original.mem p.ctx p.ctxLen
  args : ∀ j < 9, s.mem.readW (stackArgAddr original j) 64 = original.mem.readW (stackArgAddr original j) 64
  headers : Slots s.mem p.control (p.headers used keys scalars)

/-- The outputs of a finished search. -/
def KeyOutput (p : KeyPublic) (result : KeySearchResult) (m : Mem) : Prop :=
  match result.outcome with
  | .accepted sx sy => Spec.Rsa.bytesAt m p.xp p.len = Spec.Rsa.i2osp sx p.len ∧
      Spec.Rsa.bytesAt m p.yp p.len = Spec.Rsa.i2osp sy p.len
  | _ => Spec.Rsa.bytesAt m p.xp p.len = List.replicate p.len 0 ∧
      Spec.Rsa.bytesAt m p.yp p.len = List.replicate p.len 0

/-- The controller's four public words for a finished search. -/
def KeyPublic.policy (p : KeyPublic) (result : KeySearchResult) : List (BitVec 64) :=
  [BitVec.ofNat 64 result.retries.keys, BitVec.ofNat 64 result.retries.scalars,
    BitVec.ofNat 64 p.len, BitVec.ofNat 64 (if result.status = 0 then p.len else 0)]

/-- A finished search, before `finish` stores `used` and restores r12. -/
structure KeyDone (p : KeyPublic) (original : State) (result : KeySearchResult) (s : State) : Prop where
  input : KeyInput p original
  rd : s.rd = original.rd
  wr : s.wr = original.wr
  rsp : s.gpr .rsp = p.sp
  r12 : s.gpr .r12 = p.control
  saved : ∀ r ∈ calleeSaved, r ≠ .r12 → s.gpr r = original.gpr r
  savedR12 : word s.mem p.control 32 = original.gpr .r12
  usedPtr : word s.mem p.control 120 = p.up
  used : word s.mem p.control 88 = BitVec.ofNat 64 result.used
  status : word s.mem p.control 112 = BitVec.ofNat 64 result.status
  policy : Spec.Rsa.wordsAt s.mem p.control 4 = p.policy result
  output : KeyOutput p result s.mem

end VG.Proof.Ffdh.X86_64.Cached.SearchProof
