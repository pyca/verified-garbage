module
-- separate module: the contracts' preconditions, built in parallel with `Steps`, which `Sign` also imports

public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-DSA on RISC-V, `sign_message` and `verify_message_cached`: the contracts, evaluated

The preconditions of `signMessageContract` and `verifyMessageCachedContract`
by register (`MSPre`, `MVCPre`, of which `MVPre` is most); and the contracts of the functions on `μ` they
call, `vg_mldsa*_sign` and `vg_mldsa*_verify`: what their preconditions
need (`sign_pre`, `verify_pre`), what their postconditions give
(`sign_post`, `verify_post`), and their public parts (`sign_pub`,
`verify_pub`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.PreparedKey

open VG VG.RISCV64 VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa (KeyForm)

section
variable (p : Params)

/-- The length of the key a signing function is given. -/
abbrev skBytes (q : KeyForm) : Nat := keySize p p.skLen q

/-- The contract of a signing function on `μ`, with a key of the form `q`. -/
def signEK (q : KeyForm) (stk : Nat) : Contract isa :=
  match q with
  | .encoded => signContract p RISCV64.abi stk
  | .matrix => matrixSignContract p RISCV64.abi stk

/-- The length of the key a verification function is given. -/
abbrev pkBytes (q : KeyForm) : Nat := keySize p p.pkLen q

/-- The contract of a verification function on `μ`, with a key of the form `q`. -/
def verifyEK (q : KeyForm) (stk : Nat) : Contract isa :=
  match q with
  | .encoded => verifyContract p RISCV64.abi stk
  | .matrix => matrixVerifyContract p RISCV64.abi stk

end

end VG.Proof.MlDsa.RISCV64.PreparedKey

namespace VG.Proof.MlDsa.RISCV64.Message

open VG VG.RISCV64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlDsa (KeyForm signWords)

/-! ## `sign_message` -/

section
variable (p : Params) (s : State)

/-- `sk` (of the form `q`), `msg`, `ctx`, `rnd`, `sig` and `scratch` (with that key). -/
abbrev skR (q : KeyForm) : Region := ⟨s.gpr .a0, PreparedKey.skBytes p q⟩
abbrev msgR : Region := ⟨s.gpr .a1, (s.gpr .a2).toNat⟩
abbrev ctxR : Region := ⟨s.gpr .a3, (s.gpr .a4).toNat⟩
abbrev rndR : Region := ⟨s.gpr .a5, 32⟩
abbrev sigR : Region := ⟨s.gpr .a6, p.sigLen⟩
abbrev scrR (q : KeyForm) : Region := ⟨s.gpr .a7, (signWords p q + 128) * 8⟩

end

/-- `sign_message`'s contract, with a key of the form `q`. -/
def signMessageEK (p : Params) (q : KeyForm) (stk : Nat) : Contract isa :=
  match q with
  | .encoded => signMessageContract p RISCV64.abi stk
  | .matrix => matrixSignMessageContract p RISCV64.abi stk

/-- `signMessageEK`'s precondition, by register. -/
structure MSPre (p : Params) (q : KeyForm) (STK : Nat) (s : State) : Prop where
  al : s.sp.toNat % 16 = 0
  stk : STK ≤ s.sp.toNat
  rd : s.rd = [skR p s q, msgR s, ctxR s, rndR s]
  wr : s.wr = [sigR p s, scrR p s q]
  kg : (skR p s q).Disjoint (sigR p s)
  kc : (skR p s q).Disjoint (scrR p s q)
  mg : (msgR s).Disjoint (sigR p s)
  mc : (msgR s).Disjoint (scrR p s q)
  cg : (ctxR s).Disjoint (sigR p s)
  cc : (ctxR s).Disjoint (scrR p s q)
  rg : (rndR s).Disjoint (sigR p s)
  rc : (rndR s).Disjoint (scrR p s q)
  gc : (sigR p s).Disjoint (scrR p s q)
  bk : (below s.sp STK).Disjoint (skR p s q)
  bm : (below s.sp STK).Disjoint (msgR s)
  bc : (below s.sp STK).Disjoint (ctxR s)
  br : (below s.sp STK).Disjoint (rndR s)
  bg : (below s.sp STK).Disjoint (sigR p s)
  bx : (below s.sp STK).Disjoint (scrR p s q)
  fk : (s.gpr .a0).toNat + PreparedKey.skBytes p q ≤ 2 ^ 64
  fm : (s.gpr .a1).toNat + (s.gpr .a2).toNat ≤ 2 ^ 64
  fc : (s.gpr .a3).toNat + (s.gpr .a4).toNat ≤ 2 ^ 64
  fr : (s.gpr .a5).toNat + 32 ≤ 2 ^ 64
  fg : (s.gpr .a6).toNat + p.sigLen ≤ 2 ^ 64
  fx : (s.gpr .a7).toNat + (signWords p q + 128) * 8 ≤ 2 ^ 64
  alk : q = .matrix → (s.gpr .a0).toNat % 8 = 0
  alx : (s.gpr .a7).toNat % 8 = 0
  kp : SecretHolds p q s.mem (s.gpr .a0)

theorem mspre_of {p : Params} {q : KeyForm} {n : Nat} {s : State}
    (h : (signMessageEK p q (n + 1)).pre s) : MSPre p q (n + 1) s := by
  cases q
  · simp only [signMessageEK] at h
    sig_pre [signMessageContract, signMessageSig, RISCV64.abi, RISCV64.argRegs] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, nofun, h25, trivial⟩
  · simp only [signMessageEK] at h
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, RISCV64.abi, RISCV64.argRegs] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, fun _ => h26.1, h26.2, h25⟩

/-! ## `verify_message_cached` -/

section
variable (p : Params) (s : State)

/-- `pk` (of the form `q`), `sig` and `scratch` (`msg` and `ctx` as signing's). -/
abbrev pkR (q : KeyForm) : Region := ⟨s.gpr .a0, PreparedKey.pkBytes p q⟩
abbrev vsigR : Region := ⟨s.gpr .a5, p.sigLen⟩
abbrev vscrR (q : KeyForm) : Region := ⟨s.gpr .a6, (Impl.MlDsa.verifyWords p q + 128) * 8⟩

end

/-- Most of `verifyMessageCachedContract`'s precondition, by register, with
the further regions `X` to read (its `tr`). -/
structure MVPre (p : Params) (q : KeyForm) (STK : Nat) (X : List Region) (s : State) : Prop where
  al : s.sp.toNat % 16 = 0
  stk : STK ≤ s.sp.toNat
  rd : s.rd = [pkR p s q, msgR s, ctxR s, vsigR p s] ++ X
  wr : s.wr = [vscrR p s q]
  kc : (pkR p s q).Disjoint (vscrR p s q)
  mc : (msgR s).Disjoint (vscrR p s q)
  cc : (ctxR s).Disjoint (vscrR p s q)
  gc : (vsigR p s).Disjoint (vscrR p s q)
  bk : (below s.sp STK).Disjoint (pkR p s q)
  bm : (below s.sp STK).Disjoint (msgR s)
  bc : (below s.sp STK).Disjoint (ctxR s)
  bg : (below s.sp STK).Disjoint (vsigR p s)
  bx : (below s.sp STK).Disjoint (vscrR p s q)
  fk : (s.gpr .a0).toNat + PreparedKey.pkBytes p q ≤ 2 ^ 64
  fm : (s.gpr .a1).toNat + (s.gpr .a2).toNat ≤ 2 ^ 64
  fc : (s.gpr .a3).toNat + (s.gpr .a4).toNat ≤ 2 ^ 64
  fg : (s.gpr .a5).toNat + p.sigLen ≤ 2 ^ 64
  fx : (s.gpr .a6).toNat + (Impl.MlDsa.verifyWords p q + 128) * 8 ≤ 2 ^ 64
  alk : q = .matrix → (s.gpr .a0).toNat % 8 = 0
  alx : (s.gpr .a6).toNat % 8 = 0

/-- `tr`. -/
abbrev trR (s : State) : Region := ⟨s.gpr .a7, 64⟩

/-- `verifyMessageCachedContract`'s precondition, by register: `MVPre`, reading `tr` too, which is
`H(pk, 64)`. -/
structure MVCPre (p : Params) (q : KeyForm) (STK : Nat) (s : State) : Prop where
  mv : MVPre p q STK [trR s] s
  tc : (vscrR p s q).Disjoint (trR s)
  bt : (below s.sp STK).Disjoint (trR s)
  ft : (s.gpr .a7).toNat + 64 ≤ 2 ^ 64
  tr : bytesAt s.mem (s.gpr .a7) 64 = pkTr (bytesAt s.mem (s.gpr .a0) p.pkLen)
  kp : PublicHolds p q s.mem (s.gpr .a0)

/-- `verify_message_cached`'s contract, with a key of the form `q`. -/
def verifyMessageEK (p : Params) (q : KeyForm) (stk : Nat) : Contract isa :=
  match q with
  | .encoded => verifyMessageCachedContract p RISCV64.abi stk
  | .matrix => matrixVerifyMessageContract p RISCV64.abi stk

theorem mvcpre_of {p : Params} {q : KeyForm} {n : Nat} {s : State}
    (h : (verifyMessageEK p q (n + 1)).pre s) : MVCPre p q (n + 1) s := by
  cases q
  · simp only [verifyMessageEK] at h
    sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22⟩ := h
    exact ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12, h13, h15, h16, h17, h18, h19, nofun, h22⟩, h8, h14, h20,
      h21, trivial⟩
  · simp only [verifyMessageEK] at h
    sig_pre [matrixVerifyMessageContract, matrixVerifyMessageSig, RISCV64.abi, RISCV64.argRegs] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23⟩ := h
    exact ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12, h13, h15, h16, h17, h18, h19, fun _ => h23.1, h23.2⟩, h8, h14, h20,
      h22, h21⟩

/-! ## The functions on `μ` -/

section
variable {p : Params} {stk : Nat} {x y : State}

open PreparedKey (skBytes pkBytes signEK verifyEK)

theorem sign_pre {q : KeyForm} {k m r g c : Addr} (g3 : x.gpr .a0 = k) (g4 : x.gpr .a1 = m) (g5 : x.gpr .a2 = r)
    (g6 : x.gpr .a3 = g) (g7 : x.gpr .a4 = c)
    (hrd : x.rd = [⟨k, skBytes p q⟩, ⟨m, 64⟩, ⟨r, 32⟩]) (hwr : x.wr = [⟨g, p.sigLen⟩, ⟨c, signWords p q * 8⟩])
    (hsp : stk ≤ x.sp.toNat) (hal : x.sp.toNat % 16 = 0) (alk : q = .matrix → k.toNat % 8 = 0)
    (alc : c.toNat % 8 = 0)
    (d1 : Region.Disjoint ⟨k, skBytes p q⟩ ⟨g, p.sigLen⟩)
    (d2 : Region.Disjoint ⟨k, skBytes p q⟩ ⟨c, signWords p q * 8⟩)
    (d3 : Region.Disjoint ⟨m, 64⟩ ⟨g, p.sigLen⟩) (d4 : Region.Disjoint ⟨m, 64⟩ ⟨c, signWords p q * 8⟩)
    (d5 : Region.Disjoint ⟨r, 32⟩ ⟨g, p.sigLen⟩) (d6 : Region.Disjoint ⟨r, 32⟩ ⟨c, signWords p q * 8⟩)
    (d7 : Region.Disjoint ⟨g, p.sigLen⟩ ⟨c, signWords p q * 8⟩)
    (b1 : (below x.sp stk).Disjoint ⟨k, skBytes p q⟩) (b2 : (below x.sp stk).Disjoint ⟨m, 64⟩)
    (b3 : (below x.sp stk).Disjoint ⟨r, 32⟩) (b4 : (below x.sp stk).Disjoint ⟨g, p.sigLen⟩)
    (b5 : (below x.sp stk).Disjoint ⟨c, signWords p q * 8⟩)
    (f1 : k.toNat + skBytes p q ≤ 2 ^ 64) (f2 : m.toNat + 64 ≤ 2 ^ 64) (f3 : r.toNat + 32 ≤ 2 ^ 64)
    (f4 : g.toNat + p.sigLen ≤ 2 ^ 64) (f5 : c.toNat + signWords p q * 8 ≤ 2 ^ 64)
    (hk : SecretHolds p q x.mem k) :
    (signEK p q stk).pre x := by
  cases q
  · simp only [signEK, skBytes, keySize] at hrd d1 d2 b1 f1 ⊢
    sig_pre [signContract, signSig, RISCV64.abi, RISCV64.argRegs]
    simp only [g3, g4, g5, g6, g7]
    and_intros
    -- Only the reserved stack depends on `stk`: split on it in those goals alone.
    all_goals first
      | with_reducible assumption
      | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil] <;> and_intros <;> first
          | with_reducible assumption | omega | skip)
      | omega
      | skip
    all_goals assumption
  · simp only [signEK, skBytes, keySize] at hrd d1 d2 b1 f1 ⊢
    replace alk := alk rfl
    sig_pre [matrixSignContract, matrixSignSig, RISCV64.abi, RISCV64.argRegs]
    simp only [g3, g4, g5, g6, g7]
    and_intros
    -- Only the reserved stack depends on `stk`: split on it in those goals alone.
    all_goals first
      | with_reducible assumption
      | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil] <;> and_intros <;> first
          | with_reducible assumption | omega | skip)
      | omega
      | skip
    all_goals assumption

theorem sign_post {q : KeyForm} (hp : (signEK p q stk).post x y) :
    Outcome (fun b => signMu p b (bytesAt x.mem (x.gpr .a0) p.skLen) (bytesAt x.mem (x.gpr .a1) 64)
      (bytesAt x.mem (x.gpr .a2) 32)) ((y.gpr .a0).setWidth 32) (bytesAt y.mem (x.gpr .a3) p.sigLen) := by
  cases q
  · simp only [signEK] at hp
    sig_post [signContract, signSig, RISCV64.abi, RISCV64.argRegs] at hp
    exact hp
  · simp only [signEK] at hp
    sig_post [matrixSignContract, matrixSignSig, RISCV64.abi, RISCV64.argRegs] at hp
    exact hp

theorem sign_pub {q : KeyForm} (hsp : x.sp = y.sp) (h3 : x.gpr .a0 = y.gpr .a0) (h4 : x.gpr .a1 = y.gpr .a1)
    (h5 : x.gpr .a2 = y.gpr .a2) (h6 : x.gpr .a3 = y.gpr .a3) (h7 : x.gpr .a4 = y.gpr .a4)
    (hf : keyFlag p.skLen q x.mem (x.gpr .a0) = keyFlag p.skLen q y.mem (y.gpr .a0))
    (hl : signLeak p (bytesAt x.mem (x.gpr .a0) p.skLen) (bytesAt x.mem (x.gpr .a1) 64)
        (bytesAt x.mem (x.gpr .a2) 32) =
      signLeak p (bytesAt y.mem (y.gpr .a0) p.skLen) (bytesAt y.mem (y.gpr .a1) 64)
        (bytesAt y.mem (y.gpr .a2) 32)) :
    (signEK p q stk).pub x y := by
  cases q
  · simp only [signEK]
    sig_pub [signContract, signSig, RISCV64.abi, RISCV64.argRegs]
    exact ⟨hsp, hl, h3, h4, h5, h6, h7⟩
  · simp only [signEK]
    sig_pub [matrixSignContract, matrixSignSig, RISCV64.abi, RISCV64.argRegs]
    exact ⟨hsp, congr (congrArg (fun f : BitVec 64 => HAppend.hAppend [f.toNat]) hf) hl, h3, h4, h5, h6, h7⟩

theorem verify_pre {q : KeyForm} {k m g c : Addr} (g3 : x.gpr .a0 = k) (g4 : x.gpr .a1 = m) (g5 : x.gpr .a2 = g)
    (g6 : x.gpr .a3 = c)
    (hrd : x.rd = [⟨k, pkBytes p q⟩, ⟨m, 64⟩, ⟨g, p.sigLen⟩]) (hwr : x.wr = [⟨c, Impl.MlDsa.verifyWords p q * 8⟩])
    (hsp : stk ≤ x.sp.toNat) (hal : x.sp.toNat % 16 = 0) (alk : q = .matrix → k.toNat % 8 = 0)
    (alc : c.toNat % 8 = 0)
    (d1 : Region.Disjoint ⟨k, pkBytes p q⟩ ⟨c, Impl.MlDsa.verifyWords p q * 8⟩)
    (d2 : Region.Disjoint ⟨m, 64⟩ ⟨c, Impl.MlDsa.verifyWords p q * 8⟩)
    (d3 : Region.Disjoint ⟨g, p.sigLen⟩ ⟨c, Impl.MlDsa.verifyWords p q * 8⟩)
    (b1 : (below x.sp stk).Disjoint ⟨k, pkBytes p q⟩) (b2 : (below x.sp stk).Disjoint ⟨m, 64⟩)
    (b3 : (below x.sp stk).Disjoint ⟨g, p.sigLen⟩) (b4 : (below x.sp stk).Disjoint ⟨c, Impl.MlDsa.verifyWords p q * 8⟩)
    (f1 : k.toNat + pkBytes p q ≤ 2 ^ 64) (f2 : m.toNat + 64 ≤ 2 ^ 64) (f3 : g.toNat + p.sigLen ≤ 2 ^ 64)
    (f4 : c.toNat + Impl.MlDsa.verifyWords p q * 8 ≤ 2 ^ 64) (hk : PublicHolds p q x.mem k) :
    (verifyEK p q stk).pre x := by
  cases q
  · simp only [verifyEK, pkBytes, keySize] at hrd d1 b1 f1 ⊢
    sig_pre [verifyContract, verifySig, RISCV64.abi, RISCV64.argRegs]
    simp only [g3, g4, g5, g6]
    and_intros
    -- Only the reserved stack depends on `stk`: split on it in those goals alone.
    all_goals first
      | with_reducible assumption
      | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil] <;> and_intros <;> first
          | with_reducible assumption | omega | skip)
      | omega
      | skip
    all_goals assumption
  · simp only [verifyEK, pkBytes, keySize] at hrd d1 b1 f1 ⊢
    replace alk := alk rfl
    sig_pre [matrixVerifyContract, matrixVerifySig, RISCV64.abi, RISCV64.argRegs]
    simp only [g3, g4, g5, g6]
    and_intros
    -- Only the reserved stack depends on `stk`: split on it in those goals alone.
    all_goals first
      | with_reducible assumption
      | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil] <;> and_intros <;> first
          | with_reducible assumption | omega | skip)
      | omega
      | skip
    all_goals assumption

theorem verify_post {q : KeyForm} (hp : (verifyEK p q stk).post x y) :
    let v := fun b => verifyMu p b (bytesAt x.mem (x.gpr .a0) p.pkLen) (bytesAt x.mem (x.gpr .a1) 64)
      (bytesAt x.mem (x.gpr .a2) p.sigLen)
    ((y.gpr .a0).setWidth 32 = 1 ∧ ∃ b, v b = some true) ∨
      ((y.gpr .a0).setWidth 32 = 0 ∧ v minBounds ≠ some true) := by
  cases q
  · simp only [verifyEK] at hp
    sig_post [verifyContract, verifySig, RISCV64.abi, RISCV64.argRegs] at hp
    exact hp
  · simp only [verifyEK] at hp
    sig_post [matrixVerifyContract, matrixVerifySig, RISCV64.abi, RISCV64.argRegs] at hp
    exact hp

theorem verify_pub {q : KeyForm} (hsp : x.sp = y.sp) (h3 : x.gpr .a0 = y.gpr .a0) (h4 : x.gpr .a1 = y.gpr .a1)
    (h5 : x.gpr .a2 = y.gpr .a2) (h6 : x.gpr .a3 = y.gpr .a3)
    (hf : keyFlag p.pkLen q x.mem (x.gpr .a0) = keyFlag p.pkLen q y.mem (y.gpr .a0))
    (hl : bytesAt x.mem (x.gpr .a0) p.pkLen ++ bytesAt x.mem (x.gpr .a1) 64 ++ bytesAt x.mem (x.gpr .a2) p.sigLen =
      bytesAt y.mem (y.gpr .a0) p.pkLen ++ bytesAt y.mem (y.gpr .a1) 64 ++ bytesAt y.mem (y.gpr .a2) p.sigLen) :
    (verifyEK p q stk).pub x y := by
  cases q
  · simp only [verifyEK]
    sig_pub [verifyContract, verifySig, RISCV64.abi, RISCV64.argRegs]
    exact ⟨hsp, congrArg leakBytes hl, h3, h4, h5, h6⟩
  · simp only [verifyEK]
    sig_pub [matrixVerifyContract, matrixVerifySig, RISCV64.abi, RISCV64.argRegs]
    exact ⟨hsp, congr (congrArg (fun f : BitVec 64 => HAppend.hAppend [f.toNat]) hf) (congrArg leakBytes hl), h3, h4, h5, h6⟩

end

end VG.Proof.MlDsa.RISCV64.Message
