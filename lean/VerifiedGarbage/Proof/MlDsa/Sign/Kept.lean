module

public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
public import VerifiedGarbage.Proof.MlDsa.PolyBytes
public import VerifiedGarbage.Spec.Zeroize
public import VerifiedGarbage.Proof.Framework.PublicOut
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.Framework.Scratch

/-!
# ML-DSA signing: the matrix it may leave in `scratch`, for every target

Signing may leave the matrix `Â` in its working space, which is public, being
a function of `ρ`: the bytes of its entries as stored (`aBytes`), if the
target's sampler, which stops after `B` bytes of each seed's stream, found
every entry (`AOkB`), and zeros if not.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Sign

open VG.Spec.MlDsa

/-- Each entry of `Â` has its 256 coefficients within `B` bytes of its stream. -/
def AOkB (B : Nat) (p : Params) (ρ : List Byte) : Prop :=
  ∀ e < p.k * p.ℓ, (rejNTTPoly B (aSeed ρ (e / p.ℓ) (e % p.ℓ))).isSome = true

instance (B : Nat) (p : Params) (ρ : List Byte) : Decidable (AOkB B p ρ) := by unfold AOkB; infer_instance

/-- The entries of `Â`, row by row, as stored, if a sampler that stops after
`B` bytes finds them all, and zeros if not. -/
def aBytes (B : Nat) (p : Params) (ρ : List Byte) : List Byte :=
  if AOkB B p ρ then VG.Proof.MlDsa.polysBytes (fun e => aF maxBounds.rejNTT ρ (e / p.ℓ) (e % p.ℓ)) (p.k * p.ℓ)
  else Spec.Zeroize.zeros (1024 * (p.k * p.ℓ))

theorem length_aBytes (B : Nat) (p : Params) (ρ : List Byte) : (aBytes B p ρ).length = 1024 * (p.k * p.ℓ) := by
  unfold aBytes; split
  · exact VG.Proof.MlDsa.length_polysBytes _ _
  · exact List.length_replicate

/-! ## What is left in `scratch` is public -/

/-- What code leaves in the `len` bytes at `scr`, an argument, is public, if it
is a function `keep` of what was there and of `key`, on which two runs that
agree on what is public agree. -/
theorem publicOut_of_kept {T : Target} {c : Prog T.isa} {A : Abi T.isa} {sig : Sig} {o : PublicOut sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post post' : sig.Post A.ptrBits}
    {writeArgs : Bool} {stack : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {κ : Type} (len : Nat) (scr : List (BitVec 64) → Addr) (key : List (BitVec 64) → Mem → κ)
    (keep : κ → List Nat → List Nat)
    (h : Verified T c (sig.contract A pre post' writeArgs stack leak))
    (hg : ∀ vs m, Curry.apply _ (o.given A.ptrBits) vs m = Spec.Zeroize.left m (scr vs) len)
    (ho : ∀ vs m m' r, Curry.apply _ (o.out A.ptrBits) vs m m' r = Spec.Zeroize.left m' (scr vs) len)
    (hk : ∀ vals, A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals → ∀ s₁ s₂,
      (sig.contract A pre post writeArgs stack leak).pub s₁ s₂ → key (vals s₁) (A.mem s₁) = key (vals s₂) (A.mem s₂))
    (hp : ∀ vs m m' r, Curry.apply _ post' vs m m' r →
      Spec.Zeroize.left m' (scr vs) len = keep (key vs m) (Spec.Zeroize.left m (scr vs) len)) :
    o.Of A c (sig.contract A pre post writeArgs stack leak) :=
  PublicOut.of_post h fun vals hv s₁ s₂ _ _ _ _ hpub hgiven h₁ h₂ => by
    rw [ho, ho, hp _ _ _ _ h₁, hp _ _ _ _ h₂, hk vals hv s₁ s₂ hpub, ← hg, ← hg, hgiven]

/-- Leaks that agree agree on `ρ`, the first 32 bytes of the key. -/
theorem signLeak_rho {p : Params} {sk sk' mu mu' rnd rnd' : List Byte} (hl : 32 ≤ sk.length) (hl' : 32 ≤ sk'.length)
    (h : signLeak p sk mu rnd = signLeak p sk' mu' rnd') : sk.take 32 = sk'.take 32 := by
  simp only [signLeak, skDecode, leakBytes] at h
  have e := List.append_inj_left h (by simp only [List.length_map, List.length_take, Nat.min_eq_left hl, Nat.min_eq_left hl'])
  exact (List.map_inj_right fun a b h => BitVec.eq_of_toNat_eq h).mp e

/-- The postcondition of `signContract`, with `scratch` left as `keep` says, of
`ρ` and what it held. -/
def signPostK (p : Params) (keep : List Byte → List Nat → List Nat) (pb : Nat) : (signSig p).Post pb :=
  fun sk mu rnd sig scratch m m' r =>
    Outcome (fun b => signMu p b (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
      (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m' sig p.sigLen) ∧
    Spec.Zeroize.left m' scratch (8 * scratchWords p) =
      keep ((Spec.Sha3.bytesAt m sk p.skLen).take 32) (Spec.Zeroize.left m scratch (8 * scratchWords p))

/-- `signContract`, with `scratch` left as `keep` says. -/
def signContractK (p : Params) (keep : List Byte → List Nat → List Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) :
    Contract M :=
  (signSig p).contract A (post := signPostK p keep A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun sk mu rnd _sig _scratch m =>
      signLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32))

/-- `signApi` with that contract: the forms that clean up a function's code take an `Api`. -/
def signApiK (api : Api) (p : Params) (keep : List Byte → List Nat → List Nat) : Api :=
  { api with contracts := some fun A stack => signContractK p keep A stack }

/-- `F` at the arguments `vs`. -/
theorem apply5 {α : Type} (F : Addr → Addr → Addr → Addr → Addr → α) :
    ∀ vs, Curry.apply [.addr, .addr, .addr, .addr, .addr] F vs =
    F (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) (vs.getD 3 0) (vs.getD 4 0)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem skLen_ge (p : Params) : 32 ≤ p.skLen := by
  unfold Params.skLen; omega

/-- Runs that agree on what is public agree on the leak. -/
theorem pub_leak {M : ISA} {A : Abi M} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat} {f : Curry (sig.words A.ptrBits) (Mem → List Nat)}
    {vals : M.State → List (BitVec 64)} (hv : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals)
    {s₁ s₂ : M.State} (h : (sig.contract A pre post wa stack (some f)).pub s₁ s₂) :
    Curry.apply _ f (vals s₁) (A.mem s₁) = Curry.apply _ f (vals s₂) (A.mem s₂) := by
  unfold Sig.contract at h
  dsimp only at h
  rw [hv] at h
  exact h.1.2

/-- What signing leaves in `scratch` is public, if it is what `keep` says. -/
theorem sign_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat} {p : Params}
    {keep : List Byte → List Nat → List Nat} (h : Verified T c (signContractK p keep A stack)) :
    (signScratchOut p).Of A c (signContract p A stack) := by
  unfold signScratchOut
  refine publicOut_of_kept (8 * scratchWords p) (fun vs => vs.getD 4 0)
    (fun vs m => (Spec.Sha3.bytesAt m (vs.getD 0 0) p.skLen).take 32) keep h ?_ ?_
    (fun vals hv s₁ s₂ hpub => ?_) (fun vs m m' r hq => ?_)
  · intro vs m; dsimp only
    exact congrFun (apply5 (α := Mem → List Nat) (fun _ _ _ _ s m => Spec.Zeroize.left m s (8 * scratchWords p)) vs) m
  · intro vs m m' r; dsimp only
    exact congrFun (congrFun (congrFun (apply5 (α := Mem → Mem → BitVec _ → List Nat)
      (fun _ _ _ _ s _ m' _ => Spec.Zeroize.left m' s (8 * scratchWords p)) vs) m) m') r
  · have hl := pub_leak hv hpub
    have e := fun s => congrFun (apply5 (α := Mem → List Nat) (fun sk mu rnd _sig _scratch m =>
      signLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32)) (vals s)) (A.mem s)
    exact signLeak_rho (by simp only [Spec.Sha3.bytesAt, List.length_map, List.length_range]; exact skLen_ge p)
      (by simp only [Spec.Sha3.bytesAt, List.length_map, List.length_range]; exact skLen_ge p)
      ((e s₁).symm.trans (hl.trans (e s₂)))
  · exact ((congrFun (congrFun (congrFun (apply5 (α := Mem → Mem → BitVec _ → Prop) (signPostK p keep A.ptrBits) vs) m)
      m') r).mp hq).2

/-! ## With a private matrix key -/

/-- The postcondition of `matrixSignContract`, with `scratch` left as `keep`
says, of the key's flag, `ρ` and what it held. -/
def matrixSignPostK (p : Params) (keep : BitVec 64 → List Byte → List Nat → List Nat) (pb : Nat) :
    (matrixSignSig p).Post pb :=
  fun sk mu rnd sig scratch m m' r =>
    Outcome (fun b => signMu p b (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64)
      (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m' sig p.sigLen) ∧
    Spec.Zeroize.left m' scratch (8 * matrixScratchWords p) =
      keep (matrixKeyFlag p.skLen m sk) ((Spec.Sha3.bytesAt m sk p.skLen).take 32)
        (Spec.Zeroize.left m scratch (8 * matrixScratchWords p))

/-- `matrixSignContract`, with `scratch` left as `keep` says. -/
def matrixSignContractK (p : Params) (keep : BitVec 64 → List Byte → List Nat → List Nat) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (matrixSignSig p).contract A
    (pre := fun sk _mu _rnd _sig _scratch m => MatrixSecretKey p m sk)
    (post := matrixSignPostK p keep A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun sk mu rnd _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++
        signLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32))

/-- `matrixSignApi` with that contract. -/
def matrixSignApiK (api : Api) (p : Params) (keep : BitVec 64 → List Byte → List Nat → List Nat) : Api :=
  { api with contracts := some fun A stack => matrixSignContractK p keep A stack }

/-- What signing with a private matrix key leaves in `scratch` is public, if it is what `keep` says. -/
theorem matrixSign_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat} {p : Params}
    {keep : BitVec 64 → List Byte → List Nat → List Nat} (h : Verified T c (matrixSignContractK p keep A stack)) :
    (matrixSignScratchOut p).Of A c (matrixSignContract p A stack) := by
  unfold matrixSignScratchOut
  refine publicOut_of_kept (8 * matrixScratchWords p) (fun vs => vs.getD 4 0)
    (fun vs m => (matrixKeyFlag p.skLen m (vs.getD 0 0), (Spec.Sha3.bytesAt m (vs.getD 0 0) p.skLen).take 32))
    (fun k => keep k.1 k.2) h ?_ ?_ (fun vals hv s₁ s₂ hpub => ?_) (fun vs m m' r hq => ?_)
  · intro vs m; dsimp only
    exact congrFun (apply5 (α := Mem → List Nat)
      (fun _ _ _ _ s m => Spec.Zeroize.left m s (8 * matrixScratchWords p)) vs) m
  · intro vs m m' r; dsimp only
    exact congrFun (congrFun (congrFun (apply5 (α := Mem → Mem → BitVec _ → List Nat)
      (fun _ _ _ _ s _ m' _ => Spec.Zeroize.left m' s (8 * matrixScratchWords p)) vs) m) m') r
  · have hl := pub_leak hv hpub
    have e := fun s => congrFun (apply5 (α := Mem → List Nat) (fun sk mu rnd _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++
        signLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m mu 64) (Spec.Sha3.bytesAt m rnd 32))
      (vals s)) (A.mem s)
    have hl' := (e s₁).symm.trans (hl.trans (e s₂))
    simp only [matrixKeyLeak, List.cons_append, List.nil_append, List.cons.injEq] at hl'
    refine Prod.ext (BitVec.eq_of_toNat_eq hl'.1) ?_
    exact signLeak_rho (by simp only [Spec.Sha3.bytesAt, List.length_map, List.length_range]; exact skLen_ge p)
      (by simp only [Spec.Sha3.bytesAt, List.length_map, List.length_range]; exact skLen_ge p) hl'.2
  · exact ((congrFun (congrFun (congrFun (apply5 (α := Mem → Mem → BitVec _ → Prop) (matrixSignPostK p keep A.ptrBits) vs)
      m) m') r).mp hq).2

/-! ## Signing a message -/

/-- `ρ`, the first 32 bytes of the key at `sk`, if the message can be formatted
with the context string. -/
def msgRho (p : Params) (m : Mem) (sk msg : Addr) (msgLen : Nat) (ctx : Addr) (ctxLen : Nat) :
    Option (List Byte) :=
  (formatMessage (Spec.Sha3.bytesAt m ctx ctxLen) (Spec.Sha3.bytesAt m msg msgLen)).map fun _ =>
    (Spec.Sha3.bytesAt m sk p.skLen).take 32

theorem signLeak_ne {p : Params} {sk mu rnd : List Byte} (hl : 32 ≤ sk.length) : signLeak p sk mu rnd ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [signLeak, skDecode, leakBytes, List.length_append, List.length_map, List.length_take,
    Nat.min_eq_left hl, List.length_nil] at this
  omega

/-- Leaks of signing messages that agree agree on whether the message could be
formatted, and then on `ρ`. -/
theorem msgLeak_rho {p : Params} {sk sk' M M' c c' r r' : List Byte} (hl : 32 ≤ sk.length) (hl' : 32 ≤ sk'.length)
    (h : signMessageLeak p sk M c r = signMessageLeak p sk' M' c' r') :
    (formatMessage c M).map (fun _ => sk.take 32) = (formatMessage c' M').map (fun _ => sk'.take 32) := by
  unfold signMessageLeak at h
  cases e : formatMessage c M <;> cases e' : formatMessage c' M' <;> rw [e, e'] at h <;> simp only [Option.map]
  · exact absurd h.symm (signLeak_ne hl')
  · exact absurd h (signLeak_ne hl)
  · exact congrArg some (signLeak_rho hl hl' h)

/-- Bytes within a region on which two memories agree. -/
theorem bytesAt_eqOn {m₁ m₂ : Mem} {p : Addr} {L n : Nat} (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a)
    (hn : n ≤ L) : Spec.Sha3.bytesAt m₂ p n = Spec.Sha3.bytesAt m₁ p n := by
  simp only [Spec.Sha3.bytesAt]
  exact List.map_congr_left fun i hi => (h _ (Region.contains_ofNat p (by have := List.mem_range.mp hi; omega))).symm

theorem msgRho_congr {p : Params} {m₁ m₂ : Mem} {sk msg ctx : Addr} {ml cl Ls Lm Lc : Nat}
    (hs : ∀ a, Region.Contains ⟨sk, Ls⟩ a 1 → m₁ a = m₂ a) (hm : ∀ a, Region.Contains ⟨msg, Lm⟩ a 1 → m₁ a = m₂ a)
    (hc : ∀ a, Region.Contains ⟨ctx, Lc⟩ a 1 → m₁ a = m₂ a) (h1 : p.skLen ≤ Ls) (h2 : ml ≤ Lm) (h3 : cl ≤ Lc) :
    msgRho p m₂ sk msg ml ctx cl = msgRho p m₁ sk msg ml ctx cl := by
  simp only [msgRho, bytesAt_eqOn hs h1, bytesAt_eqOn hm h2, bytesAt_eqOn hc h3]

/-- `F` at the arguments `vs`. -/
theorem apply8 {α : Type} {pb : Nat} (F : Addr → Addr → BitVec pb → Addr → BitVec pb → Addr → Addr → Addr → α) :
    ∀ vs, Curry.apply [.addr, .addr, .int pb, .addr, .int pb, .addr, .addr, .addr] F vs =
    F (vs.getD 0 0) (vs.getD 1 0) ((vs.getD 2 0).setWidth pb) (vs.getD 3 0) ((vs.getD 4 0).setWidth pb)
      (vs.getD 5 0) (vs.getD 6 0) (vs.getD 7 0)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

/-- The postcondition of `signMessageContract`, with `scratch` left as `keep`
says, of `msgRho` and what it held. -/
def signMessagePostK (p : Params) (keep : Option (List Byte) → List Nat → List Nat) (pb : Nat) :
    (signMessageSig p).Post pb :=
  fun sk msg msgLen ctx ctxLen rnd sig scratch m m' r =>
    (match formatMessage (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M' (Spec.Sha3.bytesAt m rnd 32)) r
          (Spec.Sha3.bytesAt m' sig p.sigLen)) ∧
    Spec.Zeroize.left m' scratch (8 * messageScratchWords p) =
      keep (msgRho p m sk msg msgLen.toNat ctx ctxLen.toNat) (Spec.Zeroize.left m scratch (8 * messageScratchWords p))

/-- `signMessageContract`, with `scratch` left as `keep` says. -/
def signMessageContractK (p : Params) (keep : Option (List Byte) → List Nat → List Nat) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (signMessageSig p).contract A (post := signMessagePostK p keep A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen rnd _sig _scratch m =>
      signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg msgLen.toNat)
        (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m rnd 32))

/-- `signMessageApi` with that contract. -/
def signMessageApiK (api : Api) (p : Params) (keep : Option (List Byte) → List Nat → List Nat) : Api :=
  { api with contracts := some fun A stack => signMessageContractK p keep A stack }

theorem bytesAt_sk_len (p : Params) (m : Mem) (sk : Addr) : 32 ≤ (Spec.Sha3.bytesAt m sk p.skLen).length := by
  simp only [Spec.Sha3.bytesAt, List.length_map, List.length_range]; exact skLen_ge p

/-- What signing a message leaves in `scratch` is public, if it is what `keep` says. -/
theorem signMessage_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat} {p : Params}
    {keep : Option (List Byte) → List Nat → List Nat} (h : Verified T c (signMessageContractK p keep A stack)) :
    (signMessageScratchOut p).Of A c (signMessageContract p A stack) := by
  unfold signMessageScratchOut
  refine publicOut_of_kept (8 * messageScratchWords p) (fun vs => vs.getD 7 0)
    (fun vs m => msgRho p m (vs.getD 0 0) (vs.getD 1 0) ((vs.getD 2 0).setWidth A.ptrBits).toNat (vs.getD 3 0)
      ((vs.getD 4 0).setWidth A.ptrBits).toNat) keep h ?_ ?_ (fun vals hv s₁ s₂ hpub => ?_) (fun vs m m' r hq => ?_)
  · intro vs m; dsimp only
    exact congrFun (apply8 (α := Mem → List Nat)
      (fun _ _ _ _ _ _ _ s m => Spec.Zeroize.left m s (8 * messageScratchWords p)) vs) m
  · intro vs m m' r; dsimp only
    exact congrFun (congrFun (congrFun (apply8 (α := Mem → Mem → BitVec _ → List Nat)
      (fun _ _ _ _ _ _ _ s _ m' _ => Spec.Zeroize.left m' s (8 * messageScratchWords p)) vs) m) m') r
  · have hl := pub_leak hv hpub
    have e := fun s => congrFun (apply8 (α := Mem → List Nat) (pb := A.ptrBits) (fun sk msg msgLen ctx ctxLen rnd _sig _scratch m =>
      signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg msgLen.toNat)
        (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m rnd 32)) (vals s)) (A.mem s)
    exact msgLeak_rho (bytesAt_sk_len p _ _) (bytesAt_sk_len p _ _) ((e s₁).symm.trans (hl.trans (e s₂)))
  · exact ((congrFun (congrFun (congrFun (apply8 (α := Mem → Mem → BitVec _ → Prop) (signMessagePostK p keep A.ptrBits) vs)
      m) m') r).mp hq).2

/-- The postcondition of `matrixSignMessageContract`, with `scratch` left as
`keep` says, of the key's flag, `msgRho` and what it held. -/
def matrixSignMessagePostK (p : Params) (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat) (pb : Nat) :
    (matrixSignMessageSig p).Post pb :=
  fun sk msg msgLen ctx ctxLen rnd sig scratch m m' r =>
    (match formatMessage (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M' (Spec.Sha3.bytesAt m rnd 32)) r
          (Spec.Sha3.bytesAt m' sig p.sigLen)) ∧
    Spec.Zeroize.left m' scratch (8 * matrixMessageScratchWords p) =
      keep (matrixKeyFlag p.skLen m sk) (msgRho p m sk msg msgLen.toNat ctx ctxLen.toNat)
        (Spec.Zeroize.left m scratch (8 * matrixMessageScratchWords p))

/-- `matrixSignMessageContract`, with `scratch` left as `keep` says. -/
def matrixSignMessageContractK (p : Params) (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat) {M : ISA}
    (A : Abi M) (stack : Nat := 0) : Contract M :=
  (matrixSignMessageSig p).contract A
    (pre := fun sk _msg _msgLen _ctx _ctxLen _rnd _sig _scratch m => MatrixSecretKey p m sk)
    (post := matrixSignMessagePostK p keep A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen rnd _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
        (Spec.Sha3.bytesAt m msg msgLen.toNat) (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m rnd 32))

/-- `matrixSignMessageApi` with that contract. -/
def matrixSignMessageApiK (api : Api) (p : Params) (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat) :
    Api :=
  { api with contracts := some fun A stack => matrixSignMessageContractK p keep A stack }

/-- What signing a message with a private matrix key leaves in `scratch` is
public, if it is what `keep` says. -/
theorem matrixSignMessage_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat} {p : Params}
    {keep : BitVec 64 → Option (List Byte) → List Nat → List Nat}
    (h : Verified T c (matrixSignMessageContractK p keep A stack)) :
    (matrixSignMessageScratchOut p).Of A c (matrixSignMessageContract p A stack) := by
  unfold matrixSignMessageScratchOut
  refine publicOut_of_kept (8 * matrixMessageScratchWords p) (fun vs => vs.getD 7 0)
    (fun vs m => (matrixKeyFlag p.skLen m (vs.getD 0 0), msgRho p m (vs.getD 0 0) (vs.getD 1 0)
      ((vs.getD 2 0).setWidth A.ptrBits).toNat (vs.getD 3 0) ((vs.getD 4 0).setWidth A.ptrBits).toNat))
    (fun k => keep k.1 k.2) h ?_ ?_ (fun vals hv s₁ s₂ hpub => ?_) (fun vs m m' r hq => ?_)
  · intro vs m; dsimp only
    exact congrFun (apply8 (α := Mem → List Nat)
      (fun _ _ _ _ _ _ _ s m => Spec.Zeroize.left m s (8 * matrixMessageScratchWords p)) vs) m
  · intro vs m m' r; dsimp only
    exact congrFun (congrFun (congrFun (apply8 (α := Mem → Mem → BitVec _ → List Nat)
      (fun _ _ _ _ _ _ _ s _ m' _ => Spec.Zeroize.left m' s (8 * matrixMessageScratchWords p)) vs) m) m') r
  · have hl := pub_leak hv hpub
    have e := fun s => congrFun (apply8 (α := Mem → List Nat) (pb := A.ptrBits) (fun sk msg msgLen ctx ctxLen rnd _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
        (Spec.Sha3.bytesAt m msg msgLen.toNat) (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m rnd 32))
      (vals s)) (A.mem s)
    have hl' := (e s₁).symm.trans (hl.trans (e s₂))
    simp only [matrixKeyLeak, List.cons_append, List.nil_append, List.cons.injEq] at hl'
    exact Prod.ext (BitVec.eq_of_toNat_eq hl'.1)
      (msgLeak_rho (bytesAt_sk_len p _ _) (bytesAt_sk_len p _ _) hl'.2)
  · exact ((congrFun (congrFun (congrFun (apply8 (α := Mem → Mem → BitVec _ → Prop)
      (matrixSignMessagePostK p keep A.ptrBits) vs) m) m') r).mp hq).2

/-! ## Signing a message deterministically -/

/-- `F` at the arguments `vs`. -/
theorem apply7 {α : Type} {pb : Nat} (F : Addr → Addr → BitVec pb → Addr → BitVec pb → Addr → Addr → α) :
    ∀ vs, Curry.apply [.addr, .addr, .int pb, .addr, .int pb, .addr, .addr] F vs =
    F (vs.getD 0 0) (vs.getD 1 0) ((vs.getD 2 0).setWidth pb) (vs.getD 3 0) ((vs.getD 4 0).setWidth pb)
      (vs.getD 5 0) (vs.getD 6 0)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

/-- The postcondition of `signMessageDeterministicContract`, with `scratch` left
as `keep` says, of `msgRho` and what it held. -/
def signMessageDetPostK (p : Params) (keep : Option (List Byte) → List Nat → List Nat) (pb : Nat) :
    (signMessageDeterministicSig p).Post pb :=
  fun sk msg msgLen ctx ctxLen sig scratch m m' r =>
    (match formatMessage (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M' deterministicRnd) r
          (Spec.Sha3.bytesAt m' sig p.sigLen)) ∧
    Spec.Zeroize.left m' scratch (8 * messageScratchWords p) =
      keep (msgRho p m sk msg msgLen.toNat ctx ctxLen.toNat) (Spec.Zeroize.left m scratch (8 * messageScratchWords p))

/-- `signMessageDeterministicContract`, with `scratch` left as `keep` says. -/
def signMessageDetContractK (p : Params) (keep : Option (List Byte) → List Nat → List Nat) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (signMessageDeterministicSig p).contract A (post := signMessageDetPostK p keep A.ptrBits) (writeArgs := true)
    (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen _sig _scratch m =>
      signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg msgLen.toNat)
        (Spec.Sha3.bytesAt m ctx ctxLen.toNat) deterministicRnd)

/-- `signMessageDeterministicApi` with that contract. -/
def signMessageDetApiK (api : Api) (p : Params) (keep : Option (List Byte) → List Nat → List Nat) : Api :=
  { api with contracts := some fun A stack => signMessageDetContractK p keep A stack }

/-- What signing a message deterministically leaves in `scratch` is public, if it is what `keep` says. -/
theorem signMessageDet_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat} {p : Params}
    {keep : Option (List Byte) → List Nat → List Nat} (h : Verified T c (signMessageDetContractK p keep A stack)) :
    (signMessageDeterministicScratchOut p).Of A c (signMessageDeterministicContract p A stack) := by
  unfold signMessageDeterministicScratchOut
  refine publicOut_of_kept (8 * messageScratchWords p) (fun vs => vs.getD 6 0)
    (fun vs m => msgRho p m (vs.getD 0 0) (vs.getD 1 0) ((vs.getD 2 0).setWidth A.ptrBits).toNat (vs.getD 3 0)
      ((vs.getD 4 0).setWidth A.ptrBits).toNat) keep h ?_ ?_ (fun vals hv s₁ s₂ hpub => ?_) (fun vs m m' r hq => ?_)
  · intro vs m; dsimp only
    exact congrFun (apply7 (α := Mem → List Nat)
      (fun _ _ _ _ _ _ s m => Spec.Zeroize.left m s (8 * messageScratchWords p)) vs) m
  · intro vs m m' r; dsimp only
    exact congrFun (congrFun (congrFun (apply7 (α := Mem → Mem → BitVec _ → List Nat)
      (fun _ _ _ _ _ _ s _ m' _ => Spec.Zeroize.left m' s (8 * messageScratchWords p)) vs) m) m') r
  · have hl := pub_leak hv hpub
    have e := fun s => congrFun (apply7 (α := Mem → List Nat) (pb := A.ptrBits) (fun sk msg msgLen ctx ctxLen _sig _scratch m =>
      signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg msgLen.toNat)
        (Spec.Sha3.bytesAt m ctx ctxLen.toNat) deterministicRnd) (vals s)) (A.mem s)
    exact msgLeak_rho (bytesAt_sk_len p _ _) (bytesAt_sk_len p _ _) ((e s₁).symm.trans (hl.trans (e s₂)))
  · exact ((congrFun (congrFun (congrFun (apply7 (α := Mem → Mem → BitVec _ → Prop) (signMessageDetPostK p keep A.ptrBits) vs)
      m) m') r).mp hq).2

/-- The postcondition of `matrixSignMessageDeterministicContract`, with
`scratch` left as `keep` says, of the key's flag, `msgRho` and what it held. -/
def matrixSignMessageDetPostK (p : Params) (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat) (pb : Nat) :
    (matrixSignMessageDeterministicSig p).Post pb :=
  fun sk msg msgLen ctx ctxLen sig scratch m m' r =>
    (match formatMessage (Spec.Sha3.bytesAt m ctx ctxLen.toNat) (Spec.Sha3.bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M' deterministicRnd) r
          (Spec.Sha3.bytesAt m' sig p.sigLen)) ∧
    Spec.Zeroize.left m' scratch (8 * matrixMessageScratchWords p) =
      keep (matrixKeyFlag p.skLen m sk) (msgRho p m sk msg msgLen.toNat ctx ctxLen.toNat)
        (Spec.Zeroize.left m scratch (8 * matrixMessageScratchWords p))

/-- `matrixSignMessageDeterministicContract`, with `scratch` left as `keep` says. -/
def matrixSignMessageDetContractK (p : Params) (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat)
    {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (matrixSignMessageDeterministicSig p).contract A
    (pre := fun sk _msg _msgLen _ctx _ctxLen _sig _scratch m => MatrixSecretKey p m sk)
    (post := matrixSignMessageDetPostK p keep A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
        (Spec.Sha3.bytesAt m msg msgLen.toNat) (Spec.Sha3.bytesAt m ctx ctxLen.toNat) deterministicRnd)

/-- `matrixSignMessageDeterministicApi` with that contract. -/
def matrixSignMessageDetApiK (api : Api) (p : Params)
    (keep : BitVec 64 → Option (List Byte) → List Nat → List Nat) : Api :=
  { api with contracts := some fun A stack => matrixSignMessageDetContractK p keep A stack }

/-- What signing a message deterministically with a private matrix key leaves
in `scratch` is public, if it is what `keep` says. -/
theorem matrixSignMessageDet_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat} {p : Params}
    {keep : BitVec 64 → Option (List Byte) → List Nat → List Nat}
    (h : Verified T c (matrixSignMessageDetContractK p keep A stack)) :
    (matrixSignMessageDeterministicScratchOut p).Of A c (matrixSignMessageDeterministicContract p A stack) := by
  unfold matrixSignMessageDeterministicScratchOut
  refine publicOut_of_kept (8 * matrixMessageScratchWords p) (fun vs => vs.getD 6 0)
    (fun vs m => (matrixKeyFlag p.skLen m (vs.getD 0 0), msgRho p m (vs.getD 0 0) (vs.getD 1 0)
      ((vs.getD 2 0).setWidth A.ptrBits).toNat (vs.getD 3 0) ((vs.getD 4 0).setWidth A.ptrBits).toNat))
    (fun k => keep k.1 k.2) h ?_ ?_ (fun vals hv s₁ s₂ hpub => ?_) (fun vs m m' r hq => ?_)
  · intro vs m; dsimp only
    exact congrFun (apply7 (α := Mem → List Nat)
      (fun _ _ _ _ _ _ s m => Spec.Zeroize.left m s (8 * matrixMessageScratchWords p)) vs) m
  · intro vs m m' r; dsimp only
    exact congrFun (congrFun (congrFun (apply7 (α := Mem → Mem → BitVec _ → List Nat)
      (fun _ _ _ _ _ _ s _ m' _ => Spec.Zeroize.left m' s (8 * matrixMessageScratchWords p)) vs) m) m') r
  · have hl := pub_leak hv hpub
    have e := fun s => congrFun (apply7 (α := Mem → List Nat) (pb := A.ptrBits) (fun sk msg msgLen ctx ctxLen _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
        (Spec.Sha3.bytesAt m msg msgLen.toNat) (Spec.Sha3.bytesAt m ctx ctxLen.toNat) deterministicRnd)
      (vals s)) (A.mem s)
    have hl' := (e s₁).symm.trans (hl.trans (e s₂))
    simp only [matrixKeyLeak, List.cons_append, List.nil_append, List.cons.injEq] at hl'
    exact Prod.ext (BitVec.eq_of_toNat_eq hl'.1)
      (msgLeak_rho (bytesAt_sk_len p _ _) (bytesAt_sk_len p _ _) hl'.2)
  · exact ((congrFun (congrFun (congrFun (apply7 (α := Mem → Mem → BitVec _ → Prop)
      (matrixSignMessageDetPostK p keep A.ptrBits) vs) m) m') r).mp hq).2

end VG.Proof.MlDsa.Sign

end
