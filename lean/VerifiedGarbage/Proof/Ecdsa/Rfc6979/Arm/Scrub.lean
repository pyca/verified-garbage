module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.EcKey.Local
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.TableSat
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFns
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubTab
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public meta import Lean

-- separate module: what every curve's signing on 32-bit ARM needs to be scrubbed, not one curve's proof

/-!
# Deterministic ECDSA on 32-bit ARM, without secret residue

The postcondition of `vg_ecdsa_<curve>_sign` reads the memory on return only
within `out` (`Arm.Scrub.PostOut`), as on RISC-V
(`Proof/Ecdsa/Rfc6979/RISCV64/Scrub.lean`): each implementation, generic over
the HMAC implementations its table holds, which it calls indirectly, is
emitted followed by a wipe of the stack its contract reserves and
instructions that set the registers a callee may change, but the result, and
the flags to constants (`Impl.Ecdsa.Arm.Fn`), and proven so by
`Arm.Scrub.verifiedScrubbedAllFns` (`Proof.Ecdsa.Arm.Fn`), as its contract
also makes the core's address public (`Abi.withFns`).

What that cleanup needs of the code (its frames within the 560 bytes the
contract reserves, and indirect calls only of the core and of functions of
its table: `sign_fns_of`), and the body's 544 bytes the proof of the function
needs (`inner_stack_of`), are proven once, for any curve's configuration
(`sign_okT`), also one whose core uses `x` bytes more and calls the functions
`fns` by their addresses (`framedSignF`): from the code's own shape (`CodeOkT`,
`Proof/Rsa/Arm/ScrubTab.lean`), from what the curve's core states of its own
code (`CodeOk`, by `lit_decide` where the curve is proven), and from what each
HMAC implementation of the table states of its own (`HVar.scrub`): no HMAC
function's code is evaluated. `CodeOkT.icallsK` (`Proof/HmacTable/Arm.lean`) is `CodeOkT.icalls` for
called functions whose frames use some stack (HMAC's `finalize` pushes 8
bytes, its `init` for a key of any length 16), and `sign_okT_tac` walks the code as `code_okT` does, splitting the
choices the configuration makes (`Cfg.prepH`) and taking the core's code
from a hypothesis.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.Arm.Scrub

open VG.Arm VG.Arm.Scrub VG.Arm.Rec
open VG.Proof.HmacTable.Arm (HVar tables)

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

/-- The postcondition reads the memory on return only within `out`. -/
theorem signOut (T : Spec.Ecdsa.Rfc6979.TableInstance) (cs : List (String × List (BitVec 64)))
    (vs : List HVar) (coN : String) {stack : Nat} {fns : List String} :
    PostOut (specK T cs vs coN stack fns) (T.signSig.retBits 32) :=
  postOut_of_local (((ScrubAbi.consts cs).withFns (coN :: fns)).tables _ _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [out, d, dg, dl, sc, hm], _ =>
      simp only [Spec.Ecdsa.Rfc6979.TableInstance.signSig, Sig.bufs, List.mem_cons,
        forall_eq_or_imp, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := 2 * T.ecdsa.curve.len) (Nat.le_refl _) hb.1
      intro H F h1 h2
      have h' := h H F h1 h2
      revert h'
      split
      · exact fun h' => ⟨h'.1, e.trans h'.2⟩
      · exact fun h' => ⟨h'.1, e.trans h'.2⟩

open VG.Proof.Rsa.Arm.Scrub (CodeOkT CodeOkT.block CodeOkT.seq CodeOkT.ite CodeOkT.loop CodeOkT.call
  CodeOkT.alloc CodeOkT.push CodeOkT.ofOk scrubSideF_ofT)
open VG.Impl.Ecdsa.Rfc6979.Arm (Cfg Fns)
open VG.Proof.HmacTable.Arm (CodeOkT.icallsK fnsOf_init fnsOf_upd fnsOf_fin)

/-- `CodeOkT.icallsK` of functions that may call others of `T` indirectly. -/
theorem CodeOkT.icallsT {i : Instr} {k n : Nat} {T : List String} (hi : i.leavesFpK = true) (hk : k ≤ n) :
    ∀ {ts : List (String × Prog isa)}, (∀ p ∈ ts, CodeOkT p.2 k T ∧ p.1 ∈ T) → CodeOkT (Code.icalls i ts) n T
  | [], _ => CodeOkT.block
  | (f, b) :: ts, h => by
    obtain ⟨hb, hf⟩ := h (f, b) List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := CodeOkT.icallsT (i := i) hi hk fun p hp => h p (List.mem_cons_of_mem _ hp)
    refine ⟨Nat.max_le.mpr ⟨Nat.le_trans hb.1 hk, h1⟩, ?_, ?_⟩
    on_goal 2 =>
      show ((i.leavesFpK && fpOk b) && fpOk (Code.icalls i ts)) = true
      rw [hi, hb.2.2, h3]; rfl
    show ((f :: inames b ++ inames (Code.icalls i ts)).all _) = true
    simp only [List.cons_append, List.all_cons, List.all_append, h2, hb.2.1, decide_eq_true hf, Bool.and_self]

theorem CodeOkT.mono {c : Prog isa} {n n' : Nat} {T T' : List String} (h : CodeOkT c n T) (hn : n ≤ n')
    (hT : ∀ f ∈ T, f ∈ T') : CodeOkT c n' T' := by
  refine ⟨Nat.le_trans h.1 hn, ?_, h.2.2⟩
  have h2 := h.2.1
  simp only [List.all_eq_true, decide_eq_true_eq] at h2 ⊢
  exact fun f hf => hT f (h2 f hf)

open Lean Meta in
/-- `codeHead` (`Proof/Rsa/Arm/ScrubTab.lean`), stopping also at a choice
(`ite`), which `signOkTStep` splits. -/
meta partial def signCodeHead (c : Expr) : MetaM Expr := do
  let c := (← instantiateMVars c).headBeta
  let f := c.getAppFn
  if f.isFVar || c.isAppOf ``Code.icalls || c.isAppOf ``ite then return c
  if let some n := f.constName? then
    if n == ``Code.block || n == ``Code.seq || n == ``Code.ite || n == ``Code.loop ||
        n == ``Code.call || n == ``Code.frame || n == ``Code.icall then return c
  match ← unfoldDefinition? c with
  | some c' => signCodeHead c'
  | none =>
    let c' ← whnfCore c
    if c' == c then return c else signCodeHead c'

open Lean Meta Elab Tactic in
/-- One step of `sign_okT_tac` on the goal `g`: `code_okT`'s, but an indirect
call by `CodeOkT.icallsK` of functions that use at most 16 bytes of stack, or
by `CodeOkT.icallsT` for the core, a choice of the configuration (`ite`) split, and
code that is no constructor (the core, `Cfg.coreC`) by a hypothesis that it
uses at most 16 bytes (`CodeOk`). -/
meta def signOkTStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some (c, n, T) := (do
      guard (tgt.isAppOfArity ``CodeOkT 3)
      pure (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2)) | return [g]
  let run (g : MVarId) (stx : TacticM Syntax) : TacticM (List MVarId) := do
    setGoals [g]; evalTactic (← stx); getGoals
  let c ← signCodeHead c
  let g ← g.replaceTargetDefEq (mkApp3 (mkConst ``CodeOkT) c n T)
  if c.isAppOf ``ite then return ← run g `(tactic| split)
  if c.isAppOf ``Code.icalls then
    return ← run g `(tactic|
      first | exact CodeOkT.icallsK (k := 16) rfl (by decide) ‹_› | exact CodeOkT.icallsT rfl (by decide) ‹_›)
  match c.getAppFn.constName? with
  | some ``Code.block => run g `(tactic| exact CodeOkT.block)
  | some ``Code.seq => run g `(tactic| apply CodeOkT.seq)
  | some ``Code.ite => run g `(tactic| apply CodeOkT.ite)
  | some ``Code.loop => run g `(tactic| apply CodeOkT.loop)
  | some ``Code.call => run g `(tactic| apply CodeOkT.call)
  | some ``Code.frame =>
    let i ← whnfD (c.getArg! 2)
    if i.isAppOf ``VG.Arm.Instr.push then run g `(tactic| apply CodeOkT.push (by decide))
    else if i.isAppOf ``VG.Arm.Instr.alloc then run g `(tactic| apply CodeOkT.alloc (by decide))
    else throwError "sign_okT_tac: a frame of {i}"
  | _ => run g `(tactic| exact CodeOkT.ofOk (CodeOk.mono (n := 16) ‹_› (by decide)))

/-- Walk signing's code by the rules of `CodeOkT` (`signOkTStep`). -/
elab "sign_okT_tac" : tactic => do
  let mut todo ← Lean.Elab.Tactic.getGoals
  let mut rest := []
  while !todo.isEmpty do
    let g := todo.head!
    todo := todo.tail!
    let gs ← signOkTStep g
    if gs == [g] then rest := rest ++ [g] else todo := gs ++ todo
  Lean.Elab.Tactic.setGoals rest

/-- What the cleanup needs of signing's body, for any curve's configuration
`c`: its frames use at most the 544 bytes below the function's two frames, and `x` more,
and it calls indirectly only functions named in `T`, given that of the
functions of the table (`hi`, `hu`, `hf`) and of the core (`hc`), which it
calls by its address. -/
theorem inner_okT (c : Cfg) {T : List String} {x : Nat} (hx : x = 0 ∨ x = 8)
    (hi : ∀ p ∈ c.f.init, CodeOk p.2 16 ∧ p.1 ∈ T) (hu : ∀ p ∈ c.f.upd, CodeOk p.2 16 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ c.f.fin, CodeOk p.2 16 ∧ p.1 ∈ T) (hc : ∀ p ∈ [(c.coreN, c.coreC)], CodeOkT p.2 (24 + x) T ∧ p.1 ∈ T) :
    CodeOkT c.inner (544 + x) T := by
  rcases hx with rfl | rfl <;> sign_okT_tac

/-- And of the function: its two frames and the body's stack. -/
theorem sign_okT (c : Cfg) {T : List String} {x : Nat} (hx : x = 0 ∨ x = 8)
    (hi : ∀ p ∈ c.f.init, CodeOk p.2 16 ∧ p.1 ∈ T) (hu : ∀ p ∈ c.f.upd, CodeOk p.2 16 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ c.f.fin, CodeOk p.2 16 ∧ p.1 ∈ T) (hc : ∀ p ∈ [(c.coreN, c.coreC)], CodeOkT p.2 (24 + x) T ∧ p.1 ∈ T) :
    CodeOkT c.sign (560 + x) T := by
  have h := inner_okT c hx hi hu hf hc
  rcases hx with rfl | rfl <;>
    exact CodeOkT.push (by decide) (CodeOkT.seq CodeOkT.block (CodeOkT.seq
      (CodeOkT.push (by decide) (CodeOkT.call h)) CodeOkT.block))

section
variable {cfg : Cfg} {vs : List HVar} {fns : List String} {x : Nat} (hfs : cfg.f = HmacTable.Arm.fnsOf vs)
  (hx : x = 0 ∨ x = 8) (hc : CodeOkT cfg.coreC (24 + x) fns)
include hfs hc

/-- The functions of `tables vs`, the core and the functions it calls, named in `T`. -/
theorem okT_args :
    (∀ p ∈ cfg.f.init, CodeOk p.2 16 ∧ p.1 ∈ cfg.coreN :: (fns ++ tableFns [("hmac", tables vs)])) ∧
    (∀ p ∈ cfg.f.upd, CodeOk p.2 16 ∧ p.1 ∈ cfg.coreN :: (fns ++ tableFns [("hmac", tables vs)])) ∧
    (∀ p ∈ cfg.f.fin, CodeOk p.2 16 ∧ p.1 ∈ cfg.coreN :: (fns ++ tableFns [("hmac", tables vs)])) ∧
    (∀ p ∈ [(cfg.coreN, cfg.coreC)], CodeOkT p.2 (24 + x) (cfg.coreN :: (fns ++ tableFns [("hmac", tables vs)])) ∧
      p.1 ∈ cfg.coreN :: (fns ++ tableFns [("hmac", tables vs)])) := by
  have hm {n : String} (h : n ∈ tableFns [("hmac", tables vs)]) :
      n ∈ cfg.coreN :: (fns ++ tableFns [("hmac", tables vs)]) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ h)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (hfs ▸ fnsOf_init vs) p hp; exact ⟨h₁, hm h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hfs ▸ fnsOf_upd vs) p hp; exact ⟨h₁, hm h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hfs ▸ fnsOf_fin vs) p hp; exact ⟨h₁, hm h₂⟩
  · rw [List.mem_singleton] at hp; subst hp
    exact ⟨CodeOkT.mono hc (Nat.le_refl _) fun f hf => List.mem_cons_of_mem _ (List.mem_append_left _ hf),
        List.mem_cons_self⟩

include hx

/-- The body's stack, as the proof of the function needs it. -/
theorem inner_stack_ofF {c : Prog isa} (e : c = cfg.inner) : VG.Arm.FrameStack.armStack c ≤ 544 + x := by
  obtain ⟨hi, hu, hf, hk⟩ := okT_args hfs hc
  exact e ▸ (inner_okT cfg hx hi hu hf hk).1

/-- What the cleanup needs of the function: its stack, and that it calls
indirectly only the core and its functions, whose addresses are public, and the table's functions,
and that it leaves the frame pointer to frame records. -/
theorem sign_fns_ofF {c : Prog isa} (e : c = cfg.sign) :
    VG.Arm.FrameStack.armStack c ≤ 560 + x ∧ fnsCall c (cfg.coreN :: fns) [("hmac", tables vs)] = true ∧
      fpOk c = true := by
  obtain ⟨hi, hu, hf, hk⟩ := okT_args hfs hc
  obtain ⟨h₁, h₂, h₃⟩ := sign_okT cfg hx hi hu hf hk
  subst e
  refine ⟨h₁, ?_, h₃⟩
  simp only [fnsCall, List.all_eq_true, decide_eq_true_eq] at h₂ ⊢
  intro f hf'
  rcases List.mem_cons.mp (h₂ f hf') with e | e
  · exact .inl (List.mem_cons.mpr (.inl e))
  · exact (List.mem_append.mp e).imp (List.mem_cons_of_mem _) id

end

/-- `inner_stack_ofF` of a core that calls nothing indirectly. -/
theorem inner_stack_of {cfg : Cfg} {vs : List HVar} {c : Prog isa} (e : c = cfg.inner)
    (hfs : cfg.f = HmacTable.Arm.fnsOf vs) (hc : CodeOk cfg.coreC 16) :
    VG.Arm.FrameStack.armStack c ≤ 544 :=
  inner_stack_ofF (x := 0) (fns := []) hfs (.inl rfl) (CodeOkT.ofOk (hc.mono (by decide))) e

/-- `sign_fns_ofF` of a core that calls nothing indirectly. -/
theorem sign_fns_of {cfg : Cfg} {vs : List HVar} {c : Prog isa} (e : c = cfg.sign)
    (hfs : cfg.f = HmacTable.Arm.fnsOf vs) (hc : CodeOk cfg.coreC 16) :
    VG.Arm.FrameStack.armStack c ≤ 560 ∧ fnsCall c [cfg.coreN] [("hmac", tables vs)] = true ∧
      fpOk c = true :=
  sign_fns_ofF (x := 0) (fns := []) hfs (.inl rfl) (CodeOkT.ofOk (hc.mono (by decide))) e

/-- Signing's code `c'` (`c`, as its proof names it), with its cleanup, in a frame with a frame record: under the contract of 16 bytes of stack
more, which a state satisfies. -/
theorem framedSignF {T : Spec.Ecdsa.Rfc6979.TableInstance} {cs : List (String × List (BitVec 64))} {coN : String}
    {fns : List String} {x : Nat} (hx : x = 0 ∨ x = 8) {c c' : Prog isa} (e : c = c')
    (h : Verified target c (specK T cs VG.Proof.HmacTable.Arm.vars coN (560 + x) fns) ∧
      ∃ s, (specK T cs VG.Proof.HmacTable.Arm.vars coN (576 + x) fns).pre s)
    (hs : VG.Arm.FrameStack.armStack c ≤ 560 + x ∧
      fnsCall c (coN :: fns) [("hmac", tables VG.Proof.HmacTable.Arm.vars)] = true ∧ fpOk c = true) :
    VerifiedScrubbed target (Impl.Frame.Arm.framed 2 (Impl.Scrub.Arm.scrubAll 32 (560 + x) c'))
      (specK T cs VG.Proof.HmacTable.Arm.vars coN (576 + x) fns) 32 := by
  have hn : FrameOk (560 + x) := by rcases hx with rfl | rfl <;> decide
  exact e ▸ framedOf (Proof.EcKey.sign_local T _) h.2
    (verifiedScrubbedAllFns (A := abi.withConsts _) (ScrubAbi.consts _) h.1 (signOut T cs _ coN) hs.1 hn hs.2.1
        hs.2.2 rfl)
    (fs := (coN :: fns) ++ tableFns [("hmac", tables VG.Proof.HmacTable.Arm.vars)])
    (hA := ⟨((MoveAbi.consts _ _ rfl).fns (coN :: fns)).tables _ rfl, fun _ _ hp n hn => (List.mem_append.mp hn).elim
      (hp.1.2 n) (tables_pub_syms hp n)⟩)
    (hc := .of_fnsCall hs.1 hs.2.1 _) (hN := Nat.add_right_comm 560 16 x) (hp := rfl)

/-- `framedSignF` of a core that calls nothing indirectly. -/
theorem framedSign {T : Spec.Ecdsa.Rfc6979.TableInstance} {cs : List (String × List (BitVec 64))} {coN : String}
    {c c' : Prog isa} (e : c = c')
    (h : Verified target c (specK T cs VG.Proof.HmacTable.Arm.vars coN) ∧ ∃ s, (specK T cs VG.Proof.HmacTable.Arm.vars coN 576).pre s)
    (hs : VG.Arm.FrameStack.armStack c ≤ 560 ∧ fnsCall c [coN] [("hmac", tables VG.Proof.HmacTable.Arm.vars)] = true ∧
      fpOk c = true) :
    VerifiedScrubbed target (Impl.Frame.Arm.framed 2 (Impl.Scrub.Arm.scrubAll 32 560 c'))
      (specK T cs VG.Proof.HmacTable.Arm.vars coN 576) 32 :=
  framedSignF (x := 0) (.inl rfl) e h hs

end VG.Proof.Ecdsa.Rfc6979.Arm.Scrub
