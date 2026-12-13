module

public import VerifiedGarbage.Impl.X25519.RISCV64.Fn
public import VerifiedGarbage.Proof.Ed25519.RISCV64.Comb
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.X25519.Contract
public import VerifiedGarbage.Proof.X25519.RISCV64.Base
public import VerifiedGarbage.Proof.X25519.RISCV64.R64.Verified
public import VerifiedGarbage.Proof.Xdh.RISCV64
public import VerifiedGarbage.Spec.X25519.Contract
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Ed25519.RISCV64.Comb
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.X25519.Contract
meta import VerifiedGarbage.Proof.X25519.RISCV64.Base
meta import VerifiedGarbage.Proof.X25519.RISCV64.R64.Verified
meta import VerifiedGarbage.Proof.Xdh.RISCV64
meta import VerifiedGarbage.Spec.X25519.Contract
meta import VerifiedGarbage.TCB.RISCV64.Target

/-!
# `vg_x25519_base` on RISC-V, verified

The function meets `x25519BaseContract` under `abi.withConsts combConsts`
(the comb's table), with no stack: the proof against the contract's facts
by register (`baseC`: `baseR` without the table, and what the table adds),
which it implies (`consts_implies`), and a state satisfying it, with the
table at `0x100000`. Only the pointers and the table's address are public
(`x25519Base_ct`, by taint tracking: the scalar's digits select the table's
entries and the signs only by masks).
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.Base

open VG VG.RISCV64 VG.Impl.Ed25519.RISCV64 VG.Impl.X25519.RISCV64.Base
open VG.Proof.Ed25519.RISCV64

/-- `x25519BaseContract` by register, without the table: `out` in `a0`, `scalar` in `a1`,
`scratch` in `a2`. -/
def baseR : Contract isa where
  pre s :=
    let out : Region := ⟨s.gpr .a0, 32⟩
    let sc : Region := ⟨s.gpr .a1, 32⟩
    let ws : Region := ⟨s.gpr .a2, 8192⟩
    s.rd = [sc] ∧ s.wr = [out, ws] ∧ (s.gpr .a2).toNat % 8 = 0 ∧ out.Disjoint ws ∧ sc.Disjoint ws
  post s s' := Spec.Ed25519.bytesAt s'.mem (s.gpr .a0) 32 =
    Spec.X25519.x25519 (Spec.Ed25519.bytesAt s.mem (s.gpr .a1) 32) Spec.X25519.basePoint
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧ s₁.sp = s₂.sp

/-- `baseR` with the comb's table (`abi.withConsts`). -/
def baseC : Contract isa where
  pre s := baseR.pre (stripConsts combConsts s) ∧ ConstsOk combConsts 0 s
  post := baseR.post
  pub s₁ s₂ := baseR.pub s₁ s₂ ∧ s₁.syms combSym = s₂.syms combSym

theorem base_ok' (s : State) (hs : baseC.pre s) :
    ∃ t s', Exec isa x25519Base s t s' ∧ abiPreserved s s' ∧ baseC.post s s' := by
  obtain ⟨⟨a, b, c, d, e⟩, hk⟩ := hs
  simp only [stripConsts_gpr, stripConsts_wr] at *
  obtain ⟨-, tal, tfit, words, twr, -⟩ := tbl_of_consts hk
  have hrd : s.rd = [⟨s.gpr .a1, 32⟩, TBL (s.syms combSym)] := rd_of_consts hk a
  obtain ⟨t, s', he, hg, hsp, hra, hq⟩ := x25519Base_ok
    ⟨hrd, b, c, d, e, tal, tfit, words, twr _ (by rw [b]; simp)⟩
  exact ⟨t, s', he, ⟨hg, hsp, hra⟩, hq⟩

theorem x25519Base_ct : ConstantTime isa baseC.pre baseC.pub x25519Base :=
  VG.Taint.constantTime (A := taintSym [combSym]) (Taint.ofRegs [.a0, .a1, .a2])
    (fun _ _ _ _ ⟨⟨h0, h1, h2, hsp⟩, hsy⟩ => ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2⟩, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩)
    (by taint_decide)

/-- A state satisfying the precondition, without the table. -/
def baseSat : State where
  gpr r := match r with | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x4000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x2000, 32⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x4000, 8192⟩]

theorem baseR_implies : baseR.Implies (Spec.X25519.x25519BaseContract RISCV64.abi) := by
  contract_implies [Spec.X25519.x25519BaseContract, Spec.X25519.x25519BaseSig, baseR,
    RISCV64.abi, RISCV64.argRegs] [baseSat] using baseSat

/-- The comb's table at `0x100000`. -/
@[irreducible] def tblMem : Mem := constMem 0x100000 combWords

theorem tblMem_held : ∀ i < combWords.length,
    tblMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = combWords.getD i 0 := by
  have h := constMem_held 0x100000 combWords (by rw [combWords_length]; decide)
  unfold tblMem
  exact h

/-- `baseSat` with the table. -/
def baseSatC : State :=
  { baseSat with mem := tblMem, rd := baseSat.rd ++ [⟨0x100000, 49152⟩], syms := fun _ => 0x100000 }

theorem baseC_sat : (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts combConsts)).pre baseSatC := by
  have hl := combWords_length
  have held := tblMem_held
  change (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts [(combSym, combWords)])).pre baseSatC
  generalize combWords = W' at hl held ⊢
  generalize e : baseSatC = s
  sig_pre [Spec.X25519.x25519BaseContract, Spec.X25519.x25519BaseSig, RISCV64.abi, RISCV64.argRegs,
    Abi.withConsts, Abi.constRegions_cons, Abi.constRegions_nil, Abi.constsHeld, stackBelow]
  subst e
  rw [hl]
  repeat' apply And.intro
  all_goals first
    | exact fun i hi => held i (by rw [hl]; exact hi)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro r hr
       change r ∈ [(⟨0x1000, 32⟩ : Region), ⟨0x4000, 8192⟩] at hr
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
       rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

theorem x25519Base_verified :
    Verified RISCV64.target x25519Base (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts combConsts)) :=
  Verified.of_correct base_ok' x25519Base_ct
    (consts_implies (kR := baseR) baseR_implies (fun _ _ h => h) (fun _ _ h => h) ⟨baseSatC, baseC_sat⟩)

end VG.Proof.X25519.RISCV64.Base

end

/-!
# X25519 exchange, with RFC 7748's check, on RISC-V

Untrusted: everything here is checked by Lean. `vg_x25519` is a callee of
`Impl.Xdh.RISCV64.exchange` (`callee`) by its shared contract, so
`vg_x25519_exchange`, which calls it and checks its result
(`Proof/Xdh/RISCV64.lean`), is `Verified` against its shared contract, with
the 16 bytes of stack its frame uses (`exchange_verified`).
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.Exchange

open VG VG.RISCV64 VG.Proof.Xdh.RISCV64

theorem callee : Callee 32 4096 Spec.X25519.x25519 Impl.X25519.RISCV64.R64.x25519
    (Proof.X25519.x25519Contract RISCV64.abi) where
  hv := Proof.X25519.RISCV64.R64.x25519_verified.1
  hct := Proof.X25519.RISCV64.R64.x25519_verified.2.1
  pre s h := by
    obtain ⟨rd, wr, d1, d2, d3, d4, d5, b0, b1, b2, b3, al3, al⟩ := h
    sig_pre [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs]
    sig_reduce [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs, List.getD]
    sig_and_intros
    all_goals first
      | with_reducible assumption
      | trivial
      | omega
      | exact Region.Disjoint.symm ‹_›
  post s s' h := by
    sig_post [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs] at h
    exact h
  pub s₁ s₂ h := by
    obtain ⟨q0, q1, q2, q3, qsp⟩ := h
    sig_pub [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs]
    sig_reduce [Proof.X25519.x25519Contract, Proof.X25519.x25519Sig, RISCV64.abi, RISCV64.argRegs]
    sig_and_intros
    all_goals first | with_reducible assumption | trivial
  nf := by lit_decide

theorem exchange_verified :
    Verified RISCV64.target (Impl.Xdh.RISCV64.exchange "vg_x25519" Impl.X25519.RISCV64.R64.x25519 32)
      (Spec.X25519.exchangeContract RISCV64.abi 16) :=
  Verified.of_correct (k := exContract 32 4096 Spec.X25519.x25519) (exchange_correct callee (by decide))
    (exchange_ct callee ⟨_, by taint_decide⟩) (by
      contract_implies [Spec.X25519.exchangeContract, Spec.X25519.exchangeSig, Proof.X25519.x25519Sig,
        exContract, ExPre, CallPre, ExPost, Pub, RISCV64.abi, RISCV64.argRegs]
        [Proof.X25519.RISCV64.R64.x25519Sat] using Proof.X25519.RISCV64.R64.x25519Sat)

end VG.Proof.X25519.RISCV64.Exchange

end

/-!
# X25519 on RISC-V, without secret residue

`vg_x25519_base` and `vg_x25519_exchange` as emitted (`Impl.X25519.RISCV64.Fn`), each
followed by `Impl.Scrub.RISCV64.scrubTail`, which clears the caller-saved registers and the
stack its frames used: the theorems their registrations bind
(`RISCV64.Scrub.verifiedScrubbedAll`). Their postconditions read the memory on return only
within `out` (`RISCV64.Scrub.PostOut`), as on x86-64 (`Proof/X25519/X86_64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.X25519.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub

/-! ## Postconditions -/

/-- The 32 bytes at `o` read the memory only within `⟨o, n⟩`, for `32 ≤ n`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} (hn : 32 ≤ n)
    (h : ∀ a, Region.Contains ⟨o, n⟩ a 1 → m₁ a = m₂ a) :
    Spec.X25519.bytesAt m₂ o 32 = Spec.X25519.bytesAt m₁ o 32 := by
  simp only [Spec.X25519.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (Offset.contains_base _ (by omega_using [hn, this]) (by omega_using [this]))).symm

theorem baseOut (cs : List (String × List (BitVec 64))) (stack : Nat) :
    PostOut (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts cs) stack) (Spec.X25519.x25519BaseSig.retBits 64) :=
  postOut_of_local (leak := none) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨o, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.X25519.x25519BaseSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.X25519.bytesAt m₂ o 32 = _
    rw [bytesAt_of (by simp only [Elem.size]; omega_using []) hb.1]; exact h

theorem exchangeOut (cs : List (String × List (BitVec 64))) (stack : Nat) :
    PostOut (Spec.X25519.exchangeContract (RISCV64.abi.withConsts cs) stack) (Spec.X25519.exchangeSig.retBits 64) :=
  postOut_of_local (leak := none) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨o, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨u, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.X25519.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.X25519.bytesAt m₂ o 32 = _ ∧ _
    rw [bytesAt_of (by simp only [Elem.size]; omega_using []) hb.1]; exact h

/-! ## The functions as emitted -/

/-- `vg_x25519_exchange` as emitted (`Impl.X25519.RISCV64.Fn.exchange`) meets its contract in
constant time and returns without secret residue: the theorem its registration binds. -/
theorem exchange_scrubbed :
    VerifiedScrubbed target Impl.X25519.RISCV64.Fn.exchange
      (Spec.X25519.exchangeContract RISCV64.abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.X25519.exchangeApi) (W := 16)
    { code := Impl.Xdh.RISCV64.exchange "vg_x25519" Impl.X25519.RISCV64.R64.x25519 32
      verified := Proof.X25519.RISCV64.Exchange.exchange_verified }
    (exchangeOut [] _) (by lit_decide)

/-- `vg_x25519_base` as emitted (`Impl.X25519.RISCV64.Fn.base`) meets its contract in constant
time and returns without secret residue: the theorem its registration binds. -/
theorem base_scrubbed :
    VerifiedScrubbed target Impl.X25519.RISCV64.Fn.base
      (Spec.X25519.x25519BaseContract (RISCV64.abi.withConsts Impl.Ed25519.RISCV64.combConsts)) 0 :=
  verifiedScrubbedAll (api := Spec.X25519.x25519BaseApi) (W := 0)
    { code := Impl.X25519.RISCV64.Base.x25519Base
      verified := Proof.X25519.RISCV64.Base.x25519Base_verified }
    (baseOut Impl.Ed25519.RISCV64.combConsts 0) (by lit_decide)

end VG.Proof.X25519.RISCV64.Scrub
