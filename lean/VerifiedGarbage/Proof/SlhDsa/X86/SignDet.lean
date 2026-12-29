module

-- separate module: deterministic signing, which only its registration file uses

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.SlhDsa.X86.SignScrub
public import VerifiedGarbage.Proof.Framework.X86.CallWipe
public import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.SlhDsa.X86.SignPro
import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.AllocFrame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.SlhDsa.X86.SignScrub
meta import VerifiedGarbage.Proof.Framework.X86.CallWipe
meta import VerifiedGarbage.Proof.Framework.X86.StackScratch
meta import VerifiedGarbage.Proof.SlhDsa.X86.SignPro
meta import VerifiedGarbage.Proof.MlKem.X86.Leaf
meta import VerifiedGarbage.Proof.Framework.X86.Exec
meta import VerifiedGarbage.Proof.Framework.X86.Reduce
meta import VerifiedGarbage.Proof.Framework.X86.AllocFrame
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.SigEval

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): deterministic signing

`vg_slhdsa_shake_*_sign_deterministic(sk, msg, msg_len, ctx, ctx_len, sig,
scratch)` (`Impl.SlhDsa.X86.Fn.signDetBody`) calls signing, any code `c`
that meets `signContract` with `stack` bytes of stack, from a frame of 32
bytes that holds its eight arguments: its own seven, with `addrnd = sk + 2n`,
the private key's `PK.seed` (`skPkSeed`), inserted as argument 5
(`signDetArgs`). The callee runs from the call's entry with the permissions
of its contract (`narrowD`): `PK.seed` is read only, inside the private key.
With 36 more bytes of stack (the frame and the return address), the wrapper
meets `signDeterministicContract` in constant time (`verified`): its
postcondition and leak are the callee's of `PK.seed` (`signDet_verified`). As
emitted, the callee is signing as emitted, and the whole returns without
secret residue (`signDet_scrubbed`, `signDet128s_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.SignDet

open VG VG.X86 VG.X86.Scrub
open VG.Spec.SlhDsa
open VG.Impl.CallWipe.X86 (copyArgs copyArg)
open VG.Impl.SlhDsa.X86.Fn (signDetArgs signDetBody)

/-! ## The block -/

/-- `signDetArgs` after the first five copies: `addrnd = sk + 2n` to slot 5,
then the caller's `sig` and `scratch` to slots 6 and 7. -/
def tailA (p : Params) : List Instr :=
  [.mov .eax (.mem ⟨.esp, 36⟩), .alu .add .eax (.imm (BitVec.ofNat 32 (2 * p.n))), .store ⟨.esp, 20⟩ .eax,
    .mov .eax (.mem ⟨.esp, 56⟩), .store ⟨.esp, 24⟩ .eax, .mov .eax (.mem ⟨.esp, 60⟩), .store ⟨.esp, 28⟩ .eax]

theorem args_eq (p : Params) : signDetArgs p = copyArgs 32 5 ++ tailA p := rfl

/-- The memory after `tailA` from `a`. -/
def tMem (p : Params) (a : State) : Mem :=
  let m₁ := a.mem.writeW (addr (a.gpr .esp) 20) (a.mem.readW (addr (a.gpr .esp) 36) 32 + BitVec.ofNat 32 (2 * p.n))
  let m₂ := m₁.writeW (addr (a.gpr .esp) 24) (m₁.readW (addr (a.gpr .esp) 56) 32)
  m₂.writeW (addr (a.gpr .esp) 28) (m₂.readW (addr (a.gpr .esp) 60) 32)

/-- The addresses `tailA` accesses. -/
def tTrace (E : BitVec 32) : List Leak :=
  [.addr (addr E 36), .addr (addr E 20), .addr (addr E 56), .addr (addr E 24), .addr (addr E 60),
    .addr (addr E 28)]

theorem tail_exists (p : Params) (a : State)
    (hr : ∀ d ∈ [36, 56, 60], InRegions (a.rd ++ a.wr) (addr (a.gpr .esp) d) 4)
    (hw : ∀ d ∈ [20, 24, 28], InRegions a.wr (addr (a.gpr .esp) d) 4) :
    ∃ S, execBlock isa (tailA p) a = some (S, tTrace (a.gpr .esp)) ∧
      (∀ q, q ≠ .eax → q ≠ .esp → S.gpr q = a.gpr q) ∧ S.gpr .esp = a.gpr .esp ∧ S.rd = a.rd ∧
      S.wr = a.wr ∧ S.mem = tMem p a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr hw
  obtain ⟨r36, r56, r60⟩ := hr
  obtain ⟨w20, w24, w28⟩ := hw
  simp only [tailA, execBlock, isa, reduceExec, execAlu, readSrc, State.load32, State.store32, ea_mk, r36,
    ite_true, Option.map_some, Option.bind_some, addrs, srcAddrs]
  simp [State.setReg, arithFlags, State.setFlags, r56, r60, w20, w24, w28, tMem, tTrace]
  intro q h1 _
  simp [h1]

/-- The state after `tailA` from `a`. -/
def tSt (p : Params) (a : State) : State := ((execBlock isa (tailA p) a).map Prod.fst).getD a

theorem tail_run {p : Params} {a : State}
    (hr : ∀ d ∈ [36, 56, 60], InRegions (a.rd ++ a.wr) (addr (a.gpr .esp) d) 4)
    (hw : ∀ d ∈ [20, 24, 28], InRegions a.wr (addr (a.gpr .esp) d) 4) :
    execBlock isa (tailA p) a = some (tSt p a, tTrace (a.gpr .esp)) ∧
      (∀ q, q ≠ .eax → q ≠ .esp → (tSt p a).gpr q = a.gpr q) ∧ (tSt p a).gpr .esp = a.gpr .esp ∧
      (tSt p a).rd = a.rd ∧ (tSt p a).wr = a.wr ∧ (tSt p a).mem = tMem p a := by
  obtain ⟨S, h, hg, hsp, hrd, hwr, hm⟩ := tail_exists p a hr hw
  have e : tSt p a = S := by rw [tSt, h]; rfl
  rw [e]
  exact ⟨h, hg, hsp, hrd, hwr, hm⟩

/-! ## The signatures -/

/-- Argument slot `i` of `u`, as a word of the contract. -/
abbrev av (u : State) (i : Nat) : BitVec 64 := (arg u i).setWidth 64

/-- The arguments `vs` of `signDeterministicSig` with `z` inserted as `addrnd`. -/
def ins (vs : List (BitVec 64)) (z : BitVec 64) : List (BitVec 64) := vs.take 5 ++ z :: vs.drop 5

/-- `PK.seed`'s address, of the arguments `vs` of `signDeterministicSig`. -/
def zOf (p : Params) (vs : List (BitVec 64)) : BitVec 64 := vs.getD 0 0 + BitVec.ofNat 64 (2 * p.n)

section
variable (p : Params)

theorem det_slots : slots (signDeterministicSig p) = 7 := rfl
theorem hed_slots : slots (signSig p) = 8 := rfl
theorem det_hl : Sig.noLists (signDeterministicSig p).params = true := rfl
theorem hed_hl : Sig.noLists (signSig p).params = true := rfl

theorem det_args (u : State) :
    stackArgs (signDeterministicSig p) u = [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6] := rfl

theorem hed_args (u : State) :
    stackArgs (signSig p) u = [av u 0, av u 1, av u 2, av u 3, av u 4, av u 5, av u 6, av u 7] := rfl

theorem det_all (u : State) :
    allRegions (signDeterministicSig p) true u =
      [(⟨av u 0, p.skLen * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, p.sigLen * Elem.size .u8⟩, true),
        (⟨av u 6, scratchWords * Elem.size .u64⟩, true), (⟨argAddr u 0, 4 * 7⟩, true)] := rfl

theorem hed_all (u : State) :
    allRegions (signSig p) true u =
      [(⟨av u 0, p.skLen * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, p.n * Elem.size .u8⟩, false),
        (⟨av u 6, p.sigLen * Elem.size .u8⟩, true), (⟨av u 7, scratchWords * Elem.size .u64⟩, true),
        (⟨argAddr u 0, 4 * 8⟩, true)] := rfl

theorem det_bufs (u : State) :
    Sig.bufs (signDeterministicSig p).params (stackArgs (signDeterministicSig p) u) =
      [(⟨av u 0, p.skLen * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, p.sigLen * Elem.size .u8⟩, true),
        (⟨av u 6, scratchWords * Elem.size .u64⟩, true)] := rfl

theorem hed_bufs (u : State) :
    Sig.bufs (signSig p).params (stackArgs (signSig p) u) =
      [(⟨av u 0, p.skLen * Elem.size .u8⟩, false), (⟨av u 1, (av u 2).toNat * Elem.size .u8⟩, false),
        (⟨av u 3, (av u 4).toNat * Elem.size .u8⟩, false), (⟨av u 5, p.n * Elem.size .u8⟩, false),
        (⟨av u 6, p.sigLen * Elem.size .u8⟩, true), (⟨av u 7, scratchWords * Elem.size .u64⟩, true)] := rfl

end

/-! ## The wrapper's contract -/

/-- The deterministic contract. -/
abbrev detC (p : Params) (pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop))
    (post : (signDeterministicSig p).Post abi.ptrBits) (st : Nat)
    (leak : Option (Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat))) : Contract isa :=
  (signDeterministicSig p).contract abi pre post true st leak

/-- The `esp` of `s`, in 64 bits. -/
abbrev sp64 (s : State) : Addr := (s.gpr .esp).setWidth 64

/-- `PK.seed`'s address, in 32 bits and then in 64. -/
abbrev zW (p : Params) (s : State) : BitVec 32 := arg s 0 + BitVec.ofNat 32 (2 * p.n)
abbrev zA (p : Params) (s : State) : Addr := (zW p s).setWidth 64

section
variable {p : Params} {st : Nat} {pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop)}
  {post : (signDeterministicSig p).Post abi.ptrBits}
  {leak : Option (Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat))}

/-- The wrapper's precondition, spelled out. -/
theorem det_pre {s : State} (hs : (detC p pre post st leak).pre s) :
    st ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 4 + 4 * 7 ≤ 2 ^ 32 ∧
      s.rd = [⟨av s 0, p.skLen * Elem.size .u8⟩, ⟨av s 1, (av s 2).toNat * Elem.size .u8⟩,
        ⟨av s 3, (av s 4).toNat * Elem.size .u8⟩] ∧
      s.wr = [⟨av s 5, p.sigLen * Elem.size .u8⟩, ⟨av s 6, scratchWords * Elem.size .u64⟩, ⟨argAddr s 0, 4 * 7⟩] ∧
      (allRegions (signDeterministicSig p) true s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ (⟨sp64 s, 4⟩ :: stackBelow (sp64 s) st : List Region),
        ∀ a ∈ allRegions (signDeterministicSig p) true s, r.Disjoint a.1) ∧
      (∀ a ∈ Sig.bufs (signDeterministicSig p).params (stackArgs (signDeterministicSig p) s),
        a.1.base.toNat + a.1.len ≤ 2 ^ 32) ∧
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) pre (stackArgs (signDeterministicSig p) s) s.mem := by
  obtain ⟨⟨hst, hfit⟩, hrd, hwr, hpw, hres, hnw, hp⟩ := (pre_stack (det_hl p)).mp hs
  exact ⟨hst, hfit, by rw [hrd, det_all]; rfl, by rw [hwr, det_all]; rfl, hpw, hres, hnw, hp⟩

/-- The private key does not wrap around. -/
theorem sk_fit {s : State} (hs : (detC p pre post st leak).pre s) : (av s 0).toNat + 4 * p.n ≤ 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, hb, -⟩ := det_pre hs
  have h := hb _ (by rw [det_bufs]; exact List.mem_cons_self ..)
  simpa [Params.skLen, Elem.size] using h

/-- `PK.seed`'s address, without wrapping. -/
theorem zA_eq {s : State} (hs : (detC p pre post st leak).pre s) : zA p s = av s 0 + BitVec.ofNat 64 (2 * p.n) := by
  have h := sk_fit hs
  have : (arg s 0).toNat + 2 * p.n < 2 ^ 32 := by
    have e : (av s 0).toNat = (arg s 0).toNat := by
      rw [av, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (arg s 0).isLt; omega_using [this])]
    omega_using [h, e]
  exact addr_eq this

/-- `PK.seed` is inside the private key. -/
theorem seed_sub {s : State} (hs : (detC p pre post st leak).pre s) :
    Region.Sub ⟨zA p s, p.n * Elem.size .u8⟩ ⟨av s 0, p.skLen * Elem.size .u8⟩ := by
  rw [zA_eq hs]
  exact Offset.sub_base _ (by simp only [Params.skLen, Elem.size]; omega_using [])

end

/-! ## The call's site -/

/-- The frame's base. -/
abbrev fb (s : State) : BitVec 32 := s.gpr .esp - BitVec.ofNat 32 32

/-- The state after the copies. -/
abbrev cpSt (s : State) : State := cwCopied 32 (allocFrame 32 s) 5

/-- The state the call is made from. -/
def siteSt (p : Params) (s : State) : State := tSt p (cpSt s)

/-- The callee's argument slot `i` in the frame, from the wrapper's
arguments. -/
def hv (p : Params) (s : State) (i : Nat) : BitVec 32 :=
  if i < 5 then arg s i else if i = 5 then zW p s else arg s (i - 1)

theorem fb_64 {s : State} (h : 36 ≤ (s.gpr .esp).toNat) : (fb s).setWidth 64 = sp64 s - BitVec.ofNat 64 32 :=
  Taint.sub_setWidth (by omega_using [h])

theorem fb_toNat {s : State} (h : 36 ≤ (s.gpr .esp).toNat) : (fb s).toNat = (s.gpr .esp).toNat - 32 :=
  sub_toNat (by omega_using [h])

/-- The frame's addresses, in 64 bits. -/
theorem fb_addr {s : State} (h : 36 ≤ (s.gpr .esp).toNat) (hfit : (s.gpr .esp).toNat + 32 ≤ 2 ^ 32)
    {d : Nat} (hd : d < 64) : addr (fb s) d = sp64 s - BitVec.ofNat 64 32 + BitVec.ofNat 64 d := by
  rw [addr_eq (by rw [fb_toNat h]; omega_using [h, hfit, hd]), fb_64 h]

/-- The caller's argument slot `j`, from the frame's base. -/
theorem fb_arg (s : State) (j : Nat) : addr (fb s) (32 + 4 + 4 * j) = argAddr s j := by
  rw [addr, argAddr, show 32 + 4 + 4 * j = 32 + (4 + 4 * j) by omega_using [], sub_add_ofNat]

section
variable {p : Params} {st : Nat} {pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop)}
  {post : (signDeterministicSig p).Post abi.ptrBits}
  {leak : Option (Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat))}

/-- What the frame's allocation and the block before the call do. -/
theorem site_facts {s : State} (hs : (detC p pre post st leak).pre s) (h36 : 36 ≤ st) :
    execBlock isa (signDetArgs p) (allocFrame 32 s) =
        some (siteSt p s, cwCopyTrace 32 (fb s) 5 ++ tTrace (fb s)) ∧
      (siteSt p s).gpr .esp = fb s ∧ (siteSt p s).rd = s.rd ∧
      (siteSt p s).wr = ⟨(fb s).setWidth 64, 32⟩ :: s.wr ∧
      (∀ q, q ≠ .eax → q ≠ .esp → (siteSt p s).gpr q = s.gpr q) ∧
      Frame [⟨sp64 s - BitVec.ofNat 64 36, 36⟩] s.mem (siteSt p s).mem ∧
      ∀ i < 8, (siteSt p s).mem.readW (addr (fb s) (4 * i)) 32 = hv p s i := by
  obtain ⟨hst, hfit, -, hwr, -⟩ := det_pre hs
  have hu : (allocFrame 32 s).gpr .esp = fb s := allocFrame_esp _ _
  have hA : ∀ {d : Nat}, d < 64 → addr (fb s) d = sp64 s - BitVec.ofNat 64 32 + BitVec.ofNat 64 d :=
    fun hd => fb_addr (s := s) (by omega_using [hst, h36]) (by omega_using [hfit]) hd
  have hfbN := fb_toNat (s := s) (by omega_using [hst, h36])
  have hF64 := fb_64 (s := s) (by omega_using [hst, h36])
  -- Every frame address is in the frame's region.
  have inF : ∀ d, d + 4 ≤ 32 → (⟨(fb s).setWidth 64, 32⟩ : Region).Contains (addr (fb s) d) 4 := fun d hd => by
    rw [hA (by omega_using [hd]), hF64]; exact Offset.contains_base _ hd (by omega_using [hd])
  have hargs : (⟨argAddr s 0, 4 * 7⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  -- The caller's argument slots are in its region of arguments.
  have inA : ∀ j, j < 7 → (⟨argAddr s 0, 4 * 7⟩ : Region).Contains (addr (fb s) (32 + 4 + 4 * j)) 4 :=
    fun j hj => by
      rw [fb_arg, argAddr, argAddr]
      have e : (s.gpr .esp + BitVec.ofNat 32 (4 + 4 * j)).setWidth 64 = sp64 s + BitVec.ofNat 64 (4 + 4 * j) :=
        addr_eq (x := s.gpr .esp) (by omega_using [hfit, hj])
      have e0 : (s.gpr .esp + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64 = sp64 s + BitVec.ofNat 64 4 :=
        addr_eq (x := s.gpr .esp) (by omega_using [hfit])
      rw [e, e0]
      exact Offset.contains _ (by omega_using []) (by omega_using [hj]) (by omega_using [hfit])
  -- The copies.
  have hrun1 := cwCopies_run (bytes := 32) (u := allocFrame 32 s) 5
    (fun j hj => ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hargs), by
      rw [hu]; exact inA j (by omega_using [hj])⟩)
    (fun j hj => ⟨_, List.mem_cons_self .., by rw [hu]; exact inF _ (by omega_using [hj])⟩)
  obtain ⟨fc, hvc⟩ := cwCopied_mem (bytes := 32) (u := allocFrame 32 s) 5
    (by rw [hu, hfbN]; omega_using [hst, h36, hfit]) (by decide)
  rw [hu] at hrun1 fc hvc
  have hcp : (cpSt s).gpr .esp = fb s := by rw [cwCopied_esp, hu]
  have hcpw : (cpSt s).wr = ⟨(fb s).setWidth 64, 32⟩ :: s.wr := by rw [cwCopied_wr, allocFrame_wr]
  have hcpr : (cpSt s).rd = s.rd := by rw [cwCopied_rd, allocFrame_rd]
  -- The tail.
  obtain ⟨hrun2, hg2, hsp2, hrd2, hwr2, hm2⟩ := tail_run (p := p) (a := cpSt s)
    (fun d hd => ⟨_, List.mem_append_right _ (by rw [hcpw]; exact List.mem_cons_of_mem _ hargs), by
      rw [hcp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact inA 0 (by decide)
      · exact inA 5 (by decide)
      · exact inA 6 (by decide)⟩)
    (fun d hd => ⟨_, by rw [hcpw]; exact List.mem_cons_self .., by
      rw [hcp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact inF _ (by decide)⟩)
  have hsiteE : siteSt p s = tSt p (cpSt s) := rfl
  -- Separate words of the frame and the caller's slots.
  have sep : ∀ d e, d + 4 ≤ e ∨ e + 4 ≤ d → d < 64 → e < 64 →
      Mem.Sep (addr (fb s) d) (32 / 8) (addr (fb s) e) (32 / 8) := fun d e h hd he => by
    rw [hA (by omega_using [hd]), hA (by omega_using [he])]
    exact Offset.sep _ h (by omega_using [hd]) (by omega_using [he])
  -- The copies keep the caller's slots.
  have hkeep : ∀ j, j < 7 → (cpSt s).mem.readW (addr (fb s) (32 + 4 + 4 * j)) 32 = arg s j := fun j hj => by
    rw [hA (by omega_using [hj])]
    refine (fc.readW (r := ⟨sp64 s - BitVec.ofNat 64 32 + BitVec.ofNat 64 (32 + 4 + 4 * j), 4⟩)
      (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans ?_
    · simp only [List.mem_singleton] at hr; subst hr
      rw [hF64]
      have := Offset.disjoint (sp64 s - BitVec.ofNat 64 32) (d := 32 + 4 + 4 * j) (n := 4) (e := 0)
        (k := 4 * 5) (.inr (by omega_using [])) (by omega_using [hj]) (by omega_using [])
      rwa [BitVec.add_zero] at this
    · rw [allocFrame_mem, ← hA (by omega_using [hj]), fb_arg]; rfl
  rw [hsiteE]
  refine ⟨?_, by rw [hsp2, hcp], by rw [hrd2, hcpr], by rw [hwr2, hcpw], fun q h1 h3 => ?_, ?_, fun i hi => ?_⟩
  · rw [args_eq, execBlock_append, hrun1]
    simp only [Option.bind_some]
    rw [hrun2, hcp, Option.map_some]
  · rw [hg2 q h1 h3, cwCopied_gpr _ _ h1, allocFrame_gpr _ _ h3]
  · -- The copies and the tail's stores, all in the frame.
    rw [hm2, tMem, hcp]
    have hsub : ∀ d, d + 4 ≤ 32 → (⟨sp64 s - BitVec.ofNat 64 36, 36⟩ : Region).Contains (addr (fb s) d) (32 / 8) :=
      fun d hd => by
        rw [hA (by omega_using [hd])]
        rw [Offset.sub_ofNat_eq (sp64 s) (a := 32) (b := 36) (by decide)]
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact Offset.contains_base _ (by omega_using [hd]) (by omega_using [hd])
    have f1 : Frame [⟨sp64 s - BitVec.ofNat 64 36, 36⟩] s.mem (cpSt s).mem :=
      Frame.sub fc fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [hF64, Offset.sub_ofNat_eq (sp64 s) (a := 32) (b := 36) (by decide)]
        exact Offset.sub_base _ (by decide)
    exact Frame.writeW (Frame.writeW (Frame.writeW f1 (List.mem_singleton_self _) _ (hsub 20 (by decide)))
      (List.mem_singleton_self _) _ (hsub 24 (by decide))) (List.mem_singleton_self _) _ (hsub 28 (by decide))
  · rw [hm2, tMem, hcp]
    have h20 : (cpSt s).mem.readW (addr (fb s) 36) 32 = arg s 0 := hkeep 0 (by decide)
    by_cases h7 : i = 7
    · subst h7
      rw [show 4 * 7 = 28 from rfl, Mem.readW_writeW_self32,
        Mem.readW_writeW_sep (sep 60 24 (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_sep (sep 60 20 (by decide) (by decide) (by decide)) (by decide),
        show 60 = 32 + 4 + 4 * 6 from rfl, hkeep 6 (by decide)]
      simp [hv]
    · rw [Mem.readW_writeW_sep (sep _ _ (by omega_using [h7, hi]) (by omega_using [hi]) (by decide)) (by decide)]
      by_cases h6 : i = 6
      · subst h6
        rw [show 4 * 6 = 24 from rfl, Mem.readW_writeW_self32,
          Mem.readW_writeW_sep (sep 56 20 (by decide) (by decide) (by decide)) (by decide),
          show 56 = 32 + 4 + 4 * 5 from rfl, hkeep 5 (by decide)]
        simp [hv]
      · rw [Mem.readW_writeW_sep (sep _ _ (by omega_using [h6, h7, hi]) (by omega_using [hi]) (by decide))
          (by decide)]
        by_cases h5 : i = 5
        · subst h5
          rw [show 4 * 5 = 20 from rfl, Mem.readW_writeW_self32, h20]
          simp [hv]
        · rw [Mem.readW_writeW_sep (sep _ _ (by omega_using [h5, h6, h7, hi]) (by omega_using [hi]) (by decide))
            (by decide), hvc i (by omega_using [hi, h5, h6, h7]), allocFrame_mem, show 32 + 4 + 4 * i =
              32 + 4 + 4 * i from rfl, fb_arg]
          simp only [hv, show i < 5 by omega_using [hi, h5, h6, h7], ↓reduceIte]
          rfl

end

/-! ## The callee's entry -/

/-- The state the callee is entered in, before its permissions are narrowed. -/
def entrySt (p : Params) (s : State) : State := (siteSt p s).callEntry

theorem sb_mem (q : Addr) (n : Nat) : (⟨q - BitVec.ofNat 64 (n + 1), n + 1⟩ : Region) ∈ stackBelow q (n + 1) :=
  List.mem_singleton_self _

section
variable {p : Params} {stack : Nat} {pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop)}
  {post : (signDeterministicSig p).Post abi.ptrBits}
  {leak : Option (Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat))}

theorem det_sp {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    stack + 36 ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 32 ≤ 2 ^ 32 := by
  obtain ⟨h1, h2, -⟩ := det_pre hs
  exact ⟨h1, by omega_using [h2]⟩

theorem entry_esp {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    (entrySt p s).gpr .esp = fb s - 4 := by
  rw [entrySt, State.callEntry_esp, (site_facts hs (by omega_using [])).2.1]

theorem entry_esp64 {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    ((entrySt p s).gpr .esp).setWidth 64 = sp64 s - BitVec.ofNat 64 36 := by
  obtain ⟨h1, -⟩ := det_sp hs
  rw [entry_esp hs, fb, BitVec.sub_sub, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
  exact Taint.sub_setWidth (by omega_using [h1])

theorem entry_espN {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    ((entrySt p s).gpr .esp).toNat = (s.gpr .esp).toNat - 36 := by
  obtain ⟨h1, -⟩ := det_sp hs
  rw [entry_esp hs, fb, BitVec.sub_sub, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
  exact sub_toNat (by omega_using [h1])

theorem entry_arg {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) {i : Nat} (hi : i < 8) :
    arg (entrySt p s) i = hv p s i := by
  obtain ⟨h1, h2⟩ := det_sp hs
  obtain ⟨-, hesp, -, -, -, -, hsl⟩ := site_facts hs (by omega_using [])
  have hN := fb_toNat (s := s) (by omega_using [h1])
  rw [entrySt, arg_callEntry (by rw [hesp, hN]; omega_using [h1]) (by rw [hesp, hN]; omega_using [h1, h2, hi]), hesp]
  exact hsl i hi

/-- The callee's arguments: the wrapper's, with `PK.seed`'s address inserted as `addrnd`. -/
theorem entry_args {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    stackArgs (signSig p) (entrySt p s) = ins (stackArgs (signDeterministicSig p) s) (zA p s) := by
  rw [hed_args, det_args]
  simp only [av, entry_arg hs (show 0 < 8 by decide), entry_arg hs (show 1 < 8 by decide),
    entry_arg hs (show 2 < 8 by decide), entry_arg hs (show 3 < 8 by decide), entry_arg hs (show 4 < 8 by decide),
    entry_arg hs (show 5 < 8 by decide), entry_arg hs (show 6 < 8 by decide), entry_arg hs (show 7 < 8 by decide)]
  rfl

theorem entry_args' {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    stackArgs (signSig p) (entrySt p s) =
      ins (stackArgs (signDeterministicSig p) s) (zOf p (stackArgs (signDeterministicSig p) s)) := by
  rw [entry_args hs, zA_eq hs]; rfl

/-- The callee's regions. -/
theorem entry_all {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    allRegions (signSig p) true (entrySt p s) =
      [(⟨av s 0, p.skLen * Elem.size .u8⟩, false), (⟨av s 1, (av s 2).toNat * Elem.size .u8⟩, false),
        (⟨av s 3, (av s 4).toNat * Elem.size .u8⟩, false), (⟨zA p s, p.n * Elem.size .u8⟩, false),
        (⟨av s 5, p.sigLen * Elem.size .u8⟩, true), (⟨av s 6, scratchWords * Elem.size .u64⟩, true),
        (⟨sp64 s - BitVec.ofNat 64 32, 4 * 8⟩, true)] := by
  obtain ⟨h1, -⟩ := det_sp hs
  have h := entry_args hs
  rw [hed_args, det_args] at h
  simp only [ins, List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, -⟩ := h
  have hA : argAddr (entrySt p s) 0 = sp64 s - BitVec.ofNat 64 32 := by
    rw [argAddr, entry_esp hs, show 4 + 4 * 0 = 4 from rfl, show (BitVec.ofNat 32 4 : BitVec 32) = 4 from rfl,
      BitVec.sub_add_cancel]
    exact fb_64 (by omega_using [h1])
  rw [hed_all, e0, e1, e2, e3, e4, e5, e6, e7, hA]

/-- `entrySt` changes memory only in the 36 bytes below the wrapper's `esp`. -/
theorem entry_frame {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    Frame [⟨sp64 s - BitVec.ofNat 64 36, 36⟩] s.mem (entrySt p s).mem := by
  obtain ⟨h1, -⟩ := det_sp hs
  obtain ⟨-, hesp, -, -, -, f, -⟩ := site_facts hs (by omega_using [])
  rw [entrySt, State.callEntry_mem, hesp]
  refine Frame.writeW f (List.mem_singleton_self _) _ ?_
  rw [fb, BitVec.sub_sub, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
    Taint.sub_setWidth (by omega_using [h1])]
  exact Offset.contains_below _ (a := 36) (b := 36) (Nat.le_refl _) (by omega_using []) (by decide)

/-- The wrapper's stack below `esp`, which its contract reserves, is apart
from its regions. -/
theorem res_disj {s : State} (hs : (detC p pre post (stack + 36) leak).pre s)
    {R : Region} (hR : Region.Sub R ⟨sp64 s - BitVec.ofNat 64 (stack + 36), stack + 36⟩) :
    ∀ a ∈ allRegions (signDeterministicSig p) true s, R.Disjoint a.1 := by
  obtain ⟨-, -, -, -, -, hres, -⟩ := det_pre hs
  intro a ha
  exact (hres _ (List.mem_cons_of_mem _ (sb_mem _ (stack + 35))) a ha).sub_left hR

theorem sub36 (q : Addr) (stack : Nat) {a n : Nat} (h₁ : a ≤ 36) (h₂ : 36 - a + n ≤ 36) :
    Region.Sub ⟨q - BitVec.ofNat 64 a, n⟩ ⟨q - BitVec.ofNat 64 (stack + 36), stack + 36⟩ :=
  Offset.sub_below q (by omega_using [h₁]) (by omega_using [h₁, h₂])

/-- The wrapper's buffers keep their bytes on the callee's entry. -/
theorem entry_agree {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    ∀ b ∈ Sig.bufs (signDeterministicSig p).params (stackArgs (signDeterministicSig p) s), ∀ a, b.1.Contains a 1 →
      s.mem a = (entrySt p s).mem a := by
  intro b hb a ha
  refine (entry_frame hs a fun r hr hc => ?_).symm
  simp only [List.mem_singleton] at hr; subst hr
  exact res_disj hs (sub36 _ stack (Nat.le_refl _) (by omega_using [])) b (List.mem_append_left _ hb) a hc ha

/-- The callee's regions are pairwise apart where one is writable. -/
theorem entry_pairwise {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    (allRegions (signSig p) true (entrySt p s)).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) := by
  obtain ⟨-, -, -, -, hpw, -, -, -⟩ := det_pre hs
  have hz := seed_sub hs
  have hF := res_disj hs (R := ⟨sp64 s - BitVec.ofNat 64 32, 4 * 8⟩) (sub36 _ stack (by decide) (by decide))
  rw [det_all] at hpw hF
  rw [entry_all hs]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, Bool.false_or, Bool.or_true, Bool.false_eq_true,
    false_implies, true_implies, true_and] at hpw hF ⊢
  obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩, ⟨c1, c2, -⟩, ⟨d1, -⟩, -⟩ := hpw
  obtain ⟨f0, f1, f2, f3, f4, -⟩ := hF
  exact ⟨⟨a1, a2, f0.symm⟩, ⟨b1, b2, f1.symm⟩, ⟨c1, c2, f2.symm⟩, ⟨a1.sub_left hz, a2.sub_left hz,
    f0.symm.sub_left hz⟩, ⟨d1, f3.symm⟩, ⟨f4.symm, fun _ => trivial⟩⟩

/-- The callee's reserved stack is apart from its regions. -/
theorem entry_reserved {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    ∀ r ∈ (⟨sp64 s - BitVec.ofNat 64 36, 4⟩ :: stackBelow (sp64 s - BitVec.ofNat 64 36) stack : List Region),
      ∀ a ∈ allRegions (signSig p) true (entrySt p s), r.Disjoint a.1 := by
  obtain ⟨hst, hfit⟩ := det_sp hs
  have hsub : ∀ r ∈ (⟨sp64 s - BitVec.ofNat 64 36, 4⟩ :: stackBelow (sp64 s - BitVec.ofNat 64 36) stack :
      List Region), Region.Sub r ⟨sp64 s - BitVec.ofNat 64 (stack + 36), stack + 36⟩ ∧
        (r = ⟨sp64 s - BitVec.ofNat 64 36, 4⟩ ∨ r = ⟨sp64 s - BitVec.ofNat 64 (stack + 36), stack⟩) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨sub36 _ stack (by decide) (by decide), .inl rfl⟩
    · rcases stack with _ | n
      · simp [stackBelow] at hr
      · simp only [stackBelow, List.mem_singleton] at hr; subst hr
        rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 36 + (n + 1) = n + 1 + 36 by omega_using []]
        exact ⟨Region.sub_prefix (by omega_using []), .inr rfl⟩
  have hz := seed_sub hs
  intro r hr a ha
  obtain ⟨hR, hr'⟩ := hsub r hr
  have hd := res_disj hs hR
  rw [det_all] at hd
  rw [entry_all hs] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hd
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hd _ (.inl rfl)
  · exact hd _ (.inr (.inl rfl))
  · exact hd _ (.inr (.inr (.inl rfl)))
  · exact (hd _ (.inl rfl)).sub_right hz
  · exact hd _ (.inr (.inr (.inr (.inl rfl))))
  · exact hd _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  · show r.Disjoint ⟨sp64 s - BitVec.ofNat 64 32, 4 * 8⟩
    have e : sp64 s - BitVec.ofNat 64 32 = sp64 s - BitVec.ofNat 64 36 + BitVec.ofNat 64 4 := by
      rw [Offset.sub_ofNat_eq (sp64 s) (a := 32) (b := 36) (by decide)]
    rw [e]
    rcases hr' with rfl | rfl
    · exact Offset.base_disjoint _ (by decide) (by omega_using [])
    · have e2 : sp64 s - BitVec.ofNat 64 (stack + 36) = sp64 s - BitVec.ofNat 64 36 - BitVec.ofNat 64 stack := by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
      rw [e2]
      exact (Offset.disjoint_below _ (by omega_using [hst])).symm

end

/-! ## The callee's precondition -/

/-- The callee's state, with the permissions of its contract. -/
def narrowD (p : Params) (s : State) : State :=
  (entrySt p s).withRegions (((allRegions (signSig p) true (entrySt p s)).filter (!·.2)).map (·.1))
    (((allRegions (signSig p) true (entrySt p s)).filter (·.2)).map (·.1))

section
variable {p : Params} {stack : Nat} {pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop)}
  {post : (signDeterministicSig p).Post abi.ptrBits}
  {leak : Option (Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat))}

theorem narrowD_args (s : State) : stackArgs (signSig p) (narrowD p s) = stackArgs (signSig p) (entrySt p s) :=
  rfl

theorem zA_fit {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    (zA p s).toNat + p.n * Elem.size .u8 ≤ 2 ^ 32 := by
  have h := sk_fit hs
  rw [zA_eq hs, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hl : (av s 0).toNat < 2 ^ 32 := by
    rw [av, BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (arg s 0).isLt
  rw [Nat.mod_eq_of_lt (a := 2 * p.n) (by omega_using [h, hl]), Nat.mod_eq_of_lt (by omega_using [h, hl])]
  simp only [Elem.size]
  omega_using [h]

/-- The wrapper's precondition gives the callee's, in `narrowD`, if the
callee's precondition holds of the wrapper's arguments with `PK.seed`'s
address inserted (`hpre`). -/
theorem narrowD_pre {pre8 : Curry ((signSig p).words abi.ptrBits) (Mem → Prop)}
    {post8 : (signSig p).Post abi.ptrBits} {leak8 : Option (Curry ((signSig p).words abi.ptrBits) (Mem → List Nat))}
    (hpre : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) pre vs m →
      Curry.apply ((signSig p).words abi.ptrBits) pre8 (ins vs (zOf p vs)) m')
    {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    ((signSig p).contract abi pre8 post8 true stack leak8).pre (narrowD p s) := by
  obtain ⟨hst, hfit⟩ := det_sp hs
  obtain ⟨-, -, -, -, -, -, hb, hp⟩ := det_pre hs
  have hN := entry_espN hs
  have e1 : allRegions (signSig p) true (narrowD p s) = allRegions (signSig p) true (entrySt p s) := rfl
  have e2 : (narrowD p s).gpr .esp = (entrySt p s).gpr .esp := rfl
  refine (pre_stack (hed_hl p)).mpr ⟨⟨?_, ?_⟩,
    (congrArg (fun l => (l.filter (!·.2)).map (·.1)) e1).symm, (congrArg (fun l => (l.filter (·.2)).map (·.1)) e1).symm,
    ?_, ?_, ?_, ?_⟩
  · rw [e2]; omega_using [hN, hst]
  · rw [e2, hed_slots]; omega_using [hN, hst, hfit]
  · rw [e1]; exact entry_pairwise hs
  · rw [e1, e2, entry_esp64 hs]
    exact entry_reserved hs
  · intro a ha
    have h := entry_args hs
    rw [hed_args, det_args] at h
    simp only [ins, List.take, List.drop, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, -⟩ := h
    rw [narrowD_args, hed_bufs, e0, e1, e2, e3, e4, e5, e6, e7] at ha
    rw [det_bufs] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb _ (.inl rfl)
    · exact hb _ (.inr (.inl rfl))
    · exact hb _ (.inr (.inr (.inl rfl)))
    · exact zA_fit hs
    · exact hb _ (.inr (.inr (.inr (.inl rfl))))
    · exact hb _ (.inr (.inr (.inr (.inr rfl))))
  · show Curry.apply _ pre8 (stackArgs (signSig p) (narrowD p s)) (entrySt p s).mem
    rw [narrowD_args, entry_args' hs]
    exact hpre _ _ _ rfl (entry_agree hs) hp

end

/-! ## The wrapper -/

theorem noEsp {c : Prog isa} (h : NoSp c) : c.allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  rw [Code.allInstrs_eq]
  exact List.all_eq_true.mpr fun i hi => by simp [h i hi]

/-- The frame's body writes `esp` only if its callee does. -/
theorem main_noSp {p : Params} {name : String} {c : Prog isa} (hc : NoSp c) :
    NoSp (.seq (.block (signDetArgs p)) (.call name c) : Prog isa) :=
  NoSp.of_all (by simp only [Code.allInstrs, noEsp hc, Bool.and_true]; rfl)

theorem body_noSp {p : Params} {name : String} {c : Prog isa} (hc : NoSp c) : NoSp (signDetBody p name c) :=
  NoSp.of_all (by simp only [signDetBody, Code.allInstrs, noEsp hc, Bool.and_true]; rfl)

/-- The stack the wrapper and its callee use: its frame, and the callee's with
its return address. -/
theorem stackUse_body {p : Params} {name : String} {c : Prog isa} {n : Nat} (h : stackUse c ≤ n) :
    stackUse (signDetBody p name c) ≤ n + 36 := by
  simp only [signDetBody, stackUse, frameBytes, Nat.zero_max]
  exact Nat.add_le_add_right (Nat.add_le_add_right h 4) 32

section
variable {p : Params} {stack : Nat} {pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop)}
  {post : (signDeterministicSig p).Post abi.ptrBits}
  {leak : Option (Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat))}

/-- The callee's regions are among the call site's. -/
theorem site_covers {s : State} (hs : (detC p pre post (stack + 36) leak).pre s) :
    Covers ((((allRegions (signSig p) true (entrySt p s)).filter (!·.2)).map (·.1)) ++
        (((allRegions (signSig p) true (entrySt p s)).filter (·.2)).map (·.1))) ((siteSt p s).rd ++ (siteSt p s).wr) ∧
      Covers (((allRegions (signSig p) true (entrySt p s)).filter (·.2)).map (·.1)) (siteSt p s).wr := by
  obtain ⟨hst, -⟩ := det_sp hs
  obtain ⟨-, -, hrd, hwr, -⟩ := det_pre hs
  obtain ⟨-, -, hrd', hwr', -⟩ := site_facts hs (by omega_using [])
  have hfr : Covers [⟨sp64 s - BitVec.ofNat 64 32, 4 * 8⟩] (siteSt p s).wr :=
    Covers.one ⟨_, by rw [hwr', fb_64 (by omega_using [hst])]; exact List.mem_cons_self .., by
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega_using []⟩
  have hR : ((allRegions (signSig p) true (entrySt p s)).filter (!·.2)).map (·.1) =
      [⟨av s 0, p.skLen * Elem.size .u8⟩, ⟨av s 1, (av s 2).toNat * Elem.size .u8⟩,
        ⟨av s 3, (av s 4).toNat * Elem.size .u8⟩, ⟨zA p s, p.n * Elem.size .u8⟩] := by rw [entry_all hs]; rfl
  have hW : ((allRegions (signSig p) true (entrySt p s)).filter (·.2)).map (·.1) =
      [⟨av s 5, p.sigLen * Elem.size .u8⟩, ⟨av s 6, scratchWords * Elem.size .u64⟩,
        ⟨sp64 s - BitVec.ofNat 64 32, 4 * 8⟩] := by
    rw [entry_all hs]; rfl
  have mW : Covers [⟨av s 5, p.sigLen * Elem.size .u8⟩, ⟨av s 6, scratchWords * Elem.size .u64⟩] (siteSt p s).wr :=
    Covers.of_mem fun r hr => by
      rw [hwr', hwr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
  have cW : Covers [⟨av s 5, p.sigLen * Elem.size .u8⟩, ⟨av s 6, scratchWords * Elem.size .u64⟩,
      ⟨sp64 s - BitVec.ofNat 64 32, 4 * 8⟩] (siteSt p s).wr := fun a n h => by
    obtain ⟨R, hR', hc⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR'
    rcases hR' with rfl | rfl | rfl
    · exact mW a n ⟨_, List.mem_cons_self .., hc⟩
    · exact mW a n ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hc⟩
    · exact hfr a n ⟨_, List.mem_cons_self .., hc⟩
  have hsk : (⟨av s 0, p.skLen * Elem.size .u8⟩ : Region) ∈ (siteSt p s).rd := by
    rw [hrd', hrd]; exact List.mem_cons_self ..
  have cR : Covers [⟨av s 0, p.skLen * Elem.size .u8⟩, ⟨av s 1, (av s 2).toNat * Elem.size .u8⟩,
      ⟨av s 3, (av s 4).toNat * Elem.size .u8⟩, ⟨zA p s, p.n * Elem.size .u8⟩] (siteSt p s).rd := by
    refine Covers.of_forall fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hsk
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; rw [hrd', hrd]; simp
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; rw [hrd', hrd]; simp
    · refine Covers.one ⟨_, hsk, ?_⟩
      rw [zA_eq hs]
      exact Offset.contains_base _ (by simp only [Params.skLen, Elem.size]; omega_using [])
        (by have := sk_fit hs; omega_using [this])
  rw [hR, hW]
  exact ⟨Covers.append_left (Covers.left cR) (Covers.right cW), cW⟩

end

section
variable {p : Params} {stack : Nat} {pre : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → Prop)}
  {post : (signDeterministicSig p).Post abi.ptrBits}
  {leak7 : Curry ((signDeterministicSig p).words abi.ptrBits) (Mem → List Nat)}
  {pre8 : Curry ((signSig p).words abi.ptrBits) (Mem → Prop)}
  {post8 : (signSig p).Post abi.ptrBits} {leak8 : Curry ((signSig p).words abi.ptrBits) (Mem → List Nat)}

/-- A run of the wrapper from the caller's state `s`. -/
theorem wrap_wp {name : String} {c : Prog isa}
    (h : ∀ s, ((signSig p).contract abi pre8 post8 true stack (some leak8)).pre s → ∃ t s', Exec isa c s t s' ∧
      abiPreserved s s' ∧ ((signSig p).contract abi pre8 post8 true stack (some leak8)).post s s')
    (hc : NoSp c) (hd : stackUse c ≤ stack)
    (hpre : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) pre vs m →
      Curry.apply ((signSig p).words abi.ptrBits) pre8 (ins vs (zOf p vs)) m')
    (hpost : ∀ vs m m' m₁ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signSig p).words abi.ptrBits) post8 (ins vs (zOf p vs)) m' m₁ r →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₁ r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₁ r →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₂ r)
    {s : State} (hs : (detC p pre post (stack + 36) (some leak7)).pre s) :
    WP isa (signDetBody p name c) s fun G =>
      abiPreserved s G ∧ (detC p pre post (stack + 36) (some leak7)).post s G := by
  obtain ⟨hst, hfit⟩ := det_sp hs
  obtain ⟨-, -, -, -, -, hres, -⟩ := det_pre hs
  obtain ⟨hrunA, hesp, -, -, hg, hfr, -⟩ := site_facts hs (by omega_using [])
  have hE := (s.gpr .esp).isLt
  have hN := fb_toNat (s := s) (by omega_using [hst])
  obtain ⟨hcv, hcw⟩ := site_covers hs
  refine WP.frameAlloc (by decide) (by decide) (by decide) (by omega_using [hst]) (main_noSp hc) ?_
  refine WP.seq (WP.block ⟨_, hrunA, ?_⟩)
  refine WP.call (k := (signSig p).contract abi pre8 post8 true stack (some leak8)) h hc
    (by rw [hesp, hN]; omega_using [hd, hst]) (narrowD_pre (post8 := post8) (leak8 := some leak8) hpre hs) hcv hcw
    (fun c' hrd' hwr'' hcs hfr' _ ⟨s₂, hm, hg2, hq⟩ => ?_)
  intro mm u fl
  have hfl : Frame [⟨sp64 s - BitVec.ofNat 64 32, 32⟩] c'.mem mm := by
    rwa [below, Taint.sub_setWidth (by omega_using [hst])] at fl
  have hcsR : ∀ q ∈ calleeSaved, q ≠ .esp → c'.gpr q = s.gpr q := fun q hq hq' => by
    rw [hcs q hq]
    exact hg q (by intro e; subst e; simp [calleeSaved] at hq) hq'
  have hesp' : c'.gpr .esp = fb s := by rw [hcs .esp (by simp [calleeSaved]), hesp]
  show abiPreserved s { freed 32 c' with mem := mm, unknowns := u } ∧
    (detC p pre post (stack + 36) (some leak7)).post s { freed 32 c' with mem := mm, unknowns := u }
  refine ⟨⟨fun q hq => ?_, ?_⟩, ?_⟩
  · -- The callee-saved registers.
    by_cases hq' : q = .esp
    · subst hq'
      show (freed 32 c').gpr .esp = s.gpr .esp
      rw [freed_esp, hesp']; exact BitVec.sub_add_cancel _ _
    · show (freed 32 c').gpr q = s.gpr q
      rw [freed_gpr _ _ hq']; exact hcsR q hq hq'
  · -- The return address: memory changes only below `esp` and in the writable buffers.
    show mm.readW (sp64 s) 32 = s.mem.readW (sp64 s) 32
    rw [hfl.readW (r := ⟨sp64 s, 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint_below _ (by omega_using [])) (by decide)]
    rw [hfr'.readW (r := ⟨sp64 s, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)]
    · exact hfr.readW (r := ⟨sp64 s, 4⟩) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint_below _ (by omega_using [])) (by decide)
    · have hd0 := hres _ (List.mem_cons_self ..)
      rw [det_all] at hd0
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd0
      rcases List.mem_append.mp hr with hr | hr
      · have hW : ((allRegions (signSig p) true (entrySt p s)).filter (·.2)).map (·.1) =
            [⟨av s 5, p.sigLen * Elem.size .u8⟩, ⟨av s 6, scratchWords * Elem.size .u64⟩,
              ⟨sp64 s - BitVec.ofNat 64 32, 4 * 8⟩] := by
          rw [entry_all hs]; rfl
        rw [hW] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hd0.2.2.2.1
        · exact hd0.2.2.2.2.1
        · exact (Offset.base_disjoint_below _ (n := 32) (k := 4) (by omega_using [])).sub_right
            (Region.sub_prefix (by decide))
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hesp, below, fb, BitVec.sub_sub, ← BitVec.ofNat_add, Taint.sub_setWidth (by omega_using [hst, hd])]
        exact (Offset.base_disjoint_below _ (n := 32 + (stackUse c + 4)) (k := 4)
          (by omega_using [hd, hst, hE])).sub_right (Region.sub_prefix (by omega_using []))
  · -- The postcondition.
    rw [post_stack]
    show Curry.apply _ post (stackArgs (signDeterministicSig p) s) s.mem mm
      (((freed 32 c').gpr .edx ++ (freed 32 c').gpr .eax).setWidth _)
    rw [freed_gpr _ _ (by decide), freed_gpr _ _ (by decide), ← hg2 .edx (by decide), ← hg2 .eax (by decide)]
    rw [post_stack] at hq
    change Curry.apply _ post8 (stackArgs (signSig p) (narrowD p s)) (entrySt p s).mem s₂.mem _ at hq
    rw [narrowD_args, entry_args' hs, hm] at hq
    have hq' := hpost _ _ _ _ _ (stackArgs_length (signDeterministicSig p) s) (entry_agree hs) hq
    refine hpostOut _ _ _ _ _ (stackArgs_length (signDeterministicSig p) s) (fun b hb x hx => ?_) hq'
    refine (hfl x fun R hR hc => ?_).symm
    simp only [List.mem_singleton] at hR; subst hR
    exact res_disj hs (sub36 _ stack (by decide) (by decide)) b (List.mem_append_left _ hb) x hc hx

theorem av_setWidth (u : State) (i : Nat) : (av u i).setWidth 32 = arg u i := by
  simp only [av, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]

/-- Two runs of the wrapper leak the same. -/
theorem wrap_ct {name : String} {c : Prog isa}
    (h : Verified target c ((signSig p).contract abi pre8 post8 true stack (some leak8)))
    (hpre : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) pre vs m →
      Curry.apply ((signSig p).words abi.ptrBits) pre8 (ins vs (zOf p vs)) m')
    (hleak : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signSig p).words abi.ptrBits) leak8 (ins vs (zOf p vs)) m' =
        Curry.apply ((signDeterministicSig p).words abi.ptrBits) leak7 vs m) :
    ConstantTime isa (detC p pre post (stack + 36) (some leak7)).pre
      (detC p pre post (stack + 36) (some leak7)).pub (signDetBody p name c) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, ((detC p pre post (stack + 36) (some leak7)).pre σ₁ ∧
      (detC p pre post (stack + 36) (some leak7)).pre σ₂ ∧
      (detC p pre post (stack + 36) (some leak7)).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (detC p pre post (stack + 36) (some leak7)).pre σ₁ ∧
      (detC p pre post (stack + 36) (some leak7)).pre σ₂ ∧
      (detC p pre post (stack + 36) (some leak7)).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  obtain ⟨⟨hesp, hlk⟩, hpa⟩ := (pubL_stack (det_hl p)).mp hp
  have hfb : fb σ₁ = fb σ₂ := by simp only [fb, hesp]
  have hA : ∀ i, i < 7 → arg σ₁ i = arg σ₂ i := by
    intro i hi
    have := hpa i (by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi])
    have hw : (widths (signDeterministicSig p)).getD i 64 = 32 := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | omega_using [hi]
    rw [hw, det_args, det_args] at this
    clear hw
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    all_goals first
      | (simp only [List.getD_cons_zero, List.getD_cons_succ, av_setWidth] at this; exact this)
      | omega_using [hi]
  have hdet : stackArgs (signDeterministicSig p) σ₁ = stackArgs (signDeterministicSig p) σ₂ := by
    rw [det_args, det_args]
    simp only [av, hA 0 (by decide), hA 1 (by decide), hA 2 (by decide), hA 3 (by decide), hA 4 (by decide),
      hA 5 (by decide), hA 6 (by decide)]
  have hz : zA p σ₁ = zA p σ₂ := by simp only [zA, zW, hA 0 (by decide)]
  have F₁ := site_facts h₁ (by omega_using [])
  have F₂ := site_facts h₂ (by omega_using [])
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  refine RelCT.frameAlloc (R := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => a = allocFrame 32 σ₁ ∧ b = allocFrame 32 σ₂) ?_
    (fun a b hab => by obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hab; exact ⟨rfl, rfl⟩) (fun _ _ h => h)
  -- The arguments.
  refine RelCT.seq (R := fun a b => a = siteSt p σ₁ ∧ b = siteSt p σ₂) (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨_, _, _, F₁.1, by rw [F₂.1, hfb], rfl, rfl⟩
  -- The call.
  refine RelCT.callEx h.1 h.2.1 fun a b hab => ?_
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨c₁, w₁⟩ := site_covers h₁
  obtain ⟨c₂, w₂⟩ := site_covers h₂
  refine ⟨_, _, _, _, narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₁,
    narrowD_pre (post8 := post8) (leak8 := some leak8) hpre h₂, ?_, c₁, w₁, c₂, w₂,
    by rw [F₁.2.1, F₂.2.1, hfb]⟩
  refine (pubL_stack (hed_hl p)).mpr ⟨⟨?_, ?_⟩, fun i _ => ?_⟩
  · show (entrySt p σ₁).gpr .esp = (entrySt p σ₂).gpr .esp
    rw [entry_esp h₁, entry_esp h₂, hfb]
  · show Curry.apply _ leak8 (stackArgs (signSig p) (narrowD p σ₁)) (entrySt p σ₁).mem =
      Curry.apply _ leak8 (stackArgs (signSig p) (narrowD p σ₂)) (entrySt p σ₂).mem
    rw [narrowD_args, narrowD_args, entry_args' h₁, entry_args' h₂,
      hleak _ _ _ (stackArgs_length _ _) (entry_agree h₁), hleak _ _ _ (stackArgs_length _ _) (entry_agree h₂)]
    exact hlk
  · show ((stackArgs (signSig p) (narrowD p σ₁)).getD i 0).setWidth _ =
      ((stackArgs (signSig p) (narrowD p σ₂)).getD i 0).setWidth _
    rw [narrowD_args, narrowD_args, entry_args h₁, entry_args h₂, hdet, hz]

/-- Code verified against `signContract` with `stack` bytes of stack is
verified, called by the wrapper, against `signDeterministicSig`'s contract
with 36 more bytes, if `signContract`'s precondition, postcondition and leak
of the deterministic arguments with `PK.seed`'s address (`zOf`) inserted as
`addrnd`, in memory that agrees with the caller's on the deterministic
buffers, give the deterministic ones, and the deterministic postcondition
reads the memory on return only within the buffers (`hpostOut`). -/
theorem verified {name : String} {c : Prog isa}
    (h : Verified target c ((signSig p).contract abi pre8 post8 true stack (some leak8)))
    (hc : NoSp c) (hd : stackUse c ≤ stack)
    (hpre : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) pre vs m →
      Curry.apply ((signSig p).words abi.ptrBits) pre8 (ins vs (zOf p vs)) m')
    (hpost : ∀ vs m m' m₁ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signSig p).words abi.ptrBits) post8 (ins vs (zOf p vs)) m' m₁ r →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₁ r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₁ r →
      Curry.apply ((signDeterministicSig p).words abi.ptrBits) post vs m m₂ r)
    (hleak : ∀ vs m m', vs.length = 7 →
      (∀ b ∈ Sig.bufs (signDeterministicSig p).params vs, ∀ a, b.1.Contains a 1 → m a = m' a) →
      Curry.apply ((signSig p).words abi.ptrBits) leak8 (ins vs (zOf p vs)) m' =
        Curry.apply ((signDeterministicSig p).words abi.ptrBits) leak7 vs m)
    (hsat : ∃ s, (detC p pre post (stack + 36) (some leak7)).pre s) :
    Verified target (signDetBody p name c) (detC p pre post (stack + 36) (some leak7)) :=
  ⟨fun _ hs => wrap_wp h.1 hc hd hpre hpost hpostOut hs, wrap_ct h hpre hleak, hsat⟩

end

/-! ## Signing as emitted, called -/

open VG.Proof.MlKem.X86 (satState)
open VG.Proof.SlhDsa.X86.Sign (bytesAt_of' chunk_bytesAt signFn_spSafe sign_side)

/-- Code in a frame record, with copies of its 8 argument slots, uses 48 bytes of stack more. -/
theorem stackUse_framed8 (c : Prog isa) : stackUse (Impl.Frame.X86.framedWiped 8 c) = stackUse c + 48 := by
  simp only [Impl.Frame.X86.framedWiped, Impl.Frame.X86.framedThen, stackUse, frameBytes, List.length_cons,
    List.length_nil, show Impl.Frame.X86.argFrame 8 = 44 from rfl]
  omega_using []

/-- Signing as emitted uses at most 176 bytes of stack. -/
theorem fn_stackUse {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set : String) :
    stackUse (Impl.SlhDsa.X86.Fn.sign p (Inst.fnsOf p T set)) ≤ 176 := by
  have h := (of_scrubFSide (sign_side hp T set)).1
  have hw : stackUse (Impl.Scrub.X86.wipeBelow 128 : Prog isa) = 128 := by decide
  rw [Impl.SlhDsa.X86.Fn.sign, stackUse_framed8]
  simp only [Impl.SlhDsa.X86.Fn.signBody, Impl.Scrub.X86.scrubAll, stackUse, hw, Impl.SlhDsa.X86.Fn.stackKs,
    Nat.max_zero]
  have : max (stackUse (Impl.SlhDsa.X86.Shake.sign p (Inst.fnsOf p T set))) 128 ≤ 128 := Nat.max_le.mpr ⟨h, Nat.le_refl _⟩
  omega_using [this]

/-- What the cleanup of a function that calls signing's body needs of it. -/
theorem body_callee {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set : String) :
    calleeSide (Impl.SlhDsa.X86.Shake.sign p (Inst.fnsOf p T set)) 128 = true := by
  obtain ⟨hs, ht, hm, -, hfp⟩ := of_scrubFSide (sign_side hp T set)
  refine calleeSide_iff.mpr ⟨hs, (calleeOk_iff _).mpr ⟨?_, hm, hfp⟩⟩
  rw [← inames_nil_iff, inames_walk, List.eq_nil_iff_forall_not_mem]
  intro f hf
  have := List.all_eq_true.mp ht f hf
  simp [tableFns] at this

/-- The code of deterministic signing, with an empty body for signing's. -/
def stubD (p : Params) : Prog isa := signDetBody p "f"
  (Impl.Frame.X86.framedWiped 8 (Impl.Scrub.X86.scrubAll 32 128 (holeStub 128)))

theorem sideD128s : scrubFSide (stubD shake_128s) [] 212 = true := by lit_decide
theorem sideD128f : scrubFSide (stubD shake_128f) [] 212 = true := by lit_decide
theorem sideD256s : scrubFSide (stubD shake_256s) [] 212 = true := by lit_decide

/-- What the cleanup needs of deterministic signing's code over `T`, from the stub's. -/
theorem det_side {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set name : String) :
    scrubFSide (signDetBody p name (Impl.SlhDsa.X86.Fn.sign p (Inst.fnsOf p T set))) [] 212 = true := by
  have hf : FillB (stubD p) (signDetBody p name (Impl.SlhDsa.X86.Fn.sign p (Inst.fnsOf p T set))) :=
    FillB.frame _ _ (FillB.seq (FillB.refl _) (FillB.call _ _ (FillB.frame _ _ (FillB.seq (FillB.refl _)
      (FillB.frame _ _ (FillB.seq (FillB.refl _) (FillB.seq (FillB.seq (FillB.hole (body_callee hp T set))
        (FillB.refl _)) (FillB.refl _))))))))
  have hs : scrubFSide (stubD p) [] 212 = true := by
    rcases hp with rfl | rfl | rfl
    exacts [sideD128s, sideD128f, sideD256s]
  exact scrubFSide_of_fillB hf hs

/-! ## The contracts -/

/-- The postcondition of signing, of the bytes it reads. -/
def PostD (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => r = 1 ∧ sg' = signInternal p M' sk rnd

theorem setW_le (x : BitVec 64) : (x.setWidth 32).toNat ≤ x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

/-- `PK.seed`, the `n` bytes at `sk + 2n`. -/
theorem seed_bytes (p : Params) (m : Mem) (a : Addr) :
    Spec.Sha3.bytesAt m (a + BitVec.ofNat 64 (2 * p.n)) p.n = skPkSeed p (Spec.Sha3.bytesAt m a p.skLen) := by
  rw [skPkSeed, chunk_bytesAt (L := p.skLen) m a (by simp only [Params.skLen]; omega_using []), Nat.mul_comm p.n 2]

/-- A state of the deterministic precondition: the arguments `0x6000`,
`0x6200`, `0`, `0x6200`, `0`, `0x10000` and `0x20000` at `0x5004`. -/
def detSatMem : Mem := fun a =>
  if a = 0x5005 then 0x60 else if a = 0x5009 then 0x62 else if a = 0x5011 then 0x62 else
  if a = 0x501a then 1 else if a = 0x501e then 2 else 0

def detSat (p : Params) : State :=
  satState detSatMem [⟨0x6000, p.skLen⟩, ⟨0x6200, 0⟩, ⟨0x6200, 0⟩]
    [⟨0x10000, p.sigLen⟩, ⟨0x20000, scratchWords * 8⟩, ⟨0x5004, 28⟩]

theorem det_sat {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) :
    ∃ s, (signDeterministicContract p X86.abi 212).pre s := by
  refine ⟨detSat p, ?_⟩
  rcases hp with rfl | rfl | rfl <;>
    sig_sat_check [signDeterministicContract, signDeterministicSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes, detSat, satState, detSatMem]

/-- Deterministic signing over code `c` that meets `signContract` with
`stack` bytes meets `signDeterministicContract` with 36 more. -/
theorem signDet_verified_of {p : Params} {c : Prog isa} {stack : Nat} {name : String}
    (h : Verified X86.target c (signContract p X86.abi stack)) (hc : NoSp c) (hd : stackUse c ≤ stack)
    (hsat : ∃ s, (signDeterministicContract p X86.abi (stack + 36)).pre s) :
    Verified X86.target (signDetBody p name c) (signDeterministicContract p X86.abi (stack + 36)) := by
  refine verified (stack := stack) h hc hd ?_ ?_ ?_ ?_ hsat
  · exact fun vs _ _ hl _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial
  · exact fun vs m m' m₁ r hl hb' hq => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : PostD p (Spec.Sha3.bytesAt m' sk p.skLen) (Spec.Sha3.bytesAt m' msg (ml.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m' ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m' (sk + BitVec.ofNat 64 (2 * p.n)) p.n)
            (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [seed_bytes, bytesAt_of' (Nat.le_refl _) hb'.1, bytesAt_of' (setW_le ml) hb'.2.1,
          bytesAt_of' (setW_le cl) hb'.2.2.1, bytesAt_of' (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
  · exact fun vs m m₁ m₂ r hl hb' hq => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : PostD p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat) (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen))
            (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [← bytesAt_of' (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
  · exact fun vs m m' hl hb' => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen) (Spec.Sha3.bytesAt m' msg (ml.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m' ctx (cl.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m' (sk + BitVec.ofNat 64 (2 * p.n)) p.n) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat)
            (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat) (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen))
        rw [seed_bytes, bytesAt_of' (Nat.le_refl _) hb'.1, bytesAt_of' (setW_le ml) hb'.2.1,
          bytesAt_of' (setW_le cl) hb'.2.2.1]

/-- Deterministic signing over signing as emitted, over any implementation
`T` of `thash4`, meets `signDeterministicContract` with 212 bytes of stack. -/
theorem signDet_verified {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set name : String) :
    Verified X86.target (signDetBody p name (Impl.SlhDsa.X86.Fn.sign p (Inst.fnsOf p T set)))
      (signDeterministicContract p X86.abi 212) :=
  signDet_verified_of (stack := 176) (Sign.sign_scrubbed hp T "" "" set).verified
    (noSp_of_all (signFn_spSafe hp T set)) (fn_stackUse hp T set) (det_sat hp)

/-! ## Without secret residue -/

theorem signDetOut (p : Params) (stack : Nat) :
    PostOut (signDeterministicContract p X86.abi stack) ((signDeterministicSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : PostD p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg (ml.setWidth 32).toNat)
          (Spec.Sha3.bytesAt m ctx (cl.setWidth 32).toNat) (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen))
          (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of' (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

/-- The contract reads the memory only within the buffers. -/
theorem signDet_local (p : Params) {M : ISA} (A : Abi M) : LocalContract A (signDeterministicSig p) fun n => signDeterministicContract p A n := by
  entry_local [signDeterministicSig]

/-- The code as emitted never writes `esp` itself. -/
theorem signDetFn_spSafe {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (set sfx : String) :
    (Impl.SlhDsa.X86.Fn.signDeterministic p (Inst.fnsOf p T set) set sfx).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <| scrubAll_spSafe (writesSp_of_noSp (body_noSp (noSp_of_all (signFn_spSafe hp T set))))

/-- `vg_slhdsa_shake_*_sign_deterministic` as emitted, over any
implementation `T` of `thash4`, meets its contract in constant time and
returns without secret residue. -/
theorem signDet_scrubbed {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s)
    (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed X86.target (Impl.SlhDsa.X86.Fn.signDeterministic p (Inst.fnsOf p T set) set T.sfx)
      ((signDeterministicApi p module name).contract X86.abi (212 + 48)) 32 :=
  framedWipedOf (K := fun n => signDeterministicContract p X86.abi n) (signDet_local p X86.abi)
    (by rcases hp with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub (det_side hp T set _)
      (writesSp_of_noSp (body_noSp (noSp_of_all (signFn_spSafe hp T set))))).scrubAll _) (hm := rfl) (hp := rfl) <|
  verifiedScrubbedAll (api := signDeterministicApi p module name)
    { code := signDetBody p s!"vg_slhdsa_shake_{set}_sign{T.sfx}" (Impl.SlhDsa.X86.Fn.sign p (Inst.fnsOf p T set))
      verified := signDet_verified hp T set _
      spSafe := writesSp_of_noSp (body_noSp (noSp_of_all (signFn_spSafe hp T set))) }
    (by exact signDetOut p _) (det_side hp T set _)

/-! The parameter sets, as their registrations name them. -/

theorem signDet128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.Fn.signDeterministic shake_128s (Inst.fnsOf shake_128s T "128s") "128s" T.sfx)
      (signDeterministicShake_128sApi.contract X86.abi (212 + 48)) 32 :=
  signDet_scrubbed (.inl rfl) T "slhdsa_shake_128s" "SLH-DSA-SHAKE-128s" "128s"

theorem signDet128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.signDeterministic shake_128s (Inst.fnsOf shake_128s T "128s") "128s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDetFn_spSafe (.inl rfl) T "128s" T.sfx

theorem signDet128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.Fn.signDeterministic shake_128f (Inst.fnsOf shake_128f T "128f") "128f" T.sfx)
      (signDeterministicShake_128fApi.contract X86.abi (212 + 48)) 32 :=
  signDet_scrubbed (.inr (.inl rfl)) T "slhdsa_shake_128f" "SLH-DSA-SHAKE-128f" "128f"

theorem signDet128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86.Fn.signDeterministic shake_128f (Inst.fnsOf shake_128f T "128f") "128f" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDetFn_spSafe (.inr (.inl rfl)) T "128f" T.sfx

theorem signDet256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed X86.target
      (Impl.SlhDsa.X86.Fn.signDeterministic shake_256s (Inst.fnsOf shake_256s T "256s") "256s" T.sfx)
      (signDeterministicShake_256sApi.contract X86.abi (212 + 48)) 32 :=
  signDet_scrubbed (.inr (.inr rfl)) T "slhdsa_shake_256s" "SLH-DSA-SHAKE-256s" "256s"

theorem signDet256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.X86.Fn.signDeterministic shake_256s (Inst.fnsOf shake_256s T "256s") "256s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDetFn_spSafe (.inr (.inr rfl)) T "256s" T.sfx

end VG.Proof.SlhDsa.X86.SignDet
