module

public import VerifiedGarbage.Proof.Sha3.X86_64.Permute
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Proof.Sha3.X86_64.Instances
import VerifiedGarbage.Proof.Framework.X86_64.DepthFill
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.LeaCall

/-!
# ML-KEM on x86-64: calling the SHA-3 sponge

Calls of `vg_keccak_absorb`, `vg_keccak_pad` and `vg_keccak_squeeze` from
their proofs (`WP.call`): the callee's precondition on entry (`absorb_pre`,
`pad_pre`, `squeeze_pre`, which the constant-time proofs of callers use too),
and what holds when it returns (`absorb_call`, `pad_call`, `squeeze_call`). A
caller gives each call 16 bytes of stack below `rsp` (the return address and
that of the permutation's call).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64
open VG.Spec.Sha3 (stateAt bytesAt absorb pad rates squeezeFrom)

/-! ## The stack of a call -/

theorem sub_ret (sp : Addr) : Region.Sub ⟨sp - 8, 8⟩ (below sp 16) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  rw [show x - (sp - BitVec.ofNat 64 16) = (x - (sp - 8)) + 8 by bv_omega, BitVec.toNat_add]
  have : (8 : BitVec 64).toNat = 8 := rfl
  omega

theorem sub_stk (sp : Addr) : Region.Sub ⟨sp - 8 - 8, 8⟩ (below sp 16) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  rw [show x - (sp - BitVec.ofNat 64 16) = x - (sp - 8 - 8) by bv_omega]
  omega_using [hx]

theorem sub_b8 (sp : Addr) : Region.Sub (below sp 8) (below sp 16) := below_sub (by omega_using []) (by omega_using [])

/-- A region apart from the 16 bytes below `rsp` reads the same on entry to a callee. -/
theorem callEntry_bytes (s : State) {R : Region} (hd : (below (s.gpr .rsp) 16).Disjoint R)
    (hR : R.len ≤ 2 ^ 64) {i : Nat} (hi : i < R.len) :
    s.callEntry.mem (R.base + BitVec.ofNat 64 i) = s.mem (R.base + BitVec.ofNat 64 i) :=
  Frame.bytes (rs := [below (s.gpr .rsp) 8])
    (Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (below_call _ (by omega_using []) (by omega_using [])))
    (by simpa using (hd.sub_left (sub_b8 _)).symm) hR hi

theorem callEntry_stateAt (s : State) {p : Addr} (hd : (below (s.gpr .rsp) 16).Disjoint ⟨p, 200⟩) :
    stateAt s.callEntry.mem p = stateAt s.mem p :=
  Proof.Sha3.stateAt_congr fun _ hi => callEntry_bytes s (R := ⟨p, 200⟩) hd (by simp) hi

theorem callEntry_bytesAt (s : State) {p : Addr} {n : Nat} (hn : n < 2 ^ 64)
    (hd : (below (s.gpr .rsp) 16).Disjoint ⟨p, n⟩) : bytesAt s.callEntry.mem p n = bytesAt s.mem p n :=
  bytesAt_congr fun _ hi => callEntry_bytes s (R := ⟨p, n⟩) hd (by simp; omega_using [hn]) hi

theorem callEntry_repr (s : State) {p : Addr} (hd : (below (s.gpr .rsp) 16).Disjoint ⟨p, 200⟩)
    {rate : Nat} {msg : List Byte} : Spec.Sha3.Repr s.callEntry.mem p rate msg ↔ Spec.Sha3.Repr s.mem p rate msg := by
  unfold Spec.Sha3.Repr; rw [callEntry_stateAt s hd]

theorem ce_gpr (s : State) {r : Reg} (h : r ≠ .rsp) : s.callEntry.gpr r = s.gpr r := State.callEntry_gpr _ h

/-! ## The callees' registers and stack -/

theorem absorbWith_nosp (P : Proof.Sha3.X86_64.Permutation) : NoSp (Impl.Sha3.X86_64.Stream.absorbWith P.callee) := by
  have : (Impl.Sha3.X86_64.Stream.absorbWith P.callee).allInstrs (fun i => !Taint.clobbers i .rsp) = true :=
    Code.allInstrs_of_fillDeep (Proof.Sha3.X86_64.Stream.Absorb.absorb_fill _)
      (by have h := P.blocksNosp; rw [Code.allInstrs_eq, List.all_eq_true]; intro i hi; simp [h i hi])
      (by decide +kernel)
  rw [Code.allInstrs_eq] at this
  intro i hi; simpa using List.all_eq_true.mp this i hi

theorem absorbWith_depth (P : Proof.Sha3.X86_64.Permutation) : (Impl.Sha3.X86_64.Stream.absorbWith P.callee).depth = 1 := by
  simp only [Impl.Sha3.X86_64.Stream.absorbWith, Impl.Sha3.X86_64.Stream.absorbBody,
    Impl.Sha3.X86_64.Stream.blocksAt, Code.depth, P.blocksDepth]; decide

theorem absorb_nosp : NoSp Impl.Sha3.X86_64.Stream.absorb := absorbWith_nosp .scalar
theorem pad_nosp : NoSp Impl.Sha3.X86_64.Stream.pad := Proof.Sha3.X86_64.Instances.pad_nosp .scalar
theorem squeeze_nosp : NoSp Impl.Sha3.X86_64.Stream.squeeze := Proof.Sha3.X86_64.Instances.squeeze_nosp .scalar
theorem absorb_depth : Impl.Sha3.X86_64.Stream.absorb.depth = 1 := absorbWith_depth .scalar
theorem pad_depth : Impl.Sha3.X86_64.Stream.pad.depth = 1 := Proof.Sha3.X86_64.Instances.pad_depth .scalar
theorem squeeze_depth : Impl.Sha3.X86_64.Stream.squeeze.depth = 1 := Proof.Sha3.X86_64.Instances.squeeze_depth .scalar

/-! ## Sponge functions verified by contract

The proofs of callers hold for any code verified against the sponge
function's contract that never writes `rsp` but by calls nested at most once:
the sponge functions over any permutation (`SpongeFn.absorbWith` and the
others), or a call of them through a selector (`Impl.Select.X86_64.prefixed`). -/

/-- Code `c` verified against the contract `k` of a sponge function: correct and
constant time, never writing `rsp` but by calls nested at most once. -/
structure SpongeFn (c : Prog isa) (k : Contract isa) : Prop where
  ok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s'
  ct : ConstantTime isa k.pre k.pub c
  nosp : NoSp c
  depth : c.depth ≤ 1

theorem SpongeFn.of_verified {c : Prog isa} {k : Contract isa} (hv : Verified X86_64.target c k) (hn : NoSp c)
    (hd : c.depth ≤ 1) : SpongeFn c k :=
  ⟨hv.1, hv.2.1, hn, hd⟩

theorem SpongeFn.absorbWith (P : Proof.Sha3.X86_64.Permutation) :
    SpongeFn (Impl.Sha3.X86_64.Stream.absorbWith P.callee) Proof.Sha3.absorbX86_64 :=
  ⟨Proof.Sha3.X86_64.Stream.Absorb.absorbWith_correct P, P.absorbCt, absorbWith_nosp P,
    Nat.le_of_eq (absorbWith_depth P)⟩

theorem SpongeFn.padWith (P : Proof.Sha3.X86_64.Permutation) :
    SpongeFn (Impl.Sha3.X86_64.Stream.padWith P.callee) Proof.Sha3.padX86_64 :=
  ⟨Proof.Sha3.X86_64.Stream.Pad.padWith_correct P, P.padCt, Proof.Sha3.X86_64.Instances.pad_nosp P,
    Nat.le_of_eq (Proof.Sha3.X86_64.Instances.pad_depth P)⟩

theorem SpongeFn.squeezeWith (P : Proof.Sha3.X86_64.Permutation) :
    SpongeFn (Impl.Sha3.X86_64.Stream.squeezeWith P.callee) Proof.Sha3.squeezeX86_64 :=
  ⟨Proof.Sha3.X86_64.Stream.Squeeze.squeezeWith_correct P, P.squeezeCt, Proof.Sha3.X86_64.Instances.squeeze_nosp P,
    Nat.le_of_eq (Proof.Sha3.X86_64.Instances.squeeze_depth P)⟩

theorem SpongeFn.depth_lt {c : Prog isa} {k : Contract isa} (h : SpongeFn c k) : 8 * c.depth + 16 < 2 ^ 64 := by
  have := h.depth; omega

/-- The three sponge functions, each verified against its contract
(`SpongeFn`), that never load MXCSR or write `rsp`: what the proofs of
callers that reach the sponge through others' code (ML-DSA's) need of them. -/
structure SpongeOk (abs pd sqz : Prog isa) : Prop where
  absorb : SpongeFn abs Proof.Sha3.absorbX86_64
  pad : SpongeFn pd Proof.Sha3.padX86_64
  squeeze : SpongeFn sqz Proof.Sha3.squeezeX86_64
  noMx : abs.allInstrs (fun i => !loadsMxcsr i) = true ∧ pd.allInstrs (fun i => !loadsMxcsr i) = true ∧
    sqz.allInstrs (fun i => !loadsMxcsr i) = true
  spSafe : abs.all (fun i => !isa.writesSp i) = true ∧ pd.all (fun i => !isa.writesSp i) = true ∧
    sqz.all (fun i => !isa.writesSp i) = true

/-- The sponge functions over the permutation `P`. -/
theorem SpongeOk.of_permutation (P : Proof.Sha3.X86_64.Permutation) :
    SpongeOk (Impl.Sha3.X86_64.Stream.absorbWith P.callee) (Impl.Sha3.X86_64.Stream.padWith P.callee)
      (Impl.Sha3.X86_64.Stream.squeezeWith P.callee) :=
  ⟨.absorbWith P, .padWith P, .squeezeWith P, Proof.Sha3.X86_64.Instances.sponge_noMx P,
    Proof.Sha3.X86_64.Instances.sponge_spSafe P⟩

/-- The frame of a call of a sponge function, in the 16 bytes below `rsp`. -/
theorem SpongeFn.frame {c : Prog isa} {k : Contract isa} (h : SpongeFn c k) {wr : List Region} {sp : Addr}
    {m m' : Mem} (hf : Frame (wr ++ [below sp (8 * (c.depth + 1))]) m m') : Frame (wr ++ [below sp 16]) m m' :=
  Frame.below_mono hf (by have := h.depth; omega) (by omega_using [])

/-! ## `vg_keccak_absorb` -/

section
variable {s : State} {st dp scr : Addr} {rate pos len : Nat}

/-- The facts a call of `vg_keccak_absorb(st, rate, pos, dp, len, scr)` needs. -/
structure AbsorbArgs (s : State) (st dp scr : Addr) (rate pos len : Nat) : Prop where
  rdi : s.gpr .rdi = st
  rsi : s.gpr .rsi = BitVec.ofNat 64 rate
  rdx : s.gpr .rdx = BitVec.ofNat 64 pos
  rcx : s.gpr .rcx = dp
  r8 : s.gpr .r8 = BitVec.ofNat 64 len
  r9 : s.gpr .r9 = scr
  hrate : rate ∈ rates
  hpos : pos < rate
  hlen : len < 2 ^ 64
  st_scr : Region.Disjoint ⟨st, 200⟩ ⟨scr, 640⟩
  d_st : Region.Disjoint ⟨dp, len⟩ ⟨st, 200⟩
  d_scr : Region.Disjoint ⟨dp, len⟩ ⟨scr, 640⟩
  k_st : (below (s.gpr .rsp) 16).Disjoint ⟨st, 200⟩
  k_d : (below (s.gpr .rsp) 16).Disjoint ⟨dp, len⟩
  k_scr : (below (s.gpr .rsp) 16).Disjoint ⟨scr, 640⟩

theorem rate_lt {rate : Nat} (h : rate ∈ rates) : rate < 2 ^ 64 := by
  simp only [rates, List.mem_cons, List.not_mem_nil, or_false] at h; omega_using [h]

theorem ofNat_toNat' {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem absorb_pre (h : AbsorbArgs s st dp scr rate pos len) :
    Proof.Sha3.absorbX86_64.pre (s.callEntry.withRegions [⟨dp, len⟩] [⟨st, 200⟩, ⟨scr, 640⟩]) := by
  have hr := rate_lt h.hrate
  simp only [Proof.Sha3.absorbX86_64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.callEntry_rsp, ce_gpr s (by decide : Reg.rdi ≠ .rsp), ce_gpr s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr s (by decide : Reg.rdx ≠ .rsp), ce_gpr s (by decide : Reg.rcx ≠ .rsp),
    ce_gpr s (by decide : Reg.r8 ≠ .rsp), ce_gpr s (by decide : Reg.r9 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx,
    h.r8, h.r9, ofNat_toNat' h.hlen, ofNat_toNat' hr, ofNat_toNat' (Nat.lt_trans h.hpos hr)]
  exact ⟨trivial, trivial, h.st_scr, h.d_st, h.d_scr, h.k_st.sub_left (sub_ret _), h.k_scr.sub_left (sub_ret _),
    h.k_st.sub_left (sub_stk _), h.k_d.sub_left (sub_stk _), h.k_scr.sub_left (sub_stk _), h.hrate, h.hpos⟩

/-- A call of code verified against the absorption's contract, by any name. -/
theorem absorbBy_call {c : Prog isa} (hA : SpongeFn c Proof.Sha3.absorbX86_64) {f : String}
    (h : AbsorbArgs s st dp scr rate pos len)
    (hc : Covers ([⟨dp, len⟩] ++ [⟨st, 200⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      (∀ msg, Spec.Sha3.Repr s.mem st rate msg → pos = msg.length % rate →
        Spec.Sha3.Repr s'.mem st rate (msg ++ bytesAt s.mem dp len)) →
      (s'.gpr .rax).toNat = (pos + len) % rate → Q s') :
    WP isa (.call f c) s Q := by
  have hr := rate_lt h.hrate
  refine WP.call (k := Proof.Sha3.absorbX86_64) hA.ok hA.nosp hA.depth_lt (absorb_pre h) hc hw ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, hg₂, hpost, hrax⟩
  simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr s (by decide : Reg.rsi ≠ .rsp), ce_gpr s (by decide : Reg.rdx ≠ .rsp),
    ce_gpr s (by decide : Reg.rcx ≠ .rsp), ce_gpr s (by decide : Reg.r8 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx,
    h.r8, hm₂, ofNat_toNat' h.hlen, ofNat_toNat' hr, ofNat_toNat' (Nat.lt_trans h.hpos hr)] at hpost hrax
  refine hQ s' hrd hwr hcs (by simpa using hA.frame hf) (fun msg hm hp => ?_)
    (by rw [← hg₂ _ (by decide)]; exact hrax)
  have := hpost msg ((callEntry_repr s h.k_st).mpr hm) hp
  rwa [callEntry_bytesAt s h.hlen h.k_d] at this

/-- A call of the absorption of the permutation `P`, by any name. -/
theorem absorbWith_call (P : Proof.Sha3.X86_64.Permutation) {f : String} (h : AbsorbArgs s st dp scr rate pos len)
    (hc : Covers ([⟨dp, len⟩] ++ [⟨st, 200⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      (∀ msg, Spec.Sha3.Repr s.mem st rate msg → pos = msg.length % rate →
        Spec.Sha3.Repr s'.mem st rate (msg ++ bytesAt s.mem dp len)) →
      (s'.gpr .rax).toNat = (pos + len) % rate → Q s') :
    WP isa (.call f (Impl.Sha3.X86_64.Stream.absorbWith P.callee)) s Q :=
  absorbBy_call (SpongeFn.absorbWith P) h hc hw hQ

theorem absorb_call (h : AbsorbArgs s st dp scr rate pos len)
    (hc : Covers ([⟨dp, len⟩] ++ [⟨st, 200⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      (∀ msg, Spec.Sha3.Repr s.mem st rate msg → pos = msg.length % rate →
        Spec.Sha3.Repr s'.mem st rate (msg ++ bytesAt s.mem dp len)) →
      (s'.gpr .rax).toNat = (pos + len) % rate → Q s') :
    WP isa (.call "vg_keccak_absorb_scratch" Impl.Sha3.X86_64.Stream.absorb) s Q :=
  absorbWith_call Proof.Sha3.X86_64.Permutation.scalar h hc hw hQ

end

/-! ## `vg_keccak_pad` -/

section
variable {s : State} {st scr : Addr} {rate pos : Nat} {suffix : BitVec 64}

/-- The facts a call of `vg_keccak_pad(st, rate, pos, suffix, scr)` needs. -/
structure PadArgs (s : State) (st scr : Addr) (rate pos : Nat) : Prop where
  rdi : s.gpr .rdi = st
  rsi : s.gpr .rsi = BitVec.ofNat 64 rate
  rdx : s.gpr .rdx = BitVec.ofNat 64 pos
  r8 : s.gpr .r8 = scr
  hrate : rate ∈ rates
  hpos : pos < rate
  st_scr : Region.Disjoint ⟨st, 200⟩ ⟨scr, 640⟩
  k_st : (below (s.gpr .rsp) 16).Disjoint ⟨st, 200⟩
  k_scr : (below (s.gpr .rsp) 16).Disjoint ⟨scr, 640⟩

theorem pad_pre (h : PadArgs s st scr rate pos) :
    Proof.Sha3.padX86_64.pre (s.callEntry.withRegions [] [⟨st, 200⟩, ⟨scr, 640⟩]) := by
  have hr := rate_lt h.hrate
  simp only [Proof.Sha3.padX86_64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.callEntry_rsp, ce_gpr s (by decide : Reg.rdi ≠ .rsp), ce_gpr s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr s (by decide : Reg.rdx ≠ .rsp), ce_gpr s (by decide : Reg.r8 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.r8,
    ofNat_toNat' hr, ofNat_toNat' (Nat.lt_trans h.hpos hr)]
  exact ⟨trivial, trivial, h.st_scr, h.k_st.sub_left (sub_ret _), h.k_scr.sub_left (sub_ret _),
    h.k_st.sub_left (sub_stk _), h.k_scr.sub_left (sub_stk _), h.hrate, h.hpos⟩

/-- A call of code verified against the padding's contract, by any name. -/
theorem padBy_call {c : Prog isa} (hA : SpongeFn c Proof.Sha3.padX86_64) {f : String} (h : PadArgs s st scr rate pos)
    (hc : Covers ([] ++ [⟨st, 200⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      (∀ msg, Spec.Sha3.Repr s.mem st rate msg → pos = msg.length % rate →
        stateAt s'.mem st = absorb rate (pad rate ((s.gpr .rcx).setWidth 8) msg)) → Q s') :
    WP isa (.call f c) s Q := by
  have hr := rate_lt h.hrate
  refine WP.call (k := Proof.Sha3.padX86_64) hA.ok hA.nosp hA.depth_lt (pad_pre h) hc hw ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, hg₂, hpost⟩
  simp only [Proof.Sha3.padX86_64, State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr s (by decide : Reg.rsi ≠ .rsp), ce_gpr s (by decide : Reg.rdx ≠ .rsp),
    ce_gpr s (by decide : Reg.rcx ≠ .rsp), h.rdi, h.rsi, h.rdx, hm₂, ofNat_toNat' hr,
    ofNat_toNat' (Nat.lt_trans h.hpos hr)] at hpost
  exact hQ s' hrd hwr hcs (by simpa using hA.frame hf)
    (fun msg hm hp => hpost msg ((callEntry_repr s h.k_st).mpr hm) hp)

/-- A call of the padding of the permutation `P`, by any name. -/
theorem padWith_call (P : Proof.Sha3.X86_64.Permutation) {f : String} (h : PadArgs s st scr rate pos)
    (hc : Covers ([] ++ [⟨st, 200⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      (∀ msg, Spec.Sha3.Repr s.mem st rate msg → pos = msg.length % rate →
        stateAt s'.mem st = absorb rate (pad rate ((s.gpr .rcx).setWidth 8) msg)) → Q s') :
    WP isa (.call f (Impl.Sha3.X86_64.Stream.padWith P.callee)) s Q :=
  padBy_call (SpongeFn.padWith P) h hc hw hQ

theorem pad_call (h : PadArgs s st scr rate pos)
    (hc : Covers ([] ++ [⟨st, 200⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      (∀ msg, Spec.Sha3.Repr s.mem st rate msg → pos = msg.length % rate →
        stateAt s'.mem st = absorb rate (pad rate ((s.gpr .rcx).setWidth 8) msg)) → Q s') :
    WP isa (.call "vg_keccak_pad_scratch" Impl.Sha3.X86_64.Stream.pad) s Q :=
  padWith_call Proof.Sha3.X86_64.Permutation.scalar h hc hw hQ

end

/-! ## `vg_keccak_squeeze` -/

section
variable {s : State} {st out scr : Addr} {rate pos len : Nat}

/-- The facts a call of `vg_keccak_squeeze(st, rate, pos, out, len, scr)` needs. -/
structure SqueezeArgs (s : State) (st out scr : Addr) (rate pos len : Nat) : Prop where
  rdi : s.gpr .rdi = st
  rsi : s.gpr .rsi = BitVec.ofNat 64 rate
  rdx : s.gpr .rdx = BitVec.ofNat 64 pos
  rcx : s.gpr .rcx = out
  r8 : s.gpr .r8 = BitVec.ofNat 64 len
  r9 : s.gpr .r9 = scr
  hrate : rate ∈ rates
  hpos : pos ≤ rate
  hlen : len < 2 ^ 64
  st_out : Region.Disjoint ⟨st, 200⟩ ⟨out, len⟩
  st_scr : Region.Disjoint ⟨st, 200⟩ ⟨scr, 640⟩
  out_scr : Region.Disjoint ⟨out, len⟩ ⟨scr, 640⟩
  k_st : (below (s.gpr .rsp) 16).Disjoint ⟨st, 200⟩
  k_out : (below (s.gpr .rsp) 16).Disjoint ⟨out, len⟩
  k_scr : (below (s.gpr .rsp) 16).Disjoint ⟨scr, 640⟩

theorem squeeze_pre (h : SqueezeArgs s st out scr rate pos len) :
    Proof.Sha3.squeezeX86_64.pre (s.callEntry.withRegions [] [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩]) := by
  have hr := rate_lt h.hrate
  simp only [Proof.Sha3.squeezeX86_64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.callEntry_rsp, ce_gpr s (by decide : Reg.rdi ≠ .rsp), ce_gpr s (by decide : Reg.rsi ≠ .rsp),
    ce_gpr s (by decide : Reg.rdx ≠ .rsp), ce_gpr s (by decide : Reg.rcx ≠ .rsp),
    ce_gpr s (by decide : Reg.r8 ≠ .rsp), ce_gpr s (by decide : Reg.r9 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx,
    h.r8, h.r9, ofNat_toNat' h.hlen, ofNat_toNat' hr, ofNat_toNat' (Nat.lt_of_le_of_lt h.hpos hr)]
  exact ⟨trivial, trivial, h.st_out, h.st_scr, h.out_scr, h.k_st.sub_left (sub_ret _), h.k_out.sub_left (sub_ret _),
    h.k_scr.sub_left (sub_ret _), h.k_st.sub_left (sub_stk _), h.k_out.sub_left (sub_stk _),
    h.k_scr.sub_left (sub_stk _), h.hrate, h.hpos⟩

/-- A call of code verified against the squeezing's contract, by any name. -/
theorem squeezeBy_call {c : Prog isa} (hA : SpongeFn c Proof.Sha3.squeezeX86_64) {f : String}
    (h : SqueezeArgs s st out scr rate pos len)
    (hc : Covers ([] ++ [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      bytesAt s'.mem out len = squeezeFrom rate (stateAt s.mem st) pos len → Q s') :
    WP isa (.call f c) s Q := by
  have hr := rate_lt h.hrate
  refine WP.call (k := Proof.Sha3.squeezeX86_64) hA.ok hA.nosp hA.depth_lt (squeeze_pre h) hc hw ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, hg₂, hpost, _⟩
  simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr s (by decide : Reg.rdi ≠ .rsp),
    ce_gpr s (by decide : Reg.rsi ≠ .rsp), ce_gpr s (by decide : Reg.rdx ≠ .rsp),
    ce_gpr s (by decide : Reg.rcx ≠ .rsp), ce_gpr s (by decide : Reg.r8 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx,
    h.r8, hm₂, ofNat_toNat' h.hlen, ofNat_toNat' hr, ofNat_toNat' (Nat.lt_of_le_of_lt h.hpos hr)] at hpost
  refine hQ s' hrd hwr hcs (by simpa using hA.frame hf) ?_
  rw [hpost, callEntry_stateAt s h.k_st]

/-- A call of the squeezing of the permutation `P`, by any name. -/
theorem squeezeWith_call (P : Proof.Sha3.X86_64.Permutation) {f : String} (h : SqueezeArgs s st out scr rate pos len)
    (hc : Covers ([] ++ [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      bytesAt s'.mem out len = squeezeFrom rate (stateAt s.mem st) pos len → Q s') :
    WP isa (.call f (Impl.Sha3.X86_64.Stream.squeezeWith P.callee)) s Q :=
  squeezeBy_call (SpongeFn.squeezeWith P) h hc hw hQ

theorem squeeze_call (h : SqueezeArgs s st out scr rate pos len)
    (hc : Covers ([] ++ [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩]) (s.rd ++ s.wr))
    (hw : Covers [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩] s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨st, 200⟩, ⟨out, len⟩, ⟨scr, 640⟩, below (s.gpr .rsp) 16] s.mem s'.mem →
      bytesAt s'.mem out len = squeezeFrom rate (stateAt s.mem st) pos len → Q s') :
    WP isa (.call "vg_keccak_squeeze_scratch" Impl.Sha3.X86_64.Stream.squeeze) s Q :=
  squeezeWith_call Proof.Sha3.X86_64.Permutation.scalar h hc hw hQ

end


/-! ## Calls with the callee's address in `r11`

Shared code calls the functions its variants differ in through slots, by
`mov r11, [slot]; call r11`, which reaches each with its address in `r11`
(`Slotted.slotR`): as a direct call of `leaCall n c`. The proofs of callers
are over direct calls, so they hold of the slots' calls once each callee's
facts hold of `leaCall n c`: here, from `c`'s, for contracts that read
neither `r10`, `r11` nor the flags (`Insens`). -/

namespace Lea

open VG.Impl.ForwardCall.X86_64 (leaCall)

theorem nosp {n : String} {c : Prog isa} (h : NoSp c) : NoSp (leaCall n c) := by
  intro i hi
  simp only [leaCall, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | hi
  · rfl
  · exact h i hi

theorem allInstrs {p : Instr → Bool} {n : String} {c : Prog isa} (hp : p (.leaSym .r11 n) = true)
    (h : c.allInstrs p = true) : (leaCall n c).allInstrs p = true := by
  simp [leaCall, Code.allInstrs, hp, h]

theorem all {p : Instr → Bool} {n : String} {c : Prog isa} (hp : p (.leaSym .r11 n) = true)
    (h : c.all p = true) : (leaCall n c).all p = true := by
  simp [leaCall, Code.all, hp, h]

theorem depth_eq {n : String} {c : Prog isa} : (leaCall n c).depth = c.depth := by
  simp only [leaCall, Code.depth, Nat.zero_max]

theorem absorb_insens : Insens Proof.Sha3.absorbX86_64 :=
  ⟨fun s u h hp => by simp only [Proof.Sha3.absorbX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.rd, h.wr]; exact hp,
    fun s u s' h hp => by simp only [Proof.Sha3.absorbX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.mem] at hp; exact hp,
    fun s₁ s₂ u₁ u₂ h₁ h₂ hp => by simp only [Proof.Sha3.absorbX86_64] at hp ⊢; simp (disch := decide) only [h₁.gpr, h₂.gpr]; exact hp⟩

theorem pad_insens : Insens Proof.Sha3.padX86_64 :=
  ⟨fun s u h hp => by simp only [Proof.Sha3.padX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.rd, h.wr]; exact hp,
    fun s u s' h hp => by simp only [Proof.Sha3.padX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.mem] at hp; exact hp,
    fun s₁ s₂ u₁ u₂ h₁ h₂ hp => by simp only [Proof.Sha3.padX86_64] at hp ⊢; simp (disch := decide) only [h₁.gpr, h₂.gpr]; exact hp⟩

theorem squeeze_insens : Insens Proof.Sha3.squeezeX86_64 :=
  ⟨fun s u h hp => by simp only [Proof.Sha3.squeezeX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.rd, h.wr]; exact hp,
    fun s u s' h hp => by simp only [Proof.Sha3.squeezeX86_64] at hp ⊢; simp (disch := decide) only [h.gpr, h.mem] at hp; exact hp,
    fun s₁ s₂ u₁ u₂ h₁ h₂ hp => by simp only [Proof.Sha3.squeezeX86_64] at hp ⊢; simp (disch := decide) only [h₁.gpr, h₂.gpr]; exact hp⟩

theorem spongeFn {n : String} {c : Prog isa} {k : Contract isa} (hk : Insens k)
    (h : SpongeFn c k) : SpongeFn (leaCall n c) k :=
  ⟨correct_leaCall hk h.ok, ct_leaCall hk h.ct, nosp h.nosp, by rw [depth_eq]; exact h.depth⟩

end Lea

/-! ## The calls of a permutation's sponge functions, by its `via` -/

/-- A call by `via`, as proven (not through slots): a direct call of `b` or
of `leaCall n b`. -/
theorem SpongeVia.call_proven {v : Impl.Sha3.X86_64.Stream.SpongeVia} (hv : v.proven = true) (i : Nat) (n : String) (b : Prog isa) :
    v.call i n b = .call n b ∨ v.call i n b = .call n (VG.Impl.ForwardCall.X86_64.leaCall n b) := by
  cases v with
  | direct => exact .inl rfl
  | lea => exact .inr rfl
  | slots d => exact absurd hv Bool.false_ne_true

/-- `P`'s absorption, called by `P.callee.via`: a direct call of code verified
against its contract. -/
theorem absorbVia_call (P : Proof.Sha3.X86_64.Permutation) :
    ∃ c, Impl.Sha3.X86_64.Stream.absorbVia P.callee = .call ("vg_keccak_absorb_scratch" ++ P.callee.suffix) c ∧
      SpongeFn c Proof.Sha3.absorbX86_64 := by
  rcases SpongeVia.call_proven P.viaOk 0 ("vg_keccak_absorb_scratch" ++ P.callee.suffix)
    (Impl.Sha3.X86_64.Stream.absorbWith P.callee) with e | e
  · exact ⟨_, e, SpongeFn.absorbWith P⟩
  · exact ⟨_, e, Lea.spongeFn Lea.absorb_insens (SpongeFn.absorbWith P)⟩

theorem padVia_call (P : Proof.Sha3.X86_64.Permutation) :
    ∃ c, Impl.Sha3.X86_64.Stream.padVia P.callee = .call ("vg_keccak_pad_scratch" ++ P.callee.suffix) c ∧
      SpongeFn c Proof.Sha3.padX86_64 := by
  rcases SpongeVia.call_proven P.viaOk 1 ("vg_keccak_pad_scratch" ++ P.callee.suffix)
    (Impl.Sha3.X86_64.Stream.padWith P.callee) with e | e
  · exact ⟨_, e, SpongeFn.padWith P⟩
  · exact ⟨_, e, Lea.spongeFn Lea.pad_insens (SpongeFn.padWith P)⟩

theorem squeezeVia_call (P : Proof.Sha3.X86_64.Permutation) :
    ∃ c, Impl.Sha3.X86_64.Stream.squeezeVia P.callee = .call ("vg_keccak_squeeze_scratch" ++ P.callee.suffix) c ∧
      SpongeFn c Proof.Sha3.squeezeX86_64 := by
  rcases SpongeVia.call_proven P.viaOk 2 ("vg_keccak_squeeze_scratch" ++ P.callee.suffix)
    (Impl.Sha3.X86_64.Stream.squeezeWith P.callee) with e | e
  · exact ⟨_, e, SpongeFn.squeezeWith P⟩
  · exact ⟨_, e, Lea.spongeFn Lea.squeeze_insens (SpongeFn.squeezeWith P)⟩

end VG.Proof.MlKem.X86_64
