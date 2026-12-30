module

public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.TableSat
public import VerifiedGarbage.Proof.Framework.Arm.SlotFrame

-- separate module: what any curve's signing needs for one body for its variants, not one curve's proof

/-!
# Deterministic ECDSA on 32-bit ARM with one body for its variants

`vg_ecdsa_<curve>_sign_k` called from a frame that holds the addresses of the field operations
(`Impl.Arm.slotFrame`), as RFC 6979's `core`: `slotCore_ok`, from the theorem of the code without that frame
(`coreK`). In between, the contract is one that a signature gives (`coreS`), which `Verified.slotFrame` needs.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.Arm

open VG VG.Arm VG.Arm.Rec VG.Arm.Scrub VG.Impl.Arm Spec.Weierstrass Spec.Ecdsa

/-- `core(out, d, digest, k, scratch)`'s signature. -/
def coreSlotSig (E : Impl.Ecdsa.Arm.Cfg) : Sig where
  params := [("out", .array true .u8 (2 * E.C.len)), ("d", .array false .u8 E.C.len),
    ("digest", .array false .u8 E.C.len), ("k", .array false .u8 E.C.len), ("scratch", .array true .u64 1024)]
  ret := some .u32

/-- `coreK` as `coreSig` gives it, with `N` bytes of stack. -/
def coreS (E : Impl.Ecdsa.Arm.Cfg) (A : Abi isa) (N : Nat) : Contract isa :=
  (coreSlotSig E).contract A (pre := fun _ _ _ _ _ _ => True)
    (post := fun out d digest k _ m m' r =>
      match coreSigOf E m d digest k with
      | some rs => r = 1 ∧ bytesAt m' out (2 * E.C.len) = encode E.C rs
      | none => r = 0 ∧ bytesAt m' out (2 * E.C.len) = List.replicate (2 * E.C.len) 0)
    (writeArgs := true) (stack := N)

theorem coreS_local (E : Impl.Ecdsa.Arm.Cfg) (A : Abi isa) : LocalContract A (coreSlotSig E) (coreS E A) := by
  entry_local [coreSlotSig]

section
variable {E : Impl.Ecdsa.Arm.Cfg} {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {s t : State}

theorem below_args {N : Nat} (h : N ≤ s.sp.toNat) : (stkR s.sp N).Disjoint ⟨State.addr s.sp, 4⟩ := by
  have := up_disj (B := State.addr s.sp) (d := 0) (n := 4) (k := N) (m := N) (Nat.le_refl _) (by
    have := s.sp.isLt
    omega_using [this, h])
  rw [BitVec.add_zero] at this
  exact this.symm

theorem coreS_of_coreK {m : Nat} (h : (coreK E (c :: cs)).pre s) (h' : CoreStk E (c :: cs) (m + 1) s) :
    (coreS E (abi.withConsts (c :: cs)) (m + 1)).pre s := by
  obtain ⟨hrd, hwr, os, ds, gs, ks, oa, sa, fo, fd, fg, fk, fs, hsp, ht⟩ := h
  obtain ⟨hN, od, og, ok, so, sd, sg, sk, ss, st⟩ := h'
  have hl : (Abi.constRegions (fun n => State.addr (s.syms n)) (c :: cs)).length = cs.length + 1 := List.length_map ..
  sig_pre [coreS, coreSlotSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Abi.withConsts, stackBelow]
  rw [stackArg_zero]
  refine ⟨hN, hsp, ?_, fun x hx i hi => (ht x hx).1 i hi, ?_, ?_, ?_, hwr, od, og, ok, os, oa, ds, gs, ks, sa,
    so, sd, sg, sk, ss, below_args hN, fo, fd, fg, fk, fs⟩
  · rw [hrd, List.length_append, hl, Nat.add_sub_cancel, List.drop_left]; rfl
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨(toNat_addr (s.syms x.1)).symm ▸ (ht x hx).2.1,
      hwr ▸ (ht x hx).2.2.1, st x hx⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact (ht x hx).2.2.2
  · rw [hrd, List.length_append, hl, Nat.add_sub_cancel, List.take_left]; rfl

theorem coreK_of_coreS (h : (coreS E (abi.withConsts (c :: cs)) 0).pre s) : (coreK E (c :: cs)).pre s := by
  sig_pre [coreS, coreSlotSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Abi.withConsts, stackBelow] at h
  rw [stackArg_zero] at h
  obtain ⟨hsp, hrd, hc, ht, ha, hrd', hwr, od, og, ok, os, oa, ds, gs, ks, sa, fo, fd, fg, fk, fs⟩ := h
  refine ⟨?_, hwr, os, ds, gs, ks, oa, sa, fo, fd, fg, fk, fs, hsp, fun x hx => ⟨hc x hx, ?_, ?_, ?_⟩⟩
  · rw [← List.take_append_drop (s.rd.length - (cs.length + 1)) s.rd, hrd, hrd']; rfl
  · exact toNat_addr (s.syms x.1) ▸ (ht _ (List.mem_map_of_mem hx)).1
  · exact hwr ▸ (ht _ (List.mem_map_of_mem hx)).2
  · exact ha _ (List.mem_map_of_mem hx)

theorem coreS_zero {m : Nat} (h : (coreS E (abi.withConsts (c :: cs)) (m + 1)).pre s) :
    (coreS E (abi.withConsts (c :: cs)) 0).pre s := by
  sig_pre [coreS, coreSlotSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Abi.withConsts, stackBelow] at h ⊢
  obtain ⟨-, hsp, hrd, hc, ht, ha, hrd', hwr, od, og, ok, os, oa, ds, gs, ks, sa, -, -, -, -, -, -, h⟩ := h
  exact ⟨hsp, hrd, hc, fun r hr => ⟨(ht r hr).1, (ht r hr).2.1⟩, ha, hrd', hwr, od, og, ok, os, oa, ds, gs, ks, sa, h⟩

/-- The body `b` of a curve's `core`, which calls the functions `f :: fs` by their addresses, called from a frame of
`24 + x` bytes that holds those: it is what `RfcCurve` needs of its `core`, from what it needs of `b`. -/
theorem slotCore_verified {b : Prog isa} {f : String} {fs : List String} {F off : Nat} {name : String}
    (ρ : String → String)
    (hX : ∀ s, (coreK E (c :: cs)).pre s → ∃ t s', Exec isa b s t s' ∧ abiPreserved s s' ∧ (coreK E (c :: cs)).post s s')
    (hCT : ConstantTime isa (coreK E (c :: cs)).pre (coreK E (c :: cs)).pub b)
    (hb : flat b = true) (hF : slotFrameOk (F + 1) 1 off (f :: fs) = true)
    (hs : (coreK E (c :: cs)).pre s) (hs' : CoreStk E (c :: cs) (F + 1) s) :
    Verified target (slotFrame (F + 1) 1 (slotsFrom off (f :: fs)) name (Code.renameCalls ρ b))
      (coreS E ((abi.withConsts (c :: cs)).withFns (f :: fs)) (F + 1)) := by
  have h₁ := coreS_of_coreK hs hs'
  have hv : Verified target b (coreS E (abi.withConsts (c :: cs)) 0) := by
    refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ v₁ v₂ hs₁ hs₂ hp x₁ x₂ => ?_, _, coreS_zero h₁⟩
    · obtain ⟨t, s', e, ha, hq⟩ := hX s (coreK_of_coreS hs)
      refine ⟨t, s', e, ha, ?_⟩
      sig_post [coreS, coreSlotSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Abi.withConsts]
      exact hq
    · refine hCT _ _ _ _ _ _ (coreK_of_coreS hs₁) (coreK_of_coreS hs₂) ?_ x₁ x₂
      sig_pub [coreS, coreSlotSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Abi.withConsts] at hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact ⟨h1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, List.forall_mem_cons.mpr ⟨h2, h3⟩⟩
  have hb' := flat_renameCalls ρ hb
  have hA : FrameAbi ((abi.withConsts (c :: cs)).withFns (f :: fs)) (coreSlotSig E)
      (c :: cs).length 1 (f :: fs) := FrameAbi.fns' (FrameAbi.consts _ _ rfl) _ _
  have hl := coreS_local E ((abi.withConsts (c :: cs)).withFns (f :: fs))
  have hv' : Verified target (Code.renameCalls ρ b) (coreS E ((abi.withConsts (c :: cs)).withFns (f :: fs)) 0) :=
    (hv.withFns f fs).renameCalls ρ
  obtain ⟨pre, post, wa, leak, hk, hloc⟩ := hl
  have h₂ : (coreS E ((abi.withConsts (c :: cs)).withFns (f :: fs)) (F + 1)).pre s := h₁
  rw [hk] at hv' h₂ ⊢
  exact Verified.slotFrameFlat hA hloc hv' (flat_facts hb').1 (flat_icallFree hb') hF (fun _ h => h) ⟨_, h₂⟩

theorem slotCore_runs {b : Prog isa} {f : String} {fs : List String} {x off : Nat} {name : String} (ρ : String → String)
    (hX : ∀ s, (coreK E (c :: cs)).pre s → ∃ t s', Exec isa b s t s' ∧ abiPreserved s s' ∧ (coreK E (c :: cs)).post s s')
    (hCT : ConstantTime isa (coreK E (c :: cs)).pre (coreK E (c :: cs)).pub b)
    (hb : flat b = true) (hF : slotFrameOk (24 + x) 1 off (f :: fs) = true) :
    ∀ s, (coreKF E (c :: cs) (f :: fs) x).pre s → ∃ t s',
      Exec isa (slotFrame (24 + x) 1 (slotsFrom off (f :: fs)) name (Code.renameCalls ρ b)) s t s' ∧
        abiPreserved s s' ∧ (coreK E (c :: cs)).post s s' := by
  obtain ⟨F, hx⟩ : ∃ F, 24 + x = F + 1 := ⟨23 + x, by omega⟩
  intro s hs
  obtain ⟨hs, hs'⟩ := hs
  rw [hx] at hs' hF ⊢
  obtain ⟨t, s', e, ha, hq⟩ := (slotCore_verified (name := name) ρ hX hCT hb hF hs hs').1 s (coreS_of_coreK hs hs')
  refine ⟨t, s', e, ha, ?_⟩
  sig_post [coreS, coreSlotSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Abi.withConsts, Abi.withFns] at hq
  exact hq

theorem slotCore_ct {b : Prog isa} {f : String} {fs : List String} {x off : Nat} {name : String} (ρ : String → String)
    (hX : ∀ s, (coreK E (c :: cs)).pre s → ∃ t s', Exec isa b s t s' ∧ abiPreserved s s' ∧ (coreK E (c :: cs)).post s s')
    (hCT : ConstantTime isa (coreK E (c :: cs)).pre (coreK E (c :: cs)).pub b)
    (hb : flat b = true) (hF : slotFrameOk (24 + x) 1 off (f :: fs) = true) :
    ConstantTime isa (coreKF E (c :: cs) (f :: fs) x).pre (coreKF E (c :: cs) (f :: fs) x).pub
      (slotFrame (24 + x) 1 (slotsFrom off (f :: fs)) name (Code.renameCalls ρ b)) := by
  obtain ⟨F, hx⟩ : ∃ F, 24 + x = F + 1 := ⟨23 + x, by omega⟩
  intro s₁ s₂ t₁ t₂ v₁ v₂ hs₁ hs₂ hp x₁ x₂
  obtain ⟨hs₁, hs₁'⟩ := hs₁
  obtain ⟨hs₂, hs₂'⟩ := hs₂
  rw [hx] at hs₁' hs₂' hF x₁ x₂
  refine (slotCore_verified (name := name) ρ hX hCT hb hF hs₁ hs₁').2.1 _ _ _ _ _ _ (coreS_of_coreK hs₁ hs₁')
    (coreS_of_coreK hs₂ hs₂') ?_ x₁ x₂
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := hp
  sig_pub [coreS, coreSlotSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Abi.withConsts, Abi.withFns]
  exact ⟨h1, (List.forall_mem_cons.mp h7).1, (List.forall_mem_cons.mp h7).2, (List.forall_mem_cons.mp h8).1,
    (List.forall_mem_cons.mp h8).2, h2, h3, h4, h5, h6⟩

end

end VG.Proof.Ecdsa.Rfc6979.Arm
