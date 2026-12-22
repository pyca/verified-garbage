module

public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Proof.Framework.AArch64.Framed
public import VerifiedGarbage.Proof.Framework.AArch64.FramedRun
public import VerifiedGarbage.Proof.Framework.AArch64.ModeSim
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
public import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Code with its frame record, but in Go's functions (`link`)

What a function's code has, its code in `link` has too, with 16 more bytes of
stack: Go's functions, which have no record, are verified with as many.
-/

-- separate module: ML-KEM's and ML-DSA's functions, which import neither each other, both use it

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Impl.Sha3.AArch64 (link)

theorem recAll_link {p : Instr → Bool} (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) : recAll p (link fr c) = recAll p c := by
  cases fr
  · exact recAll_framed _
  · rfl

theorem sideAll_link {p : Instr → Bool} (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) : sideAll p (link fr c) = sideAll p c := by
  cases fr
  · exact sideAll_framed _
  · rfl

theorem inames_link (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) : inames (link fr c) = inames c := by
  cases fr <;> rfl

theorem noDit_link (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) :
    (link fr c).all (fun i => !i.touchesDit) = c.all (fun i => !i.touchesDit) := by
  cases fr <;> simp [link, Impl.Frame.AArch64.framed, Code.all, Instr.touchesDit]

theorem depth_link (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) :
    (link fr c).aarch64Depth = c.aarch64Depth + if fr = .go then 0 else 1 := by
  cases fr
  · exact depth_framed _
  · rfl

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {n : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}

/-- Verified code is verified with more stack. -/
theorem Verified.stackMono (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {N : Nat} (hn : n ≤ N)
    (h : Verified target c (sig.contract A pre post wa n leak))
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) :
    Verified target c (sig.contract A pre post wa N leak) :=
  ⟨fun s hs => h.1 s (hA.preMono hk hn hs), fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ =>
    h.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (hA.preMono hk hn h₁) (hA.preMono hk hn h₂) hp e₁ e₂, hsat⟩

/-- Verified code whose postcondition does not read the frame record's bytes is verified in `link`. -/
theorem Verified.link (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) (fr : Impl.Frame.AArch64.Frames)
    (h : Verified target c (sig.contract A pre post wa n leak))
    (hpost : PostKept (sig.contract A pre post wa n leak) (sig.contract A pre post wa (n + 16) leak))
    (hsat : ∃ s, (sig.contract A pre post wa (n + 16) leak).pre s) :
    Verified target (link fr c) (sig.contract A pre post wa (n + 16) leak) := by
  cases fr
  · exact VG.AArch64.Verified.framed hA h hk hpost hsat
  · exact Verified.stackMono hA hk (Nat.le_add_right _ _) h hsat

/-- `Verified.link`, for a contract that is `EntryLocal`. -/
theorem Verified.linkL {K : Nat → Contract isa} (hA : FrameAbi A) (hl : LocalContract A sig K)
    (hk : (sig.words A.ptrBits).length ≤ 8) (fr : Impl.Frame.AArch64.Frames) (h : Verified target c (K n))
    (hsat : ∃ s, (K (n + 16)).pre s) : Verified target (Impl.Sha3.AArch64.link fr c) (K (n + 16)) := by
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  exact Verified.link hA hk fr h
    (hA.kept_of_out hk fun vs m m₁ m₂ r hv hp ha hq => hl.onExit vs m m₁ m₂ r hv ha hp hq) hsat

/-- The state the code in `link` runs from. -/
def linkState (fr : Impl.Frame.AArch64.Frames) (s : State) : State := match fr with
  | .go => s
  | .rust => inner s

theorem linkState_mem (fr : Impl.Frame.AArch64.Frames) (s : State) : (linkState fr s).mem = s.mem := by cases fr <;> rfl

theorem linkState_gpr (fr : Impl.Frame.AArch64.Frames) (s : State) {r : Reg} (h : r ≠ .x29) : (linkState fr s).gpr r = s.gpr r := by
  cases fr
  · exact inner_gpr h
  · rfl

/-- Code that keeps the calling convention's registers from `linkState` does so in `link`, and leaves
its memory but for the record. -/
theorem link_wp {fr : Impl.Frame.AArch64.Frames} {s : State} {R : Mem → Prop} (hsp : 16 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r)
    (h : WP isa c (linkState fr s) fun u => abiPreserved (linkState fr s) u ∧
      ∀ m, Frame [record s] u.mem m → R m) :
    WP isa (link fr c) s fun t => abiPreserved s t ∧ R t.mem := by
  cases fr
  · refine WP.framed hsp hd (h.mono fun u ⟨ha, hr⟩ m hm => ⟨⟨fun r hr => ?_, rfl, ha.2.2⟩, hr m hm⟩)
    exact framedEnd_kept fun _ => ha.1 r hr |>.trans rfl
  · exact h.mono fun u ⟨ha, hr⟩ => ⟨ha, hr _ (Frame.refl _ _)⟩

/-- Of 48 bytes below the stack pointer, 32 are left to the code in `link`. -/
theorem linkState_sp (fr : Impl.Frame.AArch64.Frames) {s : State} (h : 48 ≤ s.sp.toNat) : 32 ≤ (linkState fr s).sp.toNat := by
  cases fr
  · show 32 ≤ (s.sp - 16).toNat
    rw [BitVec.toNat_sub]
    show 32 ≤ (2 ^ 64 - 16 + s.sp.toNat) % 2 ^ 64
    omega
  · exact Nat.le_trans (by decide) h

theorem linkState_below (fr : Impl.Frame.AArch64.Frames) {s : State} {r : Region} (h : r.Disjoint ⟨s.sp - 48, 48⟩) :
    r.Disjoint ⟨(linkState fr s).sp - 32, 32⟩ := by
  cases fr
  · refine h.sub_right ?_
    show Region.Sub ⟨s.sp - 16 - 32, 32⟩ _
    rw [show s.sp - 16 - 32 = s.sp - 48 by rw [BitVec.sub_sub]; rfl]
    exact Region.sub_prefix (by decide)
  · refine h.sub_right ?_
    show Region.Sub ⟨s.sp - 32, 32⟩ _
    rw [show s.sp - 32 = s.sp - 48 + BitVec.ofNat 64 16 by bv_omega]
    exact Offset.sub_base _ (by decide)

/-- `link_wp`, for code that uses 32 bytes below its stack pointer and whose result is in memory and `x0`:
`link`'s uses 48. -/
theorem link_ok {fr : Impl.Frame.AArch64.Frames} {s : State} {R : Mem → BitVec 64 → Prop} (hsp : 48 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, r.Disjoint ⟨s.sp - 48, 48⟩)
    (h : WP isa c (linkState fr s) fun u => abiPreserved (linkState fr s) u ∧
      ∀ m, (∀ r : Region, r.Disjoint ⟨s.sp - 48, 48⟩ → ∀ {a : Addr} {n : Nat}, Region.Contains r a n → n ≤ 64 →
        m.read a n = u.mem.read a n) → R m (u.gpr .x0)) :
    WP isa (link fr c) s fun t => abiPreserved s t ∧ R t.mem (t.gpr .x0) := by
  have hr : Region.Sub (record s) ⟨s.sp - 48, 48⟩ := by
    show Region.Sub ⟨s.sp - 16, 16⟩ _
    rw [show s.sp - 16 = s.sp - 48 + BitVec.ofNat 64 32 by bv_omega]
    exact Offset.sub_base _ (by decide)
  cases fr
  · refine WP.framed (Nat.le_trans (by decide) hsp) (fun r hm => ((hd r hm).sub_right hr).symm)
      (h.mono fun u ⟨ha, hq⟩ m hm => ⟨⟨fun r hr => ?_, rfl, ha.2.2⟩, hq m fun r hd a n hc hn => ?_⟩)
    · exact framedEnd_kept fun _ => ha.1 r hr |>.trans rfl
    · exact hm.read hc (fun x hx => by rw [List.mem_singleton.mp hx]; exact hd.sub_right hr) (by omega)
  · exact h.mono fun u ⟨ha, hq⟩ => ⟨ha, hq _ fun _ _ _ _ _ _ => rfl⟩

/-- What code leaks from `linkState` it leaks in `link`, with addresses the stack pointer gives. -/
theorem link_ct {fr : Impl.Frame.AArch64.Frames} {P R : State → State → Prop} (hsp : ∀ a b, P a b → a.sp = b.sp)
    (hw : ∀ a b, P a b → ∀ s, s = a ∨ s = b → 16 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) ∧
      WP isa c (linkState fr s) fun _ => True)
    (hb : RelCT isa (fun a b => ∃ s t, P s t ∧ a = linkState fr s ∧ b = linkState fr t) c R) :
    RelCT isa P (link fr c) fun _ _ => True := by
  cases fr
  · exact RelCT.framedInner hsp hw hb
  · exact hb.mono (fun a b h => ⟨a, b, h, rfl, rfl⟩) fun _ _ _ => trivial

/-- A run of verified code in `link` is one of the code, from `linkState`, with the same result. -/
theorem link_run (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) {fr : Impl.Frame.AArch64.Frames}
    (h : Verified target c (sig.contract A pre post wa n leak)) {s s' : State} {t : List Leak}
    (hs : (sig.contract A pre post wa (n + 16) leak).pre s) (e : Exec isa (link fr c) s t s') :
    (sig.contract A pre post wa n leak).pre (linkState fr s) ∧
      ∃ t₀ u, Exec isa c (linkState fr s) t₀ u ∧ s'.gpr .x0 = u.gpr .x0 := by
  cases fr
  · obtain ⟨-, -, hp⟩ := hA.contractPre hk hs
    obtain ⟨t₀, u, m, e₀, -, -, e', -⟩ := framed_runs hA h hk hs
    obtain ⟨-, rfl⟩ := Exec.det e e'
    exact ⟨hp, t₀, u, e₀, rfl⟩
  · exact ⟨hA.preMono hk (Nat.le_add_right _ _) hs, t, s', e, rfl⟩

theorem link_pub (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8) (fr : Impl.Frame.AArch64.Frames) {s₁ s₂ : State}
    (h : (sig.contract A pre post wa (n + 16) leak).pub s₁ s₂) :
    (sig.contract A pre post wa n leak).pub (linkState fr s₁) (linkState fr s₂) := by
  cases fr
  · exact (hA.contractPub hk h).2
  · exact h

end

end VG.Proof.Sha3.AArch64
