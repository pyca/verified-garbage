module

public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Proof.Framework.AArch64.Framed
public import VerifiedGarbage.Proof.Framework.AArch64.FramedRun
public import VerifiedGarbage.Proof.Framework.AArch64.ModeSim
public import VerifiedGarbage.Proof.Framework.AArch64.Recorded
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
public import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Code with its frame record (`framed`)

What a function's code has, its code in `framed` has too, with 16 more bytes of
stack; and `framedData`, for a function that keeps data on its stack.
-/

-- separate module: ML-KEM's and ML-DSA's functions, which import neither each other, both use it

@[expose] public section

namespace VG.Proof.Sha3.AArch64
open VG.Impl.Frame.AArch64 (Frames)

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Impl.Frame.AArch64 (framed framedData)

theorem noDit_framed (c : Prog isa) :
    (framed c).all (fun i => !i.touchesDit) = c.all (fun i => !i.touchesDit) := by
  simp [framed, Code.all, Instr.touchesDit]

/-! ## `framedData` -/

theorem recAll_framedData {p : Instr → Bool} (fr : Frames) (c : Prog isa) : recAll p (framedData fr c) = recAll p c := by
  cases fr
  · exact recAll_framed _
  · exact (recAll_framed _).trans (recAll_framed _)

theorem inames_framedData (fr : Frames) (c : Prog isa) : inames (framedData fr c) = inames c := by
  cases fr <;> rfl

theorem noDit_framedData (fr : Frames) (c : Prog isa) :
    (framedData fr c).all (fun i => !i.touchesDit) = c.all (fun i => !i.touchesDit) := by
  cases fr
  · exact noDit_framed _
  · exact (noDit_framed _).trans (noDit_framed _)

theorem depth_framedData (fr : Frames) (c : Prog isa) :
    (framedData fr c).aarch64Depth = c.aarch64Depth + if fr = .go then 2 else 1 := by
  cases fr
  · exact depth_framed _
  · exact (depth_framed _).trans (congrArg (· + 1) (depth_framed _))

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {n : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa}

/-- Verified code with a contract that is `EntryLocal` is verified in `framedData`, with 32 bytes more. -/
theorem Verified.framedDataL {K : Nat → Contract isa} (hA : FrameAbi A) (hl : LocalContract A sig K)
    (hk : (sig.words A.ptrBits).length ≤ 8) (fr : Frames) (h : Verified target c (K n))
    (hsat : ∃ s, (K (n + 32)).pre s) : Verified target (framedData fr c) (K (n + 32)) := by
  have hsat' : ∃ s, (K (n + 16)).pre s := by
    obtain ⟨pre, post, wa, leak, hK, -⟩ := hl
    rw [hK] at hsat ⊢
    exact hA.stackMono hk (Nat.add_le_add_left (by decide) n) hsat
  have h₁ := VG.Verified.framedL hA hl h hk hsat'
  cases fr
  · obtain ⟨pre, post, wa, leak, hK, -⟩ := hl
    rw [hK] at h₁ hsat ⊢
    have hn := Nat.add_le_add_left (show 16 ≤ 32 by decide) n
    exact ⟨fun s hs => h₁.1 s (hA.preMono hk hn hs), fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
      h₁.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (hA.preMono hk hn p₁) (hA.preMono hk hn p₂) hp e₁ e₂, hsat⟩
  · exact VG.Verified.framedL hA hl h₁ hk hsat

/-- Code that keeps the calling convention's registers from `inner` does so in `framed`, and leaves
its memory but for the record. -/
theorem framed_wp {s : State} {R : Mem → Prop} (hsp : 16 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r)
    (h : WP isa c (inner s) fun u => abiPreserved (inner s) u ∧ ∀ m, Frame [record s] u.mem m → R m) :
    WP isa (framed c) s fun t => abiPreserved s t ∧ R t.mem := by
  refine WP.framed hsp hd (h.mono fun u ⟨ha, hr⟩ m hm => ⟨⟨fun r hr => ?_, rfl, ha.2.2⟩, hr m hm⟩)
  exact framedEnd_kept fun _ => ha.1 r hr |>.trans rfl

/-- Of 48 bytes below the stack pointer, 32 are left to the code in `framed`. -/
theorem inner_sp {s : State} (h : 48 ≤ s.sp.toNat) : 32 ≤ (inner s).sp.toNat := by
  show 32 ≤ (s.sp - 16).toNat
  rw [BitVec.toNat_sub]
  show 32 ≤ (2 ^ 64 - 16 + s.sp.toNat) % 2 ^ 64
  omega

theorem inner_below {s : State} {r : Region} (h : r.Disjoint ⟨s.sp - 48, 48⟩) :
    r.Disjoint ⟨(inner s).sp - 32, 32⟩ := by
  refine h.sub_right ?_
  show Region.Sub ⟨s.sp - 16 - 32, 32⟩ _
  rw [show s.sp - 16 - 32 = s.sp - 48 by rw [BitVec.sub_sub]; rfl]
  exact Region.sub_prefix (by decide)

/-- `WP.framed`, for code that uses 32 bytes below its stack pointer and whose result is in memory and `x0`:
`framed`'s uses 48. -/
theorem framed_ok48 {s : State} {R : Mem → BitVec 64 → Prop} (hsp : 48 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, r.Disjoint ⟨s.sp - 48, 48⟩)
    (h : WP isa c (inner s) fun u => abiPreserved (inner s) u ∧
      ∀ m, (∀ r : Region, r.Disjoint ⟨s.sp - 48, 48⟩ → ∀ {a : Addr} {n : Nat}, Region.Contains r a n → n ≤ 64 →
        m.read a n = u.mem.read a n) → R m (u.gpr .x0)) :
    WP isa (framed c) s fun t => abiPreserved s t ∧ R t.mem (t.gpr .x0) := by
  have hr : Region.Sub (record s) ⟨s.sp - 48, 48⟩ := by
    show Region.Sub ⟨s.sp - 16, 16⟩ _
    rw [show s.sp - 16 = s.sp - 48 + BitVec.ofNat 64 32 by bv_omega]
    exact Offset.sub_base _ (by decide)
  refine WP.framed (Nat.le_trans (by decide) hsp) (fun r hm => ((hd r hm).sub_right hr).symm)
    (h.mono fun u ⟨ha, hq⟩ m hm => ⟨⟨fun r hr => ?_, rfl, ha.2.2⟩, hq m fun r hd a n hc hn => ?_⟩)
  · exact framedEnd_kept fun _ => ha.1 r hr |>.trans rfl
  · exact hm.read hc (fun x hx => by rw [List.mem_singleton.mp hx]; exact hd.sub_right hr) (by omega)

/-- A run of verified code in `framed` is one of the code, from `inner`, with the same result. -/
theorem framed_code_run (hA : FrameAbi A) (hk : (sig.words A.ptrBits).length ≤ 8)
    (h : Verified target c (sig.contract A pre post wa n leak)) {s s' : State} {t : List Leak}
    (hs : (sig.contract A pre post wa (n + 16) leak).pre s) (e : Exec isa (framed c) s t s') :
    (sig.contract A pre post wa n leak).pre (inner s) ∧
      ∃ t₀ u, Exec isa c (inner s) t₀ u ∧ s'.gpr .x0 = u.gpr .x0 := by
  obtain ⟨-, -, hp⟩ := hA.contractPre hk hs
  obtain ⟨t₀, u, m, e₀, -, -, e', -⟩ := framed_runs hA h hk hs
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact ⟨hp, t₀, u, e₀, rfl⟩

end

end VG.Proof.Sha3.AArch64
