module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkWots
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
import VerifiedGarbage.Proof.Framework.X86_64.CallBody

/-!
# SLH-DSA on x86-64: what `xmssPk` needs of its chains

`xmssPk` (`Impl/SlhDsa/X86_64/Verify.lean`) runs whatever code its functions
(`VFns`) give for the chains of a WOTS⁺ signature. `ChainsOk` is what its
proofs use of that code: from the state after its prologue (`XP`), it leaves
the ends of the chains in lane 0 of `B`, and two runs from the same signature,
key pair and digits leak the same trace. `PkFns` is what they use of the
functions `xmssPk` calls: its chains and a tweakable hash of one lane.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.XmssCT

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Proof.SlhDsa.X86_64.Levels (sx_ofNat add_add)

/-! ## What each run holds -/

/-- A run of `xmssPk` after its prologue: `scratch` at `S` in `rbx`, `idx`,
the signature `sig`, `oMsg`, the stack pointer `sp`, its regions, the digits
`dg` of the message, and an environment. -/
structure XS (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (t : State) : Prop where
  bx : t.gpr .rbx = S
  r12 : t.gpr .r12 = BitVec.ofNat 64 idx
  r13 : t.gpr .r13 = sig
  r14 : t.gpr .r14 = S + BitVec.ofNat 64 Layout.oMsg
  sp : t.gpr .rsp = sp
  rd : t.rd = [⟨sig, p.xmssSigLen⟩]
  wr : t.wr = [⟨S, scratchLen⟩, ⟨S, 0⟩]
  dig : ∀ c < p.len, t.mem (at' S (Layout.oDigits + c)) = dg c
  env : ∃ pkSeed a16, Env p t.mem S pkSeed a16

section
variable {p : Params} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte} {t : State}

theorem XS.hw (h : XS p S sig sp idx dg t) : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr := by
  rw [h.wr]; exact List.mem_cons_self ..

theorem XS.hsr (h : XS p S sig sp idx dg t) : (⟨sig, p.xmssSigLen⟩ : Region) ∈ t.rd := by
  rw [h.rd]; exact List.mem_singleton_self _

theorem XS.rc (h : XS p S sig sp idx dg t) : ∃ pk, (famOf p).Tab pk t.mem S := by
  obtain ⟨_, _, e⟩ := h.env; exact ⟨_, e.rc⟩

/-- What a step that keeps the callee-saved registers and the regions, and
changes only regions of `changes` and the stack (`hFe`), outside the digits
(`hFd`), keeps. -/
theorem XS.of_frame (h : XS p S sig sp idx dg t) (hn : p.n ≤ 32) (hl : p.len ≤ 128) {stack : Nat}
    (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩) {t' : State}
    (hg : ∀ r ∈ [Reg.rbx, .r12, .r13, .r14, .rsp], t'.gpr r = t.gpr r) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hFe : Frame (changes p S ++ [below sp stack]) t.mem t'.mem) {R : List Region} (hFd : Frame R t.mem t'.mem)
    (hdis : ∀ r ∈ R, Region.Disjoint ⟨at' S Layout.oDigits, 128⟩ r) : XS p S sig sp idx dg t' := by
  obtain ⟨pk, a, e⟩ := h.env
  refine ⟨by rw [hg _ (by simp), h.bx], by rw [hg _ (by simp), h.r12], by rw [hg _ (by simp), h.r13],
    by rw [hg _ (by simp), h.r14], by rw [hg _ (by simp), h.sp], by rw [hrd, h.rd], by rw [hwr, h.wr],
    fun c hc => ?_, pk, a, Env.of_frame hn e hFe hstk⟩
  have : c < 128 := by omega
  rw [← h.dig c hc]
  exact frame_at hFd fun r hr => (hdis r hr).sub_left
    (Offset.sub S (d := Layout.oDigits + c) (e := Layout.oDigits) (by omega) (by omega))

end

/-- A variable outside a frame's regions keeps its value. -/
theorem var_keep {R : List Region} {m m' : Mem} (hF : Frame R m m') {S : Addr} {o : Nat}
    (hd : ∀ r ∈ R, Region.Disjoint ⟨at' S o, 8⟩ r) : m'.readW (at' S o) 64 = m.readW (at' S o) 64 :=
  hF.readW (Region.contains_self _ _) hd (by decide)

/-- The digits of `M`, as bytes. -/
def dgOf (p : Params) (M : List Byte) (c : Nat) : Byte := BitVec.ofNat 8 ((wotsDigits p M).getD c 0)

/-- A run after `xmssPk`'s prologue, before the table: variable 0 zeroed. -/
def XP (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (t : State) : Prop :=
  XS p S sig sp idx dg t ∧ t.mem.readW (at' S (Layout.oVar 1 0)) 64 = BitVec.ofNat 64 0

/-! ## The chains -/

/-- What the runs of a chains' code are from: where the signature, `scratch`
and the stack are, the key pair and the digits. -/
structure ChEnv (p : Params) (stack : Nat) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) : Prop where
  hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64
  hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩
  hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64
  hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩
  hsb : Region.Disjoint ⟨sig, p.xmssSigLen⟩ (below sp stack)
  hidx : idx < 2 ^ 32
  hidx' : idx < 2 ^ p.hp
  hD : ∀ c < p.len, (dg c).toNat ≤ 15

/-- What the chains change. -/
def chainsFrame (p : Params) (S sp : Addr) (stack : Nat) : List Region :=
  chFrame p S sp stack ++ [⟨at' S (Layout.laneB 0 + p.n + 32), p.len * p.n⟩, ⟨at' S 2608, 32⟩, ⟨at' S 3040, 128⟩]

/-- What a run of the chains from `t` leaves. -/
structure ChPost (p : Params) (stack : Nat) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte)
    (pkSeed a16 : List Byte) (t t' : State) : Prop where
  gpr : ∀ r ∈ calleeSaved, t'.gpr r = t.gpr r
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  ends : ∀ c < p.len, bytesAt t'.mem (at' S (Layout.laneB 0 + p.n + 32 + c * p.n)) p.n =
    chain p (bytesAt t.mem (sig + BitVec.ofNat 64 (c * p.n)) p.n) (dg c).toNat (15 - (dg c).toNat) pkSeed
      (adrsOf a16 0 idx c 0)
  frame : Frame (chainsFrame p S sp stack) t.mem t'.mem

/-- The code `c` computes the chains of a WOTS⁺ signature, in constant time,
with at most `stack` bytes below the stack pointer. -/
structure ChainsOk (p : Params) (stack : Nat) (c : Prog isa) : Prop where
  wp : ∀ {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}, ChEnv p stack S sig sp idx dg →
    ∀ {t : State}, XP p S sig sp idx dg t → ∀ {pkSeed a16 : List Byte}, Env p t.mem S pkSeed a16 →
      WP isa c t (ChPost p stack S sig sp idx dg pkSeed a16 t)
  ct : ∀ {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}, ChEnv p stack S sig sp idx dg →
    RelCT isa (fun a b => XP p S sig sp idx dg a ∧ XP p S sig sp idx dg b) c fun _ _ => True
  nosp : NoSp c
  nomx : c.allInstrs (fun i => !loadsMxcsr i) = true
  depth_le : c.depth ≤ 4

/-- What the chains change is in `xmssPk`'s working space or the stack. -/
theorem chainsFrame_sub {p : Params} (hn : p.n ≤ 32) (hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB) (S sp : Addr)
    (stack : Nat) : ∀ r ∈ chainsFrame p S sp stack, ∃ r' ∈ [⟨S, 2 ^ 16⟩, below sp stack], Region.Sub r r' := by
  have eB : Layout.strideB = 2208 := rfl
  have eB0 : Layout.laneB 0 = 3808 := rfl
  have eA : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have eA' : Layout.strideA = 128 := rfl
  intro r hr
  simp only [chainsFrame, chFrame, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl | rfl | rfl) | ⟨c, hc, rfl⟩) | rfl) | rfl | rfl | rfl
  · exact ⟨_, .head _, Region.sub_prefix (by decide)⟩
  · exact ⟨_, .head _, Offset.sub_base S (by decide)⟩
  · exact ⟨_, .head _, Offset.sub_base S (by rw [oVar10]; decide)⟩
  · exact ⟨_, .head _, Offset.sub_base S (by rw [eA, eA']; omega)⟩
  · exact ⟨_, .tail _ (.head _), fun _ h => h⟩
  · exact ⟨_, .head _, Offset.sub_base S (by omega)⟩
  · exact ⟨_, .head _, Offset.sub_base S (by decide)⟩
  · exact ⟨_, .head _, Offset.sub_base S (by decide)⟩

/-- The chains, called. -/
theorem ChainsOk.call {p : Params} (hn : p.n ≤ 32) (hl : p.len ≤ 128) (hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB)
    {stack : Nat} (hs63 : stack + 8 < 2 ^ 63) {c : Prog isa} (h : ChainsOk p stack c) (hd : c.depth ≤ 3) (name : String) :
    ChainsOk p (stack + 8) (.call name c) := by
  have hb8 : ∀ sp : Addr, Region.Sub (below sp 8) (below sp (stack + 8)) := fun sp => below_sub (by omega) (by omega)
  have hbs : ∀ sp : Addr, Region.Sub (below (sp - 8) stack) (below sp (stack + 8)) := fun sp x hx => below_callee _ _ x hx
  have hE : ∀ {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}, ChEnv p (stack + 8) S sig sp idx dg →
      ChEnv p stack S sig (sp - 8) idx dg := fun E =>
    ⟨E.hS, E.hstk.sub_left (hbs _), E.hsfit, E.hss, E.hsb.sub_right (hbs _), E.hidx, E.hidx', E.hD⟩
  have hF : ∀ t : State, Frame [below (t.gpr .rsp) 8] t.mem t.callEntry.mem := fun t => by
    rw [State.callEntry_mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))
  have hX : ∀ {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}, ChEnv p (stack + 8) S sig sp idx dg →
      ∀ t, XP p S sig sp idx dg t → XP p S sig (sp - 8) idx dg t.callEntry ∧
        ∀ {pk a}, Env p t.mem S pk a → Env p t.callEntry.mem S pk a := fun {S sig sp idx dg} E t ⟨x, v⟩ => by
    have hf := hF t
    rw [x.sp] at hf
    have dS : (below sp 8).Disjoint ⟨S, 2 ^ 16⟩ := E.hstk.sub_left (hb8 _)
    have dj : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → ∀ r ∈ [below sp 8], Region.Disjoint ⟨at' S o, l⟩ r := fun ho r hr => by
      rw [List.mem_singleton.mp hr]; exact (dS.sub_right (Offset.sub_base S ho)).symm
    have g : ∀ r, r ≠ .rsp → t.callEntry.gpr r = t.gpr r := fun r hr => State.callEntry_gpr t hr
    have henv : ∀ {pk a}, Env p t.mem S pk a → Env p t.callEntry.mem S pk a := fun e =>
      Env.of_frame hn e (hf.mono fun r hr => List.mem_append_right _ hr) dS
    obtain ⟨_, _, e⟩ := x.env
    exact ⟨⟨⟨(g _ (by decide)).trans x.bx, (g _ (by decide)).trans x.r12, (g _ (by decide)).trans x.r13,
      (g _ (by decide)).trans x.r14, by rw [State.callEntry_rsp, x.sp], x.rd, x.wr, fun c hc => by
        rw [← x.dig c hc]; exact frame_at hf (dj (l := 1) (by rw [oDigits_eq]; omega)), _, _, henv e⟩,
      by rw [var_keep hf (dj (by rw [oVar10]; omega)), v]⟩, henv⟩
  refine ⟨fun {S sig sp idx dg} E {t} x {pk a} e => ?_, fun {S sig sp idx dg} E => ?_, fun i hi => h.nosp i hi, h.nomx, ?_⟩
  · obtain ⟨x', henv⟩ := hX E t x
    refine WP.callBody (WP.mono (h.wp (hE E) x' (henv e)) fun u hu => ?_)
    have hf := hF t
    have ht := x.1.sp
    rw [ht] at hf
    have hr : u.gpr .rsp = sp - 8 := by rw [hu.gpr _ (by decide), State.callEntry_rsp, ht]
    have o : ∀ r, r ≠ .rsp → (u.setReg .rsp (t.gpr .rsp)).gpr r = u.gpr r := fun r hr => by simp [State.setReg, hr]
    have dS : (below sp 8).Disjoint ⟨S, 2 ^ 16⟩ := E.hstk.sub_left (hb8 _)
    refine ⟨by rw [hr, ht], ?_, ⟨fun r hr' => ?_, hu.rd, hu.wr, fun c hc => ?_, ?_⟩⟩
    · rw [ht, hu.frame.readW (r := ⟨sp - 8, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide), State.callEntry_mem, ht]
      · exact Mem.readW_writeW_self64 _ _ _
      · obtain ⟨r', hr', hs⟩ := chainsFrame_sub hn hlB S (sp - 8) stack r hr
        refine Region.Disjoint.sub_right ?_ hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact dS
        · intro x h₁ h₂
          simp only [Region.Contains] at h₁ h₂
          bv_omega
    · by_cases hrs : r = .rsp
      · subst hrs; simp [State.setReg]
      · rw [o r hrs, hu.gpr r hr', State.callEntry_gpr t hrs]
    · refine (hu.ends c hc).trans ?_
      have hin : c * p.n + p.n ≤ p.xmssSigLen := by
        have h1 : c * p.n + p.n ≤ p.len * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
        have h2 : p.xmssSigLen = p.len * p.n + p.hp * p.n := by simp only [Params.xmssSigLen, Nat.add_mul]
        omega
      rw [bytesAt_frame hf (fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact (E.hsb.sub_left (Offset.sub_base sig hin)).sub_right (hb8 _)) (by omega)]
    · refine (hf.sub fun r hr => ?_).trans (hu.frame.sub fun r hr => ?_)
      · rw [List.mem_singleton.mp hr]; exact ⟨below sp (stack + 8), by simp [chainsFrame, chFrame], hb8 _⟩
      · simp only [chainsFrame, chFrame, List.mem_append, List.mem_singleton] at hr ⊢
        rcases hr with (hr | rfl) | hr
        · exact ⟨r, .inl (.inl hr), fun _ h => h⟩
        · exact ⟨_, .inl (.inr rfl), hbs _⟩
        · exact ⟨r, .inr hr, fun _ h => h⟩
  · exact RelCT.callBody (h.ct (hE E)) (fun a b ⟨ha, hb⟩ => ⟨(hX E a ha).1, (hX E b hb).1⟩)
      fun a b ⟨ha, hb⟩ => by rw [ha.1.sp, hb.1.sp]
  · show c.depth + 1 ≤ 4; omega

/-- What the proofs of `xmssPk` use of the functions it calls, whose calls
take at most `stack` bytes below the stack pointer. -/
structure PkFns (p : Params) (stack : Nat) (g : Impl.SlhDsa.X86_64.Verify.VFns) where
  T : Thash1Impl p.family p.n
  ht : g.t1 = T.code
  hst : T.stack + 16 ≤ stack
  chains : ChainsOk p stack g.chains

end VG.Proof.SlhDsa.X86_64.XmssCT
