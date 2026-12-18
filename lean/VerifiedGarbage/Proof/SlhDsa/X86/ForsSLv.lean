module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLeafP
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, its calls of `levels`

A call of `levels` from a state of the body set up for it (`LvC`): the
`2^h` nodes of height `z₀` at `oN`, the path's nodes from height `z₀` at
`auth`, frame 4's variables; what it gives (`LvPost`): the node of height
`z₀ + h`, each path node XORed with the node `levels` picks, and what it
changes (`lvP`), correct and constant time (`lv_piece`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (Piece E0 P0)
open VG.Proof.SlhDsa (upNodes pick xorB)

variable (p : Params) (stack : Nat)

/-- A call of `levels` for tree `tt` from height `z₀`, `h` heights. -/
structure LvC (tt z0 h base cap idx : Nat) (s₀ s : State) : Prop extends RB s₀ s where
  gf : GF p stack s₀ s.mem
  eax : s.gpr .eax = Sb s₀ + BitVec.ofNat 32 Layout.oN
  ecx : s.gpr .ecx = BitVec.ofNat 32 (2 ^ h)
  edx : s.gpr .edx = BitVec.ofNat 32 z0
  ebp : s.gpr .ebp = Gb s₀ + BitVec.ofNat 32 (tt * D p + p.n + z0 * p.n)
  v0 : varAt s.mem (Sa s₀) 4 0 = idx / 2 ^ z0
  v5 : varAt s.mem (Sa s₀) 4 5 = cap / 2 ^ z0
  v6 : varAt s.mem (Sa s₀) 4 6 = base / 2 ^ (z0 + 1)
  v7 : varAt s.mem (Sa s₀) 4 7 = 3
  v8 : varAt s.mem (Sa s₀) 4 8 = KP s₀

/-- What a call of `levels` changes. -/
def lvP (s₀ : State) (tt z0 h : Nat) : List Pt :=
  lanesA p ++ workL ++ [.s Layout.oN (32 * Layout.nodeSlots), .s (Layout.oFrame 4) 128,
    .g (tt * D p + p.n + z0 * p.n) (h * p.n), stkP stack s₀]

/-- The state after a call of `levels`. -/
structure LvPost (tt z0 h base cap idx : Nat) (s₀ s s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  cs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame ((lvP p stack s₀ tt z0 h).map (Pt.reg (lay p stack s₀))) s.mem s'.mem
  root : bytesAt s'.mem (at' (Sa s₀) Layout.oN) p.n =
    (upNodes p (pkS p s₀) (a16S p s₀) 3 (KP s₀) base z0 (nodesAt p s.mem (at' (Sa s₀) Layout.oN) (2 ^ h)) h).getD 0 []
  auth : ∀ r < h, bytesAt s'.mem (Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n + r * p.n)) p.n =
    xorB (bytesAt s.mem (Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n + r * p.n)) p.n)
      (pick p.n (upNodes p (pkS p s₀) (a16S p s₀) 3 (KP s₀) base z0
        (nodesAt p s.mem (at' (Sa s₀) Layout.oN) (2 ^ h)) r) (cap / 2 ^ (z0 + r)) idx (z0 + r))

/-- The arguments of `levels`, pushed. -/
abbrev lvRs : List Reg := [.ebp, .edx, .ecx, .eax]

section
variable {p stack} {s₀ : State} {stkL : Nat} (hp : PF p) (hst : 36 + stkL ≤ stack) (h₀ : FP p stack s₀)

/-- The callee's readable regions: its arguments. -/
def lvRd (s₀ : State) : List Region := [⟨(Eb s₀ - BitVec.ofNat 32 16).setWidth 64, 16⟩]

/-- The callee's writable regions: `scratch` and the path's nodes. -/
def lvWr (p : Params) (s₀ : State) (tt z0 h : Nat) : List Region :=
  [⟨Sa s₀, scratchLen⟩, ⟨Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n), h * p.n⟩]

end

/-- `Env` through a frame of regions apart from `scratch`. -/
theorem env_frame {p : Params} {m m' : Mem} {S : Addr} {pk a16 : List Byte} {rs : List Region} (hE : Env p m S pk a16)
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨S, 65536⟩ r) (hn : p.n ≤ 32) : Env p m' S pk a16 := by
  have k : ∀ o l, o + l ≤ 65536 → bytesAt m' (at' S o) l = bytesAt m (at' S o) l := fun o l h =>
    Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ h)) (by omega_using [h])
  refine ⟨(famOf p).tab_congr hE.rc fun q h₁ h₂ => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := k q 1 (by omega_using [h₂]); simpa [bytesAt] using this
  · rw [k _ _ (by rw [laneA_eq]; omega_using [hj, hn])]; exact hE.seedA j hj
  · rw [k _ _ (by rw [laneB_eq]; omega_using [hj, hn])]; exact hE.seedB j hj
  · rw [k _ _ (by rw [laneA_eq]; omega_using [hj, hn])]; exact hE.adrsA j hj
  · rw [k _ _ (by rw [laneB_eq]; omega_using [hj, hn])]; exact hE.adrsB j hj

/-- A variable of frame 4 through a frame of regions apart from `scratch`. -/
theorem varAt_frame {m m' : Mem} {S : Addr} {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨S, 65536⟩ r) {i : Nat} (hi : i < 16) : varAt m' S 4 i = varAt m S 4 i := by
  simp only [varAt]
  rw [readW_of_bytes (Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by
    rw [oVar_eq]; omega_using [hi]))) (by decide))]

/-- The callee's stack is apart from its arguments. -/
theorem below_args {E : BitVec 32} {a : Nat} (hE : 20 + a ≤ E.toNat) :
    (below (E - BitVec.ofNat 32 20) a).Disjoint ⟨(E - BitVec.ofNat 32 16).setWidth 64, 16⟩ := by
  have := E.isLt
  simp only [below]
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, Taint.sub_setWidth hE, Taint.sub_setWidth (by omega_using [hE]),
    Offset.sub_ofNat_eq (E.setWidth 64) (show 16 ≤ 20 + a by omega_using [])]
  exact Offset.base_disjoint _ (by omega_using []) (by omega_using [hE, this])

section
variable {p stack} {s₀ : State} {stkL : Nat} (hp : PF p) (hst : 36 + stkL ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

omit hp in
/-- What the callee's entry state is. -/
theorem lv_entry {s : State} (h : RB s₀ s) :
    let c := (pushed lvRs s).callEntry
    c.gpr .ebx = Sb s₀ ∧ c.gpr .esp = Eb s₀ - BitVec.ofNat 32 20 ∧
      (∀ i (hi : i < 4), arg c i = s.gpr (lvRs[3 - i]'(by simp only [List.length_cons, List.length_nil]; omega_using [hi]))) ∧
      argAddr c 0 = (Eb s₀ - BitVec.ofNat 32 16).setWidth 64 ∧
      Frame [below (Eb s₀) 20] s.mem c.mem := by
  have hE := h₀.E16 (by omega_using [hst])
  have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
  have eE : (Eb s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hE
  have hfit : 4 * lvRs.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [h.esp, eE]; simp only [List.length_cons, List.length_nil]; omega_using [hsp, hst]
  refine ⟨by rw [callEntry_gpr' _ _ (by decide), h.ebx], by rw [callEntry_esp', h.esp]; rfl,
    fun i hi => callEntry_arg hfit (by decide) (by simp only [List.length_cons, List.length_nil]; omega_using [hi]),
    by rw [callEntry_argAddr0, h.esp]; rfl, ?_⟩
  have := callEntry_frame hfit (by decide : Reg.esp ∉ lvRs)
  rw [h.esp] at this; exact this

/-- The callee's precondition. -/
theorem lv_pre {tt z0 h base cap idx : Nat} (htt : tt < p.k) (h1 : 1 ≤ h) (hzh : z0 + h ≤ p.a)
    (hi : idx / 2 ^ z0 < 2 ^ 31) (hc : cap / 2 ^ z0 + 2 ^ h ≤ 2 ^ 31) (hN : (2 ^ h + 8) * p.n ≤ 32 * Layout.nodeSlots)
    {s : State} (H : LvC p stack tt z0 h base cap idx s₀ s) :
    CallPre (levelsContract p stkL) lvRs (lvRd s₀) (lvWr p s₀ tt z0 h) s := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hn16 : 16 ≤ p.n := by rcases hp.n with h | h <;> omega_using [h]
  have hst' : 36 ≤ stack := by omega_using [hst]
  have hE := h₀.E16 hst'
  have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
  have hsp' : (E0 s₀).toNat + 4 + 4 * 2 ≤ 2 ^ 32 := h₀.R.sp'
  have eE : (Eb s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hE
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have gfit : (Gb s₀).toNat + p.forsSigLen ≤ 2 ^ 32 := by
    have := h₀.R.out_fit; simp only [Proof.MlKem.X86.toNat_setWidth64] at this; exact this
  have a14 := hp.a14
  -- the authentication path's nodes, within the tree's part of the signature
  have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hA : p.n + z0 * p.n + h * p.n ≤ D p := by
    have := Nat.mul_le_mul_right p.n (show z0 + h + 1 ≤ p.a + 1 by omega_using [hzh])
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this; simp only [D]; omega_using [this]
  have h2h : 2 ^ h ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega_using [hzh, a14])
  have hhn : p.n ≤ h * p.n := Nat.le_mul_of_pos_left _ h1
  obtain ⟨cbx, csp, carg, caddr, cfr⟩ := lv_entry hst h₀ H.toRB
  have hEc : (Eb s₀ - BitVec.ofNat 32 20).toNat = (Eb s₀).toNat - 20 := sub_toNat (by omega_using [eE, hsp, hst])
  -- the stack below `esp`, within the stack below the entry
  have stk0 : ∀ a, a + 16 ≤ stack → Region.Sub (below (Eb s₀) a) (below (E0 s₀) stack) :=
    fun a ha => below_inner (sp := E0 s₀) (k := 16) ha hsp
  have stk : ∀ a k, a + k ≤ stack - 16 → Region.Sub (below (Eb s₀ - BitVec.ofNat 32 k) a) (below (E0 s₀) stack) :=
    fun a k hk x hx => stk0 (a + k) (by omega_using [hk, hst]) x
      (below_inner (sp := Eb s₀) (k := k) (by omega_using []) (by rw [eE]; omega_using [hk, hsp, hst]) x hx)
  have dS : ∀ r, Region.Sub r (below (E0 s₀) stack) → Region.Disjoint ⟨Sa s₀, 65536⟩ r :=
    fun r hr => (h₀.R.stk_scr.sub_left hr).symm
  have hAU : (Gb s₀ + BitVec.ofNat 32 (tt * D p + p.n + z0 * p.n)).setWidth 64 =
      Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n) :=
    Proof.MlKem.X86.ea_off (by omega_using [gfit, hD, hA, hn16, hhn])
  have hAUsub : Region.Sub ⟨Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n), h * p.n⟩ ⟨Ga s₀, p.forsSigLen⟩ :=
    Offset.sub_base _ (by omega_using [hD, hA])
  have a0 : arg (pushed lvRs s).callEntry 0 = Sb s₀ + BitVec.ofNat 32 Layout.oN := by rw [carg 0 (by decide)]; exact H.eax
  have a1 : arg (pushed lvRs s).callEntry 1 = BitVec.ofNat 32 (2 ^ h) := by rw [carg 1 (by decide)]; exact H.ecx
  have a2 : arg (pushed lvRs s).callEntry 2 = BitVec.ofNat 32 z0 := by rw [carg 2 (by decide)]; exact H.edx
  have a3 : arg (pushed lvRs s).callEntry 3 = Gb s₀ + BitVec.ofNat 32 (tt * D p + p.n + z0 * p.n) := by
    rw [carg 3 (by decide)]; exact H.ebp
  have hh : (arg (pushed lvRs s).callEntry 1).toNat.log2 = h := by
    rw [a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h2h]), Nat.log2_two_pow]
  have hz : (arg (pushed lvRs s).callEntry 2).toNat = z0 := by
    rw [a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hzh, a14])]
  have hcnt : (arg (pushed lvRs s).callEntry 1).toNat = 2 ^ h := by
    rw [a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h2h])]
  have hnd : (arg (pushed lvRs s).callEntry 0).setWidth 64 = at' (Sa s₀) Layout.oN := by
    rw [a0]; exact Proof.MlKem.X86.ea_off (by rw [oN_eq]; omega_using [fit])
  have cfr' : ∀ r ∈ [below (Eb s₀) 20], Region.Disjoint ⟨Sa s₀, 65536⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact dS _ (fun x hx => below_inner (sp := E0 s₀) (a := 20) (k := 16) (b := stack) (by omega_using [hst]) hsp x
      (by rw [show Eb s₀ = E0 s₀ - BitVec.ofNat 32 16 from rfl] at hx; exact hx))
  have hv : ∀ i, i < 16 → varAt (pushed lvRs s).callEntry.mem (Sa s₀) 4 i = varAt s.mem (Sa s₀) 4 i :=
    fun i hi => varAt_frame cfr cfr' hi
  -- the callee's state
  generalize hcdef : (pushed lvRs s).callEntry.withRegions (lvRd s₀) (lvWr p s₀ tt z0 h) = c
  have cgpr : ∀ r, c.gpr r = (pushed lvRs s).callEntry.gpr r := fun r => by rw [← hcdef]; rfl
  have cmem : c.mem = (pushed lvRs s).callEntry.mem := by rw [← hcdef]; rfl
  have crd : c.rd = lvRd s₀ := by rw [← hcdef]; rfl
  have cwr : c.wr = lvWr p s₀ tt z0 h := by rw [← hcdef]; rfl
  have carg' : ∀ i, arg c i = arg (pushed lvRs s).callEntry i := fun i => by rw [← hcdef]; rfl
  have cadd : argAddr c 0 = (Eb s₀ - BitVec.ofNat 32 16).setWidth 64 := by rw [← hcdef]; exact caddr
  have hS : scrA c = Sa s₀ := by show (c.gpr .ebx).setWidth 64 = _; rw [cgpr, cbx]
  have hesp : c.gpr .esp = Eb s₀ - BitVec.ofNat 32 20 := by rw [cgpr, csp]
  have hout : (arg c 3).setWidth 64 = Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n) := by rw [carg', a3, hAU]
  have hh' : heightsOf c = h := by show (arg c 1).toNat.log2 = h; rw [carg', hh]
  have dArgs : Region.Sub (argsR c 4) (below (E0 s₀) stack) := by
    show Region.Sub ⟨argAddr c 0, 4 * 4⟩ _; rw [cadd]; exact stk0 16 (by omega_using [hst])
  have dRet : Region.Sub (retR c) (below (E0 s₀) stack) := by
    show Region.Sub ⟨(c.gpr .esp).setWidth 64, 4⟩ _
    rw [hesp]
    exact fun x hx => stk0 20 (by omega_using [hst]) x
      (Proof.MlKem.X86.sub_of_contains (below_top (sp := Eb s₀) (k := 20) (b := 20) (n := 4) (Nat.le_refl _)
        (by rw [eE]; omega_using [hsp, hst]) (by omega_using [])) x hx)
  have dStk : Region.Sub (below (c.gpr .esp) stkL) (below (E0 s₀) stack) := by
    rw [hesp]; exact stk stkL 20 (by omega_using [hst])
  have dOut : Region.Sub ⟨(arg c 3).setWidth 64, heightsOf c * p.n⟩ ⟨Ga s₀, p.forsSigLen⟩ := by
    rw [hout, hh']; exact hAUsub
  have hscr : scrR c = (⟨Sa s₀, scratchLen⟩ : Region) := by show (⟨scrA c, scratchLen⟩ : Region) = _; rw [hS]
  have R : Regions 4 stkL c [] ⟨(arg c 3).setWidth 64, heightsOf c * p.n⟩ := by
    refine ⟨by rw [crd]; show _ = [(⟨argAddr c 0, 4 * 4⟩ : Region)]; rw [cadd]; rfl,
      by rw [cwr]; show _ = [(⟨scrA c, scratchLen⟩ : Region), _]; rw [hS, hout, hh']; rfl,
      by rw [hesp, hEc, eE]; omega_using [hsp, hst], by rw [hesp, hEc, eE]; omega_using [hsp, hst, hsp'],
      by rw [cgpr, cbx]; exact fit, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩
    · show ((arg c 3).setWidth 64).toNat + heightsOf c * p.n ≤ 2 ^ 32
      have hX : (Gb s₀ + BitVec.ofNat 32 (tt * D p + p.n + z0 * p.n)).toNat = (Gb s₀).toNat + (tt * D p + p.n + z0 * p.n) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := tt * D p + p.n + z0 * p.n) (by omega_using [gfit, hD, hA, hhn, hn16]),
          Nat.mod_eq_of_lt (by omega_using [gfit, hD, hA, hhn, hn16])]
      rw [hout, hh', ← hAU, Proof.MlKem.X86.toNat_setWidth64, hX]; omega_using [gfit, hD, hA]
    · show Region.Disjoint _ ⟨scrA c, Layout.oSigTmp⟩; rw [hS]; exact h₀.R.out_scr.sub_left dOut
    · rw [hscr]; exact h₀.R.stk_scr.sub_left dArgs
    · exact (h₀.R.stk_out.sub_left dArgs).sub_right dOut
    · rw [hscr]; exact h₀.R.stk_scr.sub_left dRet
    · exact (h₀.R.stk_out.sub_left dRet).sub_right dOut
    · rw [hscr]; exact h₀.R.stk_scr.sub_left dStk
    · exact (h₀.R.stk_out.sub_left dStk).sub_right dOut
    · show (below (c.gpr .esp) stkL).Disjoint ⟨argAddr c 0, 4 * 4⟩
      rw [hesp, cadd]; exact below_args (by rw [eE]; omega_using [hsp, hst])
  have hwr : s.wr = Proof.MlKem.X86.frameR s₀ :: [(⟨Sa s₀, scratchLen⟩ : Region), ⟨Ga s₀, p.forsSigLen⟩] := by
    rw [H.wr, Proof.MlKem.X86.P0_wr, h₀.R.wr_eq]
  have wS : ∀ r ∈ lvWr p s₀ tt z0 h, ∃ r' ∈ s.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
    intro r hr
    simp only [lvWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, by rw [hwr]; simp, 0, (BitVec.add_zero _).symm, Nat.le_of_eq (Nat.zero_add _)⟩
    · exact ⟨⟨Ga s₀, p.forsSigLen⟩, by rw [hwr]; simp, tt * D p + p.n + z0 * p.n, rfl,
        show tt * D p + p.n + z0 * p.n + h * p.n ≤ p.forsSigLen by omega_using [hD, hA]⟩
  refine ⟨?_, Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩
  · rw [hcdef]
    have eN : (arg c 0).setWidth 64 = at' (scrA c) Layout.oN := by rw [carg', hnd, hS]
    refine ⟨R, ⟨pkS p s₀, a16S p s₀, by rw [hS, cmem]; exact env_frame (H.gf.env hp hst' h₀) cfr cfr' hn32⟩,
      .inl eN, by rw [hh']; exact h1, by rw [carg', hz, hh']; omega_using [hzh, a14],
      by rw [carg', hcnt, hh'], by rw [cmem, hS, hv 0 (by decide), H.v0]; exact hi,
      by rw [cmem, hS, hv 5 (by decide), H.v5, carg', hcnt]; exact hc, fun _ => by rw [carg', hcnt]; exact hN,
      fun e => absurd (eN.symm.trans e) ?_⟩
    rw [hS]; intro e
    have := congrArg BitVec.toNat ((BitVec.add_right_inj (Sa s₀)).mp e)
    rw [oN_eq, oRoots_eq] at this
    exact absurd this (by decide)
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [lvRd, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      refine ⟨below (s.gpr .esp) (4 * lvRs.length), List.mem_append_right _ (List.mem_cons_self ..), 0, ?_, Nat.le_refl _⟩
      rw [H.esp]; exact (BitVec.add_zero _).symm
    · obtain ⟨r', hr', h⟩ := wS r hr
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr'), h⟩
  · obtain ⟨r', hr', h⟩ := wS r hr
    exact ⟨r', List.mem_cons_of_mem _ hr', h⟩

end

/-- The callee's entry state, from a state set up for it. -/
structure LvE (s₀ : State) (tt z0 h : Nat) (s c : State) : Prop where
  ebx : c.gpr .ebx = Sb s₀
  esp : c.gpr .esp = Eb s₀ - BitVec.ofNat 32 20
  a0 : arg c 0 = Sb s₀ + BitVec.ofNat 32 Layout.oN
  a1 : arg c 1 = BitVec.ofNat 32 (2 ^ h)
  a2 : arg c 2 = BitVec.ofNat 32 z0
  a3 : arg c 3 = Gb s₀ + BitVec.ofNat 32 (tt * D p + p.n + z0 * p.n)
  fr : Frame [below (Eb s₀) 20] s.mem c.mem

section
variable {p stack} {s₀ : State} {stkL : Nat} (hst : 36 + stkL ≤ stack) (h₀ : FP p stack s₀)
include hst h₀

theorem lv_e {tt z0 h base cap idx : Nat} {s : State} (H : LvC p stack tt z0 h base cap idx s₀ s) (rd wr : List Region) :
    LvE p s₀ tt z0 h s ((pushed lvRs s).callEntry.withRegions rd wr) := by
  obtain ⟨cbx, csp, carg, -, cfr⟩ := lv_entry hst h₀ H.toRB
  exact ⟨cbx, csp, (carg 0 (by decide)).trans H.eax, (carg 1 (by decide)).trans H.ecx,
    (carg 2 (by decide)).trans H.edx, (carg 3 (by decide)).trans H.ebp, cfr⟩

end

/-- `[S, S + l)` as part `.s 0 l`. -/
theorem sub_s0 (Y : Lay) (l : Nat) : Region.Sub ⟨Y.Sa, l⟩ ((Pt.s 0 l).reg Y) := by
  show Region.Sub _ ⟨Y.Sa + BitVec.ofNat 64 0, l⟩
  rw [BitVec.add_zero]; exact fun _ h => h

/-- The nodes through a frame apart from `scratch`. -/
theorem nodesAt_frame {m m' : Mem} {S : Addr} {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨S, 65536⟩ r) {o c : Nat} (hc : o + c * p.n ≤ 65536) :
    nodesAt p m' (at' S o) c = nodesAt p m (at' S o) c := by
  simp only [nodesAt]
  refine List.map_congr_left fun i hi => ?_
  have hi' : i * p.n + p.n ≤ c * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (List.mem_range.mp hi)
  rw [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact Proof.MlKem.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega_using [hc, hi'])))
    (by omega_using [hc, hi'])

section
variable {p stack} {stkL : Nat} (hp : PF p) (hst : 36 + stkL ≤ stack)

include hp hst in
/-- A call of `levels`, from a state set up for it. -/
theorem lv_piece {nm : String} {c : Prog isa}
    (hvL : Verified X86.target c (levelsContract p stkL)) (hspL : NoSp c) (hsuL : stackUse c ≤ stkL)
    {tt z0 h base cap : Nat} {idx : State → Nat} {A : State → State → Prop} (htt : tt < p.k) (h1 : 1 ≤ h)
    (hzh : z0 + h ≤ p.a) (hN : (2 ^ h + 8) * p.n ≤ 32 * Layout.nodeSlots) (hc : cap / 2 ^ z0 + 2 ^ h ≤ 2 ^ 31)
    (hA : ∀ s₀ s, FP p stack s₀ → A s₀ s → LvC p stack tt z0 h base cap (idx s₀) s₀ s ∧ idx s₀ / 2 ^ z0 < 2 ^ 31) :
    Piece (FP p stack) (PubF p stack) A
      (fun s₀ s' => ∃ s, A s₀ s ∧ LvPost p stack tt z0 h base cap (idx s₀) s₀ s s')
      (Impl.MlKem.X86.callWith lvRs nm c) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hn16 : 16 ≤ p.n := by rcases hp.n with h | h <;> omega_using [h]
  have hst' : 36 ≤ stack := by omega_using [hst]
  have a14 := hp.a14
  have hNs : Layout.oN + (2 ^ h + 8) * p.n ≤ 65536 := by rw [oN_eq]; rw [nodeSlots_eq] at hN; omega_using [hN]
  refine Piece.callWith hvL.1 hvL.2.1 hspL (by decide) (by decide) lvRd (fun s₀ => lvWr p s₀ tt z0 h)
    (fun s₀ s h₀ ha => ?_) (fun s₀ s h₀ ha => lv_pre hp hst h₀ htt h1 hzh (hA _ _ h₀ ha).2 hc hN (hA _ _ h₀ ha).1)
    (fun s₀ s₀' s s' h₀ h₀' hpub ha ha' => ?_) (fun s₀ s s' h₀ ha hrd hwr hcs F ⟨s₂, f2, post⟩ => ?_)
  · -- the stack
    have H := (hA _ _ h₀ ha).1
    have hE := h₀.E16 hst'
    have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
    have eE : (Eb s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hE
    rw [H.esp, eE]
    simp only [List.length_cons, List.length_nil]; omega_using [hsp, hst, hsuL]
  · -- the public data
    obtain ⟨e₁, e₂, e₃⟩ := pub_eq hpub
    have H := (hA _ _ h₀ ha).1
    have H' := (hA _ _ h₀' ha').1
    have E := lv_e hst h₀ H (lvRd s₀) (lvWr p s₀ tt z0 h)
    have E' := lv_e hst h₀' H' (lvRd s₀) (lvWr p s₀ tt z0 h)
    refine ⟨by simp only [lvRd]; rw [e₂], by simp only [lvWr, Sa, Ga]; rw [e₁, e₃], by rw [H.esp, H'.esp, e₂], ?_⟩
    exact ⟨by rw [E.ebx, E'.ebx, e₁], by rw [E.esp, E'.esp, e₂], by rw [E.a0, E'.a0, e₁], by rw [E.a1, E'.a1],
      by rw [E.a2, E'.a2], by rw [E.a3, E'.a3, e₃]⟩
  · -- the state after the call
    obtain ⟨H, hi⟩ := hA _ _ h₀ ha
    have hE := h₀.E16 hst'
    have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
    have eE : (Eb s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hE
    have gfit : (Gb s₀).toNat + p.forsSigLen ≤ 2 ^ 32 := by
      have := h₀.R.out_fit; simp only [Proof.MlKem.X86.toNat_setWidth64] at this; exact this
    have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
    have hA' : p.n + z0 * p.n + h * p.n ≤ D p := by
      have := Nat.mul_le_mul_right p.n (show z0 + h + 1 ≤ p.a + 1 by omega_using [hzh])
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this; simp only [D]; omega_using [this]
    have hhn : p.n ≤ h * p.n := Nat.le_mul_of_pos_left _ h1
    have h2h : 2 ^ h ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega_using [hzh, a14])
    have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
    generalize hcdef : (pushed lvRs s).callEntry.withRegions (lvRd s₀) (lvWr p s₀ tt z0 h) = c at post
    have E := lv_e hst h₀ H (lvRd s₀) (lvWr p s₀ tt z0 h)
    rw [hcdef] at E
    -- the stack parts, apart from `scratch` and the signature
    have stk0 : ∀ a, a + 16 ≤ stack → Region.Sub (below (Eb s₀) a) (below (E0 s₀) stack) :=
      fun a ha => below_inner (sp := E0 s₀) (k := 16) ha hsp
    have dS : ∀ a, a + 16 ≤ stack → ∀ r ∈ [below (Eb s₀) a], Region.Disjoint ⟨Sa s₀, 65536⟩ r := fun a ha r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (h₀.R.stk_scr.sub_left (stk0 a ha)).symm
    have dG : ∀ a, a + 16 ≤ stack → ∀ r ∈ [below (Eb s₀) a], Region.Disjoint ⟨Ga s₀, p.forsSigLen⟩ r := fun a ha r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (h₀.R.stk_out.sub_left (stk0 a ha)).symm
    have hS : scrA c = Sa s₀ := by show (c.gpr .ebx).setWidth 64 = _; rw [E.ebx]
    have hnd : (arg c 0).setWidth 64 = at' (Sa s₀) Layout.oN := by
      rw [E.a0]; exact Proof.MlKem.X86.ea_off (by rw [oN_eq]; omega_using [fit])
    have hcnt : (arg c 1).toNat = 2 ^ h := by
      rw [E.a1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h2h])]
    have hz : (arg c 2).toNat = z0 := by
      rw [E.a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hzh, a14])]
    have hh' : heightsOf c = h := by show (arg c 1).toNat.log2 = h; rw [hcnt, Nat.log2_two_pow]
    have hout : (arg c 3).setWidth 64 = Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n) := by
      rw [E.a3]; exact Proof.MlKem.X86.ea_off (by omega_using [gfit, hD, hA', hn16, hhn])
    have hv : ∀ i, i < 16 → varAt c.mem (Sa s₀) 4 i = varAt s.mem (Sa s₀) 4 i :=
      fun i hi => varAt_frame E.fr (dS 20 (by omega_using [hst])) hi
    have envc : Env p c.mem (Sa s₀) (pkS p s₀) (a16S p s₀) :=
      env_frame (H.gf.env hp hst' h₀) E.fr (dS 20 (by omega_using [hst])) hn32
    have hL : nodesAt p c.mem (at' (Sa s₀) Layout.oN) (2 ^ h) = nodesAt p s.mem (at' (Sa s₀) Layout.oN) (2 ^ h) :=
      nodesAt_frame p E.fr (dS 20 (by omega_using [hst])) (by rw [Nat.add_mul] at hNs; omega_using [hNs])
    dsimp only [levelsContract] at post
    rw [hS, hnd, hcnt, hz, hh', hout, E.esp] at post
    obtain ⟨-, root, auth, fr⟩ := post _ _ envc base cap (idx s₀) (by rw [hv 6 (by decide), H.v6])
      (by rw [hv 5 (by decide), H.v5]) (by rw [hv 0 (by decide), H.v0])
    rw [hv 7 (by decide), H.v7, hv 8 (by decide), H.v8, hL] at root auth
    have f2' : Frame [below (Eb s₀) 16] s₂.mem s'.mem := by
      rw [H.esp] at f2; exact f2
    refine ⟨s, ha, hrd, hwr, hcs, ?_, ?_, fun r hr => ?_⟩
    · -- the frame
      let Y := lay p stack s₀
      have mk : ∀ r, (∃ y ∈ lvP p stack s₀ tt z0 h, Region.Sub r (y.reg Y)) →
          ∃ r' ∈ (lvP p stack s₀ tt z0 h).map (Pt.reg Y), Region.Sub r r' :=
        fun r ⟨y, hy, hs⟩ => ⟨_, List.mem_map_of_mem hy, hs⟩
      have kS : ∀ a, a + 16 ≤ stack → Region.Sub (below (Eb s₀) a) ((stkP stack s₀).reg Y) :=
        fun a ha => below_sub (by omega_using [ha]) (by rw [eE]; omega_using [hsp])
      have kM : stkP stack s₀ ∈ lvP p stack s₀ tt z0 h := by simp [lvP]
      refine (E.fr.sub fun r hr => mk r ?_).trans ((fr.sub fun r hr => mk r ?_).trans (f2'.sub fun r hr => mk r ?_))
      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, kM, kS 20 (by omega_using [hst])⟩
      · simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        rcases hr with (⟨k', hk', rfl⟩ | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
        · exact ⟨.s (Layout.laneA k' + p.n + 16) (16 + 2 * p.n), List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem (f := fun k => Pt.s (Layout.laneA k + p.n + 16) (16 + 2 * p.n)) (List.mem_range.mpr hk'))),
            fun _ h => h⟩
        · exact ⟨.s 0 1600, by simp [lvP, workL], sub_s0 Y 1600⟩
        · exact ⟨.s 2368 32, by simp [lvP, workL], fun _ h => h⟩
        · exact ⟨.s (Layout.oFrame 4) 128, by simp [lvP], fun _ h => h⟩
        · exact ⟨.s Layout.oN (32 * Layout.nodeSlots), by simp [lvP], Pt.sub_s Y (Nat.le_refl _) (by omega_using [hN])⟩
        · exact ⟨.s Layout.oKeccak 512, by simp [lvP, workL], fun _ h => h⟩
        · exact ⟨.g (tt * D p + p.n + z0 * p.n) (h * p.n), by simp [lvP], fun _ h => h⟩
        · exact ⟨_, kM, fun x hx => kS (stkL + 20) (by omega_using [hst]) x
            (below_inner (sp := Eb s₀) (k := 20) (Nat.le_refl _) (by rw [eE]; omega_using [hsp, hst]) x hx)⟩
      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, kM, kS 16 (by omega_using [hst])⟩
    · -- the root
      rw [Proof.MlKem.bytesAt_frame f2' (fun r hr => (dS 16 (by omega_using [hst]) r hr).sub_left
        (Offset.sub_base _ (by rw [oN_eq]; omega_using [hn32]))) (by omega_using [hn32])]
      exact root
    · -- the path's nodes
      have hr' : r * p.n + p.n ≤ h * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
      have ea : Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n) + BitVec.ofNat 64 (r * p.n) =
          Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n + r * p.n) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have sG : ∀ a, a + 16 ≤ stack → ∀ q ∈ [below (Eb s₀) a],
          Region.Disjoint ⟨Ga s₀ + BitVec.ofNat 64 (tt * D p + p.n + z0 * p.n + r * p.n), p.n⟩ q :=
        fun a ha q hq => (dG a ha q hq).sub_left (Offset.sub_base _ (by omega_using [hD, hA', hr']))
      have l64 : p.n ≤ 2 ^ 64 := by omega_using [hn32]
      have := auth r hr
      rw [ea, Proof.MlKem.bytesAt_frame E.fr (sG 20 (by omega_using [hst])) l64] at this
      rw [Proof.MlKem.bytesAt_frame f2' (sG 16 (by omega_using [hst])) l64]
      exact this

end

end VG.Proof.SlhDsa.X86.ForsS
