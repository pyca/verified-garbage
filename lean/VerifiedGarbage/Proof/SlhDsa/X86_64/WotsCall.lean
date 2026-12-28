module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsMain
public import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the chains as a function of their own, apart from what they compute.

/-!
# SLH-DSA on x86-64: the chains of `wotsLeaves4`, called

Code that computes the chains of `wotsLeaves4` from its arguments does so too
when `wotsLeaves4` calls it: the state of the call's entry is as one of
`wotsLeaves4`'s (`Entry.call`), and what the chains leave is as if they had
been computed in line (`call_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Wots4

open VG VG.X86_64
open VG.Spec.SlhDsa (Params)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)

variable {p : Params} {k : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- The call's return address is in the stack that `wotsLeaves4` may use. -/
theorem call_frame (S sig : Addr) (kp : Nat) (hk : k ≤ 16) :
    Frame (wch p S sig kp (σ.gpr .rsp) (8 + k)) σ.mem σ.callEntry.mem := by
  have := ce_frame (s := σ) σ.rd σ.wr
  refine Frame.sub (m' := σ.callEntry.mem) this fun r hr => ?_
  rw [List.mem_singleton.mp hr]
  exact ⟨below (σ.gpr .rsp) (8 + k), by simp [wch], below8_sub hk⟩

/-- What the chains may change is what `wotsLeaves4` may change. -/
theorem wch_call (S sig : Addr) (kp : Nat) (hk : k ≤ 16) : ∀ r ∈ wch p S sig kp (σ.callEntry.gpr .rsp) k,
    ∃ R ∈ wch p S sig kp (σ.gpr .rsp) (8 + k), Region.Sub r R := by
  intro r hr
  simp only [wch] at hr ⊢
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_append_right _ (.head _), fun _ h => h⟩
    · exact ⟨_, List.mem_append_right _ (.tail _ (.head _)), fun _ h => h⟩
    · exact ⟨_, List.mem_append_right _ (.tail _ (.tail _ (.head _))), stk8_sub (s := σ) hk σ.rd σ.wr⟩

variable (hE : Entry p (8 + k) σ S sig kp idx pkSeed a16 skSeed)
include hE

theorem call_digit (hz : Sz p) (hk : k ≤ 16) {i : Nat} (hi : i < p.len) : digitAt σ.callEntry.mem S i = digitAt σ.mem S i := by
  have hn := hz.n32; have hl := hz.len
  have := (call_frame (p := p) (σ := σ) S sig kp hk).bytes (R := ⟨at' S (Layout.oDigits + i), 1⟩) (Out.disj hE hz (by
    unfold Out; rw [oDigits_eq]; right; right; right; right; omega_using [hi, hn, hl])) (by show 1 ≤ 2 ^ 64; decide) (i := 0) (by show 0 < 1; decide)
  exact congrArg BitVec.toNat (by simpa using this)

/-- The entry of a call from the entry of `wotsLeaves4`. -/
theorem Entry.call (hz : Sz p) (hk : k ≤ 16) : Entry p k σ.callEntry S sig kp idx pkSeed a16 skSeed := by
  have hn := hz.n32
  have hf := call_frame (p := p) (σ := σ) S sig kp hk
  have hb : ∀ {a l : Nat}, Out p a l → bytesAt σ.callEntry.mem (at' S a) l = bytesAt σ.mem (at' S a) l := fun h =>
    bytesAt_frame hf (h.disj hE hz) (by unfold Out at h; omega_using [h])
  have g : ∀ {r}, r ≠ .rsp → σ.callEntry.gpr r = σ.gpr r := fun h => State.callEntry_gpr σ h
  have rs := ret_sub (s := σ) hk σ.rd σ.wr
  have ss := stk8_sub (s := σ) hk σ.rd σ.wr
  refine ⟨(g (by decide)).trans hE.rdi, (g (by decide)).trans hE.rsi, (g (by decide)).trans hE.rdx, (g (by decide)).trans hE.rcx,
    ⟨hE.reg.rd_eq, hE.reg.wr_eq, hE.reg.scr_fit, hE.reg.out_fit, hE.reg.out_scr, hE.reg.rd_fit, hE.reg.rd_scr,
      hE.reg.stk_scr.sub_left rs, hE.reg.stk_out.sub_left rs, fun _ h => absurd h List.not_mem_nil,
      hE.reg.stk_scr.sub_left ss, hE.reg.stk_out.sub_left ss, fun _ h => absurd h List.not_mem_nil⟩, ?_, ?_, hE.kp4, hE.kpN, hE.idx32, ?_⟩
  · refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · exact (famOf p).tab_frame hE.env.rc hf fun q h₁ h₂ => Out.disj hE hz (Or.inl ⟨h₁, by omega_using [h₂]⟩)
    · rw [hb (by unfold Out; rw [laneA_eq]; right; right; left; omega_using [hk, hn])]; exact hE.env.seedA k hk
    · rw [hb (by unfold Out; rw [laneB_eq]; right; right; right; left; omega_using [hk, hn])]; exact hE.env.seedB k hk
    · rw [hb (by unfold Out; rw [laneA_eq]; right; right; left; omega_using [hk, hn])]; exact hE.env.adrsA k hk
    · rw [hb (by unfold Out; rw [laneB_eq]; right; right; right; left; omega_using [hk, hn])]; exact hE.env.adrsB k hk
  · unfold SkAt; rw [hb (by unfold Out; rw [oSkSeed_eq]; right; left; omega_using [hn])]; exact hE.sk
  · intro i hi
    rw [call_digit hE hz hk hi]; exact hE.dig i hi

/-- The chains, called. -/
theorem call_ok (hz : Sz p) (hk : k ≤ 16) {name : String} {body : Prog isa}
    (h : ∀ hE' : Entry p k σ.callEntry S sig kp idx pkSeed a16 skSeed, WP isa body σ.callEntry (ChainInv hE' p.len)) :
    WP isa (.call name body) σ (ChainInv hE p.len) := by
  have hE' := hE.call hz hk
  have hn := hz.n32
  refine WP.callBody (WP.mono (h hE') fun u hu => ?_)
  have hsp : σ.callEntry.gpr .rsp = σ.gpr .rsp - 8 := State.callEntry_rsp σ
  have hret : u.mem.readW (σ.gpr .rsp - 8) 64 = σ.unknowns 0 := by
    refine (hu.base.frame.readW (r := retR σ.callEntry) (a := σ.gpr .rsp - 8) (by rw [retR, hsp]; simp [Region.Contains])
      (wch_ret hz hE'.reg hE.kpN (by omega_using [hk])) (by decide)).trans ?_
    rw [State.callEntry_mem]; exact Mem.readW_writeW_self64 _ _ _
  have o : ∀ r, r ≠ .rsp → (u.setReg .rsp (σ.gpr .rsp)).gpr r = u.gpr r := fun r hr => by simp [State.setReg, hr]
  have ce : ∀ r, r ≠ .rsp → σ.callEntry.gpr r = σ.gpr r := fun r hr => State.callEntry_gpr σ hr
  refine ⟨hu.base.rsp.trans hsp, hret, ⟨⟨hu.base.rd, hu.base.wr, by simp [State.setReg], ?_, (o _ (by decide)).trans hu.base.rbx,
    (o _ (by decide)).trans hu.base.r12, hu.base.idx, (o _ (by decide)).trans hu.base.r15, fun i hi => ?_, ?_⟩, hu.mx,
    (o _ (by decide)).trans hu.r13, hu.lanes, hu.ends, fun i hi => ?_⟩⟩
  · rw [o _ (by decide), hu.base.rbp, ce _ (by decide)]
  · refine (hu.base.saved i hi).trans (ce _ ?_)
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
  · exact (call_frame S sig kp hk).trans (hu.base.frame.sub (wch_call S sig kp hk))
  · refine (hu.sigs i hi).trans ?_
    have hl : i * p.n + p.n ≤ p.len * p.n := by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.len by omega_using [hi]); rwa [Nat.add_mul, Nat.one_mul] at this
    have e : sigC p σ.callEntry.mem sig i = sigC p σ.mem sig i := bytesAt_frame (ce_frame (s := σ) σ.rd σ.wr) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ((hE.reg.stk_out.sub_left (below8_sub hk)).sub_right (Offset.sub_base sig hl)).symm) (by omega_using [hn])
    rw [e, call_digit hE hz hk hi]

end VG.Proof.SlhDsa.X86_64.Wots4
