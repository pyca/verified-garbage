module

public import VerifiedGarbage.Impl.Scrub.PPC64LE.Inline
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubShared
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd

/-!
# Functions with the cleanup written out (PPC64LE)

`inlineScrubbedAll` and `inlineArgsScrubbedAll` are `sharedScrubbedAll` and
`sharedArgsScrubbedAll` (`ScrubShared.lean`) for the cleanup written out in the
function (`Impl.Scrub.PPC64LE.scrubAllInline`), which clears only the
registers its `Clear` names: the function may write no other
(`keepsB`).
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE

namespace VG.PPC64LE.Scrub

/-- What the cleanup of `n` bytes written out needs of its registers `cl` and
of code `c`: that `cl` has those the cleanup itself writes, that `n` is at most a
page, and that `c` writes no volatile register but `cl`'s. -/
noncomputable def inlineSide (c : Prog isa) (n : Nat) (cl : Clear) (ts : List (String × List FnTable) := []) : Bool :=
  cl.r0 && cl.r3 && cl.gs.contains .r12 && wfB cl && decide (n < 4096) && keepsB c cl (tableFns ts)

/-- The run of `inlineTail`. -/
theorem inlineTail_run {rb n : Nat} {cl : Clear} (hn : ClearOk n) (hmax : n < 4096) (hwf : cl.WF)
    (h0 : cl.r0 = true) (h12 : Reg.r12 ∈ cl.gs) (u : State) (hs : n ≤ u.sp.toNat) :
    Exec isa (inlineTail rb n cl) u
      (.addr (u.sp - BitVec.ofNat 64 n) :: zeroTr (u.sp - BitVec.ofNat 64 n + 32) (n - 32))
      { finState rb cl u with
        mem := clearM n u.sp (fun i => u.unknowns (i + 0)) u.mem, unknowns := fun i => u.unknowns (i + n / 4) } := by
  obtain ⟨h64, h96, hfm⟩ := hn
  have hp := u.sp.isLt
  have hq32 : (u.sp - BitVec.ofNat 64 n + 32).toNat = u.sp.toNat - n + 32 := by
    have hq := toNat_sub_ofNat u.sp n hs
    rw [show (32 : Addr) = BitVec.ofNat 64 32 from rfl, toNat_add_ofNat _ _ (by omega_using [hq, h96, hs, hp]), hq]
  obtain ⟨f, hf⟩ : ∃ f : State, f = { u with
      sp := u.sp - BitVec.ofNat 64 n, mem := chainStores (frameSteps probeStep n) u.mem u.sp,
      wr := ⟨u.sp - BitVec.ofNat 64 n + 32, n - 32⟩ :: u.wr } := ⟨_, rfl⟩
  have hpush : isa.push (.alloc n) u = some f := by
    rw [hf]
    simp only [isa, push, show 32 < n by omega_using [h96], hfm, show n % 16 = 0 by omega_using [h64], hs,
      and_self, ite_true]
  obtain ⟨g, hg⟩ : ∃ g : State, g = (f.write .r0 0).write .r12 (f.sp + 32) := ⟨_, rfl⟩
  have fsp : f.sp = u.sp - BitVec.ofNat 64 n := by rw [hf]
  have g12 : g.gpr .r12 = u.sp - BitVec.ofNat 64 n + 32 := by rw [hg, RegUpd.gpr_write_self, fsp]
  have hz := zeroRegion_run (u.sp - BitVec.ofNat 64 n + 32) (n - 32) (by omega_using [hmax])
    (by omega_using [h64, h96]) (by rw [hq32]; omega_using [hs, hp, h96]) g
    (by rw [hg, RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_self]) g12
    (by rw [hg, hf]; exact List.mem_cons_self)
  generalize hb : ({ g.write .r12 (zeroEnd (u.sp - BitVec.ofNat 64 n + 32) (n - 32)) with
    mem := zeroOn (u.sp - BitVec.ofNat 64 n + 32) 0 (n - 32) g.mem } : State) = b at hz
  have hbody : execBlock isa (zeroR .r0 :: .addSp .r12 32 :: zeroRegion (n - 32)) f =
      some (b, zeroTr (u.sp - BitVec.ofNat 64 n + 32) (n - 32)) := by
    have h₁ : exec (.li .r0 0) f = some (f.write .r0 0) := by
      simp only [exec_li (show 0 < 2 ^ 15 by decide)]; rfl
    have h₂ : exec (.addSp .r12 32) (f.write .r0 0) = some g := by
      rw [hg]; simp only [exec, show 32 < 2 ^ 15 by decide, ite_true]; rfl
    simp only [execBlock, zeroR, h₁, h₂, hz, Option.map_some, addrs, List.map_nil, List.nil_append]
  have hpop : isa.pop (.free n) f b = some { b with
      sp := b.sp + BitVec.ofNat 64 n, wr := b.wr.tail, mem := lose b.mem b.sp n b.unknowns,
      unknowns := fun i => b.unknowns (i + n / 4) } := by
    have h₁ : b.sp = f.sp := by rw [← hb, hg]; rfl
    have h₂ : b.wr = f.wr := by rw [← hb, hg]; rfl
    have h₃ : f.wr.head? = some ⟨f.sp + 32, n - 32⟩ := by rw [hf]; rfl
    simp only [isa, pop, show 32 < n by omega_using [h96], hfm, show n % 16 = 0 by omega_using [h64], h₁, h₂, h₃,
      and_self, ite_true]
  have ef := Exec.frame (M := isa) (i := Instr.alloc n) (j := Instr.free n) hpush (.block hbody) hpop
  generalize hc : ({ b with
      sp := b.sp + BitVec.ofNat 64 n, wr := b.wr.tail, mem := lose b.mem b.sp n b.unknowns,
      unknowns := fun i => b.unknowns (i + n / 4) } : State) = c at ef
  have e := Exec.seq ef (tail_run (rb := rb) hwf c)
  have gc : ∀ r, r ≠ .r0 → r ≠ .r12 → c.gpr r = u.gpr r := fun r a b' => by
    rw [← hc, ← hb, hg, hf]; simp only [State.write, a, b', ite_false]
  have hG : finG rb cl c.gpr = finG rb cl u.gpr := by
    funext r
    by_cases hz : cl.Zeroes r
    · simp only [finG, hz, ite_true]
    · have a : r ≠ .r0 := fun h => hz (.inl ⟨h, h0⟩)
      have b' : r ≠ .r12 := fun h => hz (.inr (h ▸ h12))
      simp only [finG, hz, ite_false, gc r a b', gc .r3 (by decide) (by decide)]
  have es : finState rb cl c = { finState rb cl u with
      mem := clearM n u.sp (fun i => u.unknowns (i + 0)) u.mem, unknowns := fun i => u.unknowns (i + n / 4) } := by
    simp only [finState, hG]
    rw [← hc, ← hb, hg, hf]
    simp only [State.write, List.tail_cons, BitVec.sub_add_cancel, clearM, Nat.add_zero]
  rw [es] at e
  refine cast ?_ e
  congr 1
  simp only [addrs, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append]

/-- The cleanup written out is one. -/
theorem inlineTail_cleanup {c : Prog isa} {rb n : Nat} {cl : Clear} {ts : List (String × List FnTable)}
    (hs : inlineSide c n cl ts = true) (hn : ClearOk n) : Cleanup cl rb n (inlineTail rb n cl) := by
  simp only [inlineSide, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hs
  obtain ⟨⟨⟨⟨⟨h0, h3⟩, h12⟩, hwf⟩, hmax⟩, -⟩ := hs
  refine ⟨⟨fun p => .addr (p - BitVec.ofNat 64 n) :: zeroTr (p - BitVec.ofNat 64 n + 32) (n - 32), 0, n / 4,
    inlineTail_run hn hmax (wf_of_wfB hwf) h0 h12⟩, wf_of_wfB hwf, h3, ?_, ?_⟩
  · simp only [inlineTail, scrubTail, Code.ppc64leDepth, frameBytes]; omega_using []
  · simp only [inlineTail, scrubTail, inames, List.append_nil]

theorem keeps_of_inlineSide {c : Prog isa} {n : Nat} {cl : Clear} {ts : List (String × List FnTable)}
    (hs : inlineSide c n cl ts = true) : cl.Keeps c := by
  simp only [inlineSide, Bool.and_eq_true] at hs
  exact keeps_of_keepsB hs.2

/-- `sharedScrubbedAll` for the cleanup written out in the function. -/
theorem inlineScrubbedAll {api : Api} (r : Unscrubbed api target) (m : Nat) (cl : Clear) {W N rb : Nat} {k' : Contract isa}
    (hpost : PostOut r.contract rb)
    (hs : (sharedSide r.code m rb r.tables && inlineSide r.code m cl r.tables) = true) (hsat : ∃ s, k'.pre s)
    (hk' : ∃ pre post leak, r.contract = api.sig.contract (rabi r) pre post api.writeArgs W leak ∧
      k' = api.sig.contract (rabi r) pre post api.writeArgs (N + 56) leak := by ppc_framed_sig)
    (hW : W ≤ N := by first | decide | (dsimp only; decide))
    (hm : m ≤ N := by first | decide | (dsimp only; decide)) (hb : retBitsOf r = rb := by rfl)
    (hk : (api.sig.words 64).length ≤ 8 := by decide) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framed (scrubAllInline rb m cl r.code)) k' rb := by
  rw [Bool.and_eq_true] at hs
  exact cleanupScrubbedAll r m hpost hs.1 hsat (inlineTail_cleanup hs.2) (keeps_of_inlineSide hs.2) hk' hW hm hb hk

/-- `sharedArgsScrubbedAll` for the cleanup written out in the function. -/
theorem inlineArgsScrubbedAll {api : Api} {K : Nat → Contract isa} (r : Unscrubbed api target)
    (hl : LocalContract (abi.withTables api.sig r.tables) api.sig K) (m : Nat) (cl : Clear) {W rb N k : Nat}
    (hpost : PostOut r.contract rb)
    (hs : (sharedSide r.code m rb r.tables && inlineSide r.code m cl r.tables) = true) (hsat : ∃ s, (K N).pre s)
    (hr : r.contract = K W := by rfl)
    (hW : W + argDrop k ≤ N := by decide) (hm : m + argDrop k ≤ N := by decide)
    (hb : api.sig.retBits 64 = rb := by rfl)
    (hk : k = (api.sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (hpub : stackPub api.sig = true := by decide)
    (ht : tablesFit api.sig.params r.tables = true := by first | decide | (dsimp only; decide)) :
    VerifiedScrubbed target (Impl.Frame.PPC64LE.framedArgs k (scrubAllInline rb m cl r.code)) (K N) rb := by
  rw [Bool.and_eq_true] at hs
  exact cleanupArgsScrubbedAll r hl m hpost hs.1 hsat (inlineTail_cleanup hs.2) (keeps_of_inlineSide hs.2) hr hW hm hb hk
    h0 hk' hpub ht

end VG.PPC64LE.Scrub
