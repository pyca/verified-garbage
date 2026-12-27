module

public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Proof.Framework.X86_64.FrameAlloc
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Rel
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignPre
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Top
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Entry
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Sha3.X86_64.Round


/-!
# ML-DSA signing on x86-64: a variant's entry to the shared body

`signVia a ns n c` stores the addresses of the callees `ns` in the words of a
frame (`fillSlots`) and `a` in `r10`, then calls the body `c` that the variants share, which
calls them by those words. What the stores leave (`fillSlots_ok`): the
memory `fillMem`, in which each word holds its callee's address
(`fillMem_read`), changed only in the words (`fillMem_frame`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep WP.keep relStart relInv Rel2)
open VG.Impl.MlKem.X86_64 (at_)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The memory after the stores of `vs` to the words from `a + o`. -/
def fillMem (m : Mem) (a : Addr) : Nat → List Addr → Mem
  | _, [] => m
  | o, v :: vs => fillMem (m.writeW (a + BitVec.ofNat 64 o) v) a (o + 8) vs

/-- The word at `a + x`, apart from the words from `a + o`, is as it was. -/
theorem fillMem_other (a : Addr) : ∀ (vs : List Addr) (m : Mem) (o x : Nat),
    (x + 8 ≤ o ∨ o + 8 * vs.length ≤ x) → x < 2 ^ 32 → o + 8 * vs.length < 2 ^ 32 →
    (fillMem m a o vs).readW (a + BitVec.ofNat 64 x) 64 = m.readW (a + BitVec.ofNat 64 x) 64
  | [], _, _, _, _, _, _ => rfl
  | v :: vs, m, o, x, hx, hx', ho => by
    simp only [List.length_cons] at hx ho
    rw [fillMem, fillMem_other a vs _ (o + 8) x (by omega_using [hx]) hx' (by omega_using [ho]),
      readW_writeW_slot m a v (by omega_using [hx]) hx' (by omega_using [ho])]

/-- The word `i` holds the `i`-th address. -/
theorem fillMem_read (a : Addr) : ∀ (vs : List Addr) (m : Mem) (o i : Nat) (hi : i < vs.length),
    o + 8 * vs.length < 2 ^ 32 →
    (fillMem m a o vs).readW (a + BitVec.ofNat 64 (o + 8 * i)) 64 = vs[i]
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | v :: vs, m, o, 0, _, ho => by
    simp only [List.length_cons] at ho
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [fillMem, fillMem_other a vs _ (o + 8) o (.inl (Nat.le_refl _))
      (by omega_using [ho]) (by omega_using [ho]), Mem.readW_writeW_self64]
    rfl
  | v :: vs, m, o, i + 1, hi, ho => by
    simp only [List.length_cons] at hi ho
    rw [fillMem, show o + 8 * (i + 1) = (o + 8) + 8 * i by omega_using [],
      fillMem_read a vs _ (o + 8) i (by omega_using [hi]) (by omega_using [ho])]
    rfl

/-- The stores change memory only in the words. -/
theorem fillMem_frame (a : Addr) : ∀ (vs : List Addr) (m : Mem) (o : Nat), o + 8 * vs.length < 2 ^ 32 →
    Frame [⟨a + BitVec.ofNat 64 o, 8 * vs.length⟩] m (fillMem m a o vs)
  | [], _, _, _ => Frame.refl _ _
  | v :: vs, m, o, ho => by
    simp only [List.length_cons] at ho
    rw [fillMem]
    have hc : (⟨a + BitVec.ofNat 64 o, 8 * (vs.length + 1)⟩ : Region).Contains (a + BitVec.ofNat 64 o) 8 := by
      have := contains_offset' (base := a + BitVec.ofNat 64 o) (off := 0) (len := 8) (n := 8 * (vs.length + 1))
        (by omega_using []) (by omega_using [ho])
      rwa [BitVec.add_zero] at this
    have h₁ := (Frame.refl [⟨a + BitVec.ofNat 64 o, 8 * (vs.length + 1)⟩] m).writeW (List.mem_singleton_self _) v hc
    have h₂ := fillMem_frame a vs (m.writeW (a + BitVec.ofNat 64 o) v) (o + 8) (by omega_using [ho])
    refine h₁.trans (Frame.sub h₂ fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    rw [List.mem_singleton] at hr; subst hr
    intro y hy
    simp only [Region.Contains] at hy ⊢
    rw [show a + BitVec.ofNat 64 (o + 8) = (a + BitVec.ofNat 64 o) + BitVec.ofNat 64 8 by
      rw [BitVec.add_assoc, BitVec.ofNat_add]] at hy
    bv_omega_using [hy, ho]

/-- The addresses of `ns` in the words from `rsp + o`, with `rax` as scratch. -/
theorem fillSlots_ok : ∀ (ns : List String) (o : Nat) (s : State),
    (∀ i < ns.length, InRegions s.wr (s.gpr .rsp + BitVec.ofNat 64 (o + 8 * i)) 8) →
    WP isa (.block (fillSlots o ns)) s fun s' =>
      (s'.mem = fillMem s.mem (s.gpr .rsp) o (ns.map s.syms) ∧ s'.mxcsr = s.mxcsr) ∧ Keep [.rax] s s'
  | [], _, s, _ => WP.block_nil ⟨⟨rfl, rfl⟩, Keep.refl _ _⟩
  | n :: ns, o, s, hw => by
    rw [fillSlots, show (Instr.leaSym .rax n :: .store (at_ .rsp o) .rax :: fillSlots (o + 8) ns) =
      ([.leaSym .rax n, .store (at_ .rsp o) .rax] : List Instr) ++ fillSlots (o + 8) ns from rfl, WP.block_append_iff]
    have h0 := hw 0 (by simp)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    refine WP.mono_syms (WP.keep [.rax] (Q := fun s1 =>
      s1.mem = s.mem.writeW (s.gpr .rsp + BitVec.ofNat 64 o) (s.syms n) ∧ s1.mxcsr = s.mxcsr)
      (by xrun [h0]; rfl) (by rfl)) fun s1 ⟨⟨hm, hx⟩, k⟩ hy => ?_
    have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
    refine WP.mono (fillSlots_ok ns (o + 8) s1 fun i hi => ?_) fun s2 ⟨⟨hm2, hx2⟩, k2⟩ =>
      ⟨⟨?_, hx2.trans hx⟩, k.trans k2 |>.mono fun r hr => by simpa using hr⟩
    · rw [hsp, k.2.2, show o + 8 + 8 * i = o + 8 * (i + 1) by omega_using []]
      exact hw (i + 1) (by simp only [List.length_cons]; omega_using [hi])
    · rw [hm2, hm, hsp, hy, List.map_cons, fillMem]

/-- `fillSlots_ok`, and then `a` in `r10`: whether the callees sample masks ahead. -/
theorem fillA_ok {a : Nat} {ns : List String} (ha : a = if aheadSL ns then 1 else 0) (s : State)
    (hw : ∀ i < ns.length, InRegions s.wr (s.gpr .rsp + BitVec.ofNat 64 (0 + 8 * i)) 8) :
    WP isa (.block (fillSlots 0 ns ++ ([.mov32 .r10 (.imm (BitVec.ofNat 32 a))] : List Instr))) s fun s' =>
      (s'.mem = fillMem s.mem (s.gpr .rsp) 0 (ns.map s.syms) ∧ s'.mxcsr = s.mxcsr ∧
        s'.gpr .r10 = if aheadSL ns then 1 else 0) ∧ Keep [.rax, .r10] s s' := by
  rw [WP.block_append_iff]
  refine WP.mono (fillSlots_ok ns 0 s hw) fun s1 ⟨⟨hm, hx⟩, k⟩ => ?_
  refine WP.mono (WP.keep [.r10] (Q := fun s2 => s2.mem = s1.mem ∧ s2.mxcsr = s1.mxcsr ∧
    s2.gpr .r10 = (BitVec.ofNat 32 a).setWidth 64) (by xrun; rfl) (by rfl)) fun s2 ⟨⟨hm2, hx2, h2⟩, k2⟩ =>
      ⟨⟨hm2.trans hm, hx2.trans hx, h2.trans ?_⟩, k.trans k2⟩
  rw [ha]
  cases aheadSL ns <;> rfl

/-- The rows of a private matrix key are in its bytes. -/
theorem KeyRows.congr {p : Params} {s t : State} (hr : t.gpr .rdi = s.gpr .rdi)
    (hb : bytesAt t.mem (s.gpr .rdi) (matrixSecretKeyBytes p) = bytesAt s.mem (s.gpr .rdi) (matrixSecretKeyBytes p))
    (h : KeyRows p s) : KeyRows p t := by
  dsimp only [KeyRows] at h ⊢
  rw [hr, encoding_congr (k := .matrix) hb]
  exact MatrixKey.matrixRows_congr (MatrixKey.bytes_ptwise hb) h

theorem toNat_sub_ofNat {sp : Addr} {x : Nat} (h : x ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 x).toNat = sp.toNat - x := by
  have := sp.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h])]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h])]

/-- `l` bytes `x` bytes below `sp`, within the `n` below it. -/
theorem sub_below {sp : Addr} {x l n : Nat} (hl : l ≤ x) (hn : x ≤ n) (hsp : n ≤ sp.toNat) :
    Region.Sub ⟨sp - BitVec.ofNat 64 x, l⟩ (below sp n) := by
  intro y hy
  simp only [Region.Contains] at hy ⊢
  have h1 := toNat_sub_ofNat (sp := sp) (x := x) (by omega_using [hn, hsp])
  have h2 := toNat_sub_ofNat (sp := sp) (x := n) hsp
  bv_omega_using [hy, h1, h2, hl, hn, hsp]

theorem contains_below {sp : Addr} {x l n : Nat} (hl : l ≤ x) (hn : x ≤ n) (hsp : n ≤ sp.toNat) :
    (below sp n).Contains (sp - BitVec.ofNat 64 x) l := by
  simp only [Region.Contains]
  have h1 := toNat_sub_ofNat (sp := sp) (x := x) (by omega_using [hn, hsp])
  have h2 := toNat_sub_ofNat (sp := sp) (x := n) hsp
  bv_omega_using [h1, h2, hl, hn, hsp]

theorem sub_sub_ofNat (a : Addr) (x y : Nat) :
    a - BitVec.ofNat 64 x - BitVec.ofNat 64 y = a - BitVec.ofNat 64 (x + y) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]

theorem sub_add_ofNat (a : Addr) (x y : Nat) (h : y ≤ x) :
    a - BitVec.ofNat 64 x + BitVec.ofNat 64 y = a - BitVec.ofNat 64 (x - y) := by
  rw [show x = (x - y) + y by omega_using [h], ← sub_sub_ofNat, BitVec.sub_add_cancel, Nat.add_sub_cancel]

/-- A word above the one written at `a` is as it was. -/
theorem readW_writeW_base (m : Mem) (a : Addr) (v : BitVec 64) {x : Nat} (hx : 8 ≤ x) (hx' : x < 2 ^ 32) :
    (m.writeW a v).readW (a + BitVec.ofNat 64 x) 64 = m.readW (a + BitVec.ofNat 64 x) 64 := by
  have := readW_writeW_slot m a v (x := x) (y := 0) (.inr (by omega_using [hx])) hx' (by decide)
  rwa [BitVec.add_zero] at this

section
variable {p : Params} {D : Nat} {ns : List String} {σ : State}

/-- The regions the body reads: `sk`, `μ`, `rnd` and the callees' words. -/
abbrev viaRd (p : Params) (ns : List String) (σ : State) : List Region :=
  [⟨σ.gpr .rdi, skL p σ⟩, ⟨σ.gpr .rsi, 64⟩, ⟨σ.gpr .rdx, 32⟩,
    ⟨σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns), 8 * ns.length⟩]

/-- The body is entered with memory that differs from `σ`'s only below `rsp`. -/
theorem via_frame (hB : viaBytes ns < 4096) (hsp : D + viaBytes ns + 8 ≤ (σ.gpr .rsp).toNat) {s1 : State}
    (hm1 : s1.mem = fillMem σ.mem (σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) 0 (ns.map σ.syms))
    (k1 : Keep [.rax, .r10] (allocState (viaBytes ns) σ) s1) (rd wr : List Region) :
    Frame [below (σ.gpr .rsp) (D + viaBytes ns + 8)] σ.mem (s1.callEntry.withRegions rd wr).mem := by
  have hlen : 8 * ns.length ≤ viaBytes ns ∧ viaBytes ns % 8 = 0 := by unfold viaBytes; omega_using []
  have hs1 : s1.gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns) := by rw [k1.gpr (by decide), allocState_rsp']
  have hslot : Region.Sub ⟨σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns), 8 * ns.length⟩
      (below (σ.gpr .rsp) (D + viaBytes ns + 8)) :=
    sub_below (by omega_using [hlen]) (by omega_using []) hsp
  have f1 := fillMem_frame (σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) (ns.map σ.syms) σ.mem 0
    (by simp only [List.length_map]; omega_using [hB, hlen])
  rw [BitVec.add_zero, List.length_map] at f1
  have f2 : Frame [below (σ.gpr .rsp) (D + viaBytes ns + 8)] σ.mem s1.mem := by
    rw [hm1]; exact Frame.sub f1 fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hslot⟩
  have hc : (below (σ.gpr .rsp) (D + viaBytes ns + 8)).Contains (s1.gpr .rsp - 8) 8 := by
    rw [hs1, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, sub_sub_ofNat]
    exact contains_below (by omega_using []) (by omega_using []) hsp
  rw [State.withRegions_mem, State.callEntry_mem]
  exact f2.writeW (List.mem_singleton_self _) _ hc

/-- The state after the stores is entered in the body's contract. -/
theorem via_pre (hns : ns ≠ []) (hB : viaBytes ns < 4096) (hp : (signK p (D + viaBytes ns + 8)).pre σ) {s1 : State}
    (hm1 : s1.mem = fillMem σ.mem (σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) 0 (ns.map σ.syms))
    (k1 : Keep [.rax, .r10] (allocState (viaBytes ns) σ) s1) (hy1 : s1.syms = σ.syms)
    (h10 : s1.gpr .r10 = if aheadSL ns then 1 else 0) :
    (signKS p D ns).pre (s1.callEntry.withRegions (viaRd p ns σ) σ.wr) := by
  have hp' := hp
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, r1, r2, r3, r4, r5, k1', k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp,
    hprep⟩ := hp'
  generalize hB' : viaBytes ns = B at *
  have hlen : 8 * ns.length ≤ B ∧ B % 8 = 0 := by rw [← hB']; unfold viaBytes; omega_using []
  obtain ⟨t, ht⟩ : ∃ t, t = s1.callEntry.withRegions (viaRd p ns σ) σ.wr := ⟨_, rfl⟩
  have hrd' : t.rd = viaRd p ns σ := by rw [ht]; rfl
  have hwr' : t.wr = σ.wr := by rw [ht]; rfl
  have hmt : t.mem = s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0) := by rw [ht]; rfl
  have hsy : t.syms = σ.syms := by rw [ht]; exact hy1
  rw [← ht]
  have eg : ∀ r, r ≠ .rsp → r ∉ ([.rax, .r10] : List Reg) → t.gpr r = σ.gpr r := fun r h1 h2 => by
    rw [ht, State.withRegions_gpr, State.callEntry_gpr _ h1, k1.gpr h2, allocState_gpr' _ _ h1]
  have hs1 : s1.gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 B := by rw [k1.gpr (by decide), allocState_rsp']
  have esp : t.gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 (B + 8) := by
    rw [ht, State.withRegions_gpr, State.callEntry_rsp, hs1]; exact sub_sub_ofNat _ _ 8
  have e1 := eg .rdi (by decide) (by decide)
  have e2 := eg .rsi (by decide) (by decide)
  have e3 := eg .rdx (by decide) (by decide)
  have e4 := eg .rcx (by decide) (by decide)
  have e5 := eg .r8 (by decide) (by decide)
  have e9 := eg .r9 (by decide) (by decide)
  have hL : skL p t = skL p σ := by simp only [skL, e9]
  have hN : scL p t = scL p σ := by simp only [scL, e9]
  have hret : Region.Sub ⟨σ.gpr .rsp - BitVec.ofNat 64 (B + 8), 8⟩ (below (σ.gpr .rsp) (D + B + 8)) :=
    sub_below (by omega_using []) (by omega_using []) hsp
  have hbel : Region.Sub (below (σ.gpr .rsp - BitVec.ofNat 64 (B + 8)) D) (below (σ.gpr .rsp) (D + B + 8)) := by
    have := below_below (σ.gpr .rsp) (B + 8) D
    rwa [show D + (B + 8) = D + B + 8 by omega_using []] at this
  have hslot : Region.Sub ⟨σ.gpr .rsp - BitVec.ofNat 64 B, 8 * ns.length⟩ (below (σ.gpr .rsp) (D + B + 8)) :=
    sub_below (by omega_using [hlen]) (by omega_using []) hsp
  have hsR : slotR ns t = ⟨σ.gpr .rsp - BitVec.ofNat 64 B, 8 * ns.length⟩ := by
    simp only [slotR, esp]
    rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl, sub_add_ofNat (σ.gpr .rsp) (B + 8) 8 (by omega_using []),
      Nat.add_sub_cancel]
  have hspN : (t.gpr .rsp).toNat = (σ.gpr .rsp).toNat - (B + 8) := by
    rw [esp]; exact toNat_sub_ofNat (by omega_using [hsp])
  -- the memory the body is entered with differs from `σ`'s only below `rsp`
  have hfr : Frame [below (σ.gpr .rsp) (D + B + 8)] σ.mem t.mem := by
    have f1 := fillMem_frame (σ.gpr .rsp - BitVec.ofNat 64 B) (ns.map σ.syms) σ.mem 0
      (by simp only [List.length_map]; omega_using [hB, hlen])
    rw [BitVec.add_zero, List.length_map] at f1
    have f2 : Frame [below (σ.gpr .rsp) (D + B + 8)] σ.mem s1.mem := by
      rw [hm1]; exact Frame.sub f1 fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hslot⟩
    have hc : (below (σ.gpr .rsp) (D + B + 8)).Contains (s1.gpr .rsp - 8) 8 := by
      rw [hs1, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, sub_sub_ofNat]
      exact contains_below (by omega_using []) (by omega_using []) hsp
    rw [hmt]
    exact f2.writeW (List.mem_singleton_self _) _ hc
  have hby : ∀ {a : Addr} {l : Nat}, (below (σ.gpr .rsp) (D + B + 8)).Disjoint ⟨a, l⟩ → l ≤ 2 ^ 64 →
      bytesAt t.mem a l = bytesAt σ.mem a l := fun hd hl =>
    VG.Proof.MlKem.bytesAt_frame hfr (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hd.symm) hl
  refine ⟨?_, ?_, .inr ?_, fun i hi => ?_, fun _ => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hrd', hwr', hL, hN, e1, e2, e3, e4, e5, e9, hspN]
    · simp only [slotRs, hns, ↓reduceIte, hsR, viaRd, List.cons_append, List.nil_append, hB']
    · exact hwr
    · exact d1
    · exact d2
    · exact d3
    · exact d4
    · exact d5
    · exact d6
    · exact d7
    · simp only [retR, esp]; exact k1'.sub_left hret
    · simp only [retR, esp]; exact k2.sub_left hret
    · simp only [retR, esp]; exact k3.sub_left hret
    · simp only [retR, esp]; exact k4.sub_left hret
    · simp only [retR, esp]; exact k5.sub_left hret
    · rw [esp]; exact k1'.sub_left hbel
    · rw [esp]; exact k2.sub_left hbel
    · rw [esp]; exact k3.sub_left hbel
    · rw [esp]; exact k4.sub_left hbel
    · rw [esp]; exact k5.sub_left hbel
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
    · omega_using [hsp]
    · intro h9
      have hk := hprep h9
      have hsk : skL p σ = matrixSecretKeyBytes p := by simp only [skL, h9, ite_false]
      rw [hsk] at k1' n1
      exact hk.congr e1 (hby k1' (by omega_using [n1]))
  · intro r hr
    rw [hsR]
    rw [hwr', hwr] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [k4.sub_left hslot, k5.sub_left hslot]
  · rw [hspN]; have := (σ.gpr .rsp).isLt; omega_using [hsp, hlen]
  · -- the callee's word `i`
    have ha : t.gpr .rsp + BitVec.ofNat 64 (8 + 8 * i) =
        (σ.gpr .rsp - BitVec.ofNat 64 B - 8) + BitVec.ofNat 64 (8 + 8 * i) := by
      rw [esp, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, sub_sub_ofNat]
    have hb : (σ.gpr .rsp - BitVec.ofNat 64 B - 8) + BitVec.ofNat 64 (8 + 8 * i) =
        (σ.gpr .rsp - BitVec.ofNat 64 B) + BitVec.ofNat 64 (0 + 8 * i) := by
      rw [BitVec.ofNat_add 8, BitVec.ofNat_add 0]; bv_omega
    have hin : InRegions (t.rd ++ t.wr) (t.gpr .rsp + BitVec.ofNat 64 (8 + 8 * i)) 8 := by
      refine ⟨⟨σ.gpr .rsp - BitVec.ofNat 64 B, 8 * ns.length⟩, List.mem_append_left _ (by rw [hrd']; simp [viaRd, hB']), ?_⟩
      rw [ha, hb]
      exact contains_offset' (by omega_using [hi]) (by omega_using [hB, hlen])
    simp only [State.load64, hin, ↓reduceIte]
    congr 1
    rw [hmt, hs1, ha, readW_writeW_base _ _ _ (by omega_using []) (by omega_using [hi, hB, hlen]), hb, hm1,
      fillMem_read _ _ _ 0 i (by simpa using hi) (by simp only [List.length_map]; omega_using [hB, hlen]),
      hsy, List.getElem_map]
  · rw [ht, State.withRegions_gpr, State.callEntry_gpr _ (by decide), h10]

end

/-- The return address is apart from bytes below `rsp`. -/
theorem ret_disj {sp : Addr} {x l : Nat} (hl : l ≤ x) (hx : x < 2 ^ 63) :
    Region.Disjoint ⟨sp, 8⟩ ⟨sp - BitVec.ofNat 64 x, l⟩ := by
  intro y h1 h2
  simp only [Region.Contains] at h1 h2
  bv_omega_using [h1, h2, hl, hx]

theorem freeState_gpr {bytes : Nat} {t : State} {r : Reg} (h : r ≠ .rsp) : (freeState bytes t).gpr r = t.gpr r := by
  simp [freeState, State.setReg, h]

section
variable {p : Params} {D : Nat} {ns : List String} {σ : State}

theorem fillSlots_blockOk : ∀ (o : Nat) (ns : List String), blockOk [.rsp] (fillSlots o ns) = true
  | _, [] => rfl
  | o, n :: ns => by
    simp only [fillSlots, blockOk, List.all_cons] at fillSlots_blockOk ⊢
    rw [fillSlots_blockOk (o + 8) ns]
    rfl

/-- The regions of the call of the body, from the state after the stores. -/
theorem via_covers (hB : viaBytes ns < 4096) (hrd : σ.rd = [⟨σ.gpr .rdi, skL p σ⟩, ⟨σ.gpr .rsi, 64⟩, ⟨σ.gpr .rdx, 32⟩])
    {s1 : State} (k1 : Keep [.rax, .r10] (allocState (viaBytes ns) σ) s1) :
    Covers (viaRd p ns σ ++ σ.wr) (s1.rd ++ s1.wr) ∧ Covers σ.wr s1.wr := by
  have hlen : 8 * ns.length ≤ viaBytes ns ∧ viaBytes ns % 8 = 0 := by unfold viaBytes; omega_using []
  have hrd1 : s1.rd = σ.rd := k1.2.1
  have hwr1 : s1.wr = ⟨σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns), viaBytes ns⟩ :: σ.wr := k1.2.2
  refine ⟨?_, Covers.of_mem fun r hr => by rw [hwr1]; exact List.mem_cons_of_mem _ hr⟩
  rw [hrd1, hwr1, hrd]
  refine Covers.append_left (Covers.cons ?_ (Covers.cons ?_ (Covers.cons ?_ (Covers.cons ?_ Covers.nil))))
    (Covers.of_mem fun r hr => List.mem_append_right _ (List.mem_cons_of_mem _ hr))
  · exact Covers.of_mem fun r hr => by simp at hr; subst hr; simp
  · exact Covers.of_mem fun r hr => by simp at hr; subst hr; simp
  · exact Covers.of_mem fun r hr => by simp at hr; subst hr; simp
  · have hc0 : (⟨σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns), viaBytes ns⟩ : Region).Contains
        (σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) (8 * ns.length) := by
      have := contains_offset' (base := σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) (off := 0)
        (len := 8 * ns.length) (n := viaBytes ns) (by omega_using [hlen]) (by omega_using [hB])
      rwa [BitVec.add_zero] at this
    exact Covers.one ⟨_, by simp, hc0⟩

/-- The stores' words are writable in the frame. -/
theorem via_w0 (hB : viaBytes ns < 4096) : ∀ i < ns.length, InRegions (allocState (viaBytes ns) σ).wr
    ((allocState (viaBytes ns) σ).gpr .rsp + BitVec.ofNat 64 (0 + 8 * i)) 8 := fun i hi =>
  ⟨⟨σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns), viaBytes ns⟩, List.mem_cons_self .., by
    rw [allocState_rsp']
    exact contains_offset' (by unfold viaBytes; omega_using [hi])
      (by omega_using [hB])⟩

/-- `signVia` from a state of `signK` with room for its frame and the call:
the body, run by the words of the frame, does what `signK` says. -/
theorem signVia_ok {a : Nat} (ha : a = if aheadSL ns then 1 else 0) (hns : ns ≠ []) (hB : viaBytes ns < 4096) {n : String} {c : Prog isa}
    (hv : ∀ s, (signKS p D ns).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (signKS p D ns).post s s')
    (hsp : NoSp c) (hd : 8 * c.depth ≤ D) (hD : D < 2 ^ 32)
    (hp : (signK p (D + viaBytes ns + 8)).pre σ) :
    WP isa (signVia a ns n c) σ fun s' => abiPreserved σ s' ∧ (signK p (D + viaBytes ns + 8)).post σ s' := by
  have hp' := hp
  obtain ⟨hrd, hwr, _, _, _, _, _, _, _, _, _, _, r4, r5, k1', k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp0, -⟩ := hp'
  have hlen : 8 * ns.length ≤ viaBytes ns ∧ viaBytes ns % 8 = 0 := by unfold viaBytes; omega_using []
  unfold signVia
  refine sub_frame_ok ⟨Nat.mul_pos (by decide) (Nat.succ_pos _), hB, by omega_using [hlen]⟩ (by omega_using [hsp0, hlen]) ?_
  refine WP.seq (WP.mono_syms (fillA_ok ha _ (via_w0 hB)) fun s1 ⟨⟨hm1, hx1, h10⟩, k1⟩ hy1 => ?_)
  have hm1' : s1.mem = fillMem σ.mem (σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) 0 (ns.map σ.syms) := by
    rw [hm1, allocState_rsp']; rfl
  have hs1 : s1.gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns) := by rw [k1.gpr (by decide), allocState_rsp']
  obtain ⟨hc, hw⟩ := via_covers hB hrd k1
  refine WP.call_mx hv hsp (by omega_using [hd, hD]) (via_pre hns hB hp hm1' k1 hy1 h10) hc hw
    fun s' hrd' hwr' hcs hf _ hpost hmx => ⟨by rw [hcs .rsp (by decide), k1.gpr (by decide)], hwr'.trans k1.2.2,
      fun m u hm => ?_⟩
  have hsp' : s'.gpr .rsp = (allocState (viaBytes ns) σ).gpr .rsp := by rw [hcs .rsp (by decide), k1.gpr (by decide)]
  have eg : ∀ r, r ≠ .rsp → r ∉ ([.rax, .r10] : List Reg) → s1.gpr r = σ.gpr r := fun r h1 h2 => by
    rw [k1.gpr h2, allocState_gpr' _ _ h1]
  have fg : ∀ r, r ≠ .rsp → (freeState (viaBytes ns) s').gpr r = s'.gpr r := fun r h => freeState_gpr h
  have fsp : (freeState (viaBytes ns) s').gpr .rsp = σ.gpr .rsp := freeState_rsp hsp'
  have hsub : 8 * (c.depth + 1) ≤ D + 8 := by omega_using [hd]
  -- the return address
  have hr1 : s1.mem.readW (σ.gpr .rsp) 64 = σ.mem.readW (σ.gpr .rsp) 64 := by
    have f1 := fillMem_frame (σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) (ns.map σ.syms) σ.mem 0
      (by simp only [List.length_map]; omega_using [hB, hlen])
    rw [BitVec.add_zero, List.length_map, ← hm1'] at f1
    refine f1.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton] at hr; subst hr
    exact ret_disj (by omega_using [hlen]) (by omega_using [hB])
  have hr2 : s'.mem.readW (σ.gpr .rsp) 64 = s1.mem.readW (σ.gpr .rsp) 64 := by
    refine hf.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rcases List.mem_append.mp hr with hr | hr
    · rw [hwr] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [r4, r5]
    · rw [List.mem_singleton] at hr; subst hr
      rw [hs1]
      show Region.Disjoint _ ⟨σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns) - BitVec.ofNat 64 (8 * (c.depth + 1)),
        8 * (c.depth + 1)⟩
      rw [sub_sub_ofNat]
      exact ret_disj (by omega_using []) (by omega_using [hB, hD, hsub])
  have hr3 : m.readW (σ.gpr .rsp) 64 = s'.mem.readW (σ.gpr .rsp) 64 := by
    refine hm.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton] at hr; subst hr
    exact ret_disj (Nat.le_refl _) (by omega_using [hB, hlen])
  have hfrm : Region.Sub ⟨σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns), viaBytes ns⟩
      (below (σ.gpr .rsp) (D + viaBytes ns + 8)) := sub_below (Nat.le_refl _) (by omega_using []) hsp0
  refine ⟨⟨fun r hr => ?_, hr3.trans (hr2.trans hr1), ?_⟩, ?_⟩
  · by_cases h : r = .rsp
    · subst h; exact fsp
    · have hax : r ∉ ([.rax, .r10] : List Reg) := fun e => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at e
        rcases e with rfl | rfl <;> exact absurd hr (by decide)
      show (freeState (viaBytes ns) s').gpr r = σ.gpr r
      rw [fg r h, hcs r hr, eg r h hax]
  · show s'.mxcsr.extractLsb' 6 10 = σ.mxcsr.extractLsb' 6 10
    rw [hmx, hx1]; rfl
  · obtain ⟨s₂, hm₂, hg₂, hq⟩ := hpost
    have hfr := via_frame (D := D) hB hsp0 hm1' k1 (viaRd p ns σ) σ.wr
    have hby : ∀ {a : Addr} {l : Nat}, (below (σ.gpr .rsp) (D + viaBytes ns + 8)).Disjoint ⟨a, l⟩ → l ≤ 2 ^ 64 →
        bytesAt (s1.callEntry.withRegions (viaRd p ns σ) σ.wr).mem a l = bytesAt σ.mem a l := fun hd hl =>
      VG.Proof.MlKem.bytesAt_frame hfr (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hd.symm) hl
    have tg : ∀ r, r ≠ .rsp → r ∉ ([.rax, .r10] : List Reg) → (s1.callEntry.withRegions (viaRd p ns σ) σ.wr).gpr r = σ.gpr r :=
      fun r h1 h2 => by rw [State.withRegions_gpr, State.callEntry_gpr _ h1, eg r h1 h2]
    have hsk := skLen_le_skL p σ
    obtain ⟨h', hk⟩ := hq
    rw [tg .rdi (by decide) (by decide), tg .rsi (by decide) (by decide), tg .rdx (by decide) (by decide),
      tg .rcx (by decide) (by decide), hby (k1'.sub_right (Region.sub_prefix hsk)) (by omega_using [n1, hsk]),
      hby k2 (by omega_using []), hby k3 (by omega_using []), hm₂, hg₂ .rax (by decide)] at h'
    have hL : scL p (s1.callEntry.withRegions (viaRd p ns σ) σ.wr) = scL p σ := by
      simp only [scL, tg .r9 (by decide) (by decide)]
    rw [hL, tg .r8 (by decide) (by decide), tg .rdi (by decide) (by decide), tg .r9 (by decide) (by decide),
      hby (k1'.sub_right (Region.sub_prefix hsk)) (by omega_using [n1, hsk]), hm₂] at hk
    have hsig : bytesAt m (σ.gpr .rcx) p.sigLen = bytesAt s'.mem (σ.gpr .rcx) p.sigLen :=
      VG.Proof.MlKem.bytesAt_frame hm (fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact (k4.sub_left hfrm).symm) (by omega_using [n4])
    have hscr : bytesAt m (σ.gpr .r8) (scL p σ) = bytesAt s'.mem (σ.gpr .r8) (scL p σ) :=
      VG.Proof.MlKem.bytesAt_frame hm (fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact (k5.sub_left hfrm).symm) (by omega_using [n5])
    refine ⟨?_, by rw [← hk]; exact hscr⟩
    show Outcome _ (((freeState (viaBytes ns) s').gpr .rax).setWidth 32) (bytesAt m (σ.gpr .rcx) p.sigLen)
    rw [fg .rax (by decide), hsig]
    exact h'

/-- The trace of `signVia` depends only on the public data and the callees'
addresses: those of its body, from states that agree on them. -/
theorem signVia_ct {a : Nat} (ha : a = if aheadSL ns then 1 else 0) (hns : ns ≠ []) (hB : viaBytes ns < 4096) {n : String} {c : Prog isa}
    (hv : ∀ s, (signKS p D ns).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (signKS p D ns).post s s')
    (hct : ConstantTime isa (signKS p D ns).pre (signKS p D ns).pub c) :
    ConstantTime isa (signK p (D + viaBytes ns + 8)).pre
      (fun s₁ s₂ => (signK p (D + viaBytes ns + 8)).pub s₁ s₂ ∧ ∀ f ∈ ns, s₁.syms f = s₂.syms f)
      (signVia a ns n c) := by
  refine relStart (Q := fun _ _ => True) ?_
  unfold signVia
  refine RelCT.mono (RelCT.subRsp (R := fun _ _ => True) ?_) (fun x y h => h) fun _ _ _ => trivial
  refine RelCT.mono (P := Rel2 (signK p (D + viaBytes ns + 8)).pre
    (fun s₁ s₂ => (signK p (D + viaBytes ns + 8)).pub s₁ s₂ ∧ ∀ f ∈ ns, s₁.syms f = s₂.syms f)
    (fun σ s => s = allocState (viaBytes ns) σ)) ?_
    (fun a b ⟨s₁, s₂, ⟨σ₁, σ₂, p₁, p₂, hpub, h₁, h₂⟩, ha, hb⟩ => ⟨σ₁, σ₂, p₁, p₂, hpub, by rw [ha, h₁], by rw [hb, h₂]⟩)
    fun _ _ h => h
  refine RelCT.seq (relInv (I' := fun σ s1 =>
      s1.mem = fillMem σ.mem (σ.gpr .rsp - BitVec.ofNat 64 (viaBytes ns)) 0 (ns.map σ.syms) ∧
        Keep [.rax, .r10] (allocState (viaBytes ns) σ) s1 ∧ s1.syms = σ.syms ∧
        s1.gpr .r10 = if aheadSL ns then 1 else 0)
    (fun σ s _ hs => by
      subst hs
      exact WP.mono_syms (fillA_ok ha _ (via_w0 hB)) fun s1 ⟨⟨hm1, _, h10⟩, k1⟩ hy1 =>
        ⟨by rw [hm1, allocState_rsp']; rfl, k1, hy1, h10⟩)
    (block_tr (by rw [blockOk, List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨fillSlots_blockOk 0 ns, rfl⟩) fun x y ⟨σ₁, σ₂, _, _, hpub, h₁, h₂⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr h₁ h₂
      rw [allocState_rsp', allocState_rsp', hpub.1.2.2.2.2.2.1])) ?_
  refine RelCT.callEx hv hct fun x y ⟨σ₁, σ₂, p₁, p₂, ⟨hpub, hsy⟩, ⟨hm₁, k₁, hy₁, ha₁⟩, ⟨hm₂, k₂, hy₂, ha₂⟩⟩ => ?_
  obtain ⟨c₁, w₁⟩ := via_covers hB p₁.1 k₁
  obtain ⟨c₂, w₂⟩ := via_covers hB p₂.1 k₂
  have q₁ := p₁; have q₂ := p₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, _, _, b1, _, _, _, _, sp₁, _⟩ := q₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a1', a2', a3', _, _, b1', _, _, _, _, sp₂, _⟩ := q₂
  have hx1 : x.gpr .rsp = σ₁.gpr .rsp - BitVec.ofNat 64 (viaBytes ns) := by rw [k₁.gpr (by decide), allocState_rsp']
  have hy1 : y.gpr .rsp = σ₂.gpr .rsp - BitVec.ofNat 64 (viaBytes ns) := by rw [k₂.gpr (by decide), allocState_rsp']
  refine ⟨_, _, _, _, via_pre hns hB p₁ hm₁ k₁ hy₁ ha₁, via_pre hns hB p₂ hm₂ k₂ hy₂ ha₂, ⟨?_, fun f hf => ?_⟩,
    c₁, w₁, c₂, w₂, by rw [hx1, hy1, hpub.2.2.2.2.2.1]⟩
  · have eg : ∀ {s s1 : State}, Keep [.rax, .r10] (allocState (viaBytes ns) s) s1 → ∀ r, r ≠ .rsp → r ∉ ([.rax, .r10] : List Reg) →
        (s1.callEntry.withRegions (viaRd p ns s) s.wr).gpr r = s.gpr r := fun k r h1 h2 => by
      rw [State.withRegions_gpr, State.callEntry_gpr _ h1, k.gpr h2, allocState_gpr' _ _ h1]
    have hf₁ := via_frame (D := D) hB sp₁ hm₁ k₁ (viaRd p ns σ₁) σ₁.wr
    have hf₂ := via_frame (D := D) hB sp₂ hm₂ k₂ (viaRd p ns σ₂) σ₂.wr
    have hby : ∀ {s s1 : State}, Frame [below (s.gpr .rsp) (D + viaBytes ns + 8)] s.mem
        (s1.callEntry.withRegions (viaRd p ns s) s.wr).mem → ∀ {a : Addr} {l : Nat},
        (below (s.gpr .rsp) (D + viaBytes ns + 8)).Disjoint ⟨a, l⟩ → l ≤ 2 ^ 64 →
        bytesAt (s1.callEntry.withRegions (viaRd p ns s) s.wr).mem a l = bytesAt s.mem a l := fun hf _ _ hd hl =>
      VG.Proof.MlKem.bytesAt_frame hf (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hd.symm) hl
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hpub
    have hsk₁ := skLen_le_skL p σ₁
    have hsk₂ := skLen_le_skL p σ₂
    show _ ∧ _
    rw [eg k₁ .rdi (by decide) (by decide), eg k₁ .rsi (by decide) (by decide), eg k₁ .rdx (by decide) (by decide),
      eg k₁ .rcx (by decide) (by decide), eg k₁ .r8 (by decide) (by decide), eg k₁ .r9 (by decide) (by decide),
      eg k₂ .rdi (by decide) (by decide), eg k₂ .rsi (by decide) (by decide), eg k₂ .rdx (by decide) (by decide),
      eg k₂ .rcx (by decide) (by decide), eg k₂ .r8 (by decide) (by decide), eg k₂ .r9 (by decide) (by decide),
      State.withRegions_gpr, State.withRegions_gpr, State.callEntry_rsp, State.callEntry_rsp, hx1, hy1,
      hby hf₁ (a1.sub_right (Region.sub_prefix hsk₁)) (by omega_using [b1, hsk₁]), hby hf₁ a2 (by omega_using []),
      hby hf₁ a3 (by omega_using []),
      hby hf₂ (a1'.sub_right (Region.sub_prefix hsk₂)) (by omega_using [b1', hsk₂]), hby hf₂ a2' (by omega_using []),
      hby hf₂ a3' (by omega_using [])]
    exact ⟨e1, e2, e3, e4, e5, by rw [e6], e7, e8⟩
  · show x.syms f = y.syms f
    rw [hy₁, hy₂]
    exact hsy f hf

end

end VG.Proof.MlDsa.X86_64.Sign

end

/-!
# ML-DSA on x86-64, `sign_message`: the call of the signing function on `μ`

Untrusted: everything here is checked by Lean. Any code that meets the
contract the proof of `vg_mldsa*_sign` is written against (`signK p 32`),
never writes `rsp` and whose calls nest at most three deep (`SignFn`): its
call from the frame, on the key, `μ` at `X + 840`, `rnd`, `sig` and the
first `signWords p key` words of `scratch` (`signCall_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlKem.X86_64 (Keep)
open VG.Proof.MlDsa.X86_64.Sign (signK scrLen skL scL wsLen wsLen_le keptE keptE_call keptSc length_keptSc)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm signWords)
open VG.Impl.MlDsa.X86_64 (callFlag)
open VG.Spec.Sha3 (bytesAt)

/-- A signing function on `μ` that `sign_message` can call. -/
structure SignFn (p : Params) (N : List String) (c : Prog isa) : Prop where
  ok : ∀ s, (signK p 192).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (signK p 192).post s s'
  ct : ConstantTime isa (signK p 192).pre (Sign.signKN p 192 N).pub c
  sp : SpSafe c
  depth : c.x86_64Depth ≤ 192

/-- The arguments of the call of the signing function on `μ`, before the flag. -/
abbrev signArgs (p : Params) (key : KeyForm) : List Arg := [.slot fKey, aMu (signWords p key), .slot fRnd, .slot fSig, .slot fScr]

section
variable {p : Params} {key : KeyForm} {s : State}

/-- The working space of the signing function on `μ`. -/
abbrev rScrMu (p : Params) (key : KeyForm) (s : State) : Region := ⟨stackArg s 1, 8 * signWords p key⟩

/-- The length of the part of it that the function uses, with the flag `f`. -/
abbrev scrUse (p : Params) (f : BitVec 64) : Nat := if f = 0 then scrLen p else wsLen p

theorem scrUse_le (p : Params) {key : KeyForm} {f : BitVec 64} (hz : key = .matrix → f ≠ 0) :
    scrUse p f ≤ 8 * signWords p key := by
  cases key
  · unfold scrUse; split
    · exact Nat.le_refl _
    · exact wsLen_le p
  · rw [scrUse, ite_eq_right (hz rfl)]
    simp only [wsLen, signWords, matrixScratchWords]; omega_using []

theorem scrMu_sub (p : Params) (key : KeyForm) (s : State) : Region.Sub (rScrMu p key s) (rScr p key s) :=
  Region.sub_prefix (by rw [mScr_eq p key]; simp [oE])

theorem mu_within (p : Params) (key : KeyForm) (s : State) (ys : List Addr := []) :
    Within ⟨(slay p key s ys).MU, 64⟩ (rScr p key s) :=
  (within_off (slay p key s ys).X (d := 840) (n := 64) (k := 1024) (by omega_using [])).trans (slay_X p key s ys)

theorem mu_scrMu {p : Params} (hp : p ∈ params) (key : KeyForm) (s : State) (ys : List Addr := []) :
    Region.Disjoint ⟨(slay p key s ys).MU, 64⟩ (rScrMu p key s) := by
  show Region.Disjoint ⟨stackArg s 1 + BitVec.ofNat 64 (oE (signWords p key)) + BitVec.ofNat 64 840, 64⟩ 
    ⟨stackArg s 1, 8 * signWords p key⟩
  rw [add_add]
  exact Offset.disjoint_base _ (by simp [oE]) (by have := oE_lt hp key; omega_using [this])

/-- The regions the signing function on `μ` reads and writes. -/
abbrev signRd (p : Params) (key : KeyForm) (s : State) (ys : List Addr := []) : List Region :=
  [⟨s.gpr .rdi, keyUse p p.skLen (keyFlag p.skLen key s.mem (s.gpr .rdi))⟩, ⟨(slay p key s ys).MU, 64⟩, ⟨s.gpr .r9, 32⟩]
abbrev signWr (p : Params) (key : KeyForm) (s : State) : List Region :=
  [⟨stackArg s 0, p.sigLen⟩, ⟨stackArg s 1, scrUse p (keyFlag p.skLen key s.mem (s.gpr .rdi))⟩]

theorem signArgs_ok (hp : p ∈ params) (key : KeyForm) : (signArgs p key).all Arg.ok = true := by
  have := oE_lt hp key
  simp only [signArgs, Impl.MlDsa.X86_64.Message.aMu, List.all_cons, List.all_nil, Arg.ok, fKey, fRnd, fSig,
    fScr, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  omega_arith

theorem signArgs_flag (p : Params) (key : KeyForm) : ∀ da ∈ argRegs6.zip (signArgs p key), da.1 ≠ .r9 := by
  simp [signArgs, argRegs6]

/-- What the moves of the arguments, and the load of the flag of the key in the memory `m`, leave. -/
abbrev SMoved (p : Params) (key : KeyForm) (a : Addr) (m : Mem) (t t1 : State) : Prop :=
  MovedK (signArgs p key) .r9 (keyFlag p.skLen key m a) t t1

/-- The registers after the moves of the arguments. -/
theorem signRegs_of {ys : List Addr} {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t t1 : State}
    (hc : Ctx (slay p key s ys) g mx m₀ t) (hm : SMoved p key (s.gpr .rdi) m₀ t t1) :
    t1.gpr .rdi = s.gpr .rdi ∧ t1.gpr .rsi = (slay p key s ys).MU ∧ t1.gpr .rdx = s.gpr .r9 ∧
      t1.gpr .rcx = stackArg s 0 ∧ t1.gpr .r8 = stackArg s 1 ∧ t1.gpr .r9 = keyFlag p.skLen key m₀ (s.gpr .rdi) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hm.args
  rw [hc.slot, fKey, hc.pKey] at e1
  rw [hc.aMu _ rfl] at e2
  rw [hc.slot, fRnd, hc.pRnd] at e3
  rw [hc.slot, fSig, hc.pSig] at e4
  rw [hc.slot, fScr, hc.pScr] at e5
  exact ⟨e1, e2, e3, e4, e5, hm.val⟩

/-- The precondition of the signing function on `μ`, on entry to it. -/
theorem signK_pre (hp : p ∈ params) (h : SPre p key s) (h8 : (s.gpr .r8).toNat < 256) {ys : List Addr}
    {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t t1 : State} (hc : Ctx (slay p key s ys) g mx m₀ t) (hm₀ : s.mem = m₀)
    (hm : SMoved p key (s.gpr .rdi) m₀ t t1)
    (hz : key = .matrix → keyFlag p.skLen key m₀ (s.gpr .rdi) ≠ 0) :
    (signK p 192).pre (t1.callEntry.withRegions (signRd p key s ys) (signWr p key s)) := by
  have hL := slay_ok hp h h8 ys
  have hc1 : Ctx (slay p key s ys) g mx m₀ t1 :=
    hm.ctx hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := signRegs_of hc hm
  have hK := keyLen_ge hp key
  have hle := keyUse_le p p.skLen key m₀ (s.gpr .rdi)
  rw [← keyLen] at hle
  have hksub : Region.Sub ⟨s.gpr .rdi, keyUse p p.skLen (keyFlag p.skLen key m₀ (s.gpr .rdi))⟩ (rSk p key s) :=
    Region.sub_prefix hle
  -- The key, unchanged until the call.
  have hb : bytesAt t1.callEntry.mem (s.gpr .rdi) (keySize p p.skLen key) =
      bytesAt m₀ (s.gpr .rdi) (keySize p p.skLen key) := hc1.key_ce hL
  subst hm₀
  have hkey : keyFlag p.skLen key s.mem (s.gpr .rdi) ≠ 0 →
      Sign.KeyRows p (t1.callEntry.withRegions (signRd p key s ys) (signWr p key s)) := fun h' => by
    dsimp only [Sign.KeyRows]
    rw [gpr_ce t1 _ _ (by decide : Reg.rdi ≠ .rsp), e1, State.withRegions_mem]
    exact KeyHolds.rows (m := t1.callEntry.mem) (SecretHolds.congr hb h.holds) (by rw [keyFlag_congr hb]; exact h')
  have hL9 : skL p (t1.callEntry.withRegions (signRd p key s ys) (signWr p key s)) =
      keyUse p p.skLen (keyFlag p.skLen key s.mem (s.gpr .rdi)) := by
    rw [skL, gpr_ce t1 _ _ (by decide : Reg.r9 ≠ .rsp), e6]; rfl
  have hN9 : scL p (t1.callEntry.withRegions (signRd p key s ys) (signWr p key s)) =
      scrUse p (keyFlag p.skLen key s.mem (s.gpr .rdi)) := by
    rw [scL, gpr_ce t1 _ _ (by decide : Reg.r9 ≠ .rsp), e6]
  simp only [signK, hL9, hN9, State.withRegions_rd, State.withRegions_wr, gpr_ce t1 _ _ (by decide : Reg.rdi ≠ .rsp),
    gpr_ce t1 _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce t1 _ _ (by decide : Reg.rdx ≠ .rsp),
    gpr_ce t1 _ _ (by decide : Reg.rcx ≠ .rsp), gpr_ce t1 _ _ (by decide : Reg.r8 ≠ .rsp), rsp_ce,
    e1, e2, e3, e4, e5, Sign.retR, hc1.rsp, sp_sub8, below192]
  have hu := scrUse_le p hz
  have hsubM : Region.Sub ⟨stackArg s 1, scrUse p (keyFlag p.skLen key s.mem (s.gpr .rdi))⟩ (rScrMu p key s) := Region.sub_prefix hu
  have hsub := fun x hx => scrMu_sub p key s x (hsubM x hx)
  have hmu := (mu_within p key s ys).sub
  have hB := hL.nB
  have hn := h.nScr
  have hE := oE_lt hp key
  refine ⟨trivial, trivial, h.skSig.sub_left hksub, (h.skScr.sub_right hsub).sub_left hksub, h.sigScr.symm.sub_left hmu, (mu_scrMu hp key s ys).sub_right hsubM, h.rndSig,
    h.rndScr.sub_right hsub, h.sigScr.sub_right hsub, (hL.stk_r (h.kSk ys) (by omega_using [])).sub_right hksub,
    hL.stk_x (d := 160) (n := 8) (e := 840) (k := 64) (by omega_using []) (by omega_using []),
    hL.stk_r (h.kRnd ys) (by omega_using []), hL.stk_r (h.kSig ys) (by omega_using []),
    hL.stk_r ((h.kScr ys).sub_right hsub) (by omega_using []), ?_, ?_, ?_, ?_, ?_, by have := h.nSk; omega_using [this, hle], ?_,
    h.nRnd, h.nSig, by simp only [mScrLen] at hn hu ⊢; omega_using [hn, hu], ?_,
    fun h9 => hkey (by rwa [gpr_ce t1 _ _ (by decide : Reg.r9 ≠ .rsp), e6] at h9)⟩
  · exact (hL.low_r (h.kSk ys) (Nat.le_add_right_of_le (by decide))).sub_right hksub
  · exact (hL.low_r hL.kX (Nat.le_add_right_of_le (by decide))).sub_right (Offset.sub_base _ (by omega_using []))
  · exact hL.low_r (h.kRnd ys) (Nat.le_add_right_of_le (by decide))
  · exact hL.low_r (h.kSig ys) (Nat.le_add_right_of_le (by decide))
  · exact hL.low_r ((h.kScr ys).sub_right hsub) (Nat.le_add_right_of_le (by decide))
  · exact mu_nowrap h ys
  · have hD : 32 ≤ (slay p key s ys).B.toNat := hL.nD
    rw [toNat_add_ofNat (by omega_using [hB])]; omega_using [hD]

/-- The call of the signing function on `μ`. -/
theorem signCall_ok {N : List String} {n : String} {c : Prog isa} (hS : SignFn p N c) (hp : p ∈ params) (h : SPre p key s)
    (h8 : (s.gpr .r8).toNat < 256) {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t : State}
    (hc : Ctx (slay p key s) g mx m₀ t) (hm₀ : s.mem = m₀) :
    WP isa (callK n c (signArgs p key) .r9 p.skLen key (callFlag .r9 key)) t fun s' =>
      s'.rd = t.rd ∧ s'.wr = t.wr ∧ s'.gpr .rsp = t.gpr .rsp ∧ (∀ r ∈ calleeSaved, s'.gpr r = t.gpr r) ∧
      s'.mxcsr.extractLsb' 6 10 = t.mxcsr.extractLsb' 6 10 ∧
      Frame [rSig p s, rScrMu p key s, ⟨(slay p key s).B - BitVec.ofNat 64 32, 200⟩] t.mem s'.mem ∧
      Outcome (fun b => signMu p b (bytesAt t.mem (s.gpr .rdi) p.skLen) (bytesAt t.mem (slay p key s).MU 64)
          (bytesAt t.mem (s.gpr .r9) 32)) ((s'.gpr .rax).setWidth 32)
        (bytesAt s'.mem (stackArg s 0) p.sigLen) ∧
      bytesAt s'.mem (stackArg s 1) (8 * signWords p key) = keptE p key (keyFlag p.skLen key s.mem (s.gpr .rdi))
        ((bytesAt t.mem (s.gpr .rdi) p.skLen).take 32) (bytesAt t.mem (stackArg s 1) (8 * signWords p key)) := by
  have hL := slay_ok hp h h8
  refine WP.seq (WP.mono (setKey_ok (signArgs_ok hp key) (by decide) (signArgs_flag p key) hL rfl hc) fun t0 h0 =>
    WP.seq (WP.mono h0.2 fun t2 ⟨hmv, _⟩ => callFlag_ok (fun t1 ht hz => ?_) fun hk h9 s' hs' => ?_))
  swap
  · have k := hmv.keep
    have g : ∀ r, r ∉ argRegs → r ≠ .rax → s'.gpr r = t.gpr r := fun r h1 h2 => (hs'.gpr r h2).trans (k.gpr h1)
    refine ⟨hs'.rd.trans k.2.1, hs'.wr.trans k.2.2, g _ (by decide) (by decide),
      fun r hr => g r (argRegs_cs r hr) (by rintro rfl; revert hr; decide), by rw [hs'.mx, hmv.mx], ?_, ⟨.inr ⟨by rw [hs'.val]; rfl, ?_⟩, ?_⟩⟩
    · rw [hs'.mem, hmv.mem]; exact Frame.refl _ _
    · subst hk hm₀
      have hb : bytesAt t.mem (s.gpr .rdi) (keySize p p.skLen .matrix) =
          bytesAt s.mem (s.gpr .rdi) (keySize p p.skLen .matrix) := hc.key_bytes hL
      exact VG.Proof.MlDsa.Sign.signMu_none_flag (SecretHolds.congr hb h.holds) ((keyFlag_congr hb).trans (hmv.val.symm.trans h9))
    · subst hk hm₀
      rw [hs'.mem, hmv.mem, keptE, ite_eq_left ⟨rfl, hmv.val.symm.trans h9⟩]
  rw [hmv.val] at hz
  replace hmv := hmv.flags ht
  have hc1 : Ctx (slay p key s) g mx m₀ t1 := hmv.ctx hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := signRegs_of hc hmv
  have hpre := signK_pre hp h h8 hc hm₀ hmv hz
  have hz' : key = .matrix → keyFlag p.skLen key s.mem (s.gpr .rdi) ≠ 0 := by rw [hm₀]; exact hz
  obtain ⟨-, -, hm, hx, k⟩ := hmv
  have hdep := hS.depth
  have hsub := scrMu_sub p key s
  have hrsp1 : t1.gpr .rsp = (slay p key s).SP := hc1.rsp
  refine WP.callF hS.ok hS.sp (by omega_using [hdep]) hpre ?_ ?_ fun s' hrd hwr hcs hf hpost hmx => ?_
  · rw [hc1.rd, hc1.wr]
    refine covers_of_within fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rSk p key s, by simp [slay, h.rd], within_base _ (keyUse_le p p.skLen key _ _)⟩
    · exact ⟨rScr p key s, by simp [slay, h.wr], mu_within p key s⟩
    · exact ⟨rRnd s, by simp [slay, h.rd], within_self _⟩
    · exact ⟨rSig p s, by simp [slay, h.wr], within_self _⟩
    · exact ⟨rScr p key s, by simp [slay, h.wr], within_base _ (Nat.le_trans (scrUse_le p hz') (by rw [mScr_eq p key]; simp [oE]))⟩
  · rw [hc1.wr]
    refine covers_of_within fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rSig p s, by simp [slay, h.wr], within_self _⟩
    · exact ⟨rScr p key s, by simp [slay, h.wr], within_base _ (Nat.le_trans (scrUse_le p hz') (by rw [mScr_eq p key]; simp [oE]))⟩
  obtain ⟨s₂, hm₂, hg₂, hq⟩ := hpost
  refine ⟨hrd.trans k.2.1, hwr.trans k.2.2, by rw [hcs .rsp (by decide), k.gpr (by decide)],
    fun r hr => by rw [hcs r hr, k.gpr (argRegs_cs r hr)], by rw [hmx, hx], ?_, ?_⟩
  · rw [← hm]
    refine Frame.sub hf fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨rSig p s, List.mem_cons_self .., fun _ h => h⟩
      · exact ⟨rScrMu p key s, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (scrUse_le p hz')⟩
    · simp only [List.mem_singleton] at hr; subst hr
      refine ⟨⟨(slay p key s).B - BitVec.ofNat 64 32, 200⟩,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), ?_⟩
      rw [hrsp1, Lay.SP, ← below200]
      exact below_sub (by omega_using [hdep]) (by decide)
  · simp only [signK, State.withRegions_mem, gpr_ce t1 _ _ (by decide : Reg.rdi ≠ .rsp),
      gpr_ce t1 _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce t1 _ _ (by decide : Reg.rdx ≠ .rsp),
      gpr_ce t1 _ _ (by decide : Reg.rcx ≠ .rsp), e1, e2, e3, e4, hm₂] at hq
    have hL := slay_ok hp h h8
    have hK := keyLen_ge hp key
    rw [hc1.ce_bytesAt (p := s.gpr .rdi) (n := p.skLen)
        ((hL.stk_r (h.kSk []) (by omega_using [])).sub_right (Region.sub_prefix hK.2.2)) (by have := h.nSk; omega_using [hK]),
      hc1.ce_bytesAt (p := (slay p key s).MU) (hL.stk_x (d := 160) (n := 8) (e := 840) (k := 64) (by omega_using [])
        (by omega_using [])) (by omega_using []),
      hc1.ce_bytesAt (p := s.gpr .r9) (hL.stk_r (h.kRnd []) (by omega_using [])) (by omega_using []), hm,
      hg₂ _ (by decide)] at hq
    refine ⟨hq.1, ?_⟩
    obtain ⟨-, hk⟩ := hq
    subst hm₀
    unfold scL at hk
    simp only [gpr_ce t1 _ _ (by decide : Reg.r8 ≠ .rsp),
      gpr_ce t1 _ _ (by decide : Reg.r9 ≠ .rsp), e5, e6] at hk
    obtain hn := h.nScr
    obtain hle := scrUse_le p hz'
    refine keptE_call (k := key) (L := 8 * signWords p key) (fun ⟨hk', hf'⟩ => hz' hk' hf')
      (by rw [length_keptSc]; exact hle) (by rw [length_keptSc]; exact hk) ?_
    rw [length_keptSc, ← hm]
    refine Proof.MlKem.bytesAt_congr fun _ hi => Frame.bytes (R := ⟨_, _⟩) hf (fun r hr => ?_)
      (by have := mScr_eq p key; simp only [oE] at this ⊢; omega_using [hn, this]) hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain hRs : (if keyFlag p.skLen key s.mem (s.gpr .rdi) = 0 then scrLen p else wsLen p) +
        (8 * signWords p key - if keyFlag p.skLen key s.mem (s.gpr .rdi) = 0 then scrLen p else wsLen p) ≤ mScrLen p key := by
      have := mScr_eq p key; simp only [oE, scrUse] at this hle ⊢; omega_using [this, hle]
    rcases hr with (rfl | rfl) | rfl
    · exact h.sigScr.symm.sub_left (Offset.sub_base _ hRs)
    · exact Offset.disjoint_base _ (Nat.le_refl _) (by omega_using [hn, hRs])
    · have hb : Region.Sub (below (t1.gpr .rsp) (Code.x86_64Depth c + 8)) ⟨(slay p key s).B - BitVec.ofNat 64 32, 200⟩ := by
        rw [hrsp1, Lay.SP, ← below200]; exact below_sub (by omega_using [hdep]) (by decide)
      exact ((hL.low_r (h.kScr []) (n := 200) (Nat.le_add_right_of_le (by decide))).sub_left hb).symm.sub_left
        (Offset.sub_base _ hRs)
