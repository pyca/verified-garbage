module

-- separate module: the leaves, which the later stages of the proof (`ForsTree`, `ForsSub`) do not rebuild when they change

public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCorrect
public import VerifiedGarbage.Proof.SlhDsa.ForsSpec
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsBlocks
public import VerifiedGarbage.Proof.SlhDsa.X86_64.LaneLoop
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fors
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# SLH-DSA (SHAKE) on x86-64: `forsSign`, its calls of `thash4`, four leaves

A call of `thash4` on the lanes `A` or `B` of `scratch` (`t4g_ok`): each
lane's output is the family's `th` of its message; only the outputs, `work` (but its
table) and the stack change.

`leafBody`: four leaves `j` to `j + 3` of a subtree, their private key
values (`PRF` of the addresses of type `FORS_PRF`), the one of the tree's
index XORed into the signature under a mask, and the leaves (`F` of them,
the addresses of type `FORS_TREE` and height 0) to the nodes (`leaf_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Fors

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout setField setFieldR copyWords)
open VG.Impl.SlhDsa.X86_64.Fors
open VG.Proof.SlhDsa (fld)
open VG.Proof.SlhDsa.X86_64.Levels (add_add sx_ofNat scr0 disj_scr frame_byte toNat_at sub_scr bytesAt_congr callEntry_byte')

/-- The lanes `A` (`o = oA`) or `B`. -/
def Lanes (o st : Nat) : Prop := (o = 3296 ∧ st = 128) ∨ (o = 3808 ∧ st = 2208)

theorem Lanes.lo {o st : Nat} (h : Lanes o st) : 2400 ≤ o := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem Lanes.hi {o st : Nat} (h : Lanes o st) : o + 4 * st ≤ 12640 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem Lanes.st {o st : Nat} (h : Lanes o st) : 128 ≤ st := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

theorem Lanes.st_lt {o st : Nat} (h : Lanes o st) : st < 2 ^ 31 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

theorem Lanes.o_lt {o st : Nat} (h : Lanes o st) : o < 2 ^ 31 := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

section Call
variable {p : Params}

/-- `thashArgs` for the lanes at `o` of stride `st`, messages of `len` bytes. -/
theorem targs_ok (hn : p.n ≤ 32) {o st len : Nat} (hl : Lanes o st) (hlen : len < 2 ^ 31) {S : Addr} {t : State}
    (hbx : t.gpr .rbx = S) {Q : State → Prop}
    (k : ∀ u, u.gpr .rdi = at' S o → u.gpr .rsi = BitVec.ofNat 64 st →
      u.gpr .rdx = BitVec.ofNat 64 len → u.gpr .rcx = at' S (o + (p.n + 32)) → u.gpr .r8 = S →
      (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 → u.gpr g = t.gpr g) →
      u.mem = t.mem → u.rd = t.rd → u.wr = t.wr → u.mxcsr = t.mxcsr → Q u) :
    WP isa (.block (Impl.SlhDsa.X86_64.thashArgs ⟨p.n, p.len⟩ o st len)) t Q := by
  refine WP.mono_mx (by rfl) (Q := fun u => u.mxcsr = t.mxcsr → Q u) ?_ fun _ hq hmx => hq hmx
  simp only [Impl.SlhDsa.X86_64.thashArgs, Layout.msgOff]
  refine Proof.Sha3.X86_64.wp_mov fun u₁ v₁ => Proof.Sha3.X86_64.wp_addi fun u₂ v₂ =>
    Proof.Sha3.X86_64.wp_mov32i fun u₃ v₃ => Proof.Sha3.X86_64.wp_mov32i fun u₄ v₄ =>
    Proof.Sha3.X86_64.wp_mov fun u₅ v₅ => Proof.Sha3.X86_64.wp_addi fun u₆ v₆ =>
    Proof.Sha3.X86_64.wp_mov fun u₇ v₇ => WP.block_nil ?_
  have hA : o < 2 ^ 31 := hl.o_lt
  have h7 : u₇.gpr .rdi = at' S o := by
    rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      v₃.other _ (by decide), v₂.gpr, v₁.gpr, hbx, sx_ofNat hA]
  refine k u₇ h7 ?_ ?_ ?_ ?_ (fun g h1 h2 h3 h4 h5 => ?_) ?_ ?_ ?_
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := hl.st_lt; omega_using [this]
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hlen]
  · rw [v₇.other _ (by decide), v₆.gpr, v₅.gpr, v₄.other _ (by decide), v₃.other _ (by decide),
      v₂.gpr, v₁.gpr, hbx, sx_ofNat hA, sx_ofNat (by omega_using [hn]), add_add]
  · rw [v₇.gpr, v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
      v₂.other _ (by decide), v₁.other _ (by decide), hbx]
  · rw [v₇.other _ h5, v₆.other _ h4, v₅.other _ h4, v₄.other _ h3, v₃.other _ h2, v₂.other _ h1, v₁.other _ h1]
  · rw [v₇.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  · rw [v₇.rd, v₆.rd, v₅.rd, v₄.rd, v₃.rd, v₂.rd, v₁.rd]
  · rw [v₇.wr, v₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr]

/-- The lanes and `work`, as the call narrows the regions to them. -/
abbrev callG (S : Addr) (o st : Nat) : List Region := [⟨at' S o, 4 * st⟩, ⟨S, workLen⟩]

/-- `thash4`'s precondition at the entry of the call after `thashArgs`, and its regions. -/
theorem t4g_entry (T : Thash4Impl p.family p.n) (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {stack : Nat}
    (hst : T.stack + 8 ≤ stack) (hs63 : stack < 2 ^ 63) {o st len : Nat} (hl : Lanes o st)
    (hpos : 0 < len) (hmod : len % 8 = 0) (hle : len ≤ st) {S : Addr} {t u : State}
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64)
    (hstk : (below (t.gpr .rsp) stack).Disjoint ⟨S, 2 ^ 16⟩) {pk : List Byte} (hrc : (famOf p).Tab pk t.mem S)
    (hlk : (famOf p).LenOk p.n len)
    (h1 : u.gpr .rdi = at' S o) (h2 : u.gpr .rsi = BitVec.ofNat 64 st)
    (h3 : u.gpr .rdx = BitVec.ofNat 64 len) (h4 : u.gpr .rcx = at' S (o + (p.n + 32)))
    (h5 : u.gpr .r8 = S) (hg : ∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 → u.gpr g = t.gpr g)
    (hm : u.mem = t.mem) (hwr : u.wr = t.wr) :
    (thash4Contract (famOf p) p.n T.stack).pre (u.callEntry.withRegions [] (callG S o st)) ∧
      Covers ([] ++ callG S o st) (u.rd ++ u.wr) ∧ Covers (callG S o st) u.wr := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlo := hl.lo
  have hhi := hl.hi
  have hst128 := hl.st
  have hstl := hl.st_lt
  have hsp : u.gpr .rsp = t.gpr .rsp := hg _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : ∀ r : Reg, r ≠ .rsp → u.callEntry.gpr r = u.gpr r := fun r h => State.callEntry_gpr _ h
  have hstk8 : (below (u.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩ := by
    rw [hsp]; exact hstk.sub_left (below_sub (by omega_using [hst]) (by omega_using [hs63]))
  have hcallee : (below (u.callEntry.gpr .rsp) T.stack).Disjoint ⟨S, 2 ^ 16⟩ := by
    rw [State.callEntry_rsp, hsp]
    exact hstk.sub_left (fun x hx => below_sub (sp := t.gpr .rsp) (a := T.stack + 8) (by omega_using [hst])
      (by omega_using [hs63]) x (below_callee _ _ x hx))
  have hret : (retR u.callEntry).Disjoint ⟨S, 2 ^ 16⟩ := by
    have : retR u.callEntry = below (u.gpr .rsp) 8 := by simp [retR, State.callEntry_rsp]
    rw [this]; exact hstk8
  have lanes_scr : Region.Sub ⟨at' S o, 4 * st⟩ ⟨S, 2 ^ 16⟩ := sub_scr S (by omega_using [hhi])
  have work_scr : Region.Sub ⟨S, workLen⟩ ⟨S, 2 ^ 16⟩ := Region.sub_prefix (by simp [workLen])
  have hcm : Frame [below (u.gpr .rsp) 8] u.mem u.callEntry.mem := by
    rw [State.callEntry_mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))
  have hgpr : ∀ r, r ≠ .rsp → (u.callEntry.withRegions [] (callG S o st)).gpr r = u.gpr r := fun r h => by
    rw [State.withRegions_gpr, hne _ h]
  have hstN : (BitVec.ofNat 64 st).toNat = st := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hstl])
  have hlen : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hle, hstl])
  have hpre : (thash4Contract (famOf p) p.n T.stack).pre (u.callEntry.withRegions [] (callG S o st)) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [State.withRegions_wr, hgpr _ (by decide), hgpr _ (by decide), hgpr _ (by decide), h1, h2, h5, hstN]
    · rw [hgpr _ (by decide), hgpr _ (by decide), hgpr _ (by decide), h1, h2, h5, hstN]
      conv => rhs; rw [scr0 S]
      exact disj_scr S (Or.inr (by simp only [workLen]; omega_using [hlo])) (by omega_using [hhi])
        (by simp [workLen])
    · rw [hgpr _ (by decide), hgpr _ (by decide), h1, h2, hstN]
      exact hret.sub_right lanes_scr
    · rw [hgpr _ (by decide), h5]; exact hret.sub_right work_scr
    · simp only [State.withRegions_gpr]; rw [hne .rdi (by decide), hne .rsi (by decide), h1, h2, hstN]
      exact hcallee.sub_right lanes_scr
    · simp only [State.withRegions_gpr]; rw [hne .r8 (by decide), h5]; exact hcallee.sub_right work_scr
    · rw [hgpr _ (by decide), hgpr _ (by decide), h1, h2, hstN, toNat_at (by omega_using [hS, hhi])]
      omega_using [hS, hhi]
    · rw [hgpr _ (by decide), h5]; simp only [workLen]; omega_using [hS]
    · rw [hgpr _ (by decide), h3, hlen]; exact hpos
    · rw [hgpr _ (by decide), h3, hlen]; exact hmod
    · rw [hgpr _ (by decide), hgpr _ (by decide), h3, h2, hlen, hstN]; exact hle
    · rw [hgpr _ (by decide), hgpr _ (by decide), h4, h1, add_add]
    · rw [hgpr _ (by decide), h2, hstN]; omega_using [hn32, hst128]
    · rw [State.withRegions_mem, hgpr _ (by decide), h5]
      refine ⟨pk, (famOf p).tab_frame (by rw [hm]; exact hrc) hcm fun q _ h₂ r' hr' => ?_⟩
      simp only [List.mem_singleton] at hr'; subst hr'
      exact (hstk8.sub_right (sub_scr S (by omega_using [h₂]))).symm
    · rw [hgpr _ (by decide), h3, hlen]; exact hlk
  have hw' : (⟨S, 2 ^ 16⟩ : Region) ∈ u.wr := by rw [hwr]; exact hw
  have hcov : Covers (callG S o st) u.wr := Covers.of_sub fun r hr => by
    simp only [callG, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hw', o, rfl, by show o + 4 * st ≤ 2 ^ 16; omega_using [hhi]⟩
    · exact ⟨_, hw', 0, scr0 S, by simp [workLen]⟩
  exact ⟨hpre, by rw [List.nil_append]; exact Covers.right hcov, hcov⟩

/-- Lane `k` of the lanes at `o`. -/
abbrev laneAt (o st k : Nat) : Nat := o + st * k

/-- What a call of `thash4` from `t` gives. -/
structure T4Post (F : Thash4Fam) (pk : List Byte) (n : Nat) (S : Addr) (stack o st len : Nat) (t t' : State) : Prop where
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  cs : ∀ r ∈ calleeSaved, t'.gpr r = t.gpr r
  mx : t'.mxcsr.extractLsb' 6 10 = t.mxcsr.extractLsb' 6 10
  out : ∀ k < 4, bytesAt t'.mem (at' S (laneAt o st k + n + 32)) n =
    F.th pk (bytesAt t.mem (at' S (laneAt o st k)) len) n
  frame : Frame ((List.range 4).map (fun k => (⟨at' S (laneAt o st k + n + 32), n⟩ : Region)) ++
    [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, below (t.gpr .rsp) stack]) t.mem t'.mem

/-- A call of `T` on the lanes at `o`, messages of `len` bytes, from a state
whose `rbx` is `scratch` (`S`), with `stack` bytes below its stack pointer
for the call. -/
theorem t4g_ok (T : Thash4Impl p.family p.n) (name : String) (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {stack : Nat}
    (hst : T.stack + 8 ≤ stack) (hs63 : stack < 2 ^ 63) {o st len : Nat} (hl : Lanes o st)
    (hpos : 0 < len) (hmod : len % 8 = 0) (hle : len ≤ st) {S : Addr} {t : State}
    (hbx : t.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64)
    (hstk : (below (t.gpr .rsp) stack).Disjoint ⟨S, 2 ^ 16⟩) {pk : List Byte} (hrc : (famOf p).Tab pk t.mem S)
    (hlk : (famOf p).LenOk p.n len) :
    WP isa (Impl.SlhDsa.X86_64.thashCall ⟨p.n, p.len⟩ name T.code o st len) t
      (T4Post (famOf p) pk p.n S stack o st len t) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hhi := hl.hi
  have hstl := hl.st_lt
  unfold Impl.SlhDsa.X86_64.thashCall
  refine WP.seq (targs_ok hn32 hl (by omega_using [hle, hstl]) hbx fun u h1 h2 h3 h4 h5 hg hm hr hwr hmx₀ => ?_)
  have hsp : u.gpr .rsp = t.gpr .rsp := hg _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : ∀ r : Reg, r ≠ .rsp → u.callEntry.gpr r = u.gpr r := fun r h => State.callEntry_gpr _ h
  have hstk8 : (below (u.gpr .rsp) 8).Disjoint ⟨S, 2 ^ 16⟩ := by
    rw [hsp]; exact hstk.sub_left (below_sub (by omega_using [hst]) (by omega_using [hs63]))
  have hcm : Frame [below (u.gpr .rsp) 8] u.mem u.callEntry.mem := by
    rw [State.callEntry_mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))
  have hstN : (BitVec.ofNat 64 st).toNat = st := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hstl])
  have hlen : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hle, hstl])
  obtain ⟨hpre, hcovl, hcov⟩ := t4g_entry T hn hst hs63 hl hpos hmod hle hw hS hstk hrc hlk h1 h2 h3 h4 h5 hg hm hwr
  have hd : 8 * T.code.depth + 16 < 2 ^ 64 := by have := T.depth_le; omega_using [this]
  refine WP.call_mx T.verified.1 T.nosp hd hpre hcovl hcov
    fun s' hrd hwr' hcs hf _ ⟨s₂, hm₂, _, hpost⟩ hmx => ?_
  have hentry : ∀ q, q < 2 ^ 16 → u.callEntry.mem (at' S q) = t.mem (at' S q) := fun q hq => by
    rw [← hm]
    exact callEntry_byte' u hstk8 hq
  have hlane : ∀ k < 4, laneAt o st k + st ≤ o + 4 * st := fun k hk => by
    simp only [laneAt]
    have : st * k + st ≤ 4 * st := by rw [Nat.mul_comm st k, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    omega_using [this]
  refine ⟨by rw [hrd, hr], by rw [hwr', hwr], fun r hr' => ?_, by rw [hmx, hmx₀], fun k hk => ?_, ?_⟩
  · have hne5 : r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .rcx ∧ r ≠ .r8 := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs r hr', hg r hne5.1 hne5.2.1 hne5.2.2.1 hne5.2.2.2.1 hne5.2.2.2.2]
  · have hrcE : (famOf p).Tab pk (u.callEntry.withRegions [] (callG S o st)).mem
        ((u.callEntry.withRegions [] (callG S o st)).gpr .r8) := by
      rw [State.withRegions_mem, State.withRegions_gpr, hne _ (by decide), h5]
      exact (famOf p).tab_frame (by rw [hm]; exact hrc) hcm fun q _ h₂ r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact (hstk8.sub_right (sub_scr S (by omega_using [h₂]))).symm
    have e := hpost.1 pk hrcE k hk
    simp only [outAt, msg, State.withRegions_gpr, State.withRegions_mem, hne .rcx (by decide), hne .rsi (by decide),
      hne .rdi (by decide), hne .rdx (by decide), h1, h2, h3, h4, hstN, hlen, hm₂] at e
    rw [add_add, show o + (p.n + 32) + k * st = laneAt o st k + p.n + 32 by
      simp only [laneAt]; rw [Nat.mul_comm k st]; omega_using [], add_add,
      show o + k * st = laneAt o st k by simp only [laneAt]; rw [Nat.mul_comm k st]] at e
    rw [e]
    congr 1
    refine bytesAt_congr fun i hi => ?_
    have hb : laneAt o st k + i < 2 ^ 16 := by have := hlane k hk; omega_using [this, hi, hle, hhi]
    rw [add_add]
    exact hentry (laneAt o st k + i) hb
  · have f1 : Frame ((List.range 4).map (fun k => (⟨at' S (laneAt o st k + p.n + 32), p.n⟩ : Region)) ++
        [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, below (t.gpr .rsp) stack]) u.mem u.callEntry.mem :=
      hcm.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨below (t.gpr .rsp) stack, by simp, by rw [hsp]; exact below_sub (by omega_using [hst]) (by omega_using [hs63])⟩
    have f2 := hpost.2
    simp only [thash4Changes, State.withRegions_gpr, State.withRegions_mem, hm₂] at f2
    refine (hm ▸ f1).trans (f2.sub fun r hr => ?_)
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · refine ⟨⟨at' S (laneAt o st k + p.n + 32), p.n⟩,
        List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), ?_⟩
      rw [outAt, State.withRegions_gpr, hne .rcx (by decide), hne .rsi (by decide), h4, h2, hstN, add_add,
        show o + (p.n + 32) + k * st = laneAt o st k + p.n + 32 by
          simp only [laneAt]; rw [Nat.mul_comm k st]; omega_using []]
      exact fun _ h => h
    · exact ⟨⟨S, 1600⟩, by simp, by rw [hne .r8 (by decide), h5]; exact fun _ h => h⟩
    · exact ⟨⟨at' S 2368, 32⟩, by simp, by rw [hne .r8 (by decide), h5]; exact fun _ h => h⟩
    · refine ⟨below (t.gpr .rsp) stack, by simp, ?_⟩
      rw [State.callEntry_rsp, hsp]
      exact fun x hx => below_sub (sp := t.gpr .rsp) (a := T.stack + 8) (by omega_using [hst]) (by omega_using [hs63]) x
        (below_callee _ _ x hx)

end Call

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `cmp r64, imm32`, setting ZF and CF. -/
theorem wp_cmpiC {d : Reg} {v : BitVec 32}
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      s'.zf = some (s.gpr d - v.signExtend 64 == 0) →
      s'.cf = some (decide ((s.gpr d).toNat < (v.signExtend 64).toNat)) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .cmp d (.imm v) :: is)) s Q :=
  Proof.Sha3.X86_64.WP.cons rfl (k _ rfl rfl rfl rfl rfl rfl)

/-- `and r64, imm32`. -/
theorem wp_andi {d : Reg} {v : BitVec 32}
    (k : ∀ s', Proof.Sha3.X86_64.Upd s s' d (s.gpr d &&& v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .and d (.imm v) :: is)) s Q :=
  Proof.Sha3.X86_64.WP.cons rfl (k _ (Proof.Sha3.X86_64.Upd.flags _ _ _ _ _ _))

/-- `or r64, r64`. -/
theorem wp_orr {d r : Reg} (k : ∀ s', Proof.Sha3.X86_64.Upd s s' d (s.gpr d ||| s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .or d (.reg r) :: is)) s Q :=
  Proof.Sha3.X86_64.WP.cons rfl (k _ (Proof.Sha3.X86_64.Upd.flags _ _ _ _ _ _))

/-- `add r64, [m]`. -/
theorem wp_addm {d : Reg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Proof.Sha3.X86_64.Upd s s' d (s.gpr d + s.mem.readW a 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.mem m) :: is)) s Q := by
  refine Proof.Sha3.X86_64.WP.cons ?_ (k _ (Proof.Sha3.X86_64.Upd.flags s d (s.gpr d + s.mem.readW a 64)
    (2 ^ 64 ≤ (s.gpr d).toNat + (s.mem.readW a 64).toNat)
    (addOverflow (s.gpr d) (s.mem.readW a 64) (s.gpr d + s.mem.readW a 64)) _))
  simp [reduceExec, execAlu, readSrc, State.load64, ha, hin]

end

theorem eval_b {s : State} {b : Bool} (h : s.cf = some b) : isa.eval .b s = some b := h

theorem eval_ne {s : State} {b : Bool} (h : s.zf = some b) : isa.eval .ne s = some (!b) := by
  show s.zf.map (!·) = _; rw [h]; rfl

/-! ## Bytes -/

theorem bytesAt_split (m : Mem) (S : Addr) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Levels.add_add, Nat.add_assoc]

/-- A byte of `scratch` that a frame of regions of `scratch` leaves. -/
theorem keepS {rs : List Region} {m m' : Mem} {S : Addr} (hf : Frame rs m m') {q : Nat}
    (h : ∀ r ∈ rs, Region.Disjoint ⟨at' S q, 1⟩ r) : m' (at' S q) = m (at' S q) := by
  have e := hf.bytes (R := ⟨at' S q, 1⟩) h (by show 1 ≤ 2 ^ 64; decide) (show 0 < 1 by decide)
  simpa using e

/-- The bytes of `scratch` that a frame leaves. -/
theorem keepSB {rs : List Region} {m m' : Mem} {S : Addr} (hf : Frame rs m m') {q l : Nat}
    (h : ∀ r ∈ rs, Region.Disjoint ⟨at' S q, l⟩ r) (hl : l ≤ 2 ^ 64) : bytesAt m' (at' S q) l = bytesAt m (at' S q) l :=
  bytesAt_frame hf h hl

/-- A word of `scratch` that a frame leaves. -/
theorem keepSW {rs : List Region} {m m' : Mem} {S : Addr} (hf : Frame rs m m') {q : Nat}
    (h : ∀ r ∈ rs, Region.Disjoint ⟨at' S q, 8⟩ r) : m'.readW (at' S q) 64 = m.readW (at' S q) 64 :=
  hf.readW (r := ⟨at' S q, 8⟩) (Region.contains_self _ _) h (by decide)

/-- Parts of `scratch` that do not overlap. -/
theorem dS (S : Addr) {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 2 ^ 16)
    (h₂ : o' + l' ≤ 2 ^ 16) : Region.Disjoint ⟨at' S o, l⟩ ⟨at' S o', l'⟩ :=
  Levels.disj_scr S h h₁ h₂

/-- The bytes of `scratch` that a frame of one region of `scratch` leaves. -/
theorem keep1 {m m' : Mem} {S : Addr} {o l q l' : Nat} (hf : Frame [⟨at' S o, l⟩] m m') (h : q + l' ≤ o ∨ o + l ≤ q)
    (h₁ : q + l' ≤ 2 ^ 16) (h₂ : o + l ≤ 2 ^ 16) : bytesAt m' (at' S q) l' = bytesAt m (at' S q) l' :=
  keepSB hf (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dS S h h₁ h₂)
    (by omega_using [h₁])

/-! ## The lanes for the private key values -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 3296 + 128 * k := rfl

/-- What `skLane` makes of the address and the message of lane `k`. -/
structure LaneP (n : Nat) (S : Addr) (t t' : State) (k kp x : Nat) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .r10 → t'.gpr g = t.gpr g
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  fields : bytesAt t'.mem (at' S (Layout.laneA k + n + 16)) 16 =
    toByte 6 4 ++ (toByte kp 4 ++ (toByte 0 4 ++ toByte x 4))
  msg : bytesAt t'.mem (at' S (Layout.laneA k + n + 32)) n = bytesAt t.mem (at' S Layout.oSkSeed) n
  frame : Frame [⟨at' S (Layout.laneA k + n + 16), 16 + n⟩] t.mem t'.mem

/-- An address in lane `k` from the lane's own (`r11`). -/
theorem lane_at (S : Addr) (k d : Nat) : at' S (128 * k) + BitVec.ofNat 64 (Layout.laneA 0 + d) = at' S (Layout.laneA k + d) := by
  rw [Levels.add_add, show 128 * k + (Layout.laneA 0 + d) = Layout.laneA k + d by rw [laneA_eq, laneA_eq]; omega_using []]

/-- Lane `k` (`r11`) for leaf `V4 + x` of all trees' (`x` in `r9`, frame 2's
variable 4), the key pair `kp` (`r12`); its message `SK.seed`. -/
theorem lane_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {k V4 x : Nat} {KP : BitVec 64}
    {t : State} (hk : k < 4) (hbx : t.gpr .rbx = S) (h11 : t.gpr .r11 = at' S (128 * k))
    (h9 : t.gpr .r9 = BitVec.ofNat 64 x) (h4 : t.mem.readW (at' S (Layout.oVar 2 4)) 64 = BitVec.ofNat 64 V4)
    (hx : V4 + x < 2 ^ 32) (h12 : t.gpr .r12 = KP) (hKP : KP.toNat < 2 ^ 32) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) :
    WP isa (.block (skLane ⟨p.n, p.len⟩)) t fun t' => LaneP p.n S t t' k KP.toNat (V4 + x) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [hn]
  have hla := laneA_eq k
  have hsk : Layout.oSkSeed = 3168 := rfl
  have hv4 : Layout.oVar 2 4 = 2736 := rfl
  have la : ∀ d, at' S (128 * k) + BitVec.ofNat 64 (Layout.laneA 0 + p.n + d) = at' S (Layout.laneA k + p.n + d) := fun d => by
    rw [Nat.add_assoc, lane_at, Nat.add_assoc]
  simp only [skLane, Layout.adrsOff, Layout.msgOff, List.append_assoc]
  refine setField_ok (by decide) (by decide : 6 < 2 ^ 31)
    (by rw [h11, la]; exact Levels.in_scr hw (by omega_using [hla, hk, hn32])) fun t₁ f₁ => ?_
  have hb₁ : t₁.gpr .r11 = at' S (128 * k) := by rw [f₁.gpr _ (by decide), h11]
  have hw₁ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₁.wr := by rw [f₁.wr]; exact hw
  refine setFieldR_ok (r := .r12) (by decide) (by rw [f₁.gpr _ (by decide), h12]; exact hKP)
    (by rw [hb₁, la]; exact Levels.in_scr hw₁ (by omega_using [hla, hk, hn32])) fun t₂ f₂ => ?_
  have hb₂ : t₂.gpr .r11 = at' S (128 * k) := by rw [f₂.gpr _ (by decide), hb₁]
  have hw₂ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₂.wr := by rw [f₂.wr]; exact hw₁
  refine setField_ok (by decide) (by decide : 0 < 2 ^ 31)
    (by rw [hb₂, la]; exact Levels.in_scr hw₂ (by omega_using [hla, hk, hn32])) fun t₃ f₃ => ?_
  simp only [hb₁, hb₂, h11, la] at f₁ f₂ f₃
  have k₃ : ∀ g, g ≠ .rax → t₃.gpr g = t.gpr g := fun g h => by rw [f₃.gpr _ h, f₂.gpr _ h, f₁.gpr _ h]
  have hv : t₃.mem.readW (at' S (Layout.oVar 2 4)) 64 = BitVec.ofNat 64 V4 := by
    rw [← h4]
    refine Mem.readW_congr fun i hi => ?_
    rw [Levels.add_add, frame_byte f₃.frame (.inl (by rw [hla, hv4]; omega_using [hi])) (by rw [hla]; omega_using [hk, hn32])
        (by rw [hv4]; omega_using [hi]),
      frame_byte f₂.frame (.inl (by rw [hla, hv4]; omega_using [hi])) (by rw [hla]; omega_using [hk, hn32])
        (by rw [hv4]; omega_using [hi]),
      frame_byte f₁.frame (.inl (by rw [hla, hv4]; omega_using [hi])) (by rw [hla]; omega_using [hk, hn32])
        (by rw [hv4]; omega_using [hi])]
  simp only [List.cons_append, List.nil_append]
  refine Proof.Sha3.X86_64.wp_movm (a := at' S (Layout.oVar 2 4))
    (by rw [var, Proof.Sha3.X86_64.ea_at, k₃ _ (by decide), hbx])
    (by rw [f₃.rd, f₃.wr, f₂.rd, f₂.wr, f₁.rd, f₁.wr]; exact Levels.in_scr' hw (by rw [hv4]; omega_using []))
    fun t₄ u₄ => Levels.wp_add fun t₅ u₅ => ?_
  have hb₅ : t₅.gpr .r11 = at' S (128 * k) := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), f₃.gpr _ (by decide), hb₂]
  have hw₅ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₅.wr := by rw [u₅.wr, u₄.wr, f₃.wr]; exact hw₂
  have h10 : (t₅.gpr .r10).toNat = V4 + x := by
    rw [u₅.gpr, u₄.gpr, u₄.other _ (by decide), k₃ _ (by decide), hv, h9, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hx])]
  refine setFieldR_ok (r := .r10) (by decide) (by rw [h10]; exact hx)
    (by rw [hb₅, la]; exact Levels.in_scr hw₅ (by omega_using [hla, hk, hn32])) fun t₆ f₆ => ?_
  simp only [hb₅, la] at f₆
  have hw₆ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₆.wr := by rw [f₆.wr]; exact hw₅
  have eo : 128 * k + (Layout.laneA 0 + (p.n + 32)) = Layout.laneA k + p.n + 32 := by
    rw [laneA_eq, laneA_eq]; omega_using []
  refine WP.mono (Levels.copy_ok (S := S) (a := 128 * k) (b := 0) (d₁ := Layout.oSkSeed) (d₂ := Layout.laneA 0 + (p.n + 32))
    (by decide) (by decide) (p.n / 8) t₆ (by rw [f₆.gpr _ (by decide), hb₅])
    (by rw [f₆.gpr _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), k₃ _ (by decide), hbx]
        exact Levels.scr0 S) hw₆
    (by omega_using [e8, hsk, hn32]) (by omega_using [e8, hla, hk, hn32, eo]) (by omega_using [e8, hla, hsk, hn32, eo]))
    fun t' ⟨g', r', w', c', f'⟩ => ?_
  rw [e8, eo, Nat.zero_add] at c'
  rw [e8, eo] at f'
  have hm₅ : t₅.mem = t₃.mem := by rw [u₅.mem, u₄.mem]
  have fr₁ := f₁.frame
  have fr₂ := f₂.frame
  have fr₃ := f₃.frame
  have fr₆ := f₆.frame
  have hL := Nat.mul_le_mul_left 128 (show k ≤ 3 by omega_using [hk])
  have hb16 : Layout.laneA k + p.n + 16 + 16 + p.n ≤ 2 ^ 16 := by omega_using [hla, hL, hn32]
  have b₁ := f₁.bytes
  have b₂ := f₂.bytes
  have b₃ := f₃.bytes
  have b₆ := f₆.bytes
  rw [f₁.gpr _ (by decide), h12] at b₂
  rw [h10] at b₆
  -- each field, through the writes after it
  have c₀ : bytesAt t'.mem (at' S (Layout.laneA k + p.n + 16)) 4 = toByte 6 4 := by
    rw [keep1 f' (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [e8, hb16]),
      keep1 fr₆ (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [hb16]), hm₅,
      keep1 fr₃ (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [hb16]),
      keep1 fr₂ (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [hb16]), b₁]
  have c₁ : bytesAt t'.mem (at' S (Layout.laneA k + p.n + 16 + 4)) 4 = toByte KP.toNat 4 := by
    rw [keep1 f' (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [e8, hb16]),
      keep1 fr₆ (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [hb16]), hm₅,
      keep1 fr₃ (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [hb16]),
      show Layout.laneA k + p.n + 16 + 4 = Layout.laneA k + p.n + 20 by omega_using [], b₂]
  have c₂ : bytesAt t'.mem (at' S (Layout.laneA k + p.n + 16 + 8)) 4 = toByte 0 4 := by
    rw [keep1 f' (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [e8, hb16]),
      keep1 fr₆ (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [hb16]), hm₅,
      show Layout.laneA k + p.n + 16 + 8 = Layout.laneA k + p.n + 24 by omega_using [], b₃]
  have c₃ : bytesAt t'.mem (at' S (Layout.laneA k + p.n + 16 + 12)) 4 = toByte (V4 + x) 4 := by
    rw [keep1 f' (.inl (by omega_using [])) (by omega_using [hb16]) (by omega_using [e8, hb16]),
      show Layout.laneA k + p.n + 16 + 12 = Layout.laneA k + p.n + 28 by omega_using [], b₆]
  -- `SK.seed`, as the writes before the copy left it
  have hsk' : bytesAt t₆.mem (at' S Layout.oSkSeed) p.n = bytesAt t.mem (at' S Layout.oSkSeed) p.n := by
    rw [keep1 fr₆ (.inl (by omega_using [hla, hsk, hn32])) (by omega_using [hsk, hn32]) (by omega_using [hb16]), hm₅,
      keep1 fr₃ (.inl (by omega_using [hla, hsk, hn32])) (by omega_using [hsk, hn32]) (by omega_using [hb16]),
      keep1 fr₂ (.inl (by omega_using [hla, hsk, hn32])) (by omega_using [hsk, hn32]) (by omega_using [hb16]),
      keep1 fr₁ (.inl (by omega_using [hla, hsk, hn32])) (by omega_using [hsk, hn32]) (by omega_using [hb16])]
  refine ⟨fun g h1 h2 => ?_, by rw [r', f₆.rd, u₅.rd, u₄.rd, f₃.rd, f₂.rd, f₁.rd],
    by rw [w', f₆.wr, u₅.wr, u₄.wr, f₃.wr, f₂.wr, f₁.wr], ?_, ?_, ?_⟩
  · rw [g' _ h1, f₆.gpr _ h1, u₅.other _ h2, u₄.other _ h2, k₃ _ h1]
  · rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_split, bytesAt_split, bytesAt_split,
      show Layout.laneA k + p.n + 16 + 4 + 4 = Layout.laneA k + p.n + 16 + 8 by omega_using [],
      show Layout.laneA k + p.n + 16 + 8 + 4 = Layout.laneA k + p.n + 16 + 12 by omega_using [], c₀, c₁, c₂, c₃]
  · rw [← hsk']
    refine bytesAt_ext fun i hi => ?_
    rw [Levels.add_add, Levels.add_add]
    exact (c' i hi)
  · have sub : ∀ o l, Layout.laneA k + p.n + 16 ≤ o → o + l ≤ Layout.laneA k + p.n + 16 + (16 + p.n) →
        ∀ r ∈ [(⟨at' S o, l⟩ : Region)], ∃ r' ∈ [(⟨at' S (Layout.laneA k + p.n + 16), 16 + p.n⟩ : Region)],
          Region.Sub r r' := fun o l h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S h₁ h₂⟩
    exact (fr₁.sub (sub _ _ (by omega_using []) (by omega_using []))).trans
      ((fr₂.sub (sub _ _ (by omega_using []) (by omega_using []))).trans
      ((hm₅ ▸ fr₃.sub (sub _ _ (by omega_using []) (by omega_using []))).trans
      ((fr₆.sub (sub _ _ (by omega_using []) (by omega_using []))).trans
      (f'.sub (sub _ _ (by omega_using []) (by omega_using [e8]))))))

/-- Variable `i` of frame 2. -/
theorem oVar2 (i : Nat) : Layout.oVar 2 i = 2704 + 8 * i := rfl

/-- The lanes' fields and messages, which the lanes for the private key
values write. -/
abbrev laneRs (n : Nat) (S : Addr) : List Region :=
  (List.range 4).map fun k => (⟨at' S (Layout.laneA k + n + 16), 16 + n⟩ : Region)

/-- What the lanes for the private key values are, after `leafBody`'s first
loop, for the leaves `x` to `x + 3`. -/
structure LanesP (n : Nat) (S : Addr) (t t' : State) (kp x : Nat) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t'.gpr g = t.gpr g
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  fields : ∀ k < 4, bytesAt t'.mem (at' S (Layout.laneA k + n + 16)) 16 =
    toByte 6 4 ++ (toByte kp 4 ++ (toByte 0 4 ++ toByte (x + k) 4))
  msg : ∀ k < 4, bytesAt t'.mem (at' S (Layout.laneA k + n + 32)) n = bytesAt t.mem (at' S Layout.oSkSeed) n
  frame : Frame (laneRs n S) t.mem t'.mem

/-- The lanes of two different `k` do not overlap. -/
theorem lane_disj {k k' : Nat} (hk : k < 4) (hk' : k' < 4) (hne : k ≠ k') {o l o' l' : Nat}
    (h₁ : o + l ≤ 128) (h₂ : o' + l' ≤ 128) (S : Addr) :
    Region.Disjoint ⟨at' S (Layout.laneA k + o), l⟩ ⟨at' S (Layout.laneA k' + o'), l'⟩ := by
  rw [laneA_eq, laneA_eq]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact dS S (.inl (by omega_using [h, h₁, h₂])) (by omega_using [hk, h₁]) (by omega_using [hk', h₂])
  · exact dS S (.inr (by omega_using [h, h₁, h₂])) (by omega_using [hk, h₁]) (by omega_using [hk', h₂])

/-- `leafLanes`' setup: the leaf `U2 + J` (frame 2's variables 2 and 3) in `r9`, lane 0 in `r11`. -/
theorem lanes_init {S : Addr} {U2 J : Nat} {t : State} {Q : State → Prop} (hbx : t.gpr .rbx = S)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (h2 : t.mem.readW (at' S (Layout.oVar 2 2)) 64 = BitVec.ofNat 64 U2)
    (h3 : t.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 J)
    (k : ∀ u, u.mem = t.mem → u.rd = t.rd → u.wr = t.wr → (∀ g, g ≠ .r9 → g ≠ .r11 → u.gpr g = t.gpr g) →
      u.gpr .r9 = BitVec.ofNat 64 (U2 + J) → u.gpr .r11 = at' S (128 * 0) → Q u) :
    WP isa (.block [.mov .r9 (.mem (var 2)), .alu .add .r9 (.mem (var 3)), .mov .r11 (.reg .rbx)]) t Q := by
  have hin : ∀ i, i < 9 → InRegions (t.rd ++ t.wr) (at' S (Layout.oVar 2 i)) 8 := fun i hi =>
    Levels.in_scr' hw (by rw [oVar2]; omega_using [hi])
  refine Proof.Sha3.X86_64.wp_movm (a := at' S (Layout.oVar 2 2)) (by rw [var, Proof.Sha3.X86_64.ea_at, hbx])
    (hin 2 (by decide)) fun t₁ u₁ => ?_
  refine wp_addm (a := at' S (Layout.oVar 2 3)) (by rw [var, Proof.Sha3.X86_64.ea_at, u₁.other _ (by decide), hbx])
    (by rw [u₁.rd, u₁.wr]; exact hin 3 (by decide)) fun t₂ u₂ => Proof.Sha3.X86_64.wp_mov fun t₃ u₃ => WP.block_nil ?_
  refine k t₃ (by rw [u₃.mem, u₂.mem, u₁.mem]) (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
    (fun g h1 h2 => by rw [u₃.other _ h2, u₂.other _ h1, u₁.other _ h1]) ?_ ?_
  · rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, u₁.mem, h2, h3, BitVec.ofNat_add_ofNat]
  · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hbx]; exact Levels.scr0 S

/-- The first loop of `leafBody`: the lanes for the private key values of the
leaves `V4 + U2 + J` to that plus 3 (frame 2's variables 4, 2 and 3). -/
theorem lanesA_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {KP : BitVec 64} {V4 U2 J : Nat}
    {t : State} (hbx : t.gpr .rbx = S) (h12 : t.gpr .r12 = KP) (hKP : KP.toNat < 2 ^ 32)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (h4 : t.mem.readW (at' S (Layout.oVar 2 4)) 64 = BitVec.ofNat 64 V4)
    (h2 : t.mem.readW (at' S (Layout.oVar 2 2)) 64 = BitVec.ofNat 64 U2)
    (h3 : t.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 J) (hX : V4 + U2 + J + 4 < 2 ^ 32)
    (hU : (U2 + J) % 4 = 0) :
    WP isa (leafLanes [] (skLane ⟨p.n, p.len⟩)) t
      fun t' => LanesP p.n S t t' KP.toNat (V4 + U2 + J) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hsk : Layout.oSkSeed = 3168 := rfl
  refine WP.seq (lanes_init hbx hw h2 h3 fun t₃ hm₃ hr₃ hw₃ hg₃ h9 h11 => ?_)
  let P : Nat → State → Prop := fun c u =>
    (∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → u.gpr g = t₃.gpr g) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧
    u.gpr .r11 = at' S (128 * c) ∧
    (∀ k < c, bytesAt u.mem (at' S (Layout.laneA k + p.n + 16)) 16 =
      toByte 6 4 ++ (toByte KP.toNat 4 ++ (toByte 0 4 ++ toByte (V4 + U2 + J + k) 4))) ∧
    (∀ k < c, bytesAt u.mem (at' S (Layout.laneA k + p.n + 32)) p.n = bytesAt t.mem (at' S Layout.oSkSeed) p.n) ∧
    Frame (laneRs p.n S) t.mem u.mem
  refine WP.mono (laneLoop_ok (I := P) hU (by omega_using [hX]) ⟨fun _ _ _ _ _ => rfl, hr₃, hw₃, h11,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), hm₃ ▸ Frame.refl _ _⟩ h9
    (fun k v v' ⟨g, r, w, r11, fl, ms, fr⟩ m' r' w' g' => ⟨fun x h1 h2 h3 h4 => by rw [g' _ h1 h2, g _ h1 h2 h3 h4],
      by rw [r', r], by rw [w', w], by rw [g' _ (by decide) (by decide), r11], by rw [m']; exact fl,
      by rw [m']; exact ms, by rw [m']; exact fr⟩)
    fun c hc u ⟨g, r, w, r11, fl, ms, fr⟩ h9 => ?_) fun t' ⟨⟨g, r, w, _, fl, ms, fr⟩, _⟩ =>
      ⟨fun g' h1 h2 h3 h4 => by rw [g _ h1 h2 h3 h4, hg₃ _ h2 h4], r, w, fl, ms, fr⟩
  have hv : u.mem.readW (at' S (Layout.oVar 2 4)) 64 = BitVec.ofNat 64 V4 := by
    rw [← h4]
    exact keepSW fr fun r hr => by
      simp only [laneRs, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact dS S (.inl (by rw [oVar2, laneA_eq]; omega_using [])) (by rw [oVar2]; omega_using [])
        (by rw [laneA_eq]; omega_using [hk, hn32])
  refine WP.block_append (WP.mono (lane_ok (V4 := V4) (x := U2 + J + c) (KP := KP) hn hc
    (by rw [g _ (by decide) (by decide) (by decide) (by decide), hg₃ _ (by decide) (by decide), hbx]) r11 h9 hv
    (by omega_using [hc, hX]) (by rw [g _ (by decide) (by decide) (by decide) (by decide), hg₃ _ (by decide) (by decide), h12])
    hKP (by rw [w]; exact hw)) fun u₁ l => Proof.Sha3.X86_64.wp_addi fun u' e => WP.block_nil ?_)
  -- the lane's region, and the others'
  have dk : ∀ k < 4, k ≠ c → ∀ o l, o + l ≤ 128 →
      ∀ r ∈ [(⟨at' S (Layout.laneA c + p.n + 16), 16 + p.n⟩ : Region)], Region.Disjoint ⟨at' S (Layout.laneA k + o), l⟩ r :=
    fun k hk hne o l hl r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [show Layout.laneA c + p.n + 16 = Layout.laneA c + (p.n + 16) by omega_using []]
      exact lane_disj hk hc hne hl (by omega_using [hn32]) S
  refine ⟨⟨fun g' h1 h2 h3 h4 => by rw [e.other _ h4, l.gpr _ h1 h3, g _ h1 h2 h3 h4], by rw [e.rd, l.rd, r],
    by rw [e.wr, l.wr, w], by rw [e.gpr, l.gpr _ (by decide) (by decide), r11, nextA_at], fun k hk => ?_, fun k hk => ?_, ?_⟩,
    by rw [e.other _ (by decide), l.gpr _ (by decide) (by decide), h9]⟩
  · rw [e.mem]
    by_cases e : k = c
    · subst e; rw [l.fields, show V4 + (U2 + J + k) = V4 + U2 + J + k by omega_using []]
    · rw [show Layout.laneA k + p.n + 16 = Layout.laneA k + (p.n + 16) by omega_using [],
        keepSB l.frame (dk k (by omega_using [hk, hc]) e _ _ (by omega_using [hn32])) (by decide),
        ← show Layout.laneA k + p.n + 16 = Layout.laneA k + (p.n + 16) by omega_using []]
      exact fl k (by omega_using [hk, e])
  · rw [e.mem]
    by_cases e : k = c
    · subst e
      rw [l.msg]
      refine keepSB fr (fun r hr => ?_) (by omega_using [hn32])
      simp only [laneRs, List.mem_map, List.mem_range] at hr
      obtain ⟨k', hk', rfl⟩ := hr
      exact dS S (.inl (by rw [laneA_eq]; omega_using [hsk, hn32])) (by omega_using [hsk, hn32])
        (by rw [laneA_eq]; omega_using [hk', hn32])
    · rw [show Layout.laneA k + p.n + 32 = Layout.laneA k + (p.n + 32) by omega_using [],
        keepSB l.frame (dk k (by omega_using [hk, hc]) e _ _ (by omega_using [hn32])) (by omega_using [hn32]),
        ← show Layout.laneA k + p.n + 32 = Layout.laneA k + (p.n + 32) by omega_using []]
      exact ms k (by omega_using [hk, e])
  · rw [e.mem]
    exact fr.trans (l.frame.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)

/-! ## The capture of the private key value -/

/-- The masked XOR of `W` words of a lane (at `S + D`, `D = B + o`, `S + B` in `r11`) into those at
`au` (`rsi`): the lane's bytes if the mask in `rdi` is all ones (`c`), kept
if it is zero. -/
theorem xorLane_ok {c : Prop} [Decidable c] {S au : Addr} {B o D : Nat} (eD : B + o = D) :
    ∀ (W : Nat) (s : State), s.gpr .r11 = at' S B → s.gpr .rsi = au →
      s.gpr .rdi = (if c then BitVec.allOnes 64 else 0) → (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr → D + 8 * W ≤ 2 ^ 16 →
      (∀ w < W, InRegions s.wr (au + BitVec.ofNat 64 (8 * w)) 8) →
      Region.Disjoint ⟨at' S D, 8 * W⟩ ⟨au, 8 * W⟩ → 8 * W ≤ 2 ^ 64 →
      WP isa (.block ((List.range W).flatMap fun w =>
          [.mov .rax (.mem (Impl.Sha3.X86_64.at_ .r11 (o + 8 * w))), .alu .and .rax (.reg .rdi),
            .alu .xor .rax (.mem (Impl.Sha3.X86_64.at_ .rsi (8 * w))), .store (Impl.Sha3.X86_64.at_ .rsi (8 * w)) .rax]))
        s (fun s' => (∀ g, g ≠ .rax → s'.gpr g = s.gpr g) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
          (∀ j < 8 * W, s'.mem (au + BitVec.ofNat 64 j) =
            (if c then s.mem (at' S (D + j)) else 0) ^^^ s.mem (au + BitVec.ofNat 64 j)) ∧
          Frame [⟨au, 8 * W⟩] s.mem s'.mem) := by
  intro W
  induction W with
  | zero =>
    intro s _ _ _ _ _ _ _ _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun j hj => absurd hj (by omega_using []), Frame.refl _ _⟩
  | succ W ih =>
    intro s h₁ h₂ h₃ hS hD hout hd hW
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih s h₁ h₂ h₃ hS (by omega_using [hD])
      (fun w hw => hout w (by omega_using [hw])) (hd.sub_left (Region.sub_prefix (by omega_using []))
        |>.sub_right (Region.sub_prefix (by omega_using []))) (by omega_using [hW]))
      fun s₁ ⟨g₁, r₁, w₁, c₁, f₁⟩ => ?_)
    refine Proof.Sha3.X86_64.wp_movm (a := at' S (D + 8 * W))
      (by rw [Proof.Sha3.X86_64.ea_at, g₁ _ (by decide), h₁, Levels.add_add, ← eD, Nat.add_assoc])
      (by rw [r₁, w₁]; exact Levels.in_scr' hS (by omega_using [hD]))
      fun s₂ u₂ => ?_
    refine Proof.Sha3.X86_64.wp_and fun s₃ u₃ => ?_
    refine Proof.Sha3.X86_64.wp_xorm (a := au + BitVec.ofNat 64 (8 * W))
      (by rw [Proof.Sha3.X86_64.ea_at, u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), h₂])
      (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, r₁, w₁]
          obtain ⟨r, hr, hc⟩ := hout W (by omega_using [])
          exact ⟨r, List.mem_append_right _ hr, hc⟩) fun s₄ u₄ => ?_
    refine Proof.Sha3.X86_64.wp_store (a := au + BitVec.ofNat 64 (8 * W))
      (by rw [Proof.Sha3.X86_64.ea_at, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
        g₁ _ (by decide), h₂])
      (by rw [u₄.wr, u₃.wr, u₂.wr, w₁]; exact hout W (by omega_using [])) fun s₅ g₅ m₅ r₅ w₅ => WP.block_nil ?_
    have hm : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
    have hrdi : s₂.gpr .rdi = (if c then BitVec.allOnes 64 else 0) := by rw [u₂.other _ (by decide), g₁ _ (by decide), h₃]
    have hnd : ∀ j < 8 * (W + 1), s₁.mem (at' S (D + j)) = s.mem (at' S (D + j)) := fun j hj => by
      have e := Frame.bytes (R := ⟨at' S D, 8 * (W + 1)⟩) f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.sub_right (Region.sub_prefix (by omega_using []))) (by omega_using [hW]) hj
      rwa [Levels.add_add] at e
    have hau : ∀ j, 8 * W ≤ j → j < 8 * (W + 1) → s₁.mem (au + BitVec.ofNat 64 j) = s.mem (au + BitVec.ofNat 64 j) := by
      intro j h1 h2
      refine f₁ _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr; subst hr
      simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt (by omega_using [hW, h2])] at hc
      omega_using [hc, h1]
    refine ⟨fun g hg => by rw [g₅, u₄.other _ hg, u₃.other _ hg, u₂.other _ hg, g₁ _ hg], by rw [r₅, u₄.rd, u₃.rd, u₂.rd, r₁],
      by rw [w₅, u₄.wr, u₃.wr, u₂.wr, w₁], fun j hj => ?_, ?_⟩
    · rw [m₅, hm, Levels.byte_write8' _ _ (by omega_using [hW]) (by omega_using [hW, hj])]
      split
      · rename_i h
        have e1 : 8 * W + (j - 8 * W) = j := by omega_using [h]
        have hm3 : s₃.mem = s₁.mem := by rw [u₃.mem, u₂.mem]
        rw [u₄.gpr, u₃.gpr, u₂.gpr, hrdi, Levels.and_mask, BitVec.extractLsb'_xor, hm3]
        rw [show au + BitVec.ofNat 64 (8 * W) = au + BitVec.ofNat 64 (8 * W) from rfl,
          VG.X86_64.byte_readW _ _ (by omega_using [h]), Levels.add_add, e1, hau j h.1 h.2]
        by_cases hc : c
        · rw [ite_eq_left hc, ite_eq_left hc, VG.X86_64.byte_readW _ _ (by omega_using [h]), Levels.add_add,
            show D + 8 * W + (j - 8 * W) = D + j by omega_using [h], hnd j hj]
        · rw [ite_eq_right hc, ite_eq_right hc]; simp
      · rename_i h
        rw [c₁ j (by omega_using [h, hj])]
    · rw [m₅, hm]
      have hsub : Frame [⟨au, 8 * (W + 1)⟩] s.mem s₁.mem := Frame.sub f₁ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
      exact hsub.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hW]))

/-- The mask's value: `x ⊕ i = 0` iff `x = i`. -/
theorem xor_zero_iff {x i : Nat} (hx : x < 2 ^ 32) (hi : i < 2 ^ 32) :
    BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 i = 0 ↔ x = i := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.mp h)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hx]),
      Nat.mod_eq_of_lt (by omega_using [hi])] at e
  · intro h; rw [h]; exact BitVec.xor_self

theorem xor_lt {x i : Nat} (hx : x < 2 ^ 32) (hi : i < 2 ^ 32) :
    (BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 i).toNat < 2 ^ 63 := by
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hx]),
    Nat.mod_eq_of_lt (by omega_using [hi])]
  have := Nat.xor_lt_two_pow hx hi
  omega_using [this]

/-- `captureLane` for lane `k` (`r11`): its message XORed into the `n` bytes at `au`
(`rsi`) if `x = idx` (`r9 = x`, `r13 = idx`), and its type `FORS_TREE`. -/
theorem capture_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S au : Addr} {k x idx : Nat} {t : State}
    (hk : k < 4) (h11 : t.gpr .r11 = at' S (128 * k)) (h9 : t.gpr .r9 = BitVec.ofNat 64 x)
    (h13 : t.gpr .r13 = BitVec.ofNat 64 idx)
    (hsi : t.gpr .rsi = au) (hx : x < 2 ^ 32) (hidx : idx < 2 ^ 32) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (hout : ∀ w < p.n / 8, InRegions t.wr (au + BitVec.ofNat 64 (8 * w)) 8)
    (hd : ∀ o l, o + l ≤ 128 → Region.Disjoint ⟨at' S (Layout.laneA k + o), l⟩ ⟨au, p.n⟩) :
    WP isa (.block (captureLane ⟨p.n, p.len⟩)) t fun t' =>
      (∀ g, g ≠ .rax → g ≠ .rdi → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      (∀ j < p.n, t'.mem (au + BitVec.ofNat 64 j) =
        (if x = idx then t.mem (at' S (Layout.laneA k + p.n + 32 + j)) else 0) ^^^ t.mem (au + BitVec.ofNat 64 j)) ∧
      bytesAt t'.mem (at' S (Layout.laneA k + p.n + 16)) 4 = toByte 3 4 ∧
      Frame [⟨au, p.n⟩, ⟨at' S (Layout.laneA k + p.n + 16), 4⟩] t.mem t'.mem := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [hn]
  have hla := laneA_eq k
  simp only [captureLane, List.cons_append, List.nil_append]
  refine Proof.Sha3.X86_64.wp_mov fun t₁ u₁ =>
    Proof.Sha3.X86_64.wp_xor fun t₃ u₃ => Proof.Sha3.X86_64.wp_subi fun t₄ u₄ _ =>
    Levels.wp_shr (by decide) (by decide) fun t₅ u₅ => Proof.Sha3.X86_64.wp_mov32i fun t₆ u₆ =>
    Levels.wp_sub fun t₇ u₇ => ?_
  have hx' : t₃.gpr .rax = BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 idx := by
    rw [u₃.gpr, u₁.gpr, u₁.other _ (by decide : Reg.r13 ≠ .rax), h9, h13]
  have hrdi : t₇.gpr .rdi = if x = idx then BitVec.allOnes 64 else 0 := by
    rw [u₇.gpr, u₆.gpr, u₆.other _ (by decide : Reg.rax ≠ .rdi), u₅.gpr, u₄.gpr, hx',
      show BitVec.signExtend 64 (1 : BitVec 32) = 1 by decide,
      show (BitVec.setWidth 64 (0 : BitVec 32)) = (0 : BitVec 64) from rfl, Levels.mask_eq (xor_lt hx hidx)]
    by_cases h : x = idx
    · rw [ite_eq_left h, ite_eq_left ((xor_zero_iff hx hidx).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h ((xor_zero_iff hx hidx).mp e))]
  have hg₇ : ∀ g, g ≠ .rax → g ≠ .rdi → t₇.gpr g = t.gpr g := fun g h1 h2 => by
    rw [u₇.other _ h2, u₆.other _ h2, u₅.other _ h1, u₄.other _ h1, u₃.other _ h1, u₁.other _ h1]
  have hm₇ : t₇.mem = t.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₁.mem]
  have hr₇ : t₇.rd = t.rd := by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₁.rd]
  have hw₇ : t₇.wr = t.wr := by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₁.wr]
  have eo : 128 * k + (Layout.laneA 0 + (p.n + 32)) = Layout.laneA k + (p.n + 32) := by
    rw [laneA_eq, laneA_eq]; omega_using []
  refine WP.block_append (WP.mono (xorLane_ok (c := x = idx) (S := S) (au := au) eo (p.n / 8) t₇
    (by rw [hg₇ _ (by decide) (by decide), h11]) (by rw [hg₇ _ (by decide) (by decide), hsi]) hrdi
    (by rw [hw₇]; exact hw) (by omega_using [e8, hla, hk, hn32]) (fun w hw' => by rw [hw₇]; exact hout w hw')
    (by rw [e8]; exact hd _ _ (by omega_using [hn32])) (by omega_using [e8, hn32])) fun t₈ ⟨g', r', w', c', f'⟩ => ?_)
  rw [e8] at c' f'
  have h11' : t₈.gpr .r11 = at' S (128 * k) := by rw [g' _ (by decide), hg₇ _ (by decide) (by decide), h11]
  have ea : at' S (128 * k) + BitVec.ofNat 64 (Layout.laneA 0 + p.n + 16) = at' S (Layout.laneA k + p.n + 16) := by
    rw [Nat.add_assoc, lane_at, Nat.add_assoc]
  rw [← List.append_nil (setField _ _ _)]
  refine setField_ok (by decide) (by decide : 3 < 2 ^ 31)
    (by rw [h11', Layout.adrsOff, ea]; exact Levels.in_scr (by rw [w', hw₇]; exact hw) (by omega_using [hla, hk, hn32]))
    fun t' f => WP.block_nil ?_
  simp only [h11', Layout.adrsOff, ea] at f
  refine ⟨fun g h1 h2 => by rw [f.gpr _ h1, g' _ h1, hg₇ _ h1 h2], by rw [f.rd, r', hr₇], by rw [f.wr, w', hw₇],
    fun j hj => ?_, f.bytes, ?_⟩
  · rw [f.frame _ fun r hr hc => ?_, c' j hj, hm₇, show Layout.laneA k + (p.n + 32) + j = Layout.laneA k + p.n + 32 + j by
      omega_using []]
    simp only [List.mem_singleton] at hr; subst hr
    have := (hd (p.n + 16) 4 (by omega_using [hn32])).symm (au + BitVec.ofNat 64 j) (by
      simp only [Region.Contains]
      rw [Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj, hn32])]
      omega_using [hj])
    rw [← Nat.add_assoc] at this
    exact this hc
  · rw [← hm₇]
    exact (f'.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp).trans
      (f.frame.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp)

theorem zero_xor8 (x : Byte) : (0 : Byte) ^^^ x = x := BitVec.zero_xor

/-- The type fields of the lanes `A`. -/
abbrev typeRs (n : Nat) (S : Addr) : List Region :=
  (List.range 4).map fun k => (⟨at' S (Layout.laneA k + n + 16), 4⟩ : Region)

/-- What the second loop of `leafBody` does: the private key value of the
index `idx`, if it is one of the leaves `C` to `C + 3` of the subtree,
XORed into the signature's at `AU`; the lanes' type `FORS_TREE`. -/
structure CapP (n : Nat) (S AU : Addr) (t t' : State) (C idx : Nat) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .r9 → g ≠ .r11 → t'.gpr g = t.gpr g
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  sk : ∀ j < n, t'.mem (AU + BitVec.ofNat 64 j) =
    if C ≤ idx ∧ idx < C + 4 then t.mem (at' S (Layout.laneA (idx - C) + n + 32 + j)) ^^^ t.mem (AU + BitVec.ofNat 64 j)
    else t.mem (AU + BitVec.ofNat 64 j)
  ty : ∀ k < 4, bytesAt t'.mem (at' S (Layout.laneA k + n + 16)) 4 = toByte 3 4
  frame : Frame (⟨AU, n⟩ :: typeRs n S) t.mem t'.mem

/-- The setup of the second loop of `leafBody`: the signature's value (frame 2's variable 1) in `rsi`,
the leaf in `r9`, lane 0 in `r11`. -/
theorem cap_init {S AU : Addr} {U2 J : Nat} {t : State} {Q : State → Prop} (hbx : t.gpr .rbx = S)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (h1 : t.mem.readW (at' S (Layout.oVar 2 1)) 64 = AU)
    (h2 : t.mem.readW (at' S (Layout.oVar 2 2)) 64 = BitVec.ofNat 64 U2)
    (h3 : t.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 J)
    (k : ∀ u, u.mem = t.mem → u.rd = t.rd → u.wr = t.wr → (∀ g, g ≠ .rsi → g ≠ .r9 → g ≠ .r11 → u.gpr g = t.gpr g) →
      u.gpr .rsi = AU → u.gpr .r9 = BitVec.ofNat 64 (U2 + J) → u.gpr .r11 = at' S (128 * 0) → Q u) :
    WP isa (.block [.mov .rsi (.mem (var 1)), .mov .r9 (.mem (var 2)), .alu .add .r9 (.mem (var 3)),
      .mov .r11 (.reg .rbx)]) t Q :=
  Proof.Sha3.X86_64.wp_movm (a := at' S (Layout.oVar 2 1)) (by rw [var, Proof.Sha3.X86_64.ea_at, hbx])
    (Levels.in_scr' hw (by rw [oVar2]; omega_using [])) fun t₁ u₁ => lanes_init (S := S) (U2 := U2) (J := J)
      (by rw [u₁.other _ (by decide), hbx]) (by rw [u₁.wr]; exact hw) (by rw [u₁.mem, h2]) (by rw [u₁.mem, h3])
      fun u hm hr hw' hg h9 h11 => k u (by rw [hm, u₁.mem]) (by rw [hr, u₁.rd]) (by rw [hw', u₁.wr])
        (fun g h h' h'' => by rw [hg _ h' h'', u₁.other _ h]) (by rw [hg _ (by decide) (by decide), u₁.gpr, h1]) h9 h11

theorem capB_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S AU : Addr} {U2 J idx : Nat} {t : State}
    (hbx : t.gpr .rbx = S) (h13 : t.gpr .r13 = BitVec.ofNat 64 idx) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (h1 : t.mem.readW (at' S (Layout.oVar 2 1)) 64 = AU)
    (h2 : t.mem.readW (at' S (Layout.oVar 2 2)) 64 = BitVec.ofNat 64 U2)
    (h3 : t.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 J) (hC : U2 + J + 4 < 2 ^ 32) (hU : (U2 + J) % 4 = 0)
    (hidx : idx < 2 ^ 32) (hout : ∀ w < p.n / 8, InRegions t.wr (AU + BitVec.ofNat 64 (8 * w)) 8)
    (hd : Region.Disjoint ⟨AU, p.n⟩ ⟨S, Layout.oSigTmp⟩) :
    WP isa (leafLanes [.mov .rsi (.mem (var 1))] (captureLane ⟨p.n, p.len⟩)) t
      fun t' => CapP p.n S AU t t' (U2 + J) idx := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hdl : ∀ k < 4, ∀ o l, o + l ≤ 128 → Region.Disjoint ⟨at' S (Layout.laneA k + o), l⟩ ⟨AU, p.n⟩ := by
    intro k hk o l hl
    exact (hd.sub_right (Offset.sub_base S (by rw [laneA_eq, show Layout.oSigTmp = 31648 from rfl]; omega_using [hk, hl]))).symm
  refine WP.seq (cap_init hbx hw h1 h2 h3 fun t₃ hm₃ hr₃ hw₃ hg₃' hsi h9 h11 => ?_)
  let P : Nat → State → Prop := fun c u =>
    (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .r9 → g ≠ .r11 → u.gpr g = t₃.gpr g) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧
    u.gpr .r11 = at' S (128 * c) ∧
    (∀ j < p.n, u.mem (AU + BitVec.ofNat 64 j) =
      if U2 + J ≤ idx ∧ idx < U2 + J + c then
        t.mem (at' S (Layout.laneA (idx - (U2 + J)) + p.n + 32 + j)) ^^^ t.mem (AU + BitVec.ofNat 64 j)
      else t.mem (AU + BitVec.ofNat 64 j)) ∧
    (∀ k < c, bytesAt u.mem (at' S (Layout.laneA k + p.n + 16)) 4 = toByte 3 4) ∧
    Frame (⟨AU, p.n⟩ :: typeRs p.n S) t.mem u.mem
  refine WP.mono (laneLoop_ok (I := P) hU hC ⟨fun _ _ _ _ _ => rfl, hr₃, hw₃, h11,
      fun j _ => by rw [ite_eq_right (by omega_using []), hm₃], fun _ h => absurd h (Nat.not_lt_zero _),
      hm₃ ▸ Frame.refl _ _⟩ h9
    (fun k v v' ⟨g, r, w, r11, sk, ty, fr⟩ m' r' w' g' => ⟨fun x h1 h2 h3 h4 => by rw [g' _ h1 h3, g _ h1 h2 h3 h4],
      by rw [r', r], by rw [w', w], by rw [g' _ (by decide) (by decide), r11], by rw [m']; exact sk,
      by rw [m']; exact ty, by rw [m']; exact fr⟩)
    fun c hc u ⟨g, r, w, r11, sk, ty, fr⟩ h9 => ?_) fun t' ⟨⟨g, r, w, _, sk, ty, fr⟩, _⟩ =>
      ⟨fun g' h1 h2 h3 h4 h5 => by rw [g _ h1 h2 h4 h5, hg₃' _ h3 h4 h5], r, w, sk, ty, fr⟩
  refine WP.block_append (WP.mono (capture_ok (S := S) (au := AU) hn hc r11 h9
    (by rw [g _ (by decide) (by decide) (by decide) (by decide), hg₃' _ (by decide) (by decide) (by decide), h13])
    (by rw [g _ (by decide) (by decide) (by decide) (by decide), hsi]) (by omega_using [hC, hc]) hidx (by rw [w]; exact hw)
    (fun w' hw' => by rw [w]; exact hout w' hw') (hdl c hc)) fun u₁ ⟨g', r', w', c', ty', f'⟩ =>
      Proof.Sha3.X86_64.wp_addi fun u' e => WP.block_nil ?_)
  refine ⟨⟨fun g'' h1 h2 h3 h4 => by rw [e.other _ h4, g' _ h1 h2, g _ h1 h2 h3 h4], by rw [e.rd, r', r], by rw [e.wr, w', w],
    by rw [e.gpr, g' _ (by decide) (by decide), r11, nextA_at], fun j hj => ?_, fun k hk => ?_, ?_⟩,
    by rw [e.other _ (by decide), g' _ (by decide) (by decide), h9]⟩
  · have hlane : u.mem (at' S (Layout.laneA c + p.n + 32 + j)) = t.mem (at' S (Layout.laneA c + p.n + 32 + j)) := by
      refine keepS fr fun r hr => ?_
      rw [show Layout.laneA c + p.n + 32 + j = Layout.laneA c + (p.n + 32 + j) by omega_using []]
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hdl c hc _ _ (by omega_using [hn32, hj])
      · simp only [typeRs, List.mem_map, List.mem_range] at hr
        obtain ⟨k, hk, rfl⟩ := hr
        exact dS S (by rw [laneA_eq, laneA_eq]; omega_using [hn32, hj]) (by rw [laneA_eq]; omega_using [hn32, hj, hc])
          (by rw [laneA_eq]; omega_using [hn32, hk])
    rw [e.mem, c' j hj, sk j hj, hlane]
    by_cases e : U2 + J + c = idx
    · rw [ite_eq_left e, ite_eq_right (by omega_using [e]), ite_eq_left (by omega_using [e, hc]),
        show idx - (U2 + J) = c by omega_using [e]]
    · rw [ite_eq_right e, zero_xor8]
      by_cases e' : U2 + J ≤ idx ∧ idx < U2 + J + c
      · rw [ite_eq_left e', ite_eq_left (by omega_using [e'])]
      · rw [ite_eq_right e', ite_eq_right (by omega_using [e', e])]
  · rw [e.mem]
    by_cases e : k = c
    · subst e; exact ty'
    · rw [← ty k (by omega_using [hk, e])]
      refine keepSB f' (fun r hr => ?_) (by decide)
      rw [show Layout.laneA k + p.n + 16 = Layout.laneA k + (p.n + 16) by omega_using []]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdl k (by omega_using [hk, hc]) _ _ (by omega_using [hn32])
      · rw [show Layout.laneA c + p.n + 16 = Layout.laneA c + (p.n + 16) by omega_using []]
        exact lane_disj (by omega_using [hk, hc]) hc e (by omega_using [hn32]) (by omega_using [hn32]) S
  · rw [e.mem]
    exact fr.trans (f'.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))

/-! ## The leaves to the nodes -/

/-- What `leafOut` does: the four outputs to the nodes `J`
to `J + 3`, `J + 4` to variable 3, compared with `P`. -/
structure OutP (n : Nat) (S : Addr) (t t' : State) (J P : Nat) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r9 → g ≠ .r11 → t'.gpr g = t.gpr g
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  out : ∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (J + k) * n)) n = bytesAt t.mem (at' S (Layout.laneA k + n + 32)) n
  v3 : t'.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 (J + 4)
  cf : t'.cf = some (decide (J + 4 < P))
  frame : Frame [⟨at' S (Layout.oN + J * n), 4 * n⟩, ⟨at' S (Layout.oVar 2 3), 8⟩] t.mem t'.mem

/-- `leafOut`'s setup: the nodes `J` in `rdx`, `J` in `r9`, lane 0 in `r11`. -/
theorem out_init {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) {S : Addr} {J : Nat} {t : State} {Q : State → Prop}
    (hbx : t.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (h3 : t.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 J)
    (k : ∀ u, u.mem = t.mem → u.rd = t.rd → u.wr = t.wr →
      (∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .r9 → g ≠ .r11 → u.gpr g = t.gpr g) →
      u.gpr .rdx = at' S (J * n) → u.gpr .r9 = BitVec.ofNat 64 J → u.gpr .r11 = S → Q u) :
    WP isa (.block (([.mov .rdx (.mem (var 3))] : List Instr) ++ Impl.SlhDsa.X86_64.Wots.mulN n .rdx .rcx ++
      ([.alu .add .rdx (.reg .rbx), .mov .r9 (.mem (var 3)), .mov .r11 (.reg .rbx)] : List Instr))) t Q := by
  have hv3 : Layout.oVar 2 3 = 2728 := rfl
  simp only [List.cons_append, List.nil_append]
  refine Proof.Sha3.X86_64.wp_movm (a := at' S (Layout.oVar 2 3)) (by rw [var, Proof.Sha3.X86_64.ea_at, hbx])
    (Levels.in_scr' hw (by rw [hv3]; omega_using [])) fun t₁ u₁ =>
    Levels.mulN_ok hn (by decide) fun t₂ h₂ g₂ m₂ r₂ w₂ => Levels.wp_add fun t₃ u₃ => ?_
  have hg₃ : ∀ g, g ≠ .rdx → g ≠ .rcx → t₃.gpr g = t.gpr g := fun g h h' => by
    rw [u₃.other _ h, g₂ _ h h', u₁.other _ h]
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, m₂, u₁.mem]
  have hr₃ : t₃.rd = t.rd := by rw [u₃.rd, r₂, u₁.rd]
  have hw₃ : t₃.wr = t.wr := by rw [u₃.wr, w₂, u₁.wr]
  have hdx : t₃.gpr .rdx = at' S (J * n) := by
    rw [u₃.gpr, h₂, u₁.gpr, g₂ _ (by decide) (by decide), u₁.other _ (by decide), hbx, h3, BitVec.ofNat_mul_ofNat,
      BitVec.add_comm]
  refine Proof.Sha3.X86_64.wp_movm (a := at' S (Layout.oVar 2 3))
    (by rw [var, Proof.Sha3.X86_64.ea_at, hg₃ _ (by decide) (by decide), hbx])
    (by rw [hr₃, hw₃]; exact Levels.in_scr' hw (by rw [hv3]; omega_using [])) fun t₄ u₄ =>
    Proof.Sha3.X86_64.wp_mov fun t₅ u₅ => WP.block_nil ?_
  exact k t₅ (by rw [u₅.mem, u₄.mem, hm₃]) (by rw [u₅.rd, u₄.rd, hr₃]) (by rw [u₅.wr, u₄.wr, hw₃])
    (fun g h1 h2 h3 h4 => by rw [u₅.other _ h4, u₄.other _ h3, hg₃ _ h2 h1])
    (by rw [u₅.other _ (by decide), u₄.other _ (by decide), hdx]) (by rw [u₅.other _ (by decide), u₄.gpr, hm₃, h3])
    (by rw [u₅.gpr, u₄.other _ (by decide), hg₃ _ (by decide) (by decide), hbx])

theorem out_ok {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) {S : Addr} {J a : Nat} {t : State}
    (hbx : t.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (h3 : t.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 J) (hJ4 : J % 4 = 0)
    (hJ : (J + 4) * p.n ≤ 32 * Layout.nodeSlots) (hP : 2 ^ s a < 2 ^ 31) :
    WP isa (leafOut ⟨p.n, p.len⟩ a) t fun t' => OutP p.n S t t' J (2 ^ s a) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have eN : Layout.oN = 12640 := rfl
  have eNS : Layout.nodeSlots = 520 := rfl
  have hv3 : Layout.oVar 2 3 = 2728 := rfl
  have hJn4 : (J + 4) * p.n = J * p.n + 4 * p.n := Nat.add_mul _ _ _
  have hJn : J < 2 ^ 16 := by
    have : J + 4 ≤ (J + 4) * p.n := Nat.le_mul_of_pos_right _ (by omega_using [hn]); omega_using [this, hJ, eNS]
  refine WP.seq (out_init hn hbx hw h3 fun t₅ hm₅ hr₅ hw₅ hg₅ hdx h9 h11 => WP.seq (WP.mono (copyOut_ok hn (S := S)
    (a := J * p.n) (d := Layout.oN) (Nat.add_comm _ _) hJ4 (by omega_using [hJn]) h9 hdx h11 (by rw [hw₅]; exact hw)
    (by omega_using [eN]) (by omega_using [eN, eNS, hJ, hJn4])) fun u ⟨g, r, w, h9, o, fr⟩ => ?_))
  rw [hm₅] at o fr
  -- the next leaf
  have g' : ∀ x, x ≠ .rax → x ≠ .rcx → x ≠ .rdx → x ≠ .r9 → x ≠ .r11 → u.gpr x = t.gpr x := fun x h1 h2 h3 h4 h5 => by
    rw [g _ h1 h3 h4 h5, hg₅ _ h2 h3 h4 h5]
  have hw' : u.wr = t.wr := by rw [w, hw₅]
  refine Proof.Sha3.X86_64.wp_store (a := at' S (Layout.oVar 2 3))
    (by rw [var, Proof.Sha3.X86_64.ea_at, g' _ (by decide) (by decide) (by decide) (by decide) (by decide), hbx])
    (by rw [hw']; exact Levels.in_scr hw (by rw [hv3]; omega_using [])) fun v₃ g₃ m₃ r₃ w₃ => ?_
  refine wp_cmpiC fun t' g'' m' r' w' _ cf' => WP.block_nil ?_
  refine ⟨fun x h1 h2 h3 h4 h5 => by rw [g'', g₃, g' _ h1 h2 h3 h4 h5], by rw [r', r₃, r, hr₅],
    by rw [w', w₃, hw'], fun k hk => ?_, ?_, ?_, ?_⟩
  · have hkn : (J + k) * p.n = J * p.n + p.n * k := by rw [Nat.add_mul, Nat.mul_comm k]
    have hk3 := Nat.mul_le_mul_left p.n (show k ≤ 3 by omega_using [hk])
    rw [m', m₃, keepSB ((Frame.refl [⟨at' S (Layout.oVar 2 3), 8⟩] _).writeW (List.mem_singleton_self _) _
      (Region.contains_self _ _)) (fun r hr => ?_) (by omega_using [hn32])]
    · refine bytesAt_ext fun i hi => ?_
      rw [Levels.add_add, Levels.add_add, hkn, ← Nat.add_assoc]
      exact o k hk i hi
    · simp only [List.mem_singleton] at hr; subst hr
      exact dS S (.inr (by rw [hv3]; omega_using [eN])) (by omega_using [eN, hJ, eNS, hJn4, hkn, hk3])
        (by rw [hv3]; omega_using [])
  · rw [m', m₃, Mem.readW_writeW_self64, h9]
  · rw [cf', g₃, h9, Levels.sx_ofNat hP, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hJn]), Nat.mod_eq_of_lt (by omega_using [hP])]
  · rw [m', m₃]
    have hrs : ∀ r ∈ [(⟨at' S (Layout.oN + J * p.n), 4 * p.n⟩ : Region)],
        r ∈ [(⟨at' S (Layout.oN + J * p.n), 4 * p.n⟩ : Region), ⟨at' S (Layout.oVar 2 3), 8⟩] := fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
    exact (fr.mono hrs).writeW (r := ⟨at' S (Layout.oVar 2 3), 8⟩) (by simp) _ (Region.contains_self _ _)

/-! ## What the code leaves of `scratch` -/

/-- The bytes of `Env`: the round constants, and each lane's `PK.seed` and `a16`. -/
def EnvB (n q : Nat) : Prop :=
  (1600 ≤ q ∧ q < 2368) ∨ (3296 ≤ q ∧ q < 3808 ∧ (q - 3296) % 128 < n + 16) ∨
    (3808 ≤ q ∧ q < 12640 ∧ (q - 3808) % 2208 < n + 16)

/-- `Env` in a memory that agrees on its bytes. -/
theorem env_bytes {p : Params} (hn32 : p.n ≤ 32) {m m' : Mem} {S : Addr} {pk a : List Byte} (hE : Env p m S pk a)
    (h : ∀ q, EnvB p.n q → m' (at' S q) = m (at' S q)) : Env p m' S pk a := by
  have hb : ∀ o l, (∀ i < l, EnvB p.n (o + i)) → bytesAt m' (at' S o) l = bytesAt m (at' S o) l := fun o l hl =>
    bytesAt_ext fun i hi => by rw [Levels.add_add]; exact h _ (hl i hi)
  refine ⟨(famOf p).tab_words hE.rc fun r hr k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · exact Mem.readW_congr fun i hi => by
      rw [Levels.add_add]
      exact h _ (.inl (by omega_using [hr, hk, hi]))
  · rw [hb _ _ fun i hi => .inr (.inl (by rw [laneA_eq]; omega_using [hk, hi, hn32]))]; exact hE.seedA k hk
  · rw [hb _ _ fun i hi => .inr (.inr (by
      rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_using [hk, hi, hn32]))]; exact hE.seedB k hk
  · rw [hb _ _ fun i hi => .inr (.inl (by rw [laneA_eq]; omega_using [hk, hi, hn32]))]; exact hE.adrsA k hk
  · rw [hb _ _ fun i hi => .inr (.inr (by
      rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_using [hk, hi, hn32]))]; exact hE.adrsB k hk

/-- `SK.seed` in a memory that agrees on its bytes. -/
theorem sk_bytes {p : Params} {m m' : Mem} {S : Addr} {sk : List Byte} (hs : SkAt p m S sk)
    (h : ∀ q, 3168 ≤ q → q < 3168 + p.n → m' (at' S q) = m (at' S q)) : SkAt p m' S sk := by
  unfold SkAt at hs ⊢
  rw [← hs]
  exact bytesAt_ext fun i hi => by
    rw [Levels.add_add, show Layout.oSkSeed = 3168 from rfl]
    exact h _ (by omega_using []) (by omega_using [hi])

/-- A byte below `oSigTmp` outside a region of `scratch`, of a region outside it below `oSigTmp`. -/
theorem dq (S : Addr) {q o l : Nat} (hq : q < 31648) (h : q < o ∨ o + l ≤ q) (hl : o + l ≤ 2 ^ 16) :
    Region.Disjoint ⟨at' S q, 1⟩ ⟨at' S o, l⟩ :=
  dS S (by omega_using [h]) (by omega_using [hq]) hl

theorem dqlow {S : Addr} {X : Region} (h : X.Disjoint ⟨S, Layout.oSigTmp⟩) {q : Nat} (hq : q < 31648) :
    Region.Disjoint ⟨at' S q, 1⟩ X :=
  (h.sub_right (Offset.sub_base S (by rw [show Layout.oSigTmp = 31648 from rfl]; omega_using [hq]))).symm

/-- What four leaves leave. -/
abbrev leafW (n : Nat) (S AU : Addr) (J : Nat) (sp : Addr) (stack : Nat) : List Region :=
  [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, ⟨at' S (Layout.oVar 2 3), 8⟩, ⟨at' S (Layout.oN + J * n), 4 * n⟩, ⟨AU, n⟩,
    below sp stack] ++ laneRs n S

/-- A part of `scratch` below `oSigTmp` outside such a list of regions. -/
theorem dW {n : Nat} (hn32 : n ≤ 32) {S AU sp : Addr} {stack A B C D o l : Nat}
    (hAU : Region.Disjoint ⟨AU, n⟩ ⟨S, Layout.oSigTmp⟩) (hst : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
    (hl : o + l ≤ 31648) (h₀ : 1600 ≤ o) (h₁ : o + l ≤ 2368 ∨ 2400 ≤ o) (h₂ : o + l ≤ A ∨ A + B ≤ o)
    (h₃ : o + l ≤ C ∨ C + D ≤ o) (hB : A + B ≤ 2 ^ 16) (hD : C + D ≤ 2 ^ 16)
    (h₄ : ∀ k < 4, o + l ≤ Layout.laneA k + n + 16 ∨ Layout.laneA k + n + 32 + n ≤ o) :
    ∀ r ∈ [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, ⟨at' S A, B⟩, ⟨at' S C, D⟩, ⟨AU, n⟩, below sp stack] ++ laneRs n S,
      Region.Disjoint ⟨at' S o, l⟩ r := by
  intro r hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, laneRs, List.mem_map, List.mem_range] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩
  · exact Offset.disjoint_base S h₀ (by omega_using [hl])
  · exact dS S (by omega_using [h₁]) (by omega_using [hl]) (by decide)
  · exact dS S h₂ (by omega_using [hl]) hB
  · exact dS S h₃ (by omega_using [hl]) hD
  · exact (hAU.sub_right (Offset.sub_base S (by rw [show Layout.oSigTmp = 31648 from rfl]; exact hl))).symm
  · exact (hst.sub_right (Levels.sub_scr S (by omega_using [hl]))).symm
  · exact dS S (by have := h₄ k hk; omega_using [this]) (by omega_using [hl])
      (by rw [laneA_eq]; omega_using [hk, hn32])

/-- What `leafBody` does: four leaves `V4 + U2 + J` to that plus 3 (`V4` the
first of the tree, `U2` of the subtree, `J` in it), their nodes; the private
key value of the tree's index `idx` XORed into the signature at `AU` if it is
one of them; the next leaf `J + 4`, compared with `P`. -/
structure LeafP (p : Params) (S AU : Addr) (stack : Nat) (pkSeed a16 skSeed : List Byte) (kp V4 U2 J idx P : Nat)
    (t t' : State) : Prop where
  cs : ∀ r ∈ calleeSaved, t'.gpr r = t.gpr r
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  mx : t'.mxcsr.extractLsb' 6 10 = t.mxcsr.extractLsb' 6 10
  v3 : t'.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 (J + 4)
  cf : t'.cf = some (decide (J + 4 < P))
  nodes : ∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (J + k) * p.n)) p.n =
    F p pkSeed (fld a16 3 kp 0 (V4 + U2 + J + k)) (prf p pkSeed skSeed (fld a16 6 kp 0 (V4 + U2 + J + k)))
  sk : ∀ j < p.n, t'.mem (AU + BitVec.ofNat 64 j) =
    if U2 + J ≤ idx ∧ idx < U2 + J + 4 then
      (prf p pkSeed skSeed (fld a16 6 kp 0 (V4 + idx))).getD j 0 ^^^ t.mem (AU + BitVec.ofNat 64 j)
    else t.mem (AU + BitVec.ofNat 64 j)
  frame : Frame (leafW p.n S AU J (t.gpr .rsp) stack) t.mem t'.mem

theorem mulN_nm (n : Nat) (r t : Reg) :
    (Impl.SlhDsa.X86_64.Wots.mulN n r t).all (fun i => !loadsMxcsr i) = true := by
  unfold Impl.SlhDsa.X86_64.Wots.mulN; split <;> rfl

theorem copyWords_nm (t : Reg) (d₂ : Nat) (s : Reg) (d₁ w : Nat) :
    (copyWords t d₂ s d₁ w).all (fun i => !loadsMxcsr i) = true := by
  simp [copyWords, List.all_flatMap, loadsMxcsr]

theorem nmA (L : Layout) : (leafLanes [] (skLane L)).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp only [Code.allInstrs_eq, leafLanes, skLane, instrs, Impl.SlhDsa.X86_64.Wots.laneLoop, List.all_append, copyWords_nm,
    setField, setFieldR]
  rfl

theorem nmB (L : Layout) : (leafLanes [.mov .rsi (.mem (var 1))] (captureLane L)).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp only [Code.allInstrs_eq, leafLanes, captureLane, instrs, Impl.SlhDsa.X86_64.Wots.laneLoop, List.all_append,
    List.all_flatMap, setField, Impl.SlhDsa.X86_64.Wots.nextA]
  simp [loadsMxcsr]

theorem nmC (L : Layout) (a : Nat) : (leafOut L a).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp only [Code.allInstrs_eq, leafOut, instrs, Impl.SlhDsa.X86_64.Wots.laneLoop, List.all_append, mulN_nm, copyWords_nm]
  rfl

/-! ## Four leaves -/

theorem prf_fam {p : Params} (hf : FamOk p) {pk : List Byte} (sk : List Byte) {a : Adrs} (hpk : pk.length = p.n)
    (ha : a.length = 32) : prf p pk sk a = (famOf p).th pk (pk ++ a ++ sk) p.n :=
  (hf.tw.prf pk a sk hpk ha).symm

theorem F_fam {p : Params} (hf : FamOk p) {pk : List Byte} {a : Adrs} (M : List Byte) (hpk : pk.length = p.n)
    (ha : a.length = 32) : F p pk a M = (famOf p).th pk (pk ++ a ++ M) p.n :=
  (hf.tw.F pk a M hpk ha).symm

/-- A lane of `A`: `PK.seed ‖ a16 ‖` its fields `‖` its message. -/
theorem lane_bytes {p : Params} {m : Mem} {S : Addr} {pk a16 F16 M : List Byte} {k L : Nat}
    (hE : Env p m S pk a16) (hk : k < 4) (hf : bytesAt m (at' S (Layout.laneA k + p.n + 16)) 16 = F16)
    (hm : bytesAt m (at' S (Layout.laneA k + p.n + 32)) L = M) :
    bytesAt m (at' S (Layout.laneA k)) (p.n + 32 + L) = pk ++ (a16 ++ F16) ++ M := by
  rw [show p.n + 32 + L = p.n + (16 + (16 + L)) by omega_using [], bytesAt_split, bytesAt_split, bytesAt_split,
    show Layout.laneA k + p.n + 16 + 16 = Layout.laneA k + p.n + 32 by omega_using [], hE.seedA k hk, hE.adrsA k hk,
    hf, hm, List.append_assoc, List.append_assoc]

/-- The bytes of `16` from their first 4 and last 12. -/
theorem bytes16 (m : Mem) (S : Addr) (o : Nat) :
    bytesAt m (at' S o) 16 = bytesAt m (at' S o) 4 ++ bytesAt m (at' S (o + 4)) 12 := bytesAt_split m S o 4 12

theorem leaf_ok {p : Params} (T : Thash4Impl p.family p.n) (name : String) (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32)
    (hf : FamOk p) {stack : Nat} (hst : T.stack + 8 ≤ stack) (hs63 : stack < 2 ^ 63) {S AU : Addr}
    {KP : BitVec 64} {V4 U2 J idx : Nat} {pkSeed a16 skSeed : List Byte} {t : State}
    (hbx : t.gpr .rbx = S) (h12 : t.gpr .r12 = KP) (hKP : KP.toNat < 2 ^ 32)
    (h13 : t.gpr .r13 = BitVec.ofNat 64 idx) (hidx : idx < 2 ^ 32)
    (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr) (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64)
    (hstk : (below (t.gpr .rsp) stack).Disjoint ⟨S, 2 ^ 16⟩)
    (hE : Env p t.mem S pkSeed a16) (hsk : SkAt p t.mem S skSeed)
    (h1 : t.mem.readW (at' S (Layout.oVar 2 1)) 64 = AU)
    (h2 : t.mem.readW (at' S (Layout.oVar 2 2)) 64 = BitVec.ofNat 64 U2)
    (h3 : t.mem.readW (at' S (Layout.oVar 2 3)) 64 = BitVec.ofNat 64 J)
    (h4 : t.mem.readW (at' S (Layout.oVar 2 4)) 64 = BitVec.ofNat 64 V4)
    (hX : V4 + U2 + J + 4 < 2 ^ 32) (hU4 : U2 % 4 = 0) (hJ4 : J % 4 = 0) (hJ : (J + 4) * p.n ≤ 32 * Layout.nodeSlots)
    (hout : ∀ w < p.n / 8, InRegions t.wr (AU + BitVec.ofNat 64 (8 * w)) 8)
    (hd : Region.Disjoint ⟨AU, p.n⟩ ⟨S, Layout.oSigTmp⟩) (hAs : Region.Disjoint ⟨AU, p.n⟩ (below (t.gpr .rsp) stack)) :
    WP isa (leafBody ⟨p.n, p.len⟩ p.a name T.code) t
      (LeafP p S AU stack pkSeed a16 skSeed KP.toNat V4 U2 J idx (2 ^ s p.a) t) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hn8 : p.n % 8 = 0 := by omega_using [hn]
  have hs9 : s p.a ≤ 9 := Nat.min_le_right _ _
  have hP : 2 ^ s p.a < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) (by omega_using [hs9])
  have hv : ∀ i, Layout.oVar 2 i = 2704 + 8 * i := fun _ => rfl
  have eT : Layout.oSigTmp = 31648 := rfl
  have eN : Layout.oN = 12640 := rfl
  have eNS : Layout.nodeSlots = 520 := rfl
  -- bytes of `scratch` below the lanes `B`, outside the lanes' fields and messages
  have dRs : ∀ q, q < 31648 → (∀ k < 4, q < Layout.laneA k + p.n + 16 ∨ Layout.laneA k + p.n + 32 + p.n ≤ q) →
      ∀ r ∈ laneRs p.n S, Region.Disjoint ⟨at' S q, 1⟩ r := fun q hq h r hr => by
    simp only [laneRs, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact dq S hq (by have := h k hk; omega_using [this]) (by rw [laneA_eq]; omega_using [hk, hn32])
  have dTy : ∀ q, q < 31648 → (∀ k < 4, q < Layout.laneA k + p.n + 16 ∨ Layout.laneA k + p.n + 20 ≤ q) →
      ∀ r ∈ typeRs p.n S, Region.Disjoint ⟨at' S q, 1⟩ r := fun q hq h r hr => by
    simp only [typeRs, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact dq S hq (by have := h k hk; omega_using [this]) (by rw [laneA_eq]; omega_using [hk, hn32])
  -- the regions of a call of `thash4` on the lanes `A`
  have dT4 : ∀ (sp : Addr) (q : Nat), q < 31648 → (below sp stack).Disjoint ⟨S, 2 ^ 16⟩ →
      1600 ≤ q ∧ (q < 2368 ∨ 2400 ≤ q) →
      (∀ k < 4, q < Layout.laneA k + p.n + 32 ∨ Layout.laneA k + p.n + 32 + p.n ≤ q) →
      ∀ r ∈ (List.range 4).map (fun k => (⟨at' S (laneAt Layout.oA Layout.strideA k + p.n + 32), p.n⟩ : Region)) ++
        [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, below sp stack], Region.Disjoint ⟨at' S q, 1⟩ r := by
    intro sp q hq hsp h2400 h r hr
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · have := h k hk
      rw [laneA_eq] at this
      exact dq S hq (by simp only [laneAt, Layout.oA, Layout.strideA]; omega_using [this]) (by
        simp only [laneAt, Layout.oA, Layout.strideA]; omega_using [hk, hn32])
    · exact Offset.disjoint_base S (by omega_using [h2400]) (by omega_using [hq])
    · exact dq S hq (by omega_using [h2400]) (by decide)
    · exact (hsp.sub_right (Levels.sub_scr S (by omega_using [hq]))).symm
  have ha16 : a16.length = 16 := by rw [← hE.adrsA 0 (by decide)]; simp [bytesAt]
  unfold leafBody
  -- the lanes for the private key values
  refine WP.seq (WP.mono_mx (nmA ⟨p.n, p.len⟩)
    (lanesA_ok hn hbx h12 hKP hw h4 h2 h3 hX (by omega_using [hU4, hJ4])) fun t₁ A mx₁ => ?_)
  have hb₁ : t₁.gpr .rbx = S := by rw [A.gpr _ (by decide) (by decide) (by decide) (by decide), hbx]
  have hsp₁ : t₁.gpr .rsp = t.gpr .rsp := A.gpr _ (by decide) (by decide) (by decide) (by decide)
  have hw₁ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₁.wr := by rw [A.wr]; exact hw
  have kA : ∀ q, q < 31648 → (∀ k < 4, q < Layout.laneA k + p.n + 16 ∨ Layout.laneA k + p.n + 32 + p.n ≤ q) →
      t₁.mem (at' S q) = t.mem (at' S q) := fun q hq h => keepS A.frame (dRs q hq h)
  have hE₁ : Env p t₁.mem S pkSeed a16 := env_bytes hn32 hE fun q hq => kA q (by simp only [EnvB] at hq; omega_using [hq])
    fun k hk => by simp only [EnvB] at hq; rw [laneA_eq]; omega_using [hq, hk, hn32]
  -- the private key values
  refine WP.seq (WP.mono (t4g_ok T name hn hst hs63 (o := Layout.oA) (st := Layout.strideA) (len := 2 * p.n + 32)
    (.inl ⟨rfl, rfl⟩) (by omega_using []) (by omega_using [hn8]) (by simp only [Layout.strideA]; omega_using [hn32])
    hb₁ hw₁ hS (by rw [hsp₁]; exact hstk) hE₁.rc hf.lenF) fun t₂ C₁ => ?_)
  have hb₂ : t₂.gpr .rbx = S := by rw [C₁.cs _ (by simp [calleeSaved]), hb₁]
  have hsp₂ : t₂.gpr .rsp = t.gpr .rsp := by rw [C₁.cs _ (by simp [calleeSaved]), hsp₁]
  have hw₂ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₂.wr := by rw [C₁.wr]; exact hw₁
  have k₁ : ∀ q, q < 31648 → 1600 ≤ q ∧ (q < 2368 ∨ 2400 ≤ q) → (∀ k < 4, q < Layout.laneA k + p.n + 32 ∨ Layout.laneA k + p.n + 32 + p.n ≤ q) →
      t₂.mem (at' S q) = t₁.mem (at' S q) := fun q hq h₀ h =>
    keepS C₁.frame (dT4 _ q hq (by rw [hsp₁]; exact hstk) h₀ h)
  have hvar : ∀ i, i < 9 → ∀ u : State, (∀ q, 2704 ≤ q → q < 2776 → u.mem (at' S q) = t.mem (at' S q)) →
      u.mem.readW (at' S (Layout.oVar 2 i)) 64 = t.mem.readW (at' S (Layout.oVar 2 i)) 64 := fun i hi u h =>
    Mem.readW_congr fun j hj => by rw [Levels.add_add, hv]; exact h _ (by omega_using []) (by omega_using [hi, hj])
  have hv₂ : ∀ q, 2704 ≤ q → q < 2776 → t₂.mem (at' S q) = t.mem (at' S q) := fun q h₁ h₂ => by
    rw [k₁ q (by omega_using [h₂]) (by omega_using [h₁]) fun k hk => .inl (by rw [laneA_eq]; omega_using [h₂]),
      kA q (by omega_using [h₂]) fun k hk => .inl (by rw [laneA_eq]; omega_using [h₂])]
  have hA₂ : ∀ j < p.n, t₂.mem (AU + BitVec.ofNat 64 j) = t.mem (AU + BitVec.ofNat 64 j) := fun j hj => by
    have e₁ := C₁.frame.bytes (R := ⟨AU, p.n⟩) (fun r hr => by
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
      · exact hd.sub_right (Offset.sub_base S (by simp only [laneAt, Layout.oA, Layout.strideA]; omega_using [hk, hn32, eT]))
      · exact hd.sub_right (Region.sub_prefix (by omega_using [eT]))
      · exact hd.sub_right (Offset.sub_base S (by omega_using [eT]))
      · rw [hsp₁]; exact hAs) (show p.n ≤ 2 ^ 64 by omega_using [hn32]) hj
    have e₀ := A.frame.bytes (R := ⟨AU, p.n⟩) (fun r hr => by
      simp only [laneRs, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact hd.sub_right (Offset.sub_base S (by rw [laneA_eq]; omega_using [hk, hn32, eT]))) (show p.n ≤ 2 ^ 64 by omega_using [hn32]) hj
    rw [e₁, e₀]
  -- the capture, and the lanes for the leaves
  refine WP.seq (WP.mono_mx (nmB ⟨p.n, p.len⟩)
    (capB_ok (U2 := U2) (J := J) hn hb₂ (by rw [C₁.cs _ (by simp [calleeSaved]), A.gpr _ (by decide) (by decide) (by decide) (by decide), h13])
      hw₂ (by rw [hvar 1 (by decide) _ hv₂, h1]) (by rw [hvar 2 (by decide) _ hv₂, h2])
      (by rw [hvar 3 (by decide) _ hv₂, h3]) (by omega_using [hX]) (by omega_using [hU4, hJ4]) hidx
      (fun w hw' => by rw [C₁.wr, A.wr]; exact hout w hw') hd) fun t₃ B mx₃ => ?_)
  have hb₃ : t₃.gpr .rbx = S := by rw [B.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide), hb₂]
  have hsp₃ : t₃.gpr .rsp = t.gpr .rsp := by rw [B.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide), hsp₂]
  have hw₃ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₃.wr := by rw [B.wr]; exact hw₂
  have kB : ∀ q, q < 31648 → (∀ k < 4, q < Layout.laneA k + p.n + 16 ∨ Layout.laneA k + p.n + 20 ≤ q) →
      t₃.mem (at' S q) = t₂.mem (at' S q) := fun q hq h => keepS B.frame fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact dqlow hd hq
    · exact dTy q hq h r hr
  have hE₂ : Env p t₂.mem S pkSeed a16 := env_bytes hn32 hE₁ fun q hq => k₁ q
    (by simp only [EnvB] at hq; omega_using [hq]) (by simp only [EnvB] at hq; omega_using [hq])
    fun k hk => by simp only [EnvB] at hq; rw [laneA_eq]; omega_using [hq, hk, hn32]
  have hE₃ : Env p t₃.mem S pkSeed a16 := env_bytes hn32 hE₂ fun q hq => kB q
    (by simp only [EnvB] at hq; omega_using [hq])
    fun k hk => by simp only [EnvB] at hq; rw [laneA_eq]; omega_using [hq, hk, hn32]
  -- the leaves
  refine WP.seq (WP.mono (t4g_ok T name hn hst hs63 (o := Layout.oA) (st := Layout.strideA) (len := 2 * p.n + 32)
    (.inl ⟨rfl, rfl⟩) (by omega_using []) (by omega_using [hn8]) (by simp only [Layout.strideA]; omega_using [hn32])
    hb₃ hw₃ hS (by rw [hsp₃]; exact hstk) hE₃.rc hf.lenF) fun t₄ C₂ => ?_)
  have hb₄ : t₄.gpr .rbx = S := by rw [C₂.cs _ (by simp [calleeSaved]), hb₃]
  have hw₄ : (⟨S, 2 ^ 16⟩ : Region) ∈ t₄.wr := by rw [C₂.wr]; exact hw₃
  have k₂ : ∀ q, q < 31648 → 1600 ≤ q ∧ (q < 2368 ∨ 2400 ≤ q) →
      (∀ k < 4, q < Layout.laneA k + p.n + 32 ∨ Layout.laneA k + p.n + 32 + p.n ≤ q) →
      t₄.mem (at' S q) = t₃.mem (at' S q) := fun q hq h₀ h =>
    keepS C₂.frame (dT4 _ q hq (by rw [hsp₃]; exact hstk) h₀ h)
  have hv₄ : ∀ q, 2704 ≤ q → q < 2776 → t₄.mem (at' S q) = t.mem (at' S q) := fun q h₁ h₂ => by
    rw [k₂ q (by omega_using [h₂]) (by omega_using [h₁]) fun k hk => .inl (by rw [laneA_eq]; omega_using [h₂]),
      kB q (by omega_using [h₂]) (fun k hk => .inl (by rw [laneA_eq]; omega_using [h₂])), hv₂ q h₁ h₂]
  -- the leaves to the nodes
  refine WP.mono_mx (nmC ⟨p.n, p.len⟩ p.a)
    (out_ok (J := J) (a := p.a) hn hb₄ hw₄ (by rw [hvar 3 (by decide) _ hv₄, h3]) hJ4 hJ hP) fun t₅ O mx₅ => ?_
  -- the messages of the lanes, and what the hashes give
  have hX4 : ∀ k < 4, V4 + U2 + J + k < 2 ^ 32 := fun k hk => by omega_using [hX, hk]
  have hm₁ : ∀ k < 4, bytesAt t₁.mem (at' S (Layout.laneA k)) (2 * p.n + 32) =
      pkSeed ++ fld a16 6 KP.toNat 0 (V4 + U2 + J + k) ++ skSeed := fun k hk => by
    rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega_using [], lane_bytes hE₁ hk (A.fields k hk) (A.msg k hk)]
    rw [hsk]; rfl
  have ho₁ : ∀ k < 4, bytesAt t₂.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
      prf p pkSeed skSeed (fld a16 6 KP.toNat 0 (V4 + U2 + J + k)) := fun k hk => by
    rw [prf_fam hf _ hE.pk_length (fld_length hE.a16_length _ _ _ _), ← hm₁ k hk]; exact C₁.out k hk
  have hf₃ : ∀ k < 4, bytesAt t₃.mem (at' S (Layout.laneA k + p.n + 16)) 16 =
      toByte 3 4 ++ (toByte KP.toNat 4 ++ (toByte 0 4 ++ toByte (V4 + U2 + J + k) 4)) := fun k hk => by
    have hl := Nat.mul_le_mul_left 128 (show k ≤ 3 by omega_using [hk])
    have e₁ := A.fields k hk
    rw [bytes16] at e₁ ⊢
    rw [B.ty k hk]
    congr 1
    have e₂ : bytesAt t₁.mem (at' S (Layout.laneA k + p.n + 16 + 4)) 12 =
        toByte KP.toNat 4 ++ (toByte 0 4 ++ toByte (V4 + U2 + J + k) 4) :=
      (List.append_inj e₁ (by simp [bytesAt, toByte])).2
    rw [← e₂]
    refine bytesAt_ext fun i hi => ?_
    rw [Levels.add_add, kB _ (by rw [laneA_eq]; omega_using [hk, hi, hn32]) fun k' hk' => by
        rw [laneA_eq, laneA_eq]; omega_using [hk, hk', hi, hn32],
      k₁ _ (by rw [laneA_eq]; omega_using [hk, hi, hn32]) (by rw [laneA_eq]; omega_using [hk, hi, hn32]) fun k' hk' => by
        rw [laneA_eq, laneA_eq]; omega_using [hk, hk', hi, hn32]]
  have hm₃ : ∀ k < 4, bytesAt t₃.mem (at' S (Layout.laneA k)) (2 * p.n + 32) =
      pkSeed ++ fld a16 3 KP.toNat 0 (V4 + U2 + J + k) ++
        prf p pkSeed skSeed (fld a16 6 KP.toNat 0 (V4 + U2 + J + k)) := fun k hk => by
    rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega_using [], lane_bytes hE₃ hk (hf₃ k hk) (L := p.n)
      (M := prf p pkSeed skSeed (fld a16 6 KP.toNat 0 (V4 + U2 + J + k))) (by
        rw [← ho₁ k hk]
        refine bytesAt_ext fun i hi => ?_
        rw [Levels.add_add]
        exact kB _ (by rw [laneA_eq]; omega_using [hk, hi, hn32]) fun k' hk' => by
          rw [laneA_eq, laneA_eq]; omega_using [hk, hk', hi, hn32])]
    rfl
  have ho₂ : ∀ k < 4, bytesAt t₄.mem (at' S (Layout.laneA k + p.n + 32)) p.n =
      F p pkSeed (fld a16 3 KP.toNat 0 (V4 + U2 + J + k)) (prf p pkSeed skSeed (fld a16 6 KP.toNat 0 (V4 + U2 + J + k))) :=
    fun k hk => by rw [F_fam hf _ hE.pk_length (fld_length hE.a16_length _ _ _ _), ← hm₃ k hk]; exact C₂.out k hk
  -- the signature's bytes, through the calls and the last block
  have hA₅ : ∀ j < p.n, t₅.mem (AU + BitVec.ofNat 64 j) = t₃.mem (AU + BitVec.ofNat 64 j) := fun j hj => by
    have e₂ := O.frame.bytes (R := ⟨AU, p.n⟩) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hJ4 : (J + 4) * p.n = J * p.n + 4 * p.n := Nat.add_mul _ _ _
        exact hd.sub_right (Offset.sub_base S (by omega_using [eN, hJ, eNS, eT, hJ4]))
      · exact hd.sub_right (Offset.sub_base S (by rw [hv]; omega_using [eT]))) (show p.n ≤ 2 ^ 64 by omega_using [hn32]) hj
    have e₁ := C₂.frame.bytes (R := ⟨AU, p.n⟩) (fun r hr => by
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
      · exact hd.sub_right (Offset.sub_base S (by simp only [laneAt, Layout.oA, Layout.strideA]; omega_using [hk, hn32, eT]))
      · exact hd.sub_right (Region.sub_prefix (by omega_using [eT]))
      · exact hd.sub_right (Offset.sub_base S (by omega_using [eT]))
      · rw [hsp₃]; exact hAs) (show p.n ≤ 2 ^ 64 by omega_using [hn32]) hj
    rw [e₂, e₁]
  refine ⟨fun r hr => ?_, by rw [O.rd, C₂.rd, B.rd, C₁.rd, A.rd], by rw [O.wr, C₂.wr, B.wr, C₁.wr, A.wr],
    by rw [mx₅, C₂.mx, mx₃, C₁.mx, mx₁], O.v3, O.cf, fun k hk => by rw [O.out k hk, ho₂ k hk], fun j hj => ?_, ?_⟩
  · have hne : r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r9 := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hne
    rw [O.gpr _ h₁ h₂ h₃ h₈ h₇, C₂.cs _ hr, B.gpr _ h₁ h₄ h₅ h₈ h₇, C₁.cs _ hr, A.gpr _ h₁ h₈ h₆ h₇]
  · rw [hA₅ j hj, B.sk j hj, hA₂ j hj]
    by_cases e : U2 + J ≤ idx ∧ idx < U2 + J + 4
    · rw [ite_eq_left e, ite_eq_left e, show at' S (Layout.laneA (idx - (U2 + J)) + p.n + 32 + j) =
        at' S (Layout.laneA (idx - (U2 + J)) + p.n + 32) + BitVec.ofNat 64 j from (Levels.add_add _ _ _).symm,
        ← bytesAt_getD t₂.mem (at' S (Layout.laneA (idx - (U2 + J)) + p.n + 32)) hj, ho₁ _ (by omega_using [e]),
        show V4 + U2 + J + (idx - (U2 + J)) = V4 + idx by omega_using [e]]
    · rw [ite_eq_right e, ite_eq_right e]
  · -- the frame
    have sub : ∀ rs : List Region, (∀ r ∈ rs, ∃ r' ∈ leafW p.n S AU J (t.gpr .rsp) stack, Region.Sub r r') →
        ∀ {m m' : Mem}, Frame rs m m' → Frame (leafW p.n S AU J (t.gpr .rsp) stack) m m' := fun rs h m m' f => f.sub h
    have inL : ∀ k < 4, ⟨at' S (Layout.laneA k + p.n + 16), 16 + p.n⟩ ∈ leafW p.n S AU J (t.gpr .rsp) stack := fun k hk =>
      List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have fT : ∀ (sp : Addr), sp = t.gpr .rsp → ∀ r ∈ (List.range 4).map (fun k =>
        (⟨at' S (laneAt Layout.oA Layout.strideA k + p.n + 32), p.n⟩ : Region)) ++
        [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, below sp stack], ∃ r' ∈ leafW p.n S AU J (t.gpr .rsp) stack, Region.Sub r r' := by
      intro sp hsp r hr
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
      · exact ⟨_, inL k hk, Offset.sub S (by simp only [laneAt]; rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using [])
          (by simp only [laneAt]; rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using [])⟩
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp [hsp], fun _ h => h⟩
    refine (sub _ (fun r hr => ⟨r, List.mem_append_right _ hr, fun _ h => h⟩) A.frame).trans
      ((sub _ (fT _ hsp₁) C₁.frame).trans ((sub _ (fun r hr => ?_) B.frame).trans
        ((sub _ (fT _ hsp₃) C₂.frame).trans (sub _ (fun r hr => ?_) O.frame))))
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, by simp, fun _ h => h⟩
      · simp only [typeRs, List.mem_map, List.mem_range] at hr
        obtain ⟨k, hk, rfl⟩ := hr
        exact ⟨_, inL k hk, Offset.sub S (by omega_using []) (by omega_using [])⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨_, by simp, fun _ h => h⟩

end VG.Proof.SlhDsa.X86_64.Fors
