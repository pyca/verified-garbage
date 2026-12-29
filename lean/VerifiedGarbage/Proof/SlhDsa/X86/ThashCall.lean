module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Contract
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
public import VerifiedGarbage.Proof.MlKem.X86.Piece
public import VerifiedGarbage.Impl.SlhDsa.X86.Layout
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.MlKem.X86.Piece
meta import VerifiedGarbage.Impl.SlhDsa.X86.Layout
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA on x86 (32-bit): a call of `thash4`

`thashCall name t4 o stride len` (`Impl/SlhDsa/X86/Layout.lean`) calls a
`thash4` on the four lanes at `scratch + o`, `stride` bytes apart, with
messages of `len` bytes, `work` the start of `scratch` (in `ebx`) and `ks`
at `oKeccak`, which it pushes in a frame of its own before the frame of the
other three arguments. From any state where `ebx` is `scratch`, a writable
region of 64 KiB, with the table of the family's key at `work` and
`20 + stack` bytes below `esp` apart from it (`TC`), the call writes each
lane's output, the family's `th` of its message, and changes nothing else
but `thash4`'s work but its table, `ks`, and the stack below `esp`
(`TPost`); two runs from states that agree on `esp` and `ebx` leak the same
(`thashCall_piece`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout thashCall thashArgs scr)

/-- The size of `scratch`. -/
def scratchLen : Nat := 65536

/-- The lanes, `stride` and `len` a call takes, for the family `F` and
outputs of `n` bytes: within `scratch`, between `work` and `ks`. -/
structure Geo (F : Thash4Fam) (n o stride len : Nat) : Prop where
  lo : workLen ≤ o
  hi : o + 4 * stride ≤ Layout.oKeccak
  out : n + 32 + n ≤ stride
  len_pos : 0 < len
  len_mod : len % 8 = 0
  len_le : len ≤ stride
  len_ok : F.LenOk n len

/-- What a call needs of the state it is made from: `scratch` in `ebx`, a
writable region, with the family's table at `work`, and `20 + stack` bytes
below `esp` apart from it. -/
structure TC (F : Thash4Fam) (stack : Nat) (s : State) : Prop where
  scr : (⟨(s.gpr .ebx).setWidth 64, scratchLen⟩ : Region) ∈ s.wr
  fit : (s.gpr .ebx).toNat + scratchLen ≤ 2 ^ 32
  room : 20 + stack ≤ (s.gpr .esp).toNat
  stk : (below (s.gpr .esp) (20 + stack)).Disjoint ⟨(s.gpr .ebx).setWidth 64, scratchLen⟩
  tab : ∃ pk, F.Tab pk s.mem ((s.gpr .ebx).setWidth 64)

/-- `S + o`, as an address. -/
abbrev sAt (S : BitVec 32) (o : Nat) : Addr := S.setWidth 64 + BitVec.ofNat 64 o

/-- What a call may change, from `scratch` at `S` and `esp` at `E`: the
outputs, `work` but its table, `ks`, and the stack. -/
def thashChanges (S : BitVec 32) (n o stride stack : Nat) (E : BitVec 32) : List Region :=
  (List.range 4).map (fun k => ⟨sAt S (o + k * stride + n + 32), n⟩) ++
    [⟨sAt S 0, 1600⟩, ⟨sAt S 2368, workLen - 2368⟩, ⟨sAt S Layout.oKeccak, 512⟩, below E (20 + stack)]

/-- The state after a call, from the state `s` it was made from: the first
`count` lanes' outputs (all four for `thash4`, lane 0's for `thash1`). -/
structure TPost (F : Thash4Fam) (n o stride len stack : Nat) (s s' : State) (count : Nat := 4) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  cs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame (thashChanges (s.gpr .ebx) n o stride stack (s.gpr .esp)) s.mem s'.mem
  out : ∀ pk, F.Tab pk s.mem ((s.gpr .ebx).setWidth 64) → ∀ k < count,
    bytesAt s'.mem (sAt (s.gpr .ebx) (o + k * stride + n + 32)) n =
      F.th pk (bytesAt s.mem (sAt (s.gpr .ebx) (o + k * stride)) len) n

/-! ## The callee's precondition -/

/-- The callee's readable regions: its first three arguments, and the
fourth, pushed before them. -/
def rdT (E : BitVec 32) : List Region :=
  [⟨(E - BitVec.ofNat 32 16).setWidth 64, 12⟩, ⟨(E - BitVec.ofNat 32 4).setWidth 64, 4⟩]

/-- The callee's writable regions: the lanes, `work`, `ks`. -/
def wrT (S : BitVec 32) (o stride : Nat) : List Region :=
  [⟨(S + BitVec.ofNat 32 o).setWidth 64, 4 * stride⟩, ⟨S.setWidth 64, workLen⟩,
    ⟨(S + BitVec.ofNat 32 Layout.oKeccak).setWidth 64, 512⟩]

theorem oKeccak_lt : Layout.oKeccak + 512 ≤ scratchLen := by decide

/-- A region of `scratch` as a 32-bit pointer computes it. -/
theorem scr_ea {S : BitVec 32} {o : Nat} (fit : S.toNat + scratchLen ≤ 2 ^ 32) (ho : o < scratchLen) :
    (S + BitVec.ofNat 32 o).setWidth 64 = sAt S o :=
  Proof.MlKem.X86.ea_off (by simp only [scratchLen] at fit ho; omega_using [fit, ho])

/-- Regions of `scratch` at offsets `[d, d + a)` and `[e, e + b)` apart. -/
theorem scr_disjoint (S : BitVec 32) {d a e b : Nat} (h : d + a ≤ e ∨ e + b ≤ d) (hd : d + a ≤ scratchLen)
    (he : e + b ≤ scratchLen) : Region.Disjoint ⟨sAt S d, a⟩ ⟨sAt S e, b⟩ :=
  Offset.disjoint _ h (by simp only [scratchLen] at hd; omega_using [hd])
    (by simp only [scratchLen] at he; omega_using [he])

/-- A region of `scratch`. -/
theorem scr_sub (S : BitVec 32) {d a : Nat} (h : d + a ≤ scratchLen) :
    Region.Sub ⟨sAt S d, a⟩ ⟨S.setWidth 64, scratchLen⟩ :=
  Offset.sub_base _ h

/-- The stack below the callee's frames, within the caller's `20 + stack`
bytes. -/
theorem below_in {E : BitVec 32} {k a stack : Nat} (h : k + a ≤ 20 + stack) (hE : 20 + stack ≤ E.toNat) :
    Region.Sub (below (E - BitVec.ofNat 32 k) a) (below E (20 + stack)) :=
  below_inner (by omega_using [h]) hE

section Callee
variable {s : State} {E : BitVec 32} (hesp : s.gpr .esp = E - BitVec.ofNat 32 4) (room : 20 ≤ E.toNat)
include hesp room

theorem callee_fit : 4 * [Reg.edx, .ecx, .eax].length + 4 ≤ (s.gpr .esp).toNat := by
  rw [hesp, sub_toNat (by omega_using [room])]; simp only [List.length_cons, List.length_nil]
  omega_using [room]

omit room in
theorem callee_esp : (pushed [.edx, .ecx, .eax] s).callEntry.gpr .esp = E - BitVec.ofNat 32 20 := by
  rw [callEntry_esp', hesp, BitVec.sub_sub, ← BitVec.ofNat_add]; rfl

omit room in
theorem callee_argAddr0 : argAddr (pushed [.edx, .ecx, .eax] s).callEntry 0 = (E - BitVec.ofNat 32 16).setWidth 64 := by
  rw [callEntry_argAddr0, hesp, BitVec.sub_sub, ← BitVec.ofNat_add]; rfl

omit room in
theorem callee_argAddr3 : argAddr (pushed [.edx, .ecx, .eax] s).callEntry 3 = (E - BitVec.ofNat 32 4).setWidth 64 := by
  rw [argAddr_callEntry, pushed_esp, hesp, show 4 * 3 = 4 * [Reg.edx, .ecx, .eax].length from rfl,
    BitVec.sub_add_cancel]

theorem callee_arg {i : Nat} (hi : i < 3) :
    arg (pushed [.edx, .ecx, .eax] s).callEntry i = s.gpr [Reg.edx, .ecx, .eax][2 - i] :=
  callEntry_arg (callee_fit hesp room) (by decide) hi

theorem callee_frame :
    Frame [below (E - BitVec.ofNat 32 4) 16] s.mem (pushed [.edx, .ecx, .eax] s).callEntry.mem := by
  have := callEntry_frame (callee_fit hesp room) (by decide : Reg.esp ∉ [Reg.edx, .ecx, .eax])
  rw [hesp] at this; exact this

theorem callee_arg3 {K : BitVec 32} (hks : s.mem.readW ((E - BitVec.ofNat 32 4).setWidth 64) 32 = K) :
    arg (pushed [.edx, .ecx, .eax] s).callEntry 3 = K := by
  rw [arg, callee_argAddr3 hesp, ← hks]
  refine (callee_frame hesp room).readW (r := ⟨(E - BitVec.ofNat 32 4).setWidth 64, 4⟩)
    (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  simp only [List.mem_singleton] at hr; subst hr
  have h4 : 4 ≤ E.toNat := by omega_using [room]
  have e4 : (E - BitVec.ofNat 32 4).toNat = E.toNat - 4 := sub_toNat h4
  simp only [below]
  rw [Taint.sub_setWidth (show 16 ≤ (E - BitVec.ofNat 32 4).toNat by rw [e4]; omega_using [room])]
  exact (Offset.below_disjoint _ (by omega_using [])).symm

end Callee


/-- `thash4`'s precondition, from the values of its arguments. -/
theorem Thash4Pre.of {F : Thash4Fam} {n stack : Nat} {c : State} {L K W0 E' : BitVec 32} {st ln : Nat}
    {A0 A3 : Addr} (hl : arg c 0 = L) (hs : (arg c 1).toNat = st) (hm : (arg c 2).toNat = ln) (hk : arg c 3 = K)
    (hw : c.gpr .ebx = W0) (he : c.gpr .esp = E') (h0 : argAddr c 0 = A0) (h3 : argAddr c 3 = A3)
    (rd : c.rd = [⟨A0, 4 * 3⟩, ⟨A3, 4⟩])
    (wr : c.wr = [⟨L.setWidth 64, 4 * st⟩, ⟨W0.setWidth 64, workLen⟩, ⟨K.setWidth 64, 512⟩])
    (sp : stack ≤ E'.toNat) (sp' : E'.toNat + 20 ≤ 2 ^ 32)
    (lw : Region.Disjoint ⟨L.setWidth 64, 4 * st⟩ ⟨W0.setWidth 64, workLen⟩)
    (lk : Region.Disjoint ⟨L.setWidth 64, 4 * st⟩ ⟨K.setWidth 64, 512⟩)
    (wk : Region.Disjoint ⟨W0.setWidth 64, workLen⟩ ⟨K.setWidth 64, 512⟩)
    (al : Region.Disjoint ⟨A0, 4 * 4⟩ ⟨L.setWidth 64, 4 * st⟩)
    (aw : Region.Disjoint ⟨A0, 4 * 4⟩ ⟨W0.setWidth 64, workLen⟩)
    (ak : Region.Disjoint ⟨A0, 4 * 4⟩ ⟨K.setWidth 64, 512⟩)
    (rl : Region.Disjoint ⟨E'.setWidth 64, 4⟩ ⟨L.setWidth 64, 4 * st⟩)
    (rw' : Region.Disjoint ⟨E'.setWidth 64, 4⟩ ⟨W0.setWidth 64, workLen⟩)
    (rk : Region.Disjoint ⟨E'.setWidth 64, 4⟩ ⟨K.setWidth 64, 512⟩)
    (sl : (below E' stack).Disjoint ⟨L.setWidth 64, 4 * st⟩)
    (sw : (below E' stack).Disjoint ⟨W0.setWidth 64, workLen⟩)
    (sk : (below E' stack).Disjoint ⟨K.setWidth 64, 512⟩)
    (sa : (below E' stack).Disjoint ⟨A0, 4 * 4⟩)
    (lf : L.toNat + 4 * st < 2 ^ 32) (wf : W0.toNat + workLen ≤ 2 ^ 32) (kf : K.toNat + 512 ≤ 2 ^ 32)
    (lp : 0 < ln) (lm : ln % 8 = 0) (ll : ln ≤ st) (of : n + 32 + n ≤ st)
    (tb : ∃ pk, F.Tab pk c.mem (W0.setWidth 64)) (lo : F.LenOk n ln) : Thash4Pre F n stack c := by
  have eL : lanesR c = ⟨L.setWidth 64, 4 * st⟩ := by
    show (⟨(arg c 0).setWidth 64, 4 * (arg c 1).toNat⟩ : Region) = _; rw [hl, hs]
  have eW : workR c = ⟨W0.setWidth 64, workLen⟩ := by
    show (⟨(c.gpr .ebx).setWidth 64, workLen⟩ : Region) = _; rw [hw]
  have eK : ksR c = ⟨K.setWidth 64, 512⟩ := by
    show (⟨(arg c 3).setWidth 64, 512⟩ : Region) = _; rw [hk]
  have eA : argsR c 4 = ⟨A0, 4 * 4⟩ := by show (⟨argAddr c 0, 4 * 4⟩ : Region) = _; rw [h0]
  have eR : retR c = ⟨E'.setWidth 64, 4⟩ := by show (⟨(c.gpr .esp).setWidth 64, 4⟩ : Region) = _; rw [he]
  have eS : below (c.gpr .esp) stack = below E' stack := by rw [he]
  have eM : msgLen c = ln := hm
  have eSt : X86.stride c = st := hs
  refine ⟨by rw [rd, ← h0, ← h3],
    by rw [wr, eL, eW, eK], by rw [he]; exact sp, by rw [he]; exact sp', by rw [eL, eW]; exact lw,
    by rw [eL, eK]; exact lk, by rw [eW, eK]; exact wk, by rw [eA, eL]; exact al, by rw [eA, eW]; exact aw,
    by rw [eA, eK]; exact ak, by rw [eR, eL]; exact rl, by rw [eR, eW]; exact rw', by rw [eR, eK]; exact rk,
    by rw [eS, eL]; exact sl, by rw [eS, eW]; exact sw, by rw [eS, eK]; exact sk, by rw [eS, eA]; exact sa,
    by show (arg c 0).toNat + 4 * X86.stride c < _; rw [hl, eSt]; exact lf,
    by show (c.gpr .ebx).toNat + _ ≤ _; rw [hw]; exact wf,
    by show (arg c 3).toNat + _ ≤ _; rw [hk]; exact kf,
    by rw [eM]; exact lp, by rw [eM]; exact lm, by rw [eM, eSt]; exact ll, by rw [eSt]; exact of,
    by show ∃ pk, F.Tab pk c.mem ((c.gpr .ebx).setWidth 64); rw [hw]; exact tb, by rw [eM]; exact lo⟩

/-- The callee's precondition, from the state after the arguments. -/
theorem thash_callPre {F : Thash4Fam} {n stack o stride len count : Nat} (hg : Geo F n o stride len) {s : State}
    {S E : BitVec 32} {W : List Region}
    (hS : s.gpr .ebx = S) (hesp : s.gpr .esp = E - BitVec.ofNat 32 4) (heax : s.gpr .eax = S + BitVec.ofNat 32 o)
    (hecx : s.gpr .ecx = BitVec.ofNat 32 stride) (hedx : s.gpr .edx = BitVec.ofNat 32 len)
    (hks : s.mem.readW ((E - BitVec.ofNat 32 4).setWidth 64) 32 = S + BitVec.ofNat 32 Layout.oKeccak)
    (hwr : s.wr = below E 4 :: W) (hscr : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ W)
    (fit : S.toNat + scratchLen ≤ 2 ^ 32) (room : 20 + stack ≤ E.toNat)
    (stk : (below E (20 + stack)).Disjoint ⟨S.setWidth 64, scratchLen⟩)
    (htab : ∃ pk, F.Tab pk s.mem (S.setWidth 64)) :
    CallPre (thash4Contract F n stack count) [.edx, .ecx, .eax] (rdT E) (wrT S o stride) s := by
  have hg1 := hg.lo; have hg2 := hg.hi; have hg3 := hg.out; have hg4 := hg.len_le
  have hk : Layout.oKeccak = 31648 := rfl
  simp only [workLen] at hg1
  have fit' := fit; simp only [scratchLen] at fit'
  have r20 : 20 ≤ E.toNat := by omega_using [room]
  have a0 := callee_arg hesp r20 (i := 0) (by decide)
  have a1 := callee_arg hesp r20 (i := 1) (by decide)
  have a2 := callee_arg hesp r20 (i := 2) (by decide)
  have a3 := callee_arg3 hesp r20 hks
  have cesp := callee_esp (s := s) hesp
  have e0 := callee_argAddr0 (s := s) hesp
  have e3 := callee_argAddr3 (s := s) hesp
  have fc := callee_frame hesp r20
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceSub] at a0 a1 a2
  rw [heax] at a0; rw [hecx] at a1; rw [hedx] at a2
  have strideN : (BitVec.ofNat 32 stride).toNat = stride := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [fit', hg2, hk])]
  have lenN : (BitVec.ofNat 32 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [fit', hg2, hk, hg4])]
  have eL : (S + BitVec.ofNat 32 o).setWidth 64 = sAt S o := scr_ea fit (by simp only [scratchLen]; omega_using [hg2, hk])
  have eK : (S + BitVec.ofNat 32 Layout.oKeccak).setWidth 64 = sAt S Layout.oKeccak := scr_ea fit (by decide)
  have eW : S.setWidth 64 = sAt S 0 := by simp [sAt]
  have dLW : Region.Disjoint ⟨sAt S o, 4 * stride⟩ ⟨sAt S 0, workLen⟩ :=
    scr_disjoint S (.inr (by simp only [workLen]; omega_using [hg1])) (by simp only [scratchLen]; omega_using [hg2, hk])
      (by decide)
  have dLK : Region.Disjoint ⟨sAt S o, 4 * stride⟩ ⟨sAt S Layout.oKeccak, 512⟩ :=
    scr_disjoint S (.inl (by omega_using [hg2])) (by simp only [scratchLen]; omega_using [hg2, hk]) (by decide)
  have dWK : Region.Disjoint ⟨sAt S 0, workLen⟩ ⟨sAt S Layout.oKeccak, 512⟩ :=
    scr_disjoint S (.inl (by decide)) (by decide) (by decide)
  have sL : Region.Sub ⟨sAt S o, 4 * stride⟩ ⟨S.setWidth 64, scratchLen⟩ :=
    scr_sub S (by simp only [scratchLen]; omega_using [hg2, hk])
  have sW : Region.Sub ⟨sAt S 0, workLen⟩ ⟨S.setWidth 64, scratchLen⟩ := scr_sub S (by decide)
  have sK : Region.Sub ⟨sAt S Layout.oKeccak, 512⟩ ⟨S.setWidth 64, scratchLen⟩ := scr_sub S (by decide)
  have d : ∀ r, Region.Sub r (below E (20 + stack)) → ∀ q, Region.Sub q ⟨S.setWidth 64, scratchLen⟩ →
      r.Disjoint q := fun r hr q hq => (stk.sub_left hr).sub_right hq
  have sA : Region.Sub ⟨(E - BitVec.ofNat 32 16).setWidth 64, 4 * 4⟩ (below E (20 + stack)) :=
    below_sub (sp := E) (a := 16) (by omega_using []) room
  have sR : Region.Sub ⟨(E - BitVec.ofNat 32 20).setWidth 64, 4⟩ (below E (20 + stack)) := fun a h =>
    below_sub (sp := E) (a := 20) (by omega_using []) room a (Region.sub_prefix (by decide) a h)
  have sB : Region.Sub (below (E - BitVec.ofNat 32 20) stack) (below E (20 + stack)) :=
    below_in (by omega_using []) room
  have hb : (pushed [.edx, .ecx, .eax] s).callEntry.gpr .ebx = S := by
    rw [callEntry_gpr' _ _ (by decide), hS]
  have e20 : (E - BitVec.ofNat 32 20).toNat = E.toNat - 20 := sub_toNat r20
  have dStk : (below (E - BitVec.ofNat 32 20) stack).Disjoint ⟨(E - BitVec.ofNat 32 16).setWidth 64, 4 * 4⟩ := by
    intro a h₁ h₂
    simp only [Region.Contains] at h₁ h₂
    have := E.isLt
    bv_omega_using [this, room, h₁, h₂]
  have hin : ∀ r, Region.Sub r ⟨S.setWidth 64, scratchLen⟩ → (below (E - BitVec.ofNat 32 4) 16).Disjoint r :=
    fun r hr => d _ (below_in (by omega_using []) room) r hr
  have sW' : Region.Sub ⟨S.setWidth 64, workLen⟩ ⟨S.setWidth 64, scratchLen⟩ := Region.sub_prefix (by decide)
  have pre : Thash4Pre F n stack ((pushed [.edx, .ecx, .eax] s).callEntry.withRegions (rdT E) (wrT S o stride)) := by
    refine Thash4Pre.of (L := S + BitVec.ofNat 32 o) (K := S + BitVec.ofNat 32 Layout.oKeccak) (W0 := S)
      (E' := E - BitVec.ofNat 32 20) (st := stride) (ln := len) (A0 := (E - BitVec.ofNat 32 16).setWidth 64)
      (A3 := (E - BitVec.ofNat 32 4).setWidth 64) (by rw [arg_withRegions, a0]) (by rw [arg_withRegions, a1, strideN])
      (by rw [arg_withRegions, a2, lenN]) (by rw [arg_withRegions, a3]) (by rw [State.withRegions_gpr, hb])
      (by rw [State.withRegions_gpr, cesp]) (by rw [argAddr_withRegions, e0]) (by rw [argAddr_withRegions, e3])
      rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hg.len_pos hg.len_mod hg4 hg3 ?_ hg.len_ok
    · rw [e20]; omega_using [room]
    · rw [e20]; have := E.isLt; omega_using [room, this]
    · rw [eL, eW]; exact dLW
    · rw [eL, eK]; exact dLK
    · rw [eW, eK]; exact dWK
    · rw [eL]; exact d _ sA _ sL
    · exact d _ sA _ sW'
    · rw [eK]; exact d _ sA _ sK
    · rw [eL]; exact d _ sR _ sL
    · exact d _ sR _ sW'
    · rw [eK]; exact d _ sR _ sK
    · rw [eL]; exact d _ sB _ sL
    · exact d _ sB _ sW'
    · rw [eK]; exact d _ sB _ sK
    · exact dStk
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [fit', hg2, hk]),
        Nat.mod_eq_of_lt (by omega_using [fit', hg2, hk])]
      omega_using [fit', hg2, hk]
    · simp only [workLen]; omega_using [fit']
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := Layout.oKeccak) (by omega_using [fit', hk]),
        Nat.mod_eq_of_lt (by omega_using [fit', hk])]
      omega_using [fit', hk]
    · obtain ⟨pk, h⟩ := htab
      exact ⟨pk, F.tab_frame h fc fun q h₁ h₂ r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hin _ (Offset.sub_base _ (by simp only [scratchLen]; omega_using [h₂]))).symm⟩
  have wS : ∀ r ∈ wrT S o stride, ∃ r' ∈ s.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
    intro r hr
    have hm : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_of_mem _ hscr
    simp only [wrT, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, hm, o, eL, by simp only [scratchLen]; omega_using [hg2, hk]⟩
    · exact ⟨_, hm, 0, by simp, show 0 + workLen ≤ scratchLen by decide⟩
    · exact ⟨_, hm, Layout.oKeccak, eK, show Layout.oKeccak + 512 ≤ scratchLen by decide⟩
  have e12 : (s.gpr .esp - BitVec.ofNat 32 (4 * 3)).setWidth 64 = (E - BitVec.ofNat 32 16).setWidth 64 := by
    rw [hesp, BitVec.sub_sub, ← BitVec.ofNat_add]
  refine ⟨pre, Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [rdT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨below (s.gpr .esp) (4 * 3), by simp, 0,
          by show (E - BitVec.ofNat 32 16).setWidth 64 = (s.gpr .esp - BitVec.ofNat 32 (4 * 3)).setWidth 64 + _
             rw [e12]; simp, by simp⟩
      · exact ⟨below E 4, by rw [hwr]; simp, 0, by simp, by simp⟩
    · obtain ⟨r', hr', h⟩ := wS r hr
      exact ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ hr'), h⟩
  · obtain ⟨r', hr', h⟩ := wS r hr
    exact ⟨r', List.mem_cons_of_mem _ hr', h⟩

/-! ## The call -/

/-- After `eax ← ebx + oKeccak`. -/
structure Blk1 (s s₁ : State) : Prop where
  eax : s₁.gpr .eax = s.gpr .ebx + BitVec.ofNat 32 Layout.oKeccak
  other : ∀ r, r ≠ .eax → s₁.gpr r = s.gpr r
  mem : s₁.mem = s.mem
  rd : s₁.rd = s.rd
  wr : s₁.wr = s.wr

theorem blk1_wp (s : State) : WP isa (.block (scr .eax Layout.oKeccak)) s (Blk1 s) :=
  wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => WP.block_nil
    ⟨by rw [u₂.gpr, u₁.gpr], fun r h => by rw [u₂.other _ h, u₁.other _ h], by rw [u₂.mem, u₁.mem],
      by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr]⟩

/-- After the arguments, `eax ← ebx + o`, `ecx ← stride`, `edx ← len`. -/
structure Blk3 (o stride len : Nat) (s s₃ : State) : Prop where
  eax : s₃.gpr .eax = s.gpr .ebx + BitVec.ofNat 32 o
  ecx : s₃.gpr .ecx = BitVec.ofNat 32 stride
  edx : s₃.gpr .edx = BitVec.ofNat 32 len
  other : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → s₃.gpr r = s.gpr r
  mem : s₃.mem = s.mem
  rd : s₃.rd = s.rd
  wr : s₃.wr = s.wr

theorem blk3_wp (o stride len : Nat) (s : State) : WP isa (.block (thashArgs o stride len)) s (Blk3 o stride len s) :=
  wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_movi fun s₃ u₃ => wp_movi fun s₄ u₄ => WP.block_nil
    ⟨by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr],
      by rw [u₄.other _ (by decide), u₃.gpr], u₄.gpr,
      fun r h₁ h₂ h₃ => by rw [u₄.other _ h₃, u₃.other _ h₂, u₂.other _ h₁, u₁.other _ h₁],
      by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]⟩

theorem argsBody_nosp {name : String} {t4 : Prog isa} (o stride len : Nat) (hsp : NoSp t4) :
    NoSp (.seq (.block (thashArgs o stride len)) (Impl.MlKem.X86.callWith [.edx, .ecx, .eax] name t4)) :=
  NoSp.seq (fun i hi => by
    simp only [VG.instrs, thashArgs, scr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | rfl | rfl <;> rfl) (NoSp.callWith hsp)

theorem thashCall_nosp {name : String} {t4 : Prog isa} (o stride len : Nat) (hsp : NoSp t4) :
    NoSp (thashCall name t4 o stride len) :=
  NoSp.seq (fun i hi => by
    simp only [VG.instrs, scr, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl) (fun i hi => by
    simp only [VG.instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | hi) | rfl
    · rfl
    · exact argsBody_nosp (name := name) o stride len hsp i (by simp only [VG.instrs, List.mem_append]; exact hi)
    · rfl)

theorem argsBody_fp {name : String} {t4 : Prog isa} (o stride len : Nat) (hsp : noFp t4 = true) :
    noFp (.seq (.block (thashArgs o stride len)) (Impl.MlKem.X86.callWith [.edx, .ecx, .eax] name t4)) = true :=
  noFp_seq rfl (Fp.callWith hsp)

/-- A call of `thash4` writes `ebp` only if `thash4` does. -/
theorem thashCall_fp {name : String} {t4 : Prog isa} (o stride len : Nat) (hsp : noFp t4 = true) :
    noFp (thashCall name t4 o stride len) = true :=
  noFp_seq rfl (noFp_frame rfl (argsBody_fp o stride len hsp) rfl)

/-- A region of `scratch` is apart from the stack the call uses. -/
theorem TC.apart {F : Thash4Fam} {stack : Nat} {s : State} (hc : TC F stack s) {r : Region}
    (hr : Region.Sub r ⟨(s.gpr .ebx).setWidth 64, scratchLen⟩) {q : Region}
    (hq : Region.Sub q (below (s.gpr .esp) (20 + stack))) : q.Disjoint r :=
  (hc.stk.sub_left hq).sub_right hr

/-- What a call changes, and its outputs, from the callee's postcondition,
for the callee's entry state `c` and the memory `m` after the call. -/
theorem tpost_core {F : Thash4Fam} {n stack o stride len count : Nat} (hg : Geo F n o stride len)
    (hcount : count ≤ 4) {s c s₅ : State} {m : Mem} (hc : TC F stack s)
    (cebx : c.gpr .ebx = s.gpr .ebx) (cesp : c.gpr .esp = s.gpr .esp - BitVec.ofNat 32 20)
    (a0 : arg c 0 = s.gpr .ebx + BitVec.ofNat 32 o) (a1 : arg c 1 = BitVec.ofNat 32 stride)
    (a2 : arg c 2 = BitVec.ofNat 32 len) (a3 : arg c 3 = s.gpr .ebx + BitVec.ofNat 32 Layout.oKeccak)
    (fIn : Frame [below (s.gpr .esp) (20 + stack)] s.mem c.mem)
    (fOut : Frame [below (s.gpr .esp) (20 + stack)] s₅.mem m)
    (post : (thash4Contract F n stack count).post c s₅) :
    Frame (thashChanges (s.gpr .ebx) n o stride stack (s.gpr .esp)) s.mem m ∧
      ∀ pk, F.Tab pk s.mem ((s.gpr .ebx).setWidth 64) → ∀ k < count,
        bytesAt m (sAt (s.gpr .ebx) (o + k * stride + n + 32)) n =
          F.th pk (bytesAt s.mem (sAt (s.gpr .ebx) (o + k * stride)) len) n := by
  have hg2 := hg.hi; have hg3 := hg.out; have hg4 := hg.len_le
  have hK : Layout.oKeccak = 31648 := rfl
  have fit := hc.fit; have room := hc.room
  have fit' := fit; simp only [scratchLen] at fit'
  generalize hS : s.gpr .ebx = S at *
  generalize hE : s.gpr .esp = E at *
  have strideN : (BitVec.ofNat 32 stride).toNat = stride := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [fit', hg2, hK])]
  have lenN : (BitVec.ofNat 32 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [fit', hg2, hK, hg4])]
  have eL : (S + BitVec.ofNat 32 o).setWidth 64 = sAt S o := scr_ea fit (by simp only [scratchLen]; omega_using [hg2, hK])
  have eK : (S + BitVec.ofNat 32 Layout.oKeccak).setWidth 64 = sAt S Layout.oKeccak := scr_ea fit (by decide)
  have eO : ∀ k, outAt n c k = sAt S (o + k * stride + n + 32) := fun k => by
    show (arg c 0).setWidth 64 + BitVec.ofNat 64 (k * (arg c 1).toNat + n + 32) = _
    rw [a0, a1, strideN, eL, sAt, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega_using []
  have eM : ∀ k, msg c k = bytesAt c.mem (sAt S (o + k * stride)) len := fun k => by
    show bytesAt c.mem ((arg c 0).setWidth 64 + BitVec.ofNat 64 (k * (arg c 1).toNat)) (arg c 2).toNat = _
    rw [a0, a1, a2, strideN, lenN, eL, sAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨pout, pfr⟩ := post
  have mE : below E (20 + stack) ∈ thashChanges S n o stride stack E := by simp [thashChanges]
  have apart : ∀ d a, d + a ≤ scratchLen → ∀ r ∈ [below E (20 + stack)], Region.Disjoint ⟨sAt S d, a⟩ r :=
    fun d a h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hc.apart (by rw [← hS]; exact scr_sub _ h) (by rw [← hE]; exact fun _ h => h)).symm
  have scrB : ∀ (d a : Nat), d + a ≤ scratchLen → ∀ (m₁ m₂ : Mem),
      Frame [below E (20 + stack)] m₁ m₂ → bytesAt m₂ (sAt S d) a = bytesAt m₁ (sAt S d) a :=
    fun d a h _ _ f => Proof.MlKem.bytesAt_congr fun i hi => f.bytes (R := ⟨sAt S d, a⟩) (apart d a h)
      (show a ≤ 2 ^ 64 by simp only [scratchLen] at h; omega_using [h]) hi
  refine ⟨(fIn.sub fun r hr => ?_).trans ((pfr.sub fun r hr => ?_).trans (fOut.sub fun r hr => ?_)),
    fun pk htab k hk => ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, mE, fun _ h => h⟩
  · simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [eO]
      exact ⟨_, by simp only [thashChanges, List.mem_append, List.mem_map, List.mem_range]; exact .inl ⟨k, hk, rfl⟩,
        fun _ h => h⟩
    · refine ⟨⟨sAt S 0, 1600⟩, by simp [thashChanges], ?_⟩
      show Region.Sub ⟨(c.gpr .ebx).setWidth 64, 1600⟩ _
      rw [cebx, show sAt S 0 = S.setWidth 64 by simp [sAt]]; exact fun _ h => h
    · refine ⟨⟨sAt S 2368, workLen - 2368⟩, by simp [thashChanges], ?_⟩
      show Region.Sub ⟨(c.gpr .ebx).setWidth 64 + _, _⟩ _
      rw [cebx]; exact fun _ h => h
    · refine ⟨⟨sAt S Layout.oKeccak, 512⟩, by simp [thashChanges], ?_⟩
      show Region.Sub ⟨(arg c 3).setWidth 64, 512⟩ _
      rw [a3, eK]; exact fun _ h => h
    · refine ⟨_, mE, ?_⟩
      show Region.Sub (below (c.gpr .esp) stack) _
      rw [cesp]; exact below_in (by omega_using []) room
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, mE, fun _ h => h⟩
  · have hkS : k * stride + stride ≤ 4 * stride := by
      have := Nat.mul_le_mul_right stride (show k + 1 ≤ 4 by omega_using [hk, hcount]); rw [Nat.succ_mul] at this
      exact this
    have tc : F.Tab pk c.mem ((c.gpr .ebx).setWidth 64) := by
      rw [cebx]
      refine F.tab_frame htab fIn fun q _ h₂ r hr => ?_
      have := apart q 1 (by simp only [scratchLen]; omega_using [h₂]) r hr
      rwa [show sAt S q = S.setWidth 64 + BitVec.ofNat 64 q from rfl] at this
    have po := pout pk tc k hk
    rw [eO, eM] at po
    rw [scrB _ _ (by simp only [scratchLen]; omega_using [hkS, hg2, hg3, hK, hk]) _ _ fOut, po,
      scrB _ _ (by simp only [scratchLen]; omega_using [hkS, hg2, hg4, hK, hk]) _ _ fIn]

/-- The state after the call, from the callee's postcondition. -/
theorem thash_tpost {F : Thash4Fam} {n stack o stride len count : Nat} (hg : Geo F n o stride len)
    (hcount : count ≤ 4) {s s₁ s₃ s₄ s₅ : State} {m : Mem} (u : Nat → BitVec 32) (hc : TC F stack s) (b₁ : Blk1 s s₁)
    (b₃ : Blk3 o stride len (pushed [.eax] s₁) s₃) (rd₄ : s₄.rd = s₃.rd) (wr₄ : s₄.wr = s₃.wr)
    (cs₄ : ∀ r ∈ calleeSaved, s₄.gpr r = s₃.gpr r)
    (f₅ : Frame [below (s₃.gpr .esp) (4 * 3)] s₅.mem s₄.mem)
    (post : (thash4Contract F n stack count).post
      ((pushed [.edx, .ecx, .eax] s₃).callEntry.withRegions (rdT (s.gpr .esp)) (wrT (s.gpr .ebx) o stride)) s₅)
    (fm : Frame [below (s.gpr .esp) 4] s₄.mem m) :
    TPost F n o stride len stack s { popped .eax 1 s₄ with mem := m, unknowns := u } count := by
  have hg2 := hg.hi; have hg3 := hg.out; have hg4 := hg.len_le
  have hk : Layout.oKeccak = 31648 := rfl
  have fit := hc.fit; have room := hc.room
  have fit' := fit; simp only [scratchLen] at fit'
  have r20 : 20 ≤ (s.gpr .esp).toNat := by omega_using [room]
  have r4 : 4 ≤ (s.gpr .esp).toNat := by omega_using [room]
  -- the states between
  have esp₂ : (pushed [.eax] s₁).gpr .esp = s.gpr .esp - BitVec.ofNat 32 4 := by
    rw [pushed_esp, b₁.other _ (by decide)]; rfl
  have esp₃ : s₃.gpr .esp = s.gpr .esp - BitVec.ofNat 32 4 := by
    rw [b₃.other _ (by decide) (by decide) (by decide), esp₂]
  have ebx₃ : s₃.gpr .ebx = s.gpr .ebx := by
    rw [b₃.other _ (by decide) (by decide) (by decide), pushed_gpr _ _ (by decide), b₁.other _ (by decide)]
  have f₂ : Frame [below (s.gpr .esp) 4] s.mem s₃.mem := by
    rw [b₃.mem, ← b₁.mem, show s.gpr .esp = s₁.gpr .esp from (b₁.other _ (by decide)).symm]
    exact pushed_frame (rs := [.eax]) (by decide) (by rw [b₁.other _ (by decide)]; exact r4)
  have hks : s₃.mem.readW ((s.gpr .esp - BitVec.ofNat 32 4).setWidth 64) 32 =
      s.gpr .ebx + BitVec.ofNat 32 Layout.oKeccak := by
    rw [b₃.mem, ← esp₂, show (pushed [.eax] s₁).gpr .esp = (pushed [.eax] s₁).gpr .esp + BitVec.ofNat 32 (4 * 0)
      by simp, pushed_word (rs := [.eax]) (by decide) (by rw [b₁.other _ (by decide)]; exact r4) (by decide)]
    exact b₁.eax
  have fc := callee_frame esp₃ r20
  have a0 := callee_arg esp₃ r20 (i := 0) (by decide)
  have a1 := callee_arg esp₃ r20 (i := 1) (by decide)
  have a2 := callee_arg esp₃ r20 (i := 2) (by decide)
  have a3 := callee_arg3 esp₃ r20 hks
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceSub] at a0 a1 a2
  have ebx₂ : (pushed [.eax] s₁).gpr .ebx = s.gpr .ebx := by
    rw [pushed_gpr _ _ (by decide), b₁.other _ (by decide)]
  rw [b₃.eax, ebx₂] at a0; rw [b₃.ecx] at a1; rw [b₃.edx] at a2
  have cesp := callee_esp (s := s₃) esp₃
  have cebx : (pushed [.edx, .ecx, .eax] s₃).callEntry.gpr .ebx = s.gpr .ebx := by
    rw [callEntry_gpr' _ _ (by decide), ebx₃]
  have strideN : (BitVec.ofNat 32 stride).toNat = stride := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [fit', hg2, hk])]
  have lenN : (BitVec.ofNat 32 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [fit', hg2, hk, hg4])]
  have eL : (s.gpr .ebx + BitVec.ofNat 32 o).setWidth 64 = sAt (s.gpr .ebx) o :=
    scr_ea fit (by simp only [scratchLen]; omega_using [hg2, hk])
  have eK : (s.gpr .ebx + BitVec.ofNat 32 Layout.oKeccak).setWidth 64 = sAt (s.gpr .ebx) Layout.oKeccak :=
    scr_ea fit (by decide)
  have eO : ∀ k, outAt n ((pushed [.edx, .ecx, .eax] s₃).callEntry.withRegions (rdT (s.gpr .esp))
      (wrT (s.gpr .ebx) o stride)) k = sAt (s.gpr .ebx) (o + k * stride + n + 32) := fun k => by
    show (arg (pushed [.edx, .ecx, .eax] s₃).callEntry 0).setWidth 64 +
      BitVec.ofNat 64 (k * (arg (pushed [.edx, .ecx, .eax] s₃).callEntry 1).toNat + n + 32) = _
    rw [a0, a1, strideN, eL, sAt, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega_using []
  have fIn : Frame [below (s.gpr .esp) (20 + stack)] s.mem
      (pushed [.edx, .ecx, .eax] s₃).callEntry.mem := by
    refine (f₂.sub fun r hr => ?_).trans (fc.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, below_sub (by omega_using []) room⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, below_in (by omega_using []) room⟩
  have fOut : Frame [below (s.gpr .esp) (20 + stack)] s₅.mem m := by
    refine (f₅.sub fun r hr => ?_).trans (fm.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      rw [esp₃]; exact ⟨_, List.mem_singleton_self _, below_in (by omega_using []) room⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, below_sub (by omega_using []) room⟩
  obtain ⟨fr, out⟩ := tpost_core hg hcount hc cebx cesp a0 a1 a2 a3 fIn fOut post
  refine ⟨?_, ?_, fun r hr => ?_, fr, out⟩
  · show (popped .eax 1 s₄).rd = _
    rw [popped_rd, rd₄, b₃.rd, pushed_rd, b₁.rd]
  · show (popped .eax 1 s₄).wr = _
    rw [popped_wr, wr₄, b₃.wr, pushed_wr, List.tail_cons, b₁.wr]
  · show (popped .eax 1 s₄).gpr r = _
    by_cases h : r = .esp
    · subst h
      rw [popped_esp, cs₄ _ hr, esp₃, show 4 * 1 = 4 from rfl, BitVec.sub_add_cancel]
    · have hne : r ≠ .eax ∧ r ≠ .ecx ∧ r ≠ .edx := by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
      rw [popped_gpr _ _ _ h hne.1, cs₄ _ hr, b₃.other _ hne.1 hne.2.1 hne.2.2, pushed_gpr _ _ h, b₁.other _ hne.1]

/-- The state after the arguments, from the state the call is made from. -/
theorem after_args {F : Thash4Fam} {stack o stride len : Nat} {s s₁ s₃ : State} (hc : TC F stack s)
    (b₁ : Blk1 s s₁) (b₃ : Blk3 o stride len (pushed [.eax] s₁) s₃) :
    s₃.gpr .esp = s.gpr .esp - BitVec.ofNat 32 4 ∧ s₃.gpr .ebx = s.gpr .ebx ∧
      s₃.gpr .eax = s.gpr .ebx + BitVec.ofNat 32 o ∧
      s₃.mem.readW ((s.gpr .esp - BitVec.ofNat 32 4).setWidth 64) 32 = s.gpr .ebx + BitVec.ofNat 32 Layout.oKeccak ∧
      s₃.wr = below (s.gpr .esp) 4 :: s.wr ∧ s₃.rd = s.rd ∧ Frame [below (s.gpr .esp) 4] s.mem s₃.mem := by
  have r4 : 4 ≤ (s.gpr .esp).toNat := by have := hc.room; omega_using [this]
  have e₁ : s₁.gpr .esp = s.gpr .esp := b₁.other _ (by decide)
  have esp₂ : (pushed [.eax] s₁).gpr .esp = s.gpr .esp - BitVec.ofNat 32 4 := by
    rw [pushed_esp, e₁]; rfl
  have ebx₂ : (pushed [.eax] s₁).gpr .ebx = s.gpr .ebx := by
    rw [pushed_gpr _ _ (by decide), b₁.other _ (by decide)]
  refine ⟨by rw [b₃.other _ (by decide) (by decide) (by decide), esp₂],
    by rw [b₃.other _ (by decide) (by decide) (by decide), ebx₂], by rw [b₃.eax, ebx₂], ?_,
    by rw [b₃.wr, pushed_wr, e₁, b₁.wr]; rfl, by rw [b₃.rd, pushed_rd, b₁.rd], ?_⟩
  · rw [b₃.mem, ← esp₂, show (pushed [.eax] s₁).gpr .esp = (pushed [.eax] s₁).gpr .esp + BitVec.ofNat 32 (4 * 0)
      by simp, pushed_word (rs := [.eax]) (by decide) (by rw [e₁]; exact r4) (by decide)]
    exact b₁.eax
  · rw [b₃.mem, ← b₁.mem, ← e₁]
    exact pushed_frame (rs := [.eax]) (by decide) (by rw [e₁]; exact r4)

/-- The arguments' block, for any lanes, `stride` and `len`: the analysis
does not look at immediates. -/
theorem args_taint (o stride len : Nat) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (thashArgs o stride len)) (.block [] 1024)).isSome = true := by
  rfl

/-- A call of `thash4`, as a piece of its caller: from states where the call
can be made (`TC`), with `scratch` and `esp` given by the caller's entry
state, to the state after it (`TPost`); two runs leak the same. -/
theorem thashCall_piece {Pre : State → Prop} {Pub : State → State → Prop} {A : State → State → Prop}
    {F : Thash4Fam} {n stack o stride len count : Nat} {name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract F n stack count)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stack)
    (hg : Geo F n o stride len) (Sf Ef : State → BitVec 32)
    (hA : ∀ s₀ s, Pre s₀ → A s₀ s → TC F stack s ∧ s.gpr .ebx = Sf s₀ ∧ s.gpr .esp = Ef s₀)
    (hpub : ∀ s₀ s₀', Pre s₀ → Pre s₀' → Pub s₀ s₀' → Sf s₀ = Sf s₀' ∧ Ef s₀ = Ef s₀')
    (hcount : count ≤ 4 := by decide) :
    Piece Pre Pub A (fun s₀ s' => ∃ s, A s₀ s ∧ TPost F n o stride len stack s s' count)
      (thashCall name t4 o stride len) := by
  have hR : ∀ {B : State → State → Prop}, (∀ s₀ s, Pre s₀ → B s₀ s → s.gpr .ebx = Sf s₀ ∧ s.gpr .esp = Ef s₀) →
      ∀ s₀ s₀' s s', Pre s₀ → Pre s₀' → Pub s₀ s₀' → B s₀ s → B s₀' s' → ∀ r ∈ [Reg.esp, .ebx], s.gpr r = s'.gpr r :=
    fun hB s₀ s₀' s s' h₀ h₀' hp b b' r hr => by
      obtain ⟨e₁, e₂⟩ := hpub _ _ h₀ h₀' hp
      obtain ⟨x₁, x₂⟩ := hB _ _ h₀ b
      obtain ⟨y₁, y₂⟩ := hB _ _ h₀' b'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [x₂, y₂, e₂]
      · rw [x₁, y₁, e₁]
  -- the first block
  let B₁ : State → State → Prop := fun s₀ s₁ => ∃ s, A s₀ s ∧ Blk1 s s₁
  have p₁ : Piece Pre Pub A B₁ (.block (scr .eax Layout.oKeccak)) :=
    pieceSse [.esp, .ebx] (fun s₀ s _ ha => (blk1_wp s).mono fun s₁ h => ⟨s, ha, h⟩)
      (hR fun s₀ s h₀ ha => ⟨(hA _ _ h₀ ha).2.1, (hA _ _ h₀ ha).2.2⟩) (by taint_decide)
  have hB₁ : ∀ s₀ s₁, Pre s₀ → B₁ s₀ s₁ → s₁.gpr .ebx = Sf s₀ ∧ s₁.gpr .esp = Ef s₀ := fun s₀ s₁ h₀ ⟨s, ha, b⟩ =>
    ⟨by rw [b.other _ (by decide)]; exact (hA _ _ h₀ ha).2.1, by rw [b.other _ (by decide)]; exact (hA _ _ h₀ ha).2.2⟩
  -- the arguments, in the frame of `ks`
  let A₂ : State → State → Prop := fun s₀ s₂ => ∃ s₁, B₁ s₀ s₁ ∧ s₂ = pushed [.eax] s₁
  let B₃ : State → State → Prop := fun s₀ s₃ => ∃ s₂, A₂ s₀ s₂ ∧ Blk3 o stride len s₂ s₃
  have hB₃ : ∀ s₀ s₃, Pre s₀ → B₃ s₀ s₃ → s₃.gpr .ebx = Sf s₀ ∧ s₃.gpr .esp = Ef s₀ - BitVec.ofNat 32 4 :=
    fun s₀ s₃ h₀ ⟨s₂, ⟨s₁, b₁, e₂⟩, b₃⟩ => by
      obtain ⟨x₁, x₂⟩ := hB₁ _ _ h₀ b₁
      subst e₂
      refine ⟨by rw [b₃.other _ (by decide) (by decide) (by decide), pushed_gpr _ _ (by decide), x₁],
        by rw [b₃.other _ (by decide) (by decide) (by decide), pushed_esp, x₂]; rfl⟩
  have p₃ : Piece Pre Pub A₂ B₃ (.block (thashArgs o stride len)) :=
    pieceSse [.esp, .ebx] (fun s₀ s₂ _ h => (blk3_wp o stride len s₂).mono fun s₃ b => ⟨s₂, h, b⟩)
      (fun s₀ s₀' s s' h₀ h₀' hp ⟨s₁, b₁, e₁⟩ ⟨s₁', b₁', e₁'⟩ r hr => by
        obtain ⟨e₃, e₄⟩ := hpub _ _ h₀ h₀' hp
        obtain ⟨x₁, x₂⟩ := hB₁ _ _ h₀ b₁
        obtain ⟨y₁, y₂⟩ := hB₁ _ _ h₀' b₁'
        subst e₁ e₁'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [pushed_esp, pushed_esp, x₂, y₂, e₄]
        · rw [pushed_gpr _ _ (by decide), pushed_gpr _ _ (by decide), x₁, y₁, e₃])
      (args_taint o stride len)
  -- unpacking the state after the arguments
  have un : ∀ s₀ s₃, Pre s₀ → B₃ s₀ s₃ → ∃ s s₁, A s₀ s ∧ Blk1 s s₁ ∧ Blk3 o stride len (pushed [.eax] s₁) s₃ :=
    fun s₀ s₃ _ ⟨s₂, ⟨s₁, ⟨s, ha, b₁⟩, e₂⟩, b₃⟩ => ⟨s, s₁, ha, b₁, e₂ ▸ b₃⟩
  have hk : ∀ s₀ s₃, Pre s₀ → B₃ s₀ s₃ →
      CallPre (thash4Contract F n stack count) [.edx, .ecx, .eax] (rdT (Ef s₀)) (wrT (Sf s₀) o stride) s₃ := by
    intro s₀ s₃ h₀ hb
    obtain ⟨s, s₁, ha, b₁, b₃⟩ := un _ _ h₀ hb
    obtain ⟨tc, hS, hE⟩ := hA _ _ h₀ ha
    obtain ⟨esp₃, ebx₃, eax₃, ks₃, wr₃, _, f₃⟩ := after_args tc b₁ b₃
    rw [← hS, ← hE]
    refine thash_callPre hg ebx₃ esp₃ eax₃ b₃.ecx b₃.edx ks₃ wr₃ tc.scr tc.fit tc.room tc.stk ?_
    obtain ⟨pk, h⟩ := tc.tab
    exact ⟨pk, F.tab_frame h f₃ fun q _ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (tc.apart (Offset.sub_base _ (by simp only [scratchLen]; omega_using [h₂]))
        (below_sub (by omega_using []) tc.room)).symm⟩
  let B : State → State → Prop := fun s₀ s' => ∃ s, A s₀ s ∧ TPost F n o stride len stack s s' count
  have p₄ : Piece Pre Pub B₃ (fun s₀ s₄ => ∀ m u, Frame [below (Ef s₀) (4 * [Reg.eax].length)] s₄.mem m →
      B s₀ { popped .eax [Reg.eax].length s₄ with mem := m, unknowns := u })
      (Impl.MlKem.X86.callWith [.edx, .ecx, .eax] name t4) := by
    refine Piece.callWith (k := thash4Contract F n stack count) hv.1 hv.2.1 hsp (by simp) (by decide)
      (fun s₀ => rdT (Ef s₀)) (fun s₀ => wrT (Sf s₀) o stride) (fun s₀ s₃ h₀ hb => ?_) hk
      (fun s₀ s₀' s s' h₀ h₀' hp hb hb' => ?_) (fun s₀ s₃ s₄ h₀ hb rd₄ wr₄ cs₄ _ ⟨s₅, f₅, post⟩ m u fm => ?_)
    · obtain ⟨s, s₁, ha, b₁, b₃⟩ := un _ _ h₀ hb
      obtain ⟨tc, _, hE⟩ := hA _ _ h₀ ha
      obtain ⟨esp₃, -⟩ := after_args tc b₁ b₃
      have := tc.room
      rw [esp₃, sub_toNat (by omega_using [this])]
      simp only [List.length_cons, List.length_nil]
      omega_using [this, hsu]
    · obtain ⟨e₁, e₂⟩ := hpub _ _ h₀ h₀' hp
      obtain ⟨x, x₁, xa, xb₁, xb₃⟩ := un _ _ h₀ hb
      obtain ⟨y, y₁, ya, yb₁, yb₃⟩ := un _ _ h₀' hb'
      obtain ⟨xtc, xS, xE⟩ := hA _ _ h₀ xa
      obtain ⟨ytc, yS, yE⟩ := hA _ _ h₀' ya
      obtain ⟨xesp, xebx, xeax, xks, -⟩ := after_args xtc xb₁ xb₃
      obtain ⟨yesp, yebx, yeax, yks, -⟩ := after_args ytc yb₁ yb₃
      have r20x : 20 ≤ (x.gpr .esp).toNat := by have := xtc.room; omega_using [this]
      have r20y : 20 ≤ (y.gpr .esp).toNat := by have := ytc.room; omega_using [this]
      have hesp : s.gpr .esp = s'.gpr .esp := by rw [xesp, yesp, xE, yE, e₂]
      refine ⟨by rw [e₂], by rw [e₁], hesp, ?_⟩
      have ax := fun i hi => callee_arg (s := s) xesp r20x (i := i) hi
      have ay := fun i hi => callee_arg (s := s') yesp r20y (i := i) hi
      refine ⟨by simp only [State.withRegions_gpr]; rw [callEntry_esp', callEntry_esp', hesp],
        by simp only [State.withRegions_gpr]; rw [callEntry_gpr' _ _ (by decide), callEntry_gpr' _ _ (by decide),
          xebx, yebx, xS, yS, e₁],
        ?_, ?_, ?_, ?_⟩ <;> simp only [arg_withRegions]
      · rw [ax 0 (by decide), ay 0 (by decide)]; simp only [List.getElem_cons_succ, List.getElem_cons_zero,
          Nat.reduceSub]; rw [xeax, yeax, xS, yS, e₁]
      · rw [ax 1 (by decide), ay 1 (by decide)]; simp only [List.getElem_cons_succ, List.getElem_cons_zero,
          Nat.reduceSub]; rw [xb₃.ecx, yb₃.ecx]
      · rw [ax 2 (by decide), ay 2 (by decide)]; simp only [List.getElem_cons_zero, Nat.reduceSub]
        rw [xb₃.edx, yb₃.edx]
      · rw [callee_arg3 xesp r20x xks, callee_arg3 yesp r20y yks, xS, yS, e₁]
    · obtain ⟨s, s₁, ha, b₁, b₃⟩ := un _ _ h₀ hb
      obtain ⟨tc, hS, hE⟩ := hA _ _ h₀ ha
      refine ⟨s, ha, thash_tpost hg hcount u tc b₁ b₃ rd₄ wr₄ cs₄ f₅ (by rw [hS, hE]; exact post) (by rw [hE]; exact fm)⟩
  have pf : Piece Pre Pub B₁ B (.frame (.push [.eax])
      (.seq (.block (thashArgs o stride len)) (Impl.MlKem.X86.callWith [.edx, .ecx, .eax] name t4)) (.pop .eax 1)) :=
    Piece.frame (by simp) (by decide) (by decide) (argsBody_nosp o stride len hsp)
      (fun s₀ s₁ h₀ ⟨s, ha, b₁⟩ => by
        rw [b₁.other _ (by decide)]; have := (hA _ _ h₀ ha).1.room; simp only [List.length_cons, List.length_nil]
        omega_using [this])
      (fun s₀ s₀' s s' h₀ h₀' hp hb hb' => by rw [(hB₁ _ _ h₀ hb).2, (hB₁ _ _ h₀' hb').2, (hpub _ _ h₀ h₀' hp).2])
      Ef (fun s₀ s h₀ hb => (hB₁ _ _ h₀ hb).2) (Piece.seq p₃ p₄)
  exact Piece.seq p₁ pf

end VG.Proof.SlhDsa.X86
