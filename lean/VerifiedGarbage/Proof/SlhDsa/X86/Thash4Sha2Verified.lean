module

-- separate module: the proof over any compression function, which does not import SHA-256's variants

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Build
public import VerifiedGarbage.Proof.Sha256.X86.Contract
public import VerifiedGarbage.Proof.MlKem.X86.Piece
import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Out
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Sha256.Stream
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.MlKem.X86.Piece
meta import VerifiedGarbage.Impl.SlhDsa.X86.Thash4Sha2
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA on x86 (32-bit), SHA2's `thash4`: correct and constant time

The code as pieces (`Piece`, `Proof/MlKem/X86/Piece.lean`), each correct and
constant time relative to the entry state: a lane's blocks (`build`, checked
by the taint analysis from `esp`, `ebx`, `esi` and `edi`, which correctness
determines from public data), the call of the compression function in a
frame of its arguments (`Piece.callWith`, from its `Verified`), the output
and the step to the next lane (the taint analysis again); the lanes, a loop
of four (`lanes_piece`); the body and the leaf's frame around it. So
`thash4 name c` meets `thash4Contract sha2Fam 16 36` for every compression
function `c` verified against `Proof.Sha256.compressX86` that keeps `esp`
and uses no stack (`verified_of`). The same leaf around the start and lane 0
alone is `thash1 name c`, which meets `thash4Contract sha2Fam 16 36 1`
(`verified1_of`).

## The compression function, and a lane's output

The call `compress(work + ST, work + BUF, nb, work + SCR)` from the state
`build` leaves (`CS`): the callee's precondition (`call_pre`), and the state
after it (`CR`): `LB`, and the first 16 bytes of the digest of the hash value
in `work[ST]` the lane's `sha2Th` (`call_post`). Then the output, the first
four words of that hash value big-endian (`out_wp`), and the step to the next
lane (`next_wp`), which leave `LB` of the next lane (`tail_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4Sha2

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Proof.SlhDsa.X86.Thash4 (Ctx L32 LA WA E1 outsR out_eq k_stride)
open VG.Proof.SlhDsa.Thash4Sha2 (tb nbOf tail)
open VG.Proof.Sha256 (md)
open VG.Spec.Sha3 (bytesAt)

/-! ## The call -/

section
variable (s₀ : State)

/-- The compression function's readable regions: the blocks, its arguments. -/
def rdC : List Region := [⟨WA s₀, 64 * nb s₀⟩, ⟨(E1 s₀ - BitVec.ofNat 32 16).setWidth 64, 16⟩]

/-- Its writable regions: the hash value and its working space. -/
def wrC : List Region :=
  [⟨(work s₀ + BitVec.ofNat 32 640).setWidth 64, 32⟩, ⟨(work s₀ + BitVec.ofNat 32 672).setWidth 64, 112⟩]

end

/-- The registers pushed as its arguments, the last first. -/
abbrev cargs : List Reg := [.ecx, .edx, .ebx, .eax]

namespace Pre

variable {s₀ : State} (hp : Pre s₀)
include hp

theorem work_lt : (work s₀).toNat + 2400 ≤ 2 ^ 32 := hp.work_fit

/-- `work + o`, as a 32-bit pointer. -/
theorem wk_ea {o : Nat} (h : o < 2400) : (work s₀ + BitVec.ofNat 32 o).setWidth 64 = WA s₀ + BitVec.ofNat 64 o :=
  Proof.MlKem.X86.ea_off (by have := hp.work_lt; omega_using [this, h])

theorem wk_toNat {o : Nat} (h : o < 2400) : (work s₀ + BitVec.ofNat 32 o).toNat = (work s₀).toNat + o := by
  have := hp.work_lt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [h]),
    Nat.mod_eq_of_lt (by omega_using [this, h])]

/-- A region of `work`, apart from the body's stack. -/
theorem stk_wk {d n : Nat} (h : d + n ≤ workLen) :
    Region.Disjoint (below (E1 s₀) 20) ⟨WA s₀ + BitVec.ofNat 64 d, n⟩ :=
  hp.stk_work'.sub_right (Offset.sub_base _ h)

end Pre

theorem below16_sub {E : BitVec 32} (h : 20 ≤ E.toNat) : Region.Sub (below E 16) (below E 20) := below_sub (by decide) h

/-- The callee's precondition, from the state `build` leaves. -/
theorem call_pre {s₀ : State} (hp : Pre s₀) {k : Nat} {s : State} (h : CS s₀ k s) :
    CallPre Proof.Sha256.compressX86 cargs (rdC s₀) (wrC s₀) s := by
  have hE := hp.e1_toNat
  have h36 := hp.sp36
  have hn := hp.nb_le
  have hn1 := hp.nb_pos
  have hesp : s.gpr .esp = E1 s₀ := h.lb.ctx.esp
  have hfit : 4 * cargs.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp, hE]; simp only [List.length_cons, List.length_nil]; omega_using [h36]
  have a0 := callEntry_arg (i := 0) hfit (by decide) (by decide)
  have a1 := callEntry_arg (i := 1) hfit (by decide) (by decide)
  have a2 := callEntry_arg (i := 2) hfit (by decide) (by decide)
  have a3 := callEntry_arg (i := 3) hfit (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceSub,
    Nat.reduceAdd] at a0 a1 a2 a3
  rw [h.eax] at a0; rw [h.lb.ctx.ebx] at a1; rw [h.edx] at a2; rw [h.ecx] at a3
  have e0 : argAddr (pushed cargs s).callEntry 0 = (E1 s₀ - BitVec.ofNat 32 16).setWidth 64 := by
    rw [callEntry_argAddr0, hesp]; rfl
  have cesp : (pushed cargs s).callEntry.gpr .esp = E1 s₀ - BitVec.ofNat 32 20 := by
    rw [callEntry_esp', hesp]; rfl
  have nbN : (BitVec.ofNat 32 (nb s₀)).toNat = nb s₀ := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn])]
  have eS := hp.wk_ea (o := 640) (by decide)
  have eC := hp.wk_ea (o := 672) (by decide)
  have tS := hp.wk_toNat (o := 640) (by decide)
  have tC := hp.wk_toNat (o := 672) (by decide)
  have hW := hp.work_lt
  have stk20 : Region.Sub (below (E1 s₀) 16) (below (E1 s₀) 20) := below16_sub (by omega_using [hE, h36])
  have retS : Region.Sub ⟨(E1 s₀ - BitVec.ofNat 32 20).setWidth 64, 4⟩ (below (E1 s₀) 20) :=
    Region.sub_prefix (by decide)
  have dSt : ∀ R : Region, Region.Sub R (below (E1 s₀) 20) → ∀ {d n : Nat}, d + n ≤ workLen →
      R.Disjoint ⟨WA s₀ + BitVec.ofNat 64 d, n⟩ := fun R hR _ _ hd => (hp.stk_wk hd).sub_left hR
  have blkW : (⟨WA s₀, 64 * nb s₀⟩ : Region) = ⟨WA s₀ + BitVec.ofNat 64 0, 64 * nb s₀⟩ := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [Proof.Sha256.compressX86, arg_withRegions, argAddr_withRegions, State.withRegions_gpr, a0, a1, a2, a3,
      e0, cesp, nbN, eS, eC]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [State.withRegions_rd]; rfl
    · rw [State.withRegions_wr, wrC, eS, eC]
    · exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
    · rw [blkW]; exact Offset.disjoint _ (.inl (by omega_using [hn])) (by omega_using [hn]) (by decide)
    · rw [blkW]; exact Offset.disjoint _ (.inl (by omega_using [hn])) (by omega_using [hn]) (by decide)
    · exact dSt _ stk20 (by decide)
    · exact dSt _ stk20 (by decide)
    · exact dSt _ retS (by decide)
    · exact dSt _ retS (by decide)
    · rw [tS]; omega_using [hW]
    · show (work s₀).toNat + 64 * nb s₀ ≤ 2 ^ 32; omega_using [hW, hn]
    · rw [tC]; omega_using [hW]
    · rw [sub_toNat (by omega_using [hE, h36]), hE]; have := (E0 s₀).isLt; omega_using [this, h36]
  · have hw : workR s₀ ∈ s.wr := by rw [h.lb.ctx.wr, P0_wr, hp.wr]; simp
    refine Covers.of_sub fun r hr => ?_
    simp only [rdC, wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨workR s₀, List.mem_append_right _ (List.mem_cons_of_mem _ hw), 0, by simp,
        by simp only [workLen]; omega_using [hn]⟩
    · exact ⟨below (s.gpr .esp) (4 * cargs.length), List.mem_append_right _ (List.mem_cons_self ..), 0,
        by rw [hesp]; simp, by simp⟩
    · exact ⟨workR s₀, List.mem_append_right _ (List.mem_cons_of_mem _ hw), 640, eS, show 640 + 32 ≤ 2400 by decide⟩
    · exact ⟨workR s₀, List.mem_append_right _ (List.mem_cons_of_mem _ hw), 672, eC, show 672 + 112 ≤ 2400 by decide⟩
  · have hw : workR s₀ ∈ s.wr := by rw [h.lb.ctx.wr, P0_wr, hp.wr]; simp
    refine Covers.of_sub fun r hr => ?_
    simp only [wrC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨workR s₀, List.mem_cons_of_mem _ hw, 640, eS, show 640 + 32 ≤ 2400 by decide⟩
    · exact ⟨workR s₀, List.mem_cons_of_mem _ hw, 672, eC, show 672 + 112 ≤ 2400 by decide⟩

/-- The callee's arguments, and its entry's memory. -/
theorem call_args {s₀ : State} (hp : Pre s₀) {k : Nat} {s : State} (h : CS s₀ k s) :
    arg (pushed cargs s).callEntry 0 = work s₀ + BitVec.ofNat 32 640 ∧
    arg (pushed cargs s).callEntry 1 = work s₀ ∧
    arg (pushed cargs s).callEntry 2 = BitVec.ofNat 32 (nb s₀) ∧
    Frame [below (E1 s₀) 20] s.mem (pushed cargs s).callEntry.mem := by
  have hE := hp.e1_toNat
  have h36 := hp.sp36
  have hesp : s.gpr .esp = E1 s₀ := h.lb.ctx.esp
  have hfit : 4 * cargs.length + 4 ≤ (s.gpr .esp).toNat := by
    rw [hesp, hE]; simp only [List.length_cons, List.length_nil]; omega_using [h36]
  have a0 := callEntry_arg (i := 0) hfit (by decide) (by decide)
  have a1 := callEntry_arg (i := 1) hfit (by decide) (by decide)
  have a2 := callEntry_arg (i := 2) hfit (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceSub,
    Nat.reduceAdd] at a0 a1 a2
  have fc := callEntry_frame hfit (by decide : Reg.esp ∉ cargs)
  rw [hesp] at fc
  exact ⟨a0.trans h.eax, a1.trans h.lb.ctx.ebx, a2.trans h.edx, fc⟩

/-- After the call: the lane's context, and the hash value in `work[ST]`,
whose digest's first 16 bytes are the lane's tweakable hash. -/
structure CR (s₀ : State) (k : Nat) (s : State) : Prop where
  lb : LB s₀ k s
  hash : ∀ pk, MidTable pk s₀.mem (WA s₀) →
    (md.digest (md.stateAt s.mem (WA s₀ + BitVec.ofNat 64 640))).take 16 = sha2Th pk (msg s₀ k) 16

theorem stateAt_reloc {m m' : Mem} {p q : Addr}
    (h : ∀ i < 32, m' (q + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    Spec.Sha256.stateAt m' q = Spec.Sha256.stateAt m p := by
  apply Vector.ext; intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW]
  congr 1
  refine Mem.read_eq_of_bytes fun i hi => ?_
  rw [Mem.extractLsb'_read _ _ hi, add_ofNat, add_ofNat, h _ (by omega_using [hi, hj])]

theorem compressBlocks_md (h : Spec.Sha256.HashValue) (m : Mem) (p : Addr) (n : Nat) :
    Spec.Sha256.compressBlocks h m p n = md.compressBlocks h m p n := rfl

/-- The state after the call, from the callee's postcondition. -/
theorem call_post {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {c : Prog isa} (hst : stackUse c = 0)
    {s s' : State} (h : CS s₀ k s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hcs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (hf : Frame (wrC s₀ ++ [below (s.gpr .esp) (4 * cargs.length + stackUse c + 4)]) s.mem s'.mem)
    (hpost : ∃ s₂ : State, Frame [below (s.gpr .esp) (4 * cargs.length)] s₂.mem s'.mem ∧
      Proof.Sha256.compressX86.post ((pushed cargs s).callEntry.withRegions (rdC s₀) (wrC s₀)) s₂) :
    CR s₀ k s' := by
  have hE := hp.e1_toNat
  have h36 := hp.sp36
  have hn := hp.nb_le
  have hl := hp.len_lo
  have hX := msg_len s₀ k
  have hesp : s.gpr .esp = E1 s₀ := h.lb.ctx.esp
  have eS := hp.wk_ea (o := 640) (by decide)
  have eC := hp.wk_ea (o := 672) (by decide)
  have hW := hp.work_lt
  obtain ⟨a0, a1, a2, fc⟩ := call_args hp h
  obtain ⟨s₂, f₂, post⟩ := hpost
  refine ⟨h.lb.mem hp (by omega_using [hk]) (rs := wrC s₀ ++ [below (s.gpr .esp) (4 * cargs.length + stackUse c + 4)])
    (fun r hr => ?_) hf hrd hwr (hcs _ (by decide)) (hcs _ (by decide)) (hcs _ (by decide)) (hcs _ (by decide)),
    fun pk hm => ?_⟩
  · simp only [wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [eS]; exact .inl (Offset.sub_base _ (by decide))
    · rw [eC]; exact .inl (Offset.sub_base _ (by decide))
    · rw [hst, hesp]; exact .inr fun _ h => h
  -- the hash value
  have dS : ∀ {d n : Nat}, d + n ≤ workLen → ∀ r ∈ [below (E1 s₀) 20], Region.Disjoint ⟨WA s₀ + BitVec.ofNat 64 d, n⟩ r :=
    fun hd r hr => by simp only [List.mem_singleton] at hr; subst hr; exact (hp.stk_wk hd).symm
  have f₂' : Frame [below (E1 s₀) 20] s₂.mem s'.mem := f₂.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hesp]
    exact ⟨_, List.mem_singleton_self _, below_sub (by decide) (by omega_using [hE, h36])⟩
  have p₁ : Spec.Sha256.stateAt s'.mem (WA s₀ + BitVec.ofNat 64 640) =
      Spec.Sha256.stateAt s₂.mem (WA s₀ + BitVec.ofNat 64 640) :=
    Proof.Sha256.Stream.stateAt_congr fun i hi =>
      f₂'.bytes (R := ⟨WA s₀ + BitVec.ofNat 64 640, 32⟩) (dS (by decide)) (show 32 ≤ 2 ^ 64 by decide) hi
  have nbN : (BitVec.ofNat 32 (nb s₀)).toNat = nb s₀ := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn])]
  replace post : Spec.Sha256.stateAt s₂.mem ((arg (pushed cargs s).callEntry 0).setWidth 64) =
      Spec.Sha256.compressBlocks (Spec.Sha256.stateAt (pushed cargs s).callEntry.mem
        ((arg (pushed cargs s).callEntry 0).setWidth 64)) (pushed cargs s).callEntry.mem
        ((arg (pushed cargs s).callEntry 1).setWidth 64) (arg (pushed cargs s).callEntry 2).toNat := post
  rw [a0, a1, a2, eS, nbN] at post
  have p₂ : Spec.Sha256.stateAt (pushed cargs s).callEntry.mem (WA s₀ + BitVec.ofNat 64 640) =
      Spec.Sha256.stateAt s₀.mem (WA s₀ + BitVec.ofNat 64 1600) :=
    stateAt_reloc fun i hi => by
      rw [fc.bytes (R := ⟨WA s₀ + BitVec.ofNat 64 640, 32⟩) (dS (by decide)) (show 32 ≤ 2 ^ 64 by decide) hi,
        h.st i hi, add_ofNat]
  have p₃ : md.compressBlocks (Spec.Sha256.stateAt s₀.mem (WA s₀ + BitVec.ofNat 64 1600)) (pushed cargs s).callEntry.mem
      (WA s₀) (nb s₀) = md.compressList (Spec.Sha256.stateAt s₀.mem (WA s₀ + BitVec.ofNat 64 1600)) (tail (msg s₀ k))
        (nb s₀) :=
    md.compressBlocks_eq fun j hj => by
      have e := fc.bytes (R := ⟨WA s₀, 64 * nb s₀⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hp.stk_work'.sub_right (Region.sub_prefix (by simp only [workLen]; omega_using [hn])) ).symm)
        (show 64 * nb s₀ ≤ 2 ^ 64 by omega_using [hn]) hj
      rw [e, h.blk j hj, Proof.SlhDsa.Thash4Sha2.tail_getD (by omega_using [hX, hl]) (by rw [hX]; exact hj)]
  have hm' : Spec.Sha256.stateAt s₀.mem (WA s₀ + BitVec.ofNat 64 1600) =
      md.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1 := hm
  show (md.digest (Spec.Sha256.stateAt s'.mem (WA s₀ + BitVec.ofNat 64 640))).take 16 = _
  rw [p₁, post, p₂, compressBlocks_md, p₃, hm', Proof.SlhDsa.Thash4Sha2.sha2Th_blocks pk _ (by omega_using [hX, hl]), hX]

/-! ## The output -/

/-- Byte `j` of the output, from the hash value at `p`. -/
abbrev outByte (m : Mem) (p : Addr) (j : Nat) : Byte :=
  (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8

/-- The first 16 bytes of the digest of the hash value at `p`. -/
theorem digest_take16 (m : Mem) (p : Addr) :
    (md.digest (md.stateAt m p)).take 16 = (List.range 16).map (outByte m p) := by
  rw [Proof.Sha256.digest_eq]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, VG.Proof.MdStream.bytes32, List.append_nil]
  rfl

/-- While output `k` is written from the state `t`: `i` doublewords of it. -/
def OX (s₀ : State) (k : Nat) (t : State) (i : Nat) (u : State) : Prop :=
  (∀ r, r ≠ .eax → u.gpr r = t.gpr r) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧
    Cont u.mem (outAt 16 s₀ k) (outByte t.mem (WA s₀ + BitVec.ofNat 64 640)) (4 * i) ∧
    Frame [⟨outAt 16 s₀ k, 16⟩] t.mem u.mem

theorem out_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {t : State} (h : LB s₀ k t) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.out) t (OX s₀ k t 4) := by
  have hof := hp.out_fit
  have hst := hp.shake.stride_lt
  refine wp_range_flatMap (M := isa) (OX s₀ k t) (fun i u hi hu => ?_) 4 (Nat.le_refl _) t
    ⟨fun _ _ => rfl, rfl, rfl, fun j hj => absurd hj (by omega_using []), Frame.refl _ _⟩
  obtain ⟨g, r, w, c, f⟩ := hu
  have hwa : addr (work s₀) (640 + 4 * i) = WA s₀ + BitVec.ofNat 64 (640 + 4 * i) :=
    hp.shake.work_addr (by simp only [workLen]; omega_using [hi])
  refine wp_ldm (b := .ebx) (B := work s₀) (o := 640 + 4 * i) (by rw [g _ (by decide)]; exact h.ctx.ebx)
    (by rw [r, w, hwa]; exact hp.shake.work_inRW h.ctx (by simp only [workLen]; omega_using [hi])) fun u₁ v₁ => ?_
  refine wp_bswap fun u₂ v₂ => ?_
  have ho : 48 + 4 * i < stride s₀ := by omega_using [hi, hof]
  have ha : addr (L32 s₀ k) (48 + 4 * i) = outAt 16 s₀ k + BitVec.ofNat 64 (4 * i) := by
    rw [hp.shake.lane_addr hk ho, Thash4.out_byte]
  refine wp_stm (b := .esi) (B := L32 s₀ k) (o := 48 + 4 * i)
    (by rw [v₂.other _ (by decide), v₁.other _ (by decide), g _ (by decide)]; exact h.esi)
    (by rw [ha, v₂.wr, v₁.wr, w, Thash4.out_byte]; exact hp.shake.out_in h.ctx hk (by omega_using [hi, hof]))
    fun u₃ v₃ => WP.block_nil ⟨fun q hq => by rw [v₃.gpr, v₂.other _ hq, v₁.other _ hq, g _ hq],
      by rw [v₃.rd, v₂.rd, v₁.rd, r], by rw [v₃.wr, v₂.wr, v₁.wr, w], ?_, ?_⟩
  · rw [v₃.mem, v₂.gpr, v₁.gpr, v₂.mem, v₁.mem, ha, hwa, Nat.mul_succ]
    refine cont_writeW32 c (by omega_using [hi]) fun j hj => ?_
    rw [bswap_byte _ hj, outByte, show (4 * i + j) / 4 = i by omega_using [hj],
      show (4 * i + j) % 4 = j by omega_using [hj], add_ofNat]
    congr 1
    exact f.readW (r := ⟨WA s₀ + BitVec.ofNat 64 (640 + 4 * i), 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((hp.shake.out_work hk).sub_right (Offset.sub_base _ (by simp only [workLen]; omega_using [hi]))).symm)
      (by decide)
  · rw [v₃.mem, v₂.mem, v₁.mem, ha]
    exact f.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))

/-! ## The next lane -/

theorem next_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {t : State} (hc : Ctx s₀ t)
    (hsi : t.gpr .esi = L32 s₀ k) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.next) t fun t' => Ctx s₀ t' ∧ t'.mem = t.mem ∧
      t'.gpr .esi = L32 s₀ (k + 1) ∧ t'.gpr .edi = t.gpr .edi ∧ isa.eval .ne t' = some (decide (k + 1 < 4)) := by
  have hs := hp.shake
  have hst := Thash4.step_wp hs hk hc hsi
  have hb : WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.next) t fun t' => t'.gpr .edi = t.gpr .edi := by
    refine wp_addm (b := .esp) rfl (hc.argIn hs (i := 1) (by decide)) fun t₁ u₁ => ?_
    have c₁ : Ctx s₀ t₁ := hc.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
    refine wp_ldm (b := .esp) rfl (c₁.argIn hs (i := 1) (by decide)) fun t₂ u₂ => ?_
    have c₂ : Ctx s₀ t₂ := c₁.regs u₂.rd u₂.wr u₂.mem (u₂.other _ (by decide)) (u₂.other _ (by decide))
    refine wp_imul3 fun t₃ u₃ => ?_
    have c₃ : Ctx s₀ t₃ := c₂.regs u₃.rd u₃.wr u₃.mem (u₃.other _ (by decide)) (u₃.other _ (by decide))
    refine wp_addm (b := .esp) rfl (c₃.argIn hs (i := 0) (by decide)) fun t₄ u₄ => ?_
    refine wp_cmp fun t₅ u₅ _ _ => WP.block_nil ?_
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  exact (WP.and hst hb).mono fun _ ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, e, d⟩

/-- The output, and the step to the next lane. -/
theorem tail_wp {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 4) {t : State} (h : CR s₀ k t) :
    WP isa (.block (Impl.SlhDsa.X86.Thash4Sha2.out ++ Impl.SlhDsa.X86.Thash4Sha2.next)) t fun t' =>
      LB s₀ (k + 1) t' ∧ isa.eval .ne t' = some (decide (k + 1 < 4)) := by
  have hs := hp.shake
  refine WP.block_append ((out_wp hp hk h.lb).mono fun u ⟨g, r, w, c, f⟩ => ?_)
  have cu : Ctx s₀ u := h.lb.ctx.mem hs r w (g _ (by decide)) (g _ (by decide)) f (fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq; exact hs.out_args hk)
  refine (next_wp hp hk cu (by rw [g _ (by decide)]; exact h.lb.esi)).mono fun t' ⟨c', m', si', bp', ev'⟩ =>
    ⟨⟨c', si', by rw [bp', g _ (by decide), h.lb.edi], ?_, fun pk hm j hj => ?_⟩, ev'⟩
  · rw [m', chg, Thash4.outsR_succ]
    refine (h.lb.frame.mono fun q hq => ?_).trans (f.mono fun q hq => ?_)
    · simp only [chg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with hq | hq <;> [exact .inl (.inl hq); exact .inr hq]
    · simp only [List.mem_singleton] at hq
      simp [hq]
  · rw [m']
    by_cases hjk : j < k
    · rw [← h.lb.done pk hm j hjk]
      exact Proof.MlKem.bytesAt_congr fun i hi => f.bytes (R := ⟨outAt 16 s₀ j, 16⟩)
        (fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq
          exact Thash4.Pre.out_out hs hk (by omega_using [hj, hk]) (by omega_using [hjk]))
        (show 16 ≤ 2 ^ 64 by decide) hi
    · obtain rfl : j = k := by omega_using [hj, hjk]
      rw [← h.hash pk hm, digest_take16]
      simp only [bytesAt]
      exact List.map_congr_left fun i hi => c i (by have := List.mem_range.mp hi; omega_using [this])


open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr Piece LeafEnd LeafPost)
open VG.Proof.SlhDsa.X86.Thash4 (Ctx L32 LA WA E1 outsR out_eq k_stride ctx_P0)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.Sha256 (md)

/-- The public data. -/
abbrev Pub : State → State → Prop := (thash4Contract sha2Fam 16 36).pub

/-- Within lane `k`, correctness determines `esp`, `ebx`, `esi` and `edi` from public data. -/
theorem lb_regs {s₀ s₀' s s' : State} {k : Nat} (hp : Pub s₀ s₀') (h : LB s₀ k s) (h' : LB s₀' k s') :
    ∀ r ∈ [Reg.esp, .ebx, .esi, .edi], s.gpr r = s'.gpr r := by
  obtain ⟨e0, e1, a0, a1, a2, _⟩ := hp
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h.ctx.esp, h'.ctx.esp]; simp only [E1, E0, e0]
  · rw [h.ctx.ebx, h'.ctx.ebx]; exact e1
  · rw [h.esi, h'.esi]; simp only [L32, lanes, stride, a0, a1]
  · rw [h.edi, h'.edi, a2]

theorem lb_regs3 {s₀ s₀' s s' : State} {k : Nat} (hp : Pub s₀ s₀') (h : LB s₀ k s) (h' : LB s₀' k s') :
    ∀ r ∈ [Reg.esp, .ebx, .esi], s.gpr r = s'.gpr r := fun r hr =>
  lb_regs hp h h' r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)

/-! ## A lane -/

theorem build_piece {k : Nat} (hk : k < 4) :
    Piece Pre Pub (fun s₀ s => LB s₀ k s) (fun s₀ s => CS s₀ k s) Impl.SlhDsa.X86.Thash4Sha2.build :=
  pieceSse [.esp, .ebx, .esi, .edi] (fun _ _ hp h => build_wp hp hk h)
    (fun _ _ _ _ _ _ hp h h' => lb_regs hp h h') (by taint_decide)

theorem tail_piece {k : Nat} (hk : k < 4) :
    Piece Pre Pub (fun s₀ s => CR s₀ k s) (fun s₀ s => LB s₀ (k + 1) s ∧ isa.eval .ne s = some (decide (k + 1 < 4)))
      (.block (Impl.SlhDsa.X86.Thash4Sha2.out ++ Impl.SlhDsa.X86.Thash4Sha2.next)) :=
  pieceSse [.esp, .ebx, .esi] (fun _ _ hp h => tail_wp hp hk h)
    (fun _ _ _ _ _ _ hp h h' => lb_regs3 hp h.lb h'.lb) (by taint_decide)

/-- The registers a call takes its arguments from, in two runs. -/
theorem cs_regs {s₀ s₀' s s' : State} {k : Nat} (hp : Pub s₀ s₀') (h : CS s₀ k s) (h' : CS s₀' k s') :
    ∀ r ∈ cargs, s.gpr r = s'.gpr r := by
  obtain ⟨_, e1, _, _, a2, _⟩ := hp
  have ew : work s₀ = work s₀' := e1
  have en : nb s₀ = nb s₀' := by simp only [nb, msgLen, a2]
  intro r hr
  simp only [cargs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h.ecx, h'.ecx, ew]
  · rw [h.edx, h'.edx, en]
  · rw [h.lb.ctx.ebx, h'.lb.ctx.ebx, ew]
  · rw [h.eax, h'.eax, ew]

theorem call_piece {name : String} {c : Prog isa} (hv : Verified X86.target c Proof.Sha256.compressX86)
    (hsp : NoSp c) (hst : stackUse c = 0) {k : Nat} (hk : k < 4) :
    Piece Pre Pub (fun s₀ s => CS s₀ k s) (fun s₀ s => CR s₀ k s) (Impl.MlKem.X86.callWith cargs name c) := by
  refine Piece.callWith (k := Proof.Sha256.compressX86) (rs := cargs) hv.1 hv.2.1 hsp (by simp) (by decide) rdC wrC
    (fun s₀ s hp h => ?_) (fun _ _ hp h => call_pre hp h) (fun s₀ s₀' s s' hp₀ _ hpub h h' => ?_)
    (fun _ _ _ hp h hrd hwr hcs hf hpost => call_post hp hk hst h hrd hwr hcs hf hpost)
  · rw [h.lb.ctx.esp, hp.e1_toNat, hst]; have := hp.sp36; simp only [cargs, List.length_cons, List.length_nil]
    omega_using [this]
  · have hesp : s.gpr .esp = s'.gpr .esp := lb_regs hpub h.lb h'.lb .esp (by decide)
    have hr := cs_regs hpub h h'
    obtain ⟨e0, e1, _, _, a2, _⟩ := hpub
    have hfit : 4 * cargs.length + 4 ≤ (s.gpr .esp).toNat := by
      rw [h.lb.ctx.esp, hp₀.e1_toNat]; have := hp₀.sp36; simp only [cargs, List.length_cons, List.length_nil]
      omega_using [this]
    have ha := fun i (hi : i < 4) => callEntry_arg_eq (rs := cargs) (by decide) hfit hesp hr (i := i) hi
    refine ⟨by simp only [rdC, WA, work, nb, msgLen, E1, E0, e0, e1, a2], by simp only [wrC, work, e1], hesp, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (pushed cargs s).callEntry.gpr .esp = (pushed cargs s').callEntry.gpr .esp
      rw [callEntry_esp', callEntry_esp', hesp]
    · exact ha 0 (by decide)
    · exact ha 1 (by decide)
    · exact ha 2 (by decide)
    · exact ha 3 (by decide)

theorem lane_piece {name : String} {c : Prog isa} (hv : Verified X86.target c Proof.Sha256.compressX86)
    (hsp : NoSp c) (hst : stackUse c = 0) {k : Nat} (hk : k < 4) :
    Piece Pre Pub (fun s₀ s => LB s₀ k s) (fun s₀ s => LB s₀ (k + 1) s ∧ isa.eval .ne s = some (decide (k + 1 < 4)))
      (Impl.SlhDsa.X86.Thash4Sha2.lane name c) :=
  Piece.seq (build_piece hk) (Piece.seq (call_piece hv hsp hst hk) (tail_piece hk))

/-! ## The body -/

theorem start_wp {s₀ : State} (hp : Pre s₀) :
    WP isa (.block Impl.SlhDsa.X86.Thash4Sha2.start) (P0 s₀) (LB s₀ 0) := by
  have hs := hp.shake
  have c₀ := ctx_P0 hs
  refine wp_ldm (b := .esp) rfl (c₀.argIn hs (i := 0) (by decide)) fun s₁ u₁ => ?_
  have c₁ : Ctx s₀ s₁ := c₀.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
  refine wp_ldm (b := .esp) rfl (c₁.argIn hs (i := 2) (by decide)) fun s₂ u₂ => WP.block_nil ?_
  refine ⟨c₁.regs u₂.rd u₂.wr u₂.mem (u₂.other _ (by decide)) (u₂.other _ (by decide)), ?_, ?_, ?_,
    fun _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rw [u₂.other _ (by decide), u₁.gpr, c₀.argV 0 (by decide)]; simp [L32]
  · rw [u₂.gpr, c₁.argV 2 (by decide)]
  · rw [u₂.mem, u₁.mem]; exact Frame.refl _ _

theorem start_piece :
    Piece Pre Pub (fun s₀ s => s = P0 s₀) (fun s₀ s => LB s₀ 0 s) (.block Impl.SlhDsa.X86.Thash4Sha2.start) :=
  pieceSse [.esp] (fun _ _ hp e => e ▸ start_wp hp) (fun s₀ s₀' s s' _ _ hp e e' r hr => by
    simp only [List.mem_singleton] at hr; subst hr e e'
    rw [P0_esp, P0_esp]; simp only [E0, hp.1]) (by taint_decide)

theorem body_piece {name : String} {c : Prog isa} (hv : Verified X86.target c Proof.Sha256.compressX86)
    (hsp : NoSp c) (hst : stackUse c = 0) :
    Piece Pre Pub (fun s₀ s => s = P0 s₀) (fun s₀ s => LB s₀ 4 s)
      (.seq (.block Impl.SlhDsa.X86.Thash4Sha2.start) (.loop (Impl.SlhDsa.X86.Thash4Sha2.lane name c) .ne)) :=
  Piece.seq start_piece (Piece.loop (fun k s₀ s => LB s₀ k s) (by decide) fun _ hk => lane_piece hv hsp hst hk)

/-! ## `esp`, and the stack -/

theorem lane_nosp {name : String} {c : Prog isa} (hsp : NoSp c) : NoSp (Impl.SlhDsa.X86.Thash4Sha2.lane name c) :=
  NoSp.seq (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.loop (NoSp.of_all (by kernel_rfl)))
      (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.loop (NoSp.of_all (by kernel_rfl)))
        (NoSp.of_all (by kernel_rfl))))))
    (NoSp.seq (NoSp.callWith hsp) (NoSp.of_all (by kernel_rfl)))

theorem lane_fp {name : String} {c : Prog isa} (hsp : noFp c = true) : noFp (Impl.SlhDsa.X86.Thash4Sha2.lane name c) = true :=
  noFp_seq (noFp_seq (by kernel_rfl) (noFp_seq (noFp_loop (by kernel_rfl))
      (noFp_seq (by kernel_rfl) (noFp_seq (noFp_loop (by kernel_rfl))
        (by kernel_rfl)))))
    (noFp_seq (Fp.callWith hsp) (by kernel_rfl))

theorem body_nosp {name : String} {c : Prog isa} (hsp : NoSp c) :
    NoSp (.seq (.block Impl.SlhDsa.X86.Thash4Sha2.start) (.loop (Impl.SlhDsa.X86.Thash4Sha2.lane name c) .ne)) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.loop (lane_nosp hsp))

theorem body_fp {name : String} {c : Prog isa} (hsp : noFp c = true) :
    noFp (.seq (.block Impl.SlhDsa.X86.Thash4Sha2.start) (.loop (Impl.SlhDsa.X86.Thash4Sha2.lane name c) .ne)) = true :=
  noFp_seq (by kernel_rfl) (noFp_loop (lane_fp hsp))

/-- The code writes `esp` only in its frames and calls. -/
theorem thash4_nosp {name : String} {c : Prog isa} (hsp : NoSp c) :
    NoSp (Impl.SlhDsa.X86.Thash4Sha2.thash4 name c) := NoSp.leaf (body_nosp hsp)

/-- The code writes `esp` only in its frames and calls. -/
theorem thash4_fp {name : String} {c : Prog isa} (hsp : noFp c = true) :
    noFp (Impl.SlhDsa.X86.Thash4Sha2.thash4 name c) = true := Fp.leaf (body_fp hsp)

/-- Its frames and calls take 36 bytes of stack and the compression function's: the leaf's frame (16), the
call's arguments (16) and return address (4). -/
theorem thash4_stack (name : String) (c : Prog isa) :
    stackUse (Impl.SlhDsa.X86.Thash4Sha2.thash4 name c) = 36 + stackUse c := by
  simp only [Impl.SlhDsa.X86.Thash4Sha2.thash4, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Thash4Sha2.lane,
    Impl.SlhDsa.X86.Thash4Sha2.build, Impl.MlKem.X86.callWith, stackUse, frameBytes, Impl.MlKem.X86.saveRegs,
    List.length_cons, List.length_nil, Nat.zero_max, Nat.max_zero, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd,
    Nat.reduceMul]
  exact Nat.add_comm _ _

/-! ## The leaf -/

namespace Pre

variable {s₀ : State} (hp : Pre s₀)
include hp

theorem frame_stk : (frameR s₀).Disjoint (below (E1 s₀) 20) := by
  have h₁ := hp.sp36
  simp only [E0] at h₁
  intro a ha hb
  simp only [Region.Contains] at ha hb
  have := (s₀.gpr .esp).isLt
  bv_omega

theorem ret_stk : (Proof.MlKem.X86.retR s₀).Disjoint (below (E1 s₀) 20) := by
  have h₁ := hp.sp36; have h₃ := hp.sp'
  simp only [E0] at h₁
  intro a ha hb
  simp only [Region.Contains] at ha hb
  have := (s₀.gpr .esp).isLt
  bv_omega

/-- The leaf's frame and the return address are apart from what the body
changes, after `L` lanes. -/
theorem chg_ok {L : Nat} (hL : L ≤ 4) :
    ∀ r ∈ chg s₀ L, (frameR s₀).Disjoint r ∧ (Proof.MlKem.X86.retR s₀).Disjoint r := by
  have hs := hp.shake
  intro r hr
  simp only [chg, outsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · have hj : j < 4 := Nat.lt_of_lt_of_le hj hL
    exact ⟨hs.frame_lanes.sub_right (hp.out_sub hj), hp.ret_lanes.sub_right (hp.out_sub hj)⟩
  · exact ⟨hs.frame_work.sub_right (bufR_work s₀), hp.ret_work.sub_right (bufR_work s₀)⟩
  · exact ⟨hp.frame_stk, hp.ret_stk⟩

end Pre

/-- The leaf's postcondition, after `L` lanes, gives the contract's for
their outputs. -/
theorem post_of {L : Nat} (hL : L ≤ 4) {s₀ s' : State} (hp : Pre s₀)
    (h : LeafPost (fun s => LeafEnd s₀ (chg s₀ L) s ∧ Done s₀ L s.mem) s₀ s') :
    abiPreserved s₀ s' ∧ (thash4Contract sha2Fam 16 36 L).post s₀ s' := by
  obtain ⟨abi, _, _, s, ⟨le, dn⟩, fl, _⟩ := h
  refine ⟨abi, fun pk hm k hk => ?_, ?_⟩
  · show _ = sha2Th pk (msg s₀ k) 16
    rw [← dn pk hm k hk]
    refine Proof.MlKem.bytesAt_congr fun i hi => fl.bytes (R := ⟨outAt 16 s₀ k, 16⟩) (fun r hr => ?_)
      (show 16 ≤ 2 ^ 64 by decide) hi
    simp only [List.mem_singleton] at hr; subst hr
    exact (hp.chg_ok hL _ (by simp [chg, outsR]; exact ⟨k, hk, rfl⟩)).1.symm
  · have f₀ := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
      (by rw [Proof.MlKem.X86.saveRegs_len]; exact hp.shake.sp16)
    rw [Proof.MlKem.X86.saveRegs_len] at f₀
    have hfr : Region.Sub (frameR s₀) (below (s₀.gpr .esp) 36) := below_sub (by decide) hp.sp
    refine (f₀.sub fun r hr => ?_).trans ((le.frame.sub fun r hr => ?_).trans (fl.sub fun r hr => ?_))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨below (s₀.gpr .esp) 36, by simp [thash4Changes], hfr⟩
    · simp only [chg, outsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
      · refine ⟨_, ?_, fun _ h => h⟩
        simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]
        exact .inl ⟨j, Nat.lt_of_lt_of_le hj hL, rfl⟩
      · exact ⟨⟨(work s₀).setWidth 64, 1600⟩, by simp [thash4Changes], fun _ h => h⟩
      · exact ⟨below (s₀.gpr .esp) 36, by simp [thash4Changes], hp.stk_sub⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨below (s₀.gpr .esp) 36, by simp [thash4Changes], hfr⟩

/-- The leaf around a body that hashes the first `L` lanes. -/
theorem leaf_piece_of {L : Nat} (hL : L ≤ 4) {body : Prog isa} (hsp : NoSp body) (hfp : noFp body = true)
    (hb : Piece Pre Pub (fun s₀ s => s = P0 s₀) (fun s₀ s => LB s₀ L s) body) :
    Piece Pre Pub (fun s₀ s => s = s₀) (fun s₀ s' => abiPreserved s₀ s' ∧ (thash4Contract sha2Fam 16 36 L).post s₀ s')
      (Impl.MlKem.X86.leaf body) :=
  (Piece.leaf (B := fun s₀ s => LeafEnd s₀ (chg s₀ L) s ∧ Done s₀ L s.mem) (fun s₀ => chg s₀ L) hsp hfp
    (fun s₀ h => ⟨h.shake.sp16, by have := h.sp'; simp only [E0]; omega_using [this]⟩)
    (fun s₀ h => h.chg_ok hL) (fun _ _ _ _ hp => by simp only [E0, hp.1])
    (hb.mono (fun _ _ _ h => h) fun _ _ _ h =>
      have le : LeafEnd _ _ _ := ⟨h.frame, by rw [h.ctx.esp, P0_esp], h.ctx.rd, h.ctx.wr⟩
      ⟨le, le, h.done⟩)).mono (fun _ _ _ h => h)
    fun _ _ hp h => post_of hL hp h

theorem leaf_piece {name : String} {c : Prog isa} (hv : Verified X86.target c Proof.Sha256.compressX86)
    (hsp : NoSp c) (hfp : noFp c = true) (hst : stackUse c = 0) :
    Piece Pre Pub (fun s₀ s => s = s₀) (fun s₀ s' => abiPreserved s₀ s' ∧ (thash4Contract sha2Fam 16 36).post s₀ s')
      (Impl.SlhDsa.X86.Thash4Sha2.thash4 name c) :=
  leaf_piece_of (Nat.le_refl 4) (body_nosp hsp) (body_fp hfp) (body_piece hv hsp hst)

/-- `thash1`'s body: the start, and lane 0. -/
theorem body1_piece {name : String} {c : Prog isa} (hv : Verified X86.target c Proof.Sha256.compressX86)
    (hsp : NoSp c) (hst : stackUse c = 0) :
    Piece Pre Pub (fun s₀ s => s = P0 s₀) (fun s₀ s => LB s₀ 1 s)
      (.seq (.block Impl.SlhDsa.X86.Thash4Sha2.start) (Impl.SlhDsa.X86.Thash4Sha2.lane name c)) :=
  (Piece.seq start_piece (lane_piece hv hsp hst (k := 0) (by decide))).mono (fun _ _ _ h => h)
    fun _ _ _ h => h.1

theorem body1_nosp {name : String} {c : Prog isa} (hsp : NoSp c) :
    NoSp (.seq (.block Impl.SlhDsa.X86.Thash4Sha2.start) (Impl.SlhDsa.X86.Thash4Sha2.lane name c)) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (lane_nosp hsp)

theorem body1_fp {name : String} {c : Prog isa} (hsp : noFp c = true) :
    noFp (.seq (.block Impl.SlhDsa.X86.Thash4Sha2.start) (Impl.SlhDsa.X86.Thash4Sha2.lane name c)) = true :=
  noFp_seq (by kernel_rfl) (lane_fp hsp)

/-- `thash1` writes `esp` only in its frames and calls. -/
theorem thash1_nosp {name : String} {c : Prog isa} (hsp : NoSp c) :
    NoSp (Impl.SlhDsa.X86.Thash4Sha2.thash1 name c) := NoSp.leaf (body1_nosp hsp)

/-- `thash1` writes `esp` only in its frames and calls. -/
theorem thash1_fp {name : String} {c : Prog isa} (hsp : noFp c = true) :
    noFp (Impl.SlhDsa.X86.Thash4Sha2.thash1 name c) = true := Fp.leaf (body1_fp hsp)

/-- Its frames and calls take `thash4`'s stack. -/
theorem thash1_stack (name : String) (c : Prog isa) :
    stackUse (Impl.SlhDsa.X86.Thash4Sha2.thash1 name c) = 36 + stackUse c := by
  simp only [Impl.SlhDsa.X86.Thash4Sha2.thash1, Impl.MlKem.X86.leaf, Impl.SlhDsa.X86.Thash4Sha2.lane,
    Impl.SlhDsa.X86.Thash4Sha2.build, Impl.MlKem.X86.callWith, stackUse, frameBytes, Impl.MlKem.X86.saveRegs,
    List.length_cons, List.length_nil, Nat.zero_max, Nat.max_zero, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd,
    Nat.reduceMul]
  exact Nat.add_comm _ _

/-! ## A state satisfying the precondition -/

/-- The hash value after the block of the key of 16 zero bytes. -/
def midHV : Spec.Sha256.HashValue :=
  md.compressList Spec.Sha256.H0 (List.replicate 16 0 ++ Spec.SlhDsa.toByte 0 (64 - (List.replicate 16 (0 : Byte)).length)) 1

/-- `midHV` as its 32 bytes at `1600` (little-endian words); zeros elsewhere. -/
def tabByte (x : Addr) : Byte :=
  if 1600 ≤ x.toNat ∧ x.toNat < 1632 then (midHV.toList.getD ((x.toNat - 1600) / 4) 0).extractLsb' (8 * ((x.toNat - 1600) % 4)) 8
  else 0

/-- `thash4(0x10000, 128, 64, 0x20000)`, with `work` at 0 holding `midHV`. -/
def sat : State :=
  Proof.MlKem.X86.satState (fun a => bif Nat.beq a.toNat 0x5006 then 0x01 else bif Nat.beq a.toNat 0x5008 then 0x80
      else bif Nat.beq a.toNat 0x500C then 0x40 else bif Nat.beq a.toNat 0x5012 then 0x02 else tabByte a)
    [⟨0x5004, 12⟩, ⟨0x5010, 4⟩] [⟨0x10000, 512⟩, ⟨0, 2400⟩, ⟨0x20000, 512⟩]

theorem sat_tab : MidTable (List.replicate 16 0) sat.mem ((sat.gpr .ebx).setWidth 64) := by
  show Spec.Sha256.stateAt _ (_ + BitVec.ofNat 64 1600) = midHV
  apply Vector.ext
  intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW, Nat.reduceDiv]
  rw [show (sat.gpr .ebx).setWidth 64 + BitVec.ofNat 64 1600 = BitVec.ofNat 64 1600 from rfl, ← BitVec.ofNat_add]
  refine (congrArg (BitVec.setWidth 32) (Mem.read_eq_of_bytes (v := midHV[j]) fun i hi => ?_)).trans
    (BitVec.setWidth_eq _)
  have ha : (BitVec.ofNat 64 (1600 + 4 * j) + BitVec.ofNat 64 i).toNat = 1600 + 4 * j + i := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj, hi])]
  have hne : ∀ c : Nat, 1632 ≤ c → Nat.beq (1600 + 4 * j + i) c = false := fun c hc =>
    Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega_using [hj, hi, hc, this]
  show (bif Nat.beq _ 0x5006 then _ else _) = _
  rw [ha, hne _ (by decide), hne _ (by decide), hne _ (by decide), hne _ (by decide)]
  simp only [Bool.cond_false, tabByte, ha]
  rw [ite_eq_left ⟨by omega_using [], by omega_using [hj, hi]⟩, show (1600 + 4 * j + i - 1600) / 4 = j by omega_using [hi],
    show (1600 + 4 * j + i - 1600) % 4 = i by omega_using [hi]]
  simp [List.getD_eq_getElem?_getD, hj]

theorem sat_pre : Pre sat := by
  obtain a0 : arg sat 0 = 0x10000 := by decide
  obtain a1 : arg sat 1 = 128 := by decide
  obtain a2 : arg sat 2 = 64 := by decide
  obtain a3 : arg sat 3 = 0x20000 := by decide
  obtain e0 : argAddr sat 0 = 0x5004 := by decide
  obtain e3 : argAddr sat 3 = 0x5010 := by decide
  obtain esp : sat.gpr .esp = 0x5000 := rfl
  have tab := sat_tab
  obtain ebx : sat.gpr .ebx = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, tab⟩,
    ?_⟩ <;>
    simp only [argsR, kargR, lanesR, workR, ksR, retR, lanes, stride, msgLen, ks, work, a0, a1, a2, a3, e0, e3, esp,
      ebx, workLen]
  all_goals first
    | rfl
    | decide
    | (apply Region.disjoint_of_sep; decide)
    | exact ⟨by decide, by decide⟩

theorem verified_of {name : String} {c : Prog isa} (hv : Verified X86.target c Proof.Sha256.compressX86)
    (hsp : NoSp c) (hfp : noFp c = true) (hst : stackUse c = 0) :
    Verified X86.target (Impl.SlhDsa.X86.Thash4Sha2.thash4 name c) (thash4Contract sha2Fam 16 36) :=
  Piece.verified (leaf_piece hv hsp hfp hst) ⟨sat, sat_pre⟩

/-- `thash1 name c` meets `thash4`'s contract for lane 0. -/
theorem verified1_of {name : String} {c : Prog isa} (hv : Verified X86.target c Proof.Sha256.compressX86)
    (hsp : NoSp c) (hfp : noFp c = true) (hst : stackUse c = 0) :
    Verified X86.target (Impl.SlhDsa.X86.Thash4Sha2.thash1 name c) (thash4Contract sha2Fam 16 36 1) :=
  Piece.verified (leaf_piece_of (by decide) (body1_nosp hsp) (body1_fp hfp) (body1_piece hv hsp hst)) ⟨sat, sat_pre⟩

end VG.Proof.SlhDsa.X86.Thash4Sha2
