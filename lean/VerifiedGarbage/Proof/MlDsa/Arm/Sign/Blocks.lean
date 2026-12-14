module
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Call

import VerifiedGarbage.Proof.MlKem.Arm.Loops
public import VerifiedGarbage.Proof.MlDsa.Pack.Written
import VerifiedGarbage.Proof.MlKem.Arm.Add
import VerifiedGarbage.Proof.MlKem.Arm.Common
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-DSA signing on ARMv7: the blocks between the calls

As on x86-64: what the function's own instructions do, in its layout: copies
(`copy_okB`, with ML-KEM's `copy_loop`), stores of a byte or of a word
(`setB_okB`, `setW_okB`), the AND of a result into `r11` (`and11_ok`), the
counters in `scratch` (`addW_ok`, `decW_ok`), and the loops over polynomials
(`loopOk_ok`, `loopR_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Spec.MlDsa (integerToBytes)
open VG.Spec.Sha3 (bytesAt)


/-! ## The word loop -/

section
variable {s : State} {x y c : BitVec 32}

theorem copyWBody_ok (h0 : s.gpr .r0 = x) (h1 : s.gpr .r1 = y) (h2 : s.gpr .r2 = c)
    (ir : InRegions (s.rd ++ s.wr) (State.addr (x + BitVec.ofNat 32 0)) 4)
    (ow : InRegions s.wr (State.addr (y + BitVec.ofNat 32 0)) 4) :
    WP isa (.block copyWBody) s fun s' =>
      s'.gpr .r0 = x + 4 ∧ s'.gpr .r1 = y + 4 ∧ s'.gpr .r2 = c - 1 ∧ s'.z = (c - 1 == 0) ∧
      s'.mem = s.mem.writeW (State.addr (y + BitVec.ofNat 32 0))
        (s.mem.readW (State.addr (x + BitVec.ofNat 32 0)) 32) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ ∀ r ∈ preserved, s'.gpr r = s.gpr r := by
  run_block [copyWBody, h0, h1, h2, ir, ow, preserved,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_self, and_true]

end

/-- A word written is its four bytes written. -/
theorem written_word32 (m : Mem) (out : Addr) (v : BitVec 32) :
    VG.Proof.MlDsa.Pack.Written m (m.writeW out v) out 4 (fun j => v.extractLsb' (8 * j) 8) := by
  intro x
  simp only [Mem.writeW, show 32 / 8 = 4 by rfl, Mem.write]
  rfl

/-- After copying `k` of `N` words from `S` to `D`. -/
structure CopyWInv (S D : BitVec 32) (N : Nat) (s₀ : State) (k : Nat) (s : State) : Prop where
  r0 : s.gpr .r0 = S + BitVec.ofNat 32 (4 * k)
  r1 : s.gpr .r1 = D + BitVec.ofNat 32 (4 * k)
  r2 : s.gpr .r2 = BitVec.ofNat 32 (1 * (N - k))
  cs : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [⟨State.addr D, 4 * N⟩] s₀.mem s.mem
  bytes : ∀ t < 4 * k, s.mem (State.addr D + BitVec.ofNat 64 t) = s₀.mem (State.addr S + BitVec.ofNat 64 t)

theorem copyW_step {S D : BitVec 32} {N : Nat} {s₀ : State} (fS : S.toNat + 4 * N ≤ 2 ^ 32)
    (fD : D.toNat + 4 * N ≤ 2 ^ 32) (hN : 4 * N < 2 ^ 32)
    (hd : (⟨State.addr S, 4 * N⟩ : Region).Disjoint ⟨State.addr D, 4 * N⟩)
    (cr : Covers [⟨State.addr S, 4 * N⟩] (s₀.rd ++ s₀.wr)) (cw : Covers [⟨State.addr D, 4 * N⟩] s₀.wr)
    {k : Nat} (hk : k < N) {s : State} (h : CopyWInv S D N s₀ k s) :
    WP isa (.block copyWBody) s fun s' => CopyWInv S D N s₀ (k + 1) s' ∧ s'.z = decide (k + 1 = N) := by
  have eS : State.addr (S + BitVec.ofNat 32 (4 * k) + BitVec.ofNat 32 0) = State.addr S + BitVec.ofNat 64 (4 * k) := by
    rw [VG.Proof.MlKem.Arm.addr_ptr _ _ _ (by omega_using [fS, hk])]; simp
  have eD : State.addr (D + BitVec.ofNat 32 (4 * k) + BitVec.ofNat 32 0) = State.addr D + BitVec.ofNat 64 (4 * k) := by
    rw [VG.Proof.MlKem.Arm.addr_ptr _ _ _ (by omega_using [fD, hk])]; simp
  have cS : (⟨State.addr S, 4 * N⟩ : Region).Contains (State.addr S + BitVec.ofNat 64 (4 * k)) 4 :=
    VG.Proof.MlKem.Arm.contains_off (by omega_using [hk]) (by omega_using [fS, hk])
  have cD : (⟨State.addr D, 4 * N⟩ : Region).Contains (State.addr D + BitVec.ofNat 64 (4 * k)) 4 :=
    VG.Proof.MlKem.Arm.contains_off (by omega_using [hk]) (by omega_using [fS, hk])
  refine WP.mono (copyWBody_ok h.r0 h.r1 h.r2 (by rw [eS, h.rd, h.wr]; exact cr _ _ ⟨_, List.mem_singleton_self _, cS⟩)
    (by rw [eD, h.wr]; exact cw _ _ ⟨_, List.mem_singleton_self _, cD⟩))
    fun s' ⟨r0, r1, r2, z, m, rd, wr, sp, cs⟩ => ?_
  have hw : VG.Proof.MlDsa.Pack.Written s.mem s'.mem (State.addr D + BitVec.ofNat 64 (4 * k)) 4
      (fun j => s₀.mem (State.addr S + BitVec.ofNat 64 (4 * k + j))) := by
    rw [m, eD, eS]
    refine (written_word32 s.mem _ (s.mem.readW (State.addr S + BitVec.ofNat 64 (4 * k)) 32)).congr fun j hj => ?_
    simp only [Mem.readW, BitVec.setWidth_eq]
    rw [Mem.extractLsb'_read _ _ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.frame _ fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact hd _ (VG.Proof.MlKem.Arm.contains_off (show 4 * k + j + 1 ≤ 4 * N by omega_using [hk, hj])
        (by omega_using [fS, hk, hj]))
  obtain ⟨hf', hb'⟩ := VG.Proof.MlDsa.Pack.Written.step h.frame h.bytes hw (by omega_using [hk]) (by omega_using [hN])
  refine ⟨⟨?_, ?_, ?_, fun r hr => (cs r hr).trans (h.cs r hr), rd.trans h.rd, wr.trans h.wr,
    sp.trans h.sp, hf', fun t ht => hb' t (by omega_using [ht])⟩, ?_⟩
  · rw [r0]; exact VG.Proof.MlKem.Arm.Add.ptr_succ _ 4 k
  · rw [r1]; exact VG.Proof.MlKem.Arm.Add.ptr_succ _ 4 k
  · rw [r2]; exact VG.Proof.MlKem.Arm.count_sub (k := 1) hk
  · rw [z]; exact VG.Proof.MlKem.Arm.count_z (k := 1) hk (by decide) (by omega_using [hN])

/-- `4 N` bytes copied from `S` to `D` a word at a time, with the pointers and
the count of words set up in `r0`–`r2`. -/
theorem copyW_loop {S D : BitVec 32} {N : Nat} {s₀ : State} (fS : S.toNat + 4 * N ≤ 2 ^ 32)
    (fD : D.toNat + 4 * N ≤ 2 ^ 32) (hN : 4 * N < 2 ^ 32) (hN0 : 0 < N)
    (hd : (⟨State.addr S, 4 * N⟩ : Region).Disjoint ⟨State.addr D, 4 * N⟩)
    (cr : Covers [⟨State.addr S, 4 * N⟩] (s₀.rd ++ s₀.wr)) (cw : Covers [⟨State.addr D, 4 * N⟩] s₀.wr)
    (h0 : s₀.gpr .r0 = S) (h1 : s₀.gpr .r1 = D) (h2 : s₀.gpr .r2 = BitVec.ofNat 32 N) :
    WP isa (.loop (.block copyWBody) .ne) s₀ fun s =>
      (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧
      Frame [⟨State.addr D, 4 * N⟩] s₀.mem s.mem ∧
      bytesAt s.mem (State.addr D) (4 * N) = bytesAt s₀.mem (State.addr S) (4 * N) :=
  VG.Proof.MlKem.Arm.wp_loop_ne (CopyWInv S D N s₀) hN0 (fun k hk s h => copyW_step fS fD hN hd cr cw hk h)
    (fun s h => ⟨h.cs, h.rd, h.wr, h.sp, h.frame, by
      simp only [bytesAt]
      exact List.map_congr_left fun i hi => h.bytes i (List.mem_range.mp hi)⟩)
    ⟨by rw [h0]; simp, by rw [h1]; simp, by rw [h2]; simp, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _,
      fun t ht => absurd ht (by omega_using [ht])⟩

/-- The same for a length in bytes, a multiple of 4. -/
theorem copyW_loopB {S D : BitVec 32} {len : Nat} {s₀ : State} (fS : S.toNat + len ≤ 2 ^ 32)
    (fD : D.toNat + len ≤ 2 ^ 32) (hlen : len < 2 ^ 32) (hl0 : 0 < len) (h4 : len % 4 = 0)
    (hd : (⟨State.addr S, len⟩ : Region).Disjoint ⟨State.addr D, len⟩)
    (cr : Covers [⟨State.addr S, len⟩] (s₀.rd ++ s₀.wr)) (cw : Covers [⟨State.addr D, len⟩] s₀.wr)
    (h0 : s₀.gpr .r0 = S) (h1 : s₀.gpr .r1 = D) (h2 : s₀.gpr .r2 = BitVec.ofNat 32 (len / 4)) :
    WP isa (.loop (.block copyWBody) .ne) s₀ fun s =>
      (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧
      Frame [⟨State.addr D, len⟩] s₀.mem s.mem ∧ bytesAt s.mem (State.addr D) len = bytesAt s₀.mem (State.addr S) len := by
  have e : 4 * (len / 4) = len := by omega_using [h4]
  have h := copyW_loop (N := len / 4) (by rw [e]; exact fS) (by rw [e]; exact fD) (by rw [e]; exact hlen)
    (by omega_using [hl0, h4]) (by rw [e]; exact hd) (by rw [e]; exact cr) (by rw [e]; exact cw) h0 h1 h2
  rw [e] at h
  exact h

section
variable {D : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay D rbs wbs s)
include L

/-! ## Copies -/

/-- What a copy of `n` bytes from `src` to `dst` needs of the layout. -/
def copyChk (bs wbs : List (Reg × Nat)) (dst src : Ptr) (n : Nat) : Bool :=
  inB wbs dst n && inB bs src n && sepB bs src n dst n && decide (0 < n) && decide (src.1 ∈ bases) &&
    decide (dst.1 ∈ bases) && decide (n % 4 = 0)

omit L in
theorem copyChk_spec {bs wbs : List (Reg × Nat)} {dst src : Ptr} {n : Nat} (hc : copyChk bs wbs dst src n = true) :
    inB wbs dst n = true ∧ inB bs src n = true ∧ sepB bs src n dst n = true ∧ 0 < n ∧ src.1 ∈ bases ∧
      dst.1 ∈ bases ∧ n % 4 = 0 := by
  simp only [copyChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

omit L in
theorem copySetup_ok {dst src : Ptr} {n : Nat} (b1 : src.1 ∈ bases) (b2 : dst.1 ∈ bases) (s : State) :
    WP isa (.block (lea .r0 src ++ lea .r1 dst ++ movi .r2 (n / 4))) s fun s1 =>
      s1.gpr .r0 = s.gpr src.1 + BitVec.ofNat 32 src.2 ∧ s1.gpr .r1 = s.gpr dst.1 + BitVec.ofNat 32 dst.2 ∧
        s1.gpr .r2 = BitVec.ofNat 32 (n / 4) ∧ Keep argRegs s s1 := by
  have h := setArgsTo_ok [.r0, .r1, .r2] [.ptr src, .ptr dst, .imm (n / 4)] (by decide) (by decide)
    (by simp [Arg.ok, b1, b2]) s
  simp only [setArgsTo, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Arg.mov] at h
  rw [List.append_assoc]
  refine WP.mono h fun s1 ⟨hA, k⟩ => ⟨hA (.r0, .ptr src) (by simp), hA (.r1, .ptr dst) (by simp), hA (.r2, .imm (n / 4)) (by simp),
    k.mono (by decide)⟩

theorem copy_okB {dst src : Ptr} {n : Nat} (hc : copyChk (rbs ++ wbs) wbs dst src n = true) :
    WP isa (copy dst src n) s fun s' => PPostB D s s' [(dst, n)] ∧ CS s s' ∧
      bytesAt s'.mem (pa s dst) n = bytesAt s.mem (pa s src) n := by
  obtain ⟨w, i, d, h0, b1, b2, h4⟩ := copyChk_spec hc
  have id : inB (rbs ++ wbs) dst n = true := (sepB_spec d).2.1
  unfold copy
  refine WP.seq (WP.mono (copySetup_ok b1 b2 s) fun s1 ⟨g0, g1, g2, k⟩ => ?_)
  have as := L.pa32 i h0
  have ad := L.pa32 id h0
  refine WP.mono (copyW_loopB (L.fit i h0) (L.fit id h0) (L.lenlt i) h0 h4
    (by rw [as, ad]; exact L.disj d) (by rw [as, k.rd, k.wr]; exact L.cR i) (by rw [ad, k.wr]; exact L.cW w)
    g0 g1 g2) fun s' ⟨hcs, rd, wr, sp, hf, hb⟩ => ?_
  rw [ad] at hf
  rw [ad, as, k.mem] at hb
  rw [k.mem] at hf
  have c : CS s s' := fun r hr hl => (hcs r hr).trans (k.cs r hr hl)
  exact ⟨PostB.of_cs c (rd.trans k.rd) (wr.trans k.wr) (sp.trans k.sp) hf, c, hb⟩

/-! ## Stores -/

omit L in
theorem encodable_small {v : Nat} (hv : v < 256) : encodable (BitVec.ofNat 32 v) = true := by
  unfold encodable; rw [List.any_eq_true]
  refine ⟨0, by simp, ?_⟩
  have : (BitVec.ofNat 32 v).rotateLeft 0 = BitVec.ofNat 32 v := by
    rw [BitVec.rotateLeft_def]; simp [BitVec.ushiftRight_eq_zero]
  rw [this]; simp; omega_using [hv]

omit L in
/-- What a store of the block through `r0` leaves. -/
theorem postB_store {s' : State} {p : Ptr} {l : Nat}
    (hg : ∀ r, r ≠ .r0 → s'.gpr r = s.gpr r) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hsp : s'.sp = s.sp)
    (hf : Frame [⟨pa s p, l⟩] s.mem s'.mem) : PPostB D s s' [(p, l)] ∧ CS s s' :=
  have c : CS s s' := fun r hr _ => hg r fun h => by subst h; exact absurd hr (by decide)
  ⟨PostB.of_cs c hrd hwr hsp hf, c⟩

theorem setB_okB {p : Ptr} {v : Nat} (hv : v < 256) (ho : p.2 < 4096) (hb : p.1 ∈ bases)
    (hc : inB wbs p 1 = true) :
    WP isa (.block (setB p v)) s fun s' => PPostB D s s' [(p, 1)] ∧ CS s s' ∧
      s'.mem = s.mem.writeW (pa s p) (BitVec.ofNat 8 v) := by
  have e := L.pa32W hc (by decide)
  have hw : InRegions s.wr (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 1 := by rw [e]; exact L.iW hc
  have h0 : p.1 ≠ .r0 := fun h => by revert hb; rw [h]; decide
  have enc := encodable_small hv
  have hr : WP isa (.block (setB p v)) s fun s' => s'.mem = s.mem.writeW (pa s p) (BitVec.ofNat 8 v) ∧
      (∀ r, r ≠ .r0 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    unfold setB
    run_block [hw, ho, enc, h0]
    refine ⟨by rw [e]; congr 1; apply BitVec.eq_of_toNat_eq; simp, fun r hr => by simp [hr], trivial⟩
  refine WP.mono hr fun s' ⟨hm, hg, hrd, hwr, hsp⟩ => ?_
  have hf : Frame [⟨pa s p, 1⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  exact ⟨(postB_store (D := D) hg hrd hwr hsp hf).1, (postB_store (D := D) hg hrd hwr hsp hf).2, hm⟩

theorem setW_okB {p : Ptr} {v : Nat} (ho : p.2 < 4096) (hb : p.1 ∈ bases) (hc : inB wbs p 4 = true) :
    WP isa (.block (setW p v)) s fun s' => PPostB D s s' [(p, 4)] ∧ CS s s' ∧
      s'.mem = s.mem.writeW (pa s p) (BitVec.ofNat 32 v) := by
  have e := L.pa32W hc (by decide)
  have hw : InRegions s.wr (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 4 := by rw [e]; exact L.iW hc
  have h0 : p.1 ≠ .r0 := fun h => by revert hb; rw [h]; decide
  have hr : WP isa (.block (setW p v)) s fun s' => s'.mem = s.mem.writeW (pa s p) (BitVec.ofNat 32 v) ∧
      (∀ r, r ≠ .r0 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    unfold setW movi
    run_block [hw, ho, h0]
    refine ⟨by rw [e, movi_val], fun r hr => by simp [hr], trivial⟩
  refine WP.mono hr fun s' ⟨hm, hg, hrd, hwr, hsp⟩ => ?_
  have hf : Frame [⟨pa s p, 4⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  exact ⟨(postB_store (D := D) hg hrd hwr hsp hf).1, (postB_store (D := D) hg hrd hwr hsp hf).2, hm⟩

end

/-! ## Results in `r11` -/

/-- A result (1 or 0) as a register. -/
abbrev bit (b : Prop) [Decidable b] : BitVec 32 := if b then 1 else 0

theorem and11_ok (s : State) :
    WP isa (.block [.dp .and .r11 .r11 (.reg .r0)]) s fun s' =>
      s'.gpr .r11 = s.gpr .r11 &&& s.gpr .r0 ∧ Keep [.r11] s s' := by
  run_block []
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr; simp [hr]

theorem bit_and {a b : Prop} [Decidable a] [Decidable b] {x y : BitVec 32} (hx : x = bit a)
    (hy : y = if b then 1 else 0) : x &&& y = bit (a ∧ b) := by
  subst hx hy
  by_cases ha : a <;> by_cases hb : b <;> simp [bit, ha, hb]

/-- A block that writes `r11` alone, and flags, leaves `PostB` but for `r11`. -/
theorem postB11 {D : Nat} {s s' : State} (k : Keep [.r11] s s') (W : List Region) :
    PostB D s s' W ∧ ∀ r ∈ preserved, r ≠ .lr → r ≠ .r11 → s'.gpr r = s.gpr r :=
  ⟨⟨k.rd, k.wr, fun r hr => k.gpr r (by revert hr; decide +revert), k.sp, by rw [k.mem]; exact Frame.refl _ _⟩,
    fun r _ _ hne => k.gpr r (by simpa using hne)⟩

/-! ## Counters -/

/-- A block writing registers `rs` and memory only. -/
def KeepM (rs : List Reg) (s s' : State) : Prop :=
  (∀ r, r ∉ rs → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp

/-- `[p] ← [p] + v`, through `r0` (`v` encodable). -/
theorem addW_ok (p : Ptr) (v : Nat) (ho : p.2 < 4096) (h0 : p.1 ≠ .r0) (hv : encodable (BitVec.ofNat 32 v) = true)
    (s : State) (hw : InRegions s.wr (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 4) :
    WP isa (.block [.ldr .r0 p.1 p.2, .dp .add .r0 .r0 (.imm (BitVec.ofNat 32 v)), .str .r0 p.1 p.2]) s fun s' =>
      s'.mem = s.mem.writeW (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2))
        (s.mem.readW (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 32 + BitVec.ofNat 32 v) ∧ KeepM [.r0] s s' := by
  have hr : InRegions (s.rd ++ s.wr) (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 4 := Covers.right (Covers.one hw) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  run_block [hw, hr, ho, h0, hv]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr; simp [hr]

/-- `[p] ← [p] - 1`, through `r0`, and `Z` set when it is 0. -/
theorem decW_ok (p : Ptr) (ho : p.2 < 4096) (h0 : p.1 ≠ .r0) (s : State)
    (hw : InRegions s.wr (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 4) :
    WP isa (.block [.ldr .r0 p.1 p.2, .subs .r0 .r0 (.imm 1), .str .r0 p.1 p.2]) s fun s' =>
      (s'.mem = s.mem.writeW (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2))
        (s.mem.readW (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 32 - 1) ∧
        s'.z = (s.mem.readW (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 32 - 1 == 0)) ∧ KeepM [.r0] s s' := by
  have hr : InRegions (s.rd ++ s.wr) (State.addr (s.gpr p.1 + BitVec.ofNat 32 p.2)) 4 := Covers.right (Covers.one hw) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  run_block [hw, hr, ho, h0]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr; simp [hr]

/-! ## Loops over polynomials, with the index in `r10` -/

/-- A block that writes `r10` alone, and flags, leaves `PostB`. -/
theorem post10 {D : Nat} {s s' : State} (k : Keep [.r10] s s') {W : List Region} : PostB D s s' W :=
  ⟨k.rd, k.wr, fun r hr => k.gpr r (by revert hr; decide +revert), k.sp, by rw [k.mem]; exact Frame.refl _ _⟩

/-- The index of a loop from 0. -/
theorem zero10_ok (s : State) (D : Nat) : WP isa (.block [.mov .r10 (.imm 0)]) s fun s' => PPostB D s s' [] ∧
    s'.gpr .r11 = s.gpr .r11 ∧ s'.gpr .r10 = BitVec.ofNat 32 0 := by
  have h : WP isa (.block [.mov .r10 (.imm 0)]) s fun s' => s'.gpr .r10 = BitVec.ofNat 32 0 ∧ Keep [.r10] s s' := by
    run_block []
    refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_singleton] at hr; simp [hr]
  exact WP.mono h fun s' ⟨h10, k⟩ => ⟨post10 k, k.gpr _ (by decide), h10⟩

theorem add10 {x : BitVec 32} {k : Nat} (h : x = BitVec.ofNat 32 k) : x + 1 = BitVec.ofNat 32 (k + 1) := by
  rw [h, BitVec.ofNat_add]; rfl

theorem cmp10 {k n : Nat} (hn : n < 256) (hk : k < n) :
    (BitVec.ofNat 32 (k + 1) == BitVec.ofNat 32 n) = decide (k + 1 = n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega_arith

theorem okCmp_ok {n k : Nat} (D : Nat) (hn : n < 256) (hk : k < n) {s : State}
    (h10 : s.gpr .r10 = BitVec.ofNat 32 (k + 1)) :
    WP isa (.block [.cmp .r10 (.imm (BitVec.ofNat 32 n))]) s fun s' => PPostB D s s' [] ∧
      s'.gpr .r11 = s.gpr .r11 ∧ s'.gpr .r10 = s.gpr .r10 ∧ s'.z = decide (k + 1 = n) := by
  have enc := encodable_small hn
  have h : WP isa (.block [.cmp .r10 (.imm (BitVec.ofNat 32 n))]) s fun s' =>
      s'.z = (s.gpr .r10 == BitVec.ofNat 32 n) ∧ Keep [] s s' := by
    run_block [enc]
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
      show _ = 0#32 + _ ↔ _
      rw [BitVec.zero_add]
    · simp
  refine WP.mono h fun s' ⟨z, k'⟩ => ⟨post10 (k'.mono fun _ h => absurd h List.not_mem_nil), k'.gpr _ List.not_mem_nil,
    k'.gpr _ List.not_mem_nil, by rw [z, h10, cmp10 hn hk]⟩

/-- `okStep` after the check of polynomial `k`. -/
theorem okStep_ok {n k : Nat} (D : Nat) (hn : n < 256) (hk : k < n) {s : State}
    (h10 : s.gpr .r10 = BitVec.ofNat 32 k) :
    WP isa (okStep n) s fun s' => PPostB D s s' [] ∧ s'.gpr .r11 = s.gpr .r11 ∧
      s'.gpr .r10 = BitVec.ofNat 32 (k + 1) ∧ s'.z = decide (s.gpr .r11 = 0 ∨ k + 1 = n) := by
  have h : WP isa (.block [.dp .add .r10 .r10 (.imm 1), .cmp .r11 (.imm 0)]) s fun s' =>
      s'.gpr .r10 = s.gpr .r10 + 1 ∧ s'.z = (s.gpr .r11 == 0) ∧ Keep [.r10] s s' := by
    run_block []
    refine ⟨trivial, by simp, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_singleton] at hr; simp [hr]
  refine WP.seq (WP.mono h fun s₁ ⟨g10, z, k₁⟩ => ?_)
  rw [add10 h10] at g10
  have P₁ : PPostB D s s₁ [] := post10 k₁
  have e11 : s₁.gpr .r11 = s.gpr .r11 := k₁.gpr _ (by decide)
  refine WP.ite (M := isa) (!(s.gpr .r11 == 0)) (show some (!s₁.z) = _ by rw [z]) (fun hb => ?_) fun hb => ?_
  · have hne : s.gpr .r11 ≠ 0 := by simpa using hb
    refine WP.mono (okCmp_ok D hn hk g10) fun s₂ ⟨P₂, f11, f10, z₂⟩ => ⟨PostB.trans P₁ P₂ (fun _ h => h) fun _ h => absurd h List.not_mem_nil,
      f11.trans e11, f10.trans g10, ?_⟩
    rw [z₂]; simp only [hne, false_or]
  · have he : s.gpr .r11 = 0 := by simpa using hb
    refine WP.block_nil ⟨P₁, e11, g10, ?_⟩
    rw [z]; simp only [he, true_or, decide_true, beq_self_eq_true]

/-- The end of an iteration of `loopR`. -/
theorem rStep_ok {n k : Nat} (D : Nat) (hn : n < 256) (hk : k < n) {s : State}
    (h10 : s.gpr .r10 = BitVec.ofNat 32 k) :
    WP isa (.block [.dp .add .r10 .r10 (.imm 1), .cmp .r10 (.imm (BitVec.ofNat 32 n))]) s fun s' => PPostB D s s' [] ∧
      s'.gpr .r11 = s.gpr .r11 ∧ s'.gpr .r10 = BitVec.ofNat 32 (k + 1) ∧ s'.z = decide (k + 1 = n) := by
  rw [show ([.dp .add .r10 .r10 (.imm 1), .cmp .r10 (.imm (BitVec.ofNat 32 n))] : List Instr) =
    [.dp .add .r10 .r10 (.imm 1)] ++ [.cmp .r10 (.imm (BitVec.ofNat 32 n))] from rfl, WP.block_append_iff]
  have h : WP isa (.block [.dp .add .r10 .r10 (.imm 1)]) s fun s' =>
      s'.gpr .r10 = s.gpr .r10 + 1 ∧ Keep [.r10] s s' := by
    run_block []
    refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_singleton] at hr; simp [hr]
  refine WP.mono h fun s₁ ⟨g10, k₁⟩ => ?_
  rw [add10 h10] at g10
  exact WP.mono (okCmp_ok D hn hk g10) fun s₂ ⟨P₂, f11, f10, z₂⟩ =>
    ⟨PostB.trans (W₁ := []) (post10 k₁) P₂ (fun _ h => h) fun _ h => absurd h List.not_mem_nil,
      f11.trans (k₁.gpr _ (by decide)), f10.trans g10, z₂⟩

theorem eval_ne (s : State) {b : Bool} (h : s.z = b) : isa.eval .ne s = some (!b) := by rw [← h]; rfl

/-- `loopOk` under invariants: each check from `I k` to `I (k + 1)` with its
index in `r10`, and `I k` kept by the code between them (but for its index);
it ends in `I k` after the last check, or after the first that leaves
`r11 = 0`. -/
theorem loopOk_ok {D n : Nat} (h0 : 0 < n) (hn : n < 256) {body : Prog isa} {I : Nat → State → Prop}
    (hst : ∀ k ≤ n, ∀ s s₁, I k s → PPostB D s s₁ [] → s₁.gpr .r11 = s.gpr .r11 → I k s₁)
    (h : ∀ k < n, ∀ s, I k s → s.gpr .r10 = BitVec.ofNat 32 k →
      WP isa body s fun s' => I (k + 1) s' ∧ s'.gpr .r10 = s.gpr .r10) {s : State} (hs : I 0 s) :
    WP isa (loopOk body n) s fun s' => ∃ k ≤ n, I k s' ∧ (k = n ∨ s'.gpr .r11 = 0) := by
  refine WP.seq (WP.mono (zero10_ok s D) fun s₁ ⟨P₁, e₁, g₁⟩ => ?_)
  refine WP.loop (M := isa) (fun m s => ∃ k, m = n - k ∧ k < n ∧ I k s ∧ s.gpr .r10 = BitVec.ofNat 32 k)
    (fun m s ⟨k, hm, hk, hI, h10⟩ => ?_) n s₁ ⟨0, rfl, h0, hst 0 (Nat.zero_le _) _ _ hs P₁ e₁, g₁⟩
  refine WP.seq (WP.mono (h k hk s hI h10) fun s₂ ⟨I₂, g₂⟩ => ?_)
  refine WP.mono (okStep_ok D hn hk (g₂.trans h10)) fun s₃ ⟨P₃, e₃, g₃, z₃⟩ => ?_
  have I₃ := hst (k + 1) hk _ _ I₂ P₃ e₃
  rw [eval_ne s₃ z₃]
  by_cases hd : s₂.gpr .r11 = 0 ∨ k + 1 = n
  · refine .inl ⟨by rw [decide_eq_true hd]; rfl, k + 1, hk, I₃, hd.symm.imp id fun h => e₃.trans h⟩
  · have hne : ¬ k + 1 = n := fun h => hd (.inr h)
    exact .inr ⟨by rw [decide_eq_false hd]; rfl, n - (k + 1), by omega_using [hm, hk], k + 1, rfl, by omega_using [hk, hne], I₃, g₃⟩

/-- `loopR` under invariants, as `loopOk_ok`. -/
theorem loopR_ok {D n : Nat} (h0 : 0 < n) (hn : n < 256) {body : Prog isa} {I : Nat → State → Prop}
    (hst : ∀ k ≤ n, ∀ s s₁, I k s → PPostB D s s₁ [] → s₁.gpr .r11 = s.gpr .r11 → I k s₁)
    (h : ∀ k < n, ∀ s, I k s → s.gpr .r10 = BitVec.ofNat 32 k →
      WP isa body s fun s' => I (k + 1) s' ∧ s'.gpr .r10 = s.gpr .r10) {s : State} (hs : I 0 s) :
    WP isa (loopR body n) s (I n) := by
  refine WP.seq (WP.mono (zero10_ok s D) fun s₁ ⟨P₁, e₁, g₁⟩ => ?_)
  refine WP.loop (M := isa) (fun m s => ∃ k, m = n - k ∧ k < n ∧ I k s ∧ s.gpr .r10 = BitVec.ofNat 32 k)
    (fun m s ⟨k, hm, hk, hI, h10⟩ => ?_) n s₁ ⟨0, rfl, h0, hst 0 (Nat.zero_le _) _ _ hs P₁ e₁, g₁⟩
  refine WP.seq (WP.mono (h k hk s hI h10) fun s₂ ⟨I₂, g₂⟩ => ?_)
  refine WP.mono (rStep_ok D hn hk (g₂.trans h10)) fun s₃ ⟨P₃, e₃, g₃, z₃⟩ => ?_
  have I₃ := hst (k + 1) hk _ _ I₂ P₃ e₃
  rw [eval_ne s₃ z₃]
  by_cases hd : k + 1 = n
  · exact .inl ⟨by rw [decide_eq_true hd]; rfl, hd ▸ I₃⟩
  · exact .inr ⟨by rw [decide_eq_false hd]; rfl, n - (k + 1), by omega_using [hm, hk], k + 1, rfl, by omega_using [hk, hd], I₃, g₃⟩

theorem okStep_tr (n : Nat) : RelCT isa (fun x y => x.gpr .r11 = y.gpr .r11) (okStep n) fun _ _ => True := by
  have h : ∀ s : State, WP isa (.block [.dp .add .r10 .r10 (.imm 1), .cmp .r11 (.imm 0)]) s fun s' =>
      s'.z = (s.gpr .r11 == 0) := fun s => by
    run_block []
    simp
  refine RelCT.seq (postDep (block_nomem_tr fun i hi s => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
    (F := fun x x₁ => x₁.z = (x.gpr .r11 == 0)) (fun x y _ => ⟨h x, h y⟩) (Q := fun x₁ y₁ => x₁.z = y₁.z)
    fun x y _ _ hp h1 h2 => by rw [h1, h2, hp]) (RelCT.ite (fun x y h => ?_) ?_ ?_)
  · rw [eval_ne x h, eval_ne y rfl]
  · exact block_nomem_tr fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl
  · exact block_nomem_tr fun _ hi => absurd hi List.not_mem_nil

end VG.Proof.MlDsa.Arm.Sign
