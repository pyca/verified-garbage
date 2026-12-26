module
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Call

import VerifiedGarbage.Proof.MlKem.Arm.Loops
public import VerifiedGarbage.Proof.MlDsa.Pack.Written
public import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Rc2.PairMem
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Merge
import VerifiedGarbage.Proof.MlKem.Arm.Add
import VerifiedGarbage.Proof.MlKem.Arm.Common
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-DSA signing on ARMv7: the blocks between the calls

As on x86-64: what the function's own instructions do, in its layout: copies
(`copy_okB`, with ML-KEM's `copy_loop`), stores of a byte or of a word
(`setB_okB`, `setW_okB`), the AND of a result into `r11` (`and11_ok`), and the
counters in `scratch` (`addW_ok`, `decW_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Spec.MlDsa (integerToBytes)
open VG.Spec.Sha3 (bytesAt)


/-! ## Where a key's rows are -/

section
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.MlDsa (matrixKeyRows)

/-- What `rowsTo` gives for a key at `a`. -/
def rowsV (len : Nat) (kf : KeyForm) (m : Mem) (a : BitVec 32) : BitVec 32 :=
  if keyFlag len kf m (State.addr a) = 0 then 0 else a + BitVec.ofNat 32 (matrixKeyRows len)

/-- The flag of a key is 0 or 1. -/
theorem flag_01 {p : Spec.MlDsa.Params} {len : Nat} {ρ : List Byte} {ts : List Spec.MlDsa.Poly} {kf : KeyForm} {m : Mem}
    {key : Addr} (h : KeyHolds p len ρ ts kf m key) : keyFlag len kf m key = 0 ∨ keyFlag len kf m key = 1 := by
  cases kf
  · exact .inl rfl
  · exact h.imp And.left And.left

theorem encodable_lt : ∀ v < 72, encodable (BitVec.ofNat 32 v) = true := by decide

theorem rowsTo_ok {d t : Reg} (hdt : d ≠ t) (hd : d ≠ .r0) {len : Nat} {kf : KeyForm} {s : State}
    (h01 : keyFlag len kf s.mem (State.addr (s.gpr .r0)) = 0 ∨ keyFlag len kf s.mem (State.addr (s.gpr .r0)) = 1)
    (hf : kf = .matrix → (s.gpr .r0).toNat + (len + 8) ≤ 2 ^ 32)
    (hr : kf = .matrix → InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0) + BitVec.ofNat 64 len) 4) :
    WP isa (.block (rowsTo d t len kf)) s fun s' => s'.gpr d = rowsV len kf s.mem (s.gpr .r0) ∧
      (∀ r, r ≠ d → r ≠ t → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  cases kf with
  | encoded =>
    exact WP.mono (movi_ok d 0 s) fun s' ⟨v, k⟩ =>
      ⟨v, fun r h _ => k.gpr r (by simpa using h), k.mem, k.rd, k.wr, k.sp⟩
  | matrix =>
    have hf := hf rfl
    have hge := MatrixKey.rows_ge len
    have hle : matrixKeyRows len - len < 72 := by unfold matrixKeyRows; omega_using []
    refine WP.block_append_iff.mpr (WP.mono (lea_ok d (.r0, len) hd.symm s) fun s₂ ⟨g₂, k₂⟩ => ?_)
    dsimp only at g₂
    refine Steps.wp_ldr (a := State.addr (s.gpr .r0) + BitVec.ofNat 64 len) (by decide)
      (by rw [g₂, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_zero]; exact addr_add (by omega_using [hf]))
      (by rw [k₂.rd, k₂.wr]; exact hr rfl) fun s₃ u₃ => ?_
    refine Steps.wp_addi (encodable_lt _ hle) fun s₄ u₄ => ?_
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
    have g₄ : s₄.gpr d = s.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows len) := by
      rw [u₄.gpr, u₃.other _ hdt, g₂, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2
      omega_using [hge]
    have g₅ : s₄.gpr t = (keyFlag len .matrix s.mem (State.addr (s.gpr .r0))).extractLsb' 0 32 := by
      rw [u₄.other _ hdt.symm, u₃.gpr, k₂.mem]
      exact (VG.Proof.Rc2.Word32.readW64_lo _ _).symm
    refine ⟨?_, fun r h h' => ?_, ?_, ?_, ?_, ?_⟩
    · rw [RegUpd.gpr_setReg_self, g₄, g₅]
      unfold rowsV
      rcases h01 with h | h <;> rw [h]
      · exact BitVec.mul_zero
      · exact BitVec.mul_one _
    · rw [RegUpd.gpr_setReg_of_ne _ _ h, u₄.other _ h, u₃.other _ h', k₂.gpr r (by simpa using h)]
    · exact u₄.mem.trans (u₃.mem.trans k₂.mem)
    · exact u₄.rd.trans (u₃.rd.trans k₂.rd)
    · exact u₄.wr.trans (u₃.wr.trans k₂.wr)
    · exact u₄.sp.trans (u₃.sp.trans k₂.sp)

/-- `rowsTo` keeps the stack pointer. -/
theorem rowsTo_sp {d t : Reg} {len : Nat} {kf : KeyForm} {s s' : State} {l : List Leak}
    (h : execBlock isa (rowsTo d t len kf) s = some (s', l)) : s'.sp = s.sp :=
  execBlock_sp h

/-- `rowsTo` leaks at most the address of the key. -/
theorem rowsTo_leak {d t : Reg} (hd : d ≠ .r0) {len : Nat} {kf : KeyForm} {s s' : State} {l : List Leak}
    (h : execBlock isa (rowsTo d t len kf) s = some (s', l)) :
    l = match (generalizing := false) kf with
      | .encoded => []
      | .matrix => [Leak.addr (State.addr (s.gpr .r0 + BitVec.ofNat 32 len + BitVec.ofNat 32 0))] := by
  cases kf with
  | encoded =>
    exact execBlock_nomem (is := movi d 0) (by
      intro i hi _; simp only [movi, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl) h
  | matrix =>
    have hn : ∀ i ∈ lea d (.r0, len), ∀ s, isa.addrs i s = [] := by
      intro i hi _
      simp only [lea, movi, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    refine (lea_ok d (.r0, len) hd.symm s).elim fun tr ⟨s₂, e, g₂, _⟩ => ?_
    dsimp only at g₂
    rw [Exec.block_iff] at e
    have h : execBlock isa (lea d (.r0, len) ++ _) s = _ := h
    rw [execBlock_append, e, Option.bind_some] at h
    obtain ⟨⟨u, l'⟩, h₁, eq₁⟩ := Option.map_eq_some_iff.mp h
    cases eq₁
    rw [execBlock_nomem hn e, List.nil_append]
    simp only [execBlock] at h₁
    split at h₁
    · cases h₁
    obtain ⟨⟨u', l''⟩, h₂, eq₂⟩ := Option.map_eq_some_iff.mp h₁
    cases eq₂
    have := execBlock_nomem (is := [.dp .add d d (.imm (BitVec.ofNat 32 (matrixKeyRows len - len))), .mul d d t]) (by
      intro i hi _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl) h₂
    rw [this, ← g₂]
    rfl
end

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

end VG.Proof.MlDsa.Arm.Sign
