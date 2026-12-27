module

public import VerifiedGarbage.Impl.Ed25519.PPC64LE.PointMul
public import VerifiedGarbage.Proof.Ed25519.ScalarMul
public import VerifiedGarbage.Proof.Ed25519.Group.Double
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Ed25519.PPC64LE.Field
public import VerifiedGarbage.Proof.Ed25519.PPC64LE.Packed
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Packed
public import VerifiedGarbage.Proof.X25519.PPC64LE.Field
public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Point
import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Ed25519.Point32Contract
public import VerifiedGarbage.Proof.X25519.Field32Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Impl.Ed25519.PPC64LE.Power
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.RelCT

/-! ### `Ed25519.PPC64LE.PointTable`, which this module and modules that import it used -/

section

/-! ### `Ed25519.PPC64LE.PointOps`, which this module and modules that import it used -/

section

/-! ### `Ed25519.PPC64LE.FieldVerified`, which this module and modules that import it used -/

section

/-!
# `vg_gf25519_r32_pow250` and `vg_ed25519_r32_point_add` on PPC64LE, by register

Each function meets a contract of its facts by register (`powPPC`),
with no stack (`pow_ok'`, `add_ok'`). The elements as the contracts read them
are the proofs' (`SpecConv`). No function writes a nonvolatile register or the
link register, or calls another.
-/

@[expose] public section

namespace VG.Proof.Ed25519.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed25519.PPC64LE VG.Proof.X25519.PPC64LE
open VG.Spec.X25519 (P)
open VG.Proof.X25519.Field32 (valAt Fits Keeps Keeps₂)

/-- The working space of `pow250` and the point addition, `bytes` long, in `r3`. -/
def wsPre (bytes : Nat) (s : State) : Prop := s.rd = [] ∧ s.wr = [⟨s.gpr .r3, bytes⟩]

def wsPub (s₁ s₂ : State) : Prop := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.sp = s₂.sp

/-- `pow250`'s facts by register: `a^(2^250 - 1)` and `a^11` from `a`, the rest of the
working space kept. -/
def powPPC : Contract isa where
  pre := wsPre 4096
  post s s' :=
    valAt s'.mem (s.gpr .r3) (BitVec.ofNat 32 Proof.X25519.Field32.oAt) % P =
        valAt s.mem (s.gpr .r3) (BitVec.ofNat 32 Proof.X25519.Field32.aAt) ^ (2 ^ 250 - 1) % P ∧
      valAt s'.mem (s.gpr .r3) (BitVec.ofNat 32 Proof.X25519.Field32.eAt) % P =
        valAt s.mem (s.gpr .r3) (BitVec.ofNat 32 Proof.X25519.Field32.aAt) ^ 11 % P ∧
      Keeps₂ (s.gpr .r3) s.mem s'.mem ∧ s'.gpr .r3 = s.gpr .r3
  pub := wsPub

/-! ## `pow250` -/

theorem pow_ok' (s : State) (hs : powPPC.pre s) :
    ∃ t s', VG.Exec isa pow250Fn s t s' ∧ abiPreserved s s' ∧ powPPC.post s s' := by
  obtain ⟨_, hwr⟩ := hs
  obtain ⟨t, s', he, hR, hF, hE, h3, hlr⟩ := pow250Fn_ok (s := s) rfl
    ⟨4096, Nat.le_refl _, by rw [hwr]; exact List.mem_singleton_self _⟩
  have h15 : env s'.mem (s.gpr .r3) 15 = Proof.X25519.pw (env s.mem (s.gpr .r3) 2) (2 ^ 250 - 1) := by
    rw [congrFun hE 15, (power250Env_eval _).1, Proof.X25519.chainF_eq]
  have h14 : env s'.mem (s.gpr .r3) 14 = Proof.X25519.pw (env s.mem (s.gpr .r3) 2) 11 := by
    rw [congrFun hE 14, (power250Env_eval _).2, Proof.X25519.chainF_eq]
  refine ⟨t, s', he, ⟨fun r hr => hR.gpr r (by revert r; decide), hR.sp, hlr⟩, ?_, ?_, keeps_pow hF, h3⟩
  · rw [show Proof.X25519.Field32.oAt = offset 15 from rfl, show Proof.X25519.Field32.aAt = offset 2 from rfl,
      valAt_ofNat, valAt_ofNat]
    have h := val_of_env h15
    exact h
  · rw [show Proof.X25519.Field32.eAt = offset 14 from rfl, show Proof.X25519.Field32.aAt = offset 2 from rfl,
      valAt_ofNat, valAt_ofNat]
    exact val_of_env (e := 11) h14

end VG.Proof.Ed25519.PPC64LE

end

end

/-!
# Ed25519 on PPC64LE: calls of the point addition, and doubling

A call of `vg_ed25519_r32_point_add` (`addCall_ok`), from a working space of
8192 bytes with `d` in slot 16, leaves in slots 0–3 the sum of the points in
slots 0–3 and 4–7, keeps every slot but 0–3 and the temporaries 8–15
(`Keeps`), and keeps `Keep`: no register but `fclob`, no memory
but the field area. A doubling (`doubleCall_ok`) copies the point to slots
4–7 and adds.
-/

@[expose] public section

namespace VG.Proof.Ed25519.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed25519.PPC64LE VG.Proof.X25519.PPC64LE

/-- The point addition's working space: `ws` in `r6`, its 8192 bytes writable. -/
structure Ctx8 (b : Addr) (s : State) : Prop where
  r6 : s.gpr .r6 = b
  wr : (⟨b, 8192⟩ : Region) ∈ s.wr

theorem Ctx8.ctx {b : Addr} {s : State} (h : Ctx8 b s) : Ctx b s := ⟨h.r6, 8192, by decide, h.wr⟩

theorem Ctx8.of_keep {b : Addr} {s t : State} (h : Ctx8 b s) (k : Keep b s t) : Ctx8 b t :=
  ⟨by rw [k.rest.gpr _ (by decide), h.r6], by rw [k.rest.wr]; exact h.wr⟩

/-- The slots the point addition keeps: all but the sum's and the temporaries'. -/
def Kept (i : Slot) : Prop := 4 ≤ i.val ∧ i.val < 8 ∨ 16 ≤ i.val

instance (i : Slot) : Decidable (Kept i) := by unfold Kept; infer_instance

end VG.Proof.Ed25519.PPC64LE

end

end

/-!
# Ed25519 on PPC64LE: points in tables

A table entry is a point's four coordinates, 128 bytes at an offset `o` of
the working space above the field area (`tableAt`). `pointToTable` with
`r14` at the entry writes the point of slots 0–3 there
(`pointToTable_ok`), and `pointFromTable` reads it into slots 0–3
(`pointFromTable_ok`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed25519.PPC64LE VG.Proof.X25519.PPC64LE

theorem Ctx8.inW {b : Addr} {s : State} (h : Ctx8 b s) {d n : Nat} (hd : d + n ≤ 8192) :
    InRegions s.wr (b + BitVec.ofNat 64 d) n :=
  in_base h.wr hd (by omega_using [hd])

theorem Ctx8.inR {b : Addr} {s : State} (h : Ctx8 b s) {d n : Nat} (hd : d + n ≤ 8192) :
    InRegions (s.rd ++ s.wr) (b + BitVec.ofNat 64 d) n :=
  in_base (List.mem_append_right _ h.wr) hd (by omega_using [hd])

theorem Ctx8.of_rest {b : Addr} {s t : State} {R : List Reg} (h : Ctx8 b s) (hr : Rest R s t)
    (h6 : Reg.r6 ∉ R) : Ctx8 b t :=
  ⟨by rw [hr.gpr _ h6, h.r6], by rw [hr.wr]; exact h.wr⟩

/-- The point at offset `o`, as four elements. -/
def tableAt (m : Mem) (b : Addr) (o : Nat) : Spec.Ed25519.Point :=
  ⟨FS m b o, FS m b (o + 32), FS m b (o + 64), FS m b (o + 96)⟩

section
variable {b : Addr}

/-- After `j` coordinates of `pointToTable` from `s0`. -/
structure ToTableInv (b : Addr) (o : Nat) (s0 : State) (j : Nat) (s : State) : Prop where
  rest : Rest [.r7] s0 s
  frame : Frame [⟨b + BitVec.ofNat 64 o, 32 * j⟩] s0.mem s.mem
  outs : ∀ i < j, V s.mem b (o + 32 * i) = V s0.mem b (64 + 32 * i)

theorem pointToTable_ok {s : State} (hc : Ctx8 b s) {o : Nat} (h14 : s.gpr .r14 = b + BitVec.ofNat 64 o)
    (ho : 1024 ≤ o) (ho' : o + 128 ≤ 8192) :
    WP isa (.block pointToTable) s fun t =>
      Rest [.r7] s t ∧ Frame [⟨b + BitVec.ofNat 64 o, 128⟩] s.mem t.mem ∧
      tableAt t.mem b o = point (env s.mem b) 0 1 2 3 := by
  refine WP.mono (wp_range_flatMap (M := isa) (ToTableInv b o s) (fun j t hj h => ?_) 4 (Nat.le_refl _) s
    ⟨Rest.refl _ _, Frame.refl _ _, fun i hi => by omega⟩) fun t h => ⟨h.rest, h.frame, ?_⟩
  · have hct : Ctx8 b t := hc.of_rest h.rest (by decide)
    refine WP.mono (packField_ok hct.ctx (q := b + BitVec.ofNat 64 o) (a := 64 + 32 * j) (dst := 32 * j)
      (by rw [h.rest.gpr _ (by decide), h14]) (by omega_using [hj]) (by omega_using [hj])
      (fun k hk => by rw [Offset.add_add]; exact hct.inW (by omega_using [ho', hj, hk]))
      (by rw [Offset.add_add]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [ho', hj]) (by omega_using [hj]))) fun u hu => ?_
    have hf : Frame [⟨b + BitVec.ofNat 64 (o + 32 * j), 32⟩] t.mem u.mem := by
      have := hu.frame; rwa [Offset.add_add] at this
    have hsrc : V t.mem b (64 + 32 * j) = V s.mem b (64 + 32 * j) := by
      unfold V
      exact val32_congr (limb_frame h.frame fun r hr k hk => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by omega_using [ho, hj, hk])) (by omega_using [hj, hk]) (by omega_using [ho', hj]))
    refine ⟨h.rest.trans hu.rest, ?_, fun i hi => ?_⟩
    · refine (h.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).trans
        (hf.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega_using [])
      · rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by omega_using []) (by omega_using [])
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [← h.outs i hi]
        unfold V
        exact val32_congr (limb_frame hf fun r hr k hk => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by omega_using [hi, hk])) (by omega_arith) (by omega_using [ho', hj]))
      · rw [← hsrc, V, V]
        refine val32_congr fun k hk => ?_
        have := hu.outs k hk
        rw [wd_shift] at this
        rw [limb, show o + 32 * i + 4 * k = o + (32 * i + 4 * k) by omega_using [], this]
  · simp only [tableAt, point, env, FS]
    have e0 := h.outs 0 (by decide)
    have e1 := h.outs 1 (by decide)
    have e2 := h.outs 2 (by decide)
    have e3 := h.outs 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at e0 e1 e2 e3
    rw [e0, e1, e2, e3]
    rfl

/-- After `j` coordinates of `pointFromTable` from `s0`. -/
structure FromTableInv (b : Addr) (o : Nat) (s0 : State) (j : Nat) (s : State) : Prop where
  rest : Rest [.r7] s0 s
  frame : Frame [⟨b + BitVec.ofNat 64 64, 32 * j⟩] s0.mem s.mem
  outs : ∀ i < j, V s.mem b (64 + 32 * i) = V s0.mem b (o + 32 * i)

theorem pointFromTable_ok {s : State} (hc : Ctx8 b s) {o : Nat} (h14 : s.gpr .r14 = b + BitVec.ofNat 64 o)
    (ho : 1024 ≤ o) (ho' : o + 128 ≤ 8192) :
    WP isa (.block pointFromTable) s fun t =>
      Rest [.r7] s t ∧ Frame [⟨b + BitVec.ofNat 64 64, 128⟩] s.mem t.mem ∧
      point (env t.mem b) 0 1 2 3 = tableAt s.mem b o ∧ ∀ i : Slot, 4 ≤ i.val → env t.mem b i = env s.mem b i := by
  refine WP.mono (wp_range_flatMap (M := isa) (FromTableInv b o s) (fun j t hj h => ?_) 4 (Nat.le_refl _) s
    ⟨Rest.refl _ _, Frame.refl _ _, fun i hi => by omega⟩) fun t h => ⟨h.rest, h.frame, ?_, fun i hi => ?_⟩
  · have hct : Ctx8 b t := hc.of_rest h.rest (by decide)
    refine WP.mono (unpackField_ok hct.ctx (q := b + BitVec.ofNat 64 o) (o := 64 + 32 * j) (src := 32 * j)
      (by rw [h.rest.gpr _ (by decide), h14]) (by omega_using [hj]) (by omega_using [hj])
      (fun k hk => by rw [Offset.add_add]; exact hct.inR (by omega_using [ho', hj, hk]))
      (by rw [Offset.add_add]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [ho', hj]) (by omega_using [hj])))
      fun u ⟨ru, fu, lu⟩ => ?_
    have hsrc : V t.mem b (o + 32 * j) = V s.mem b (o + 32 * j) := by
      unfold V
      exact val32_congr (limb_frame h.frame fun r hr k hk => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inr (by omega_using [ho])) (by omega_using [ho', hj, hk]) (by omega_using [hj]))
    refine ⟨h.rest.trans ru, ?_, fun i hi => ?_⟩
    · refine (h.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).trans
        (fu.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
      · rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega_using [])
      · rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by omega_using []) (by omega_using [])
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [← h.outs i hi]
        unfold V
        exact val32_congr (limb_frame fu fun r hr k hk => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by omega_using [hi, hk])) (by omega_arith) (by omega_using [hj]))
      · rw [← hsrc, V, V]
        refine val32_congr fun k hk => ?_
        rw [lu k hk, wd_shift, limb, show o + 32 * i + 4 * k = o + (32 * i + 4 * k) by omega_using []]
  · have e0 := h.outs 0 (by decide)
    have e1 := h.outs 1 (by decide)
    have e2 := h.outs 2 (by decide)
    have e3 := h.outs 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at e0 e1 e2 e3
    simp only [tableAt, point, env, FS]
    rw [show offset 0 = 64 from rfl, show offset 1 = 96 from rfl, show offset 2 = 128 from rfl,
      show offset 3 = 160 from rfl, e0, e1, e2, e3]
  · have hs := slot_range i
    unfold env FS V
    refine congrArg _ (val32_congr (limb_frame h.frame fun r hr k hk => ?_))
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (.inr (by simp only [offset]; omega_using [hi])) (by omega_using [hs, hk]) (by omega_using [])

end

end VG.Proof.Ed25519.PPC64LE

end

end

/-!
# Ed25519 on PPC64LE: doublings and tables of powers

The specifications of a point's operation in slots 0–3 (`PtSpec`), the
tables' entries kept by what does not write them, and doublings without `T`.
-/

@[expose] public section

namespace VG.Proof.Ed25519.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed25519.PPC64LE VG.Proof.X25519.PPC64LE
open VG.Proof.Ed25519 (powerPoint)

/-- Code that keeps the registers outside `R` and the memory outside the field area, maps the
point of slots 0–3 by `f` and keeps slot 16 and above. -/
def PtSpec (b : Addr) (R : List Reg) (c : Prog isa) (f : Spec.Ed25519.Point → Spec.Ed25519.Point) : Prop :=
  ∀ s, Ctx8 b s → env s.mem b 16 = Spec.Ed25519.d → WP isa c s fun t =>
    Rest R s t ∧ Frame [FA b] s.mem t.mem ∧ point (env t.mem b) 0 1 2 3 = f (point (env s.mem b) 0 1 2 3) ∧
      ∀ i : Slot, 16 ≤ i.val → env t.mem b i = env s.mem b i

theorem PtSpec.mono {b : Addr} {R R' : List Reg} {c : Prog isa} {f : Spec.Ed25519.Point → Spec.Ed25519.Point}
    (h : PtSpec b R c f) (hR : ∀ r ∈ R, r ∈ R') : PtSpec b R' c f :=
  fun s hc hd => WP.mono (h s hc hd) fun _ ⟨r, fr, p, k⟩ => ⟨r.mono hR, fr, p, k⟩

/-- A table entry outside a frame's regions keeps its point. -/
theorem tableAt_keep {b : Addr} {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {o : Nat}
    (hd : ∀ r ∈ rs, (⟨b + BitVec.ofNat 64 o, 128⟩ : Region).Disjoint r) : tableAt m' b o = tableAt m b o := by
  obtain h : ∀ c < 4, V m' b (o + 32 * c) = V m b (o + 32 * c) := fun c hc => by
    unfold V
    exact val32_congr (limb_frame hf fun r hr k hk =>
      (hd r hr).sub_left (Offset.sub b (d := o + 32 * c + 4 * k) (n := 4) (e := o) (k := 128) (by omega_arith) (by omega_arith)))
  simp only [tableAt, FS]
  rw [← Nat.add_zero o, ← Nat.mul_zero 32, h 0 (by decide), Nat.mul_zero, Nat.add_zero,
    show o + 32 = o + 32 * 1 from rfl, h 1 (by decide), show o + 64 = o + 32 * 2 from rfl, h 2 (by decide),
    show o + 96 = o + 32 * 3 from rfl, h 3 (by decide)]

/-- A slot outside a frame's regions keeps its element. -/
theorem env_keep {b : Addr} {rs : List Region} {m m' : Mem} (hf : Frame rs m m') (i : Slot)
    (hd : ∀ r ∈ rs, (⟨b + BitVec.ofNat 64 (offset i), 32⟩ : Region).Disjoint r) : env m' b i = env m b i := by
  have := slot_range i
  unfold env FS V
  exact congrArg _ (val32_congr (limb_frame hf fun r hr k hk =>
    (hd r hr).sub_left (Offset.sub b (d := offset i + 4 * k) (n := 4) (e := offset i) (k := 32) (by omega_arith) (by omega_arith))))

/-- `r14` at entry `n` of the table at `start`. -/
theorem tableAddr_ok {b : Addr} {s : State} (hc : Ctx8 b s) {start n : Nat} (hs : start < 2 ^ 15) (hn : n < 64)
    (h16 : s.gpr .r16 = BitVec.ofNat 64 n) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, Rest [.r7, .r14] s t → t.mem = s.mem → t.gpr .r14 = b + BitVec.ofNat 64 (start + 128 * n) →
      WP isa (.block is) t Q) :
    WP isa (.block (tableAddr start ++ is)) s Q := by
  unfold tableAddr
  simp only [List.cons_append, List.nil_append]
  refine wp_addi (by decide) hs fun s1 u1 => wp_lsl (by decide) fun s2 u2 => wp_add fun s3 u3 => ?_
  refine k s3 ((u1.rest (by decide)).trans ((u2.rest (by decide)).trans (u3.rest (by decide))))
    (by rw [u3.mem, u2.mem, u1.mem]) ?_
  rw [u3.gpr, u2.gpr, u2.other _ (by decide), u1.gpr, u1.other _ (by decide), hc.r6, h16, BitVec.add_assoc,
    show BitVec.ofNat 64 n <<< 7 = BitVec.ofNat 64 (128 * n) by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_shl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith), Nat.mod_eq_of_lt (by omega_arith),
        Nat.mod_eq_of_lt (by omega_arith)]
      omega_arith, BitVec.ofNat_add]

theorem ofNat_sub_ne_zero {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 c != 0) = decide (a ≠ c) := by
  by_cases h : a = c
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 c ≠ 0 := fun e => h (by
      obtain e' : BitVec.ofNat 64 a = BitVec.ofNat 64 c := by
        rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 a) (BitVec.ofNat 64 c), e]; simp
      have := congrArg BitVec.toNat e'
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this)
    rw [bne_iff_ne.mpr this]
    simp [h]

/-! ## Doublings without `T`

What `dblOpsXYZ` computes, which verification's windows and the comb use. -/

section

open VG VG.Impl.Ed25519.PPC64LE
open VG.Proof.Ed25519 (Rep RepP dblPoint dZ)
open Edwards

/-- Slots `ops` does not write keep their elements. -/
theorem evalOps_keep (ops : List FieldOp) (e : Env) (i : Slot)
    (h : ∀ op ∈ ops, match op with
      | .copy o _ | .const o _ | .mul o _ _ | .mulc o _ _ | .add o _ _ | .sub o _ _ => o ≠ i) :
    evalOps ops e i = e i := by
  induction ops generalizing e with
  | nil => rfl
  | cons op ops ih =>
    simp only [evalOps, List.foldl_cons] at ih ⊢
    rw [ih _ fun op' h' => h op' (List.mem_cons_of_mem _ h')]
    obtain hop := h op List.mem_cons_self
    cases op <;> simp only [evalOp] at hop ⊢ <;> exact Fun.update_of_ne (Ne.symm hop) _ _

/-- `dblOpsXYZ` leaves `T` as it was and the double's `X`, `Y` and `Z`. -/
theorem dblOpsXYZ_eval (e : Env) : point (evalOps dblOpsXYZ e) 0 1 2 3 =
    { dblPoint (point e 0 1 2 3) with T := e 3 } := rfl

theorem dblOpsXYZ_keep (e : Env) (i : Slot) (hi : 4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) :
    evalOps dblOpsXYZ e i = e i :=
  evalOps_keep _ e i fun op hop => by
    simp only [dblOpsXYZ, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact fun h => by subst h; revert hi; decide

/-- A doubling reads only `X`, `Y` and `Z`. -/
theorem dblPoint_T (p : Spec.Ed25519.Point) (t : Spec.X25519.Fe) : dblPoint { p with T := t } = dblPoint p := rfl

/-- `n` doublings. -/
def dblN (p : Spec.Ed25519.Point) : Nat → Spec.Ed25519.Point
  | 0 => p
  | n + 1 => dblPoint (dblN p n)

/-- After `dblOpsXYZ`, slots 11 and 14 hold the double's `E` and `H`, whose product is its `T`. -/
theorem dblOpsXYZ_ET (e : Env) :
    evalOps dblOpsXYZ e 11 * evalOps dblOpsXYZ e 14 = (dblPoint (point e 0 1 2 3)).T := rfl

/-- `T = EH`: the point whose `X`, `Y` and `Z` slots 0–2 hold and whose `T` is `EH`. -/
theorem mulT_eval (e : Env) {q : Spec.Ed25519.Point} {t : Spec.X25519.Fe}
    (hq : point e 0 1 2 3 = { q with T := t }) (hT : e 11 * e 14 = q.T) :
    point (evalOps [.mul 3 11 14] e) 0 1 2 3 = q := by
  obtain hx : e 0 = q.X := congrArg Spec.Ed25519.Point.X hq
  obtain hy : e 1 = q.Y := congrArg Spec.Ed25519.Point.Y hq
  obtain hz : e 2 = q.Z := congrArg Spec.Ed25519.Point.Z hq
  show (⟨e 0, e 1, e 2, e 11 * e 14⟩ : Spec.Ed25519.Point) = q
  rw [hx, hy, hz, hT]

theorem rep_repP {p : Spec.Ed25519.Point} {a : EPoint dZ} (h : Rep p a) : RepP p a := ⟨h.z, h.x, h.y⟩

/-- Four doublings: `16 • a`. -/
theorem dbl4_rep {p : Spec.Ed25519.Point} {a : EPoint dZ} (h : RepP p a) :
    Rep (dblN p 4) ((16 : Nat) • a) := by
  obtain h1 := Proof.Ed25519.dblPoint_rep h
  rw [← two_nsmul] at h1
  obtain h2 := Proof.Ed25519.dblPoint_rep (rep_repP h1)
  rw [← two_nsmul, smul_smul] at h2
  obtain h3 := Proof.Ed25519.dblPoint_rep (rep_repP h2)
  rw [← two_nsmul, smul_smul] at h3
  obtain h4 := Proof.Ed25519.dblPoint_rep (rep_repP h3)
  rw [← two_nsmul, smul_smul] at h4
  exact h4

end

end VG.Proof.Ed25519.PPC64LE
