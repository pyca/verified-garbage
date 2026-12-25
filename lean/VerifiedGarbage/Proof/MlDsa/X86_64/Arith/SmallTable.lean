module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.SmallContract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Half
public import VerifiedGarbage.Proof.MlKem.X86_64.VLay
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Wp
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
meta import VerifiedGarbage.Proof.MlDsa.SmallBits
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows

/-!
# ML-DSA on x86-64: `vg_mldsa_small_table{2,4}`

The table of a small secret polynomial, eight coefficients at a time in a
general register, and 32 at a time with AVX2: each quadword of a register goes
through the same steps as the general register.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.SmallF

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Impl.MlDsa.X86_64.Arith.Small
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlKem.X86_64 (Keep ifp ifn GOnly wp_countdown read_zero WP.keep writesIn writesOnly_of gprPreserved_of add_ofNat_zero retR)
open VG.Spec.MlDsa (q)
open VG.Proof.MlDsa.SmallBits hiding ifp ifn
open VG.Proof.MlDsa (TableOf tabB smallTableContract smallTableSig)
open VG.Proof.MlDsa.X86_64.Half (HalfOf halfV halfM smallTableHalfContract)

/-- A state that satisfies the preconditions. -/
def wsat (n : Nat) (m : Nat) : State where
  gpr r := match r with | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := fun _ => 0
  rd := [⟨0x1000, n⟩]
  wr := [⟨0x2000, m⟩]

/-! ## In general registers -/

theorem spr_ok (n : Nat) (hn : n ≤ 63 ∧ 1 ≤ n) {m : Reg} (hm : m ≠ .rax ∧ m ≠ .rdx) (s : State) : WP isa (.block (spr n m)) s fun s' =>
    s'.gpr .rax = (s.gpr .rax ||| s.gpr .rax <<< n) &&& s.gpr m ∧ GOnly [.rax, .rdx] s s' := by
  simp only [spr]
  vrund [execShift, hn.1, hn.2, hm.1, hm.2]
  gonlyd

/-- The load of a group of bytes. -/
theorem bits2_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 3) : WP isa (.block (bits 2)) s fun s' =>
    (s'.gpr .rax).toNat = num s.mem (s.gpr .rdi) 3 ∧ s'.gpr .rdi = s.gpr .rdi + 3 ∧ GOnly [.rax, .rdx, .rdi] s s' := by
  have r1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 2 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, by have := contains_off h' (k := 0) (n := 2) (by decide); rwa [add_ofNat_zero] at this⟩
  have r2 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 2) 1 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, contains_off h' (k := 2) (n := 1) (by decide)⟩
  simp only [bits, beq_self_eq_true, Bool.cond_true]
  vrund [r1, r2, execShift, State.load16, State.load8]
  refine ⟨?_, rfl, by gonlyd⟩
  rw [num3, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (BitVec.isLt _) (by decide)) (by decide : 2 ^ 8 * 2 ^ 16 < 2 ^ 64)),
    ← Nat.shiftLeft_eq, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]
  rfl

theorem bits4_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 4) : WP isa (.block (bits 4)) s fun s' =>
    (s'.gpr .rax).toNat = num s.mem (s.gpr .rdi) 4 ∧ s'.gpr .rdi = s.gpr .rdi + 4 ∧ GOnly [.rax, .rdx, .rdi] s s' := by
  rw [show bits 4 = [.mov32 .rax (.mem (at_ .rdi 0)), .alu .add .rdi (.imm 4)] from rfl]
  vrund [hr]
  refine ⟨?_, rfl, by gonlyd⟩
  rw [num4, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  rfl

/-- The constants of `smallTable η`. -/
structure Cts (η : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = bif η == 2 then 0x00000fff00000fff else 0x0000ffff0000ffff
  r9 : s.gpr .r9 = bif η == 2 then 0x003f003f003f003f else 0x00ff00ff00ff00ff
  r10 : s.gpr .r10 = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f
  r11 : s.gpr .r11 = bif η == 2 then 0x0303030303030303 else 0x0707070707070707

/-- The bits of eight coefficients, each in a byte. -/
abbrev spread (η : Nat) : List Instr :=
  bits η ++ (bif η == 2 then spr 20 .r8 ++ spr 10 .r9 ++ spr 5 .r10 else spr 16 .r8 ++ spr 8 .r9 ++ spr 4 .r10)

/-- Only the registers `rs` change. -/
def KM (rs : List Reg) (s s' : State) : Prop := Keep rs s s' ∧ s'.mem = s.mem

theorem KM.step {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h : KM rs s₁ s₂) (h' : KM rs' s₂ s₃) (hs : ∀ r ∈ rs', r ∈ rs) : KM rs s₁ s₃ :=
  ⟨(h.1.trans h'.1).mono fun r hr => (List.mem_append.mp hr).elim id (hs r), h'.2.trans h.2⟩

theorem spread_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : Cts η s) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) (dd η)) :
    WP isa (.block (spread η)) s fun s' => KM [.rax, .rdx, .rdi] s s' ∧ s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (dd η) ∧
      ∀ k < 8, ((s'.gpr .rax).extractLsb' (8 * k) 8).toNat = num s.mem (s.gpr .rdi) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η := by
  have step {n : Nat} {m : Reg} {M : BitVec 64} {p p' : Nat → Bool} {f f' : Nat → Nat} (hn : n ≤ 63 ∧ 1 ≤ n) (hm : m ∉ [Reg.rax, .rdx, .rdi])
      (hM : s.gpr m = M) (hc : sprOk n M p p' f f' = true) {u : State} {x : BitVec 64} (g : KM [.rax, .rdx, .rdi] s u)
      (hb : Bits p f (u.gpr .rax) x) : WP isa (.block (spr n m)) u fun v => KM [.rax, .rdx, .rdi] s v ∧ v.gpr .rdi = u.gpr .rdi ∧ Bits p' f' (v.gpr .rax) x :=
    WP.mono (spr_ok n hn ⟨fun e => hm (by simp [e]), fun e => hm (by simp [e])⟩ u) fun v ⟨h, k⟩ => ⟨g.step ⟨k.keep, k.mem⟩ (by decide), k.keep.gpr (by decide), by
      rw [h, g.1.gpr hm, hM]; exact spr_bits hb hc⟩
  rcases hη with rfl | rfl
  · rw [show spread 2 = bits 2 ++ (spr 20 .r8 ++ (spr 10 .r9 ++ spr 5 .r10)) from rfl, WP.block_append_iff]
    refine WP.mono (bits2_ok s hr) fun u ⟨h1, h2, g⟩ => ?_
    have g : KM [.rax, .rdx, .rdi] s u := ⟨g.keep, g.mem⟩
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r8 (p' := fp 3 32) (f' := ff 3 32) (by decide) g (bits_start (d := 3) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r9 (p' := fp 3 16) (f' := ff 3 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.r10 (p' := fp 3 8) (f' := ff 3 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl
  · rw [show spread 4 = bits 4 ++ (spr 16 .r8 ++ (spr 8 .r9 ++ spr 4 .r10)) from rfl, WP.block_append_iff]
    refine WP.mono (bits4_ok s hr) fun u ⟨h1, h2, g⟩ => ?_
    have g : KM [.rax, .rdx, .rdi] s u := ⟨g.keep, g.mem⟩
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r8 (p' := fp 4 32) (f' := ff 4 32) (by decide) g (bits_start (d := 4) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.r9 (p' := fp 4 16) (f' := ff 4 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.r10 (p' := fp 4 8) (f' := ff 4 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl

/-! ### The stores -/

theorem store_ok {s : State} (hr : ∀ o ∈ [0, 256, 512, 768], InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 o) 8) :
    WP isa (.block [.store (at_ .rsi 0) .rax, .store (at_ .rsi 256) .rdx, .store (at_ .rsi 512) .rax, .store (at_ .rsi 768) .rdx]) s fun s' =>
      s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.mem = put4 s.mem (s.gpr .rsi) (s.gpr .rax) (s.gpr .rdx) := by
  have h0 := hr 0 (by decide); have h1 := hr 256 (by decide); have h2 := hr 512 (by decide); have h3 := hr 768 (by decide)
  rw [add_ofNat_zero] at h0
  vrund [h0, h1, h2, h3]
  rfl

/-! ### The loop -/

/-- `smallTable η`. -/
def stK (η : Nat) : Contract isa where
  pre s := s.rd = [⟨s.gpr .rdi, 32 * dd η⟩] ∧ s.wr = [⟨s.gpr .rsi, 1024⟩] ∧ Region.Disjoint ⟨s.gpr .rdi, 32 * dd η⟩ ⟨s.gpr .rsi, 1024⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 1024⟩
  post s s' := TableOf 1024 s'.mem (s.gpr .rsi) (tabB η) fun i => (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt s.mem (s.gpr .rdi) (32 * dd η)) η η)[i]!
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi

/-- Before group `g`. -/
structure St (η : Nat) (g : Nat) (σ s : State) : Prop where
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (dd η * g)
  rsi : s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (8 * g)
  cts : Cts η s
  out : ∀ i < 1024, i % 256 < 8 * g → ((s.mem (σ.gpr .rsi + BitVec.ofNat 64 i)).toNat : Int) = tv η σ.mem (σ.gpr .rdi) i
  fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem st_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {g : Nat} (hg : g < 32) {s : State} (h : St η g σ s) :
    WP isa (.block (tabBody η)) s fun s' => St η (g + 1) σ s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain ⟨hrd, hwr, d1, d2⟩ := hp
  have hdg : dd η * g + dd η ≤ 32 * dd η := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
  have hd := tabB_cases hη
  have hd4 : dd η ≤ 4 := by omega_using [hd]
  have hc1 : Region.Contains ⟨σ.gpr .rdi, 32 * dd η⟩ (s.gpr .rdi) (dd η) := by
    rw [h.rdi]; exact Offset.contains_base _ hdg (by omega_using [hdg, hd4])
  have hx : num s.mem (s.gpr .rdi) (dd η) = num σ.mem (s.gpr .rdi) (dd η) := by
    rw [num_read, num_read, h.fr.read hc1 (fun r hr => by rw [List.mem_singleton.mp hr]; exact d1) (by omega_using [hd4])]
  rw [show tabBody η = spread η ++ (([.mov .rdx (.reg .r10), .alu .sub .rdx (.reg .rax), .alu .add .rax (.reg .r11)] : List Instr) ++
    (([.store (at_ .rsi 0) .rax, .store (at_ .rsi 256) .rdx, .store (at_ .rsi 512) .rax, .store (at_ .rsi 768) .rdx] : List Instr) ++
      ([.alu .add .rsi (.imm 8), .alu .sub .rcx (.imm 1)] : List Instr))) from rfl, WP.block_append_iff]
  refine WP.mono (spread_ok hη h.cts ⟨_, by rw [h.rd, hrd]; simp, hc1⟩) fun u ⟨k1, i1, b1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun (v : State) => KM [.rax, .rdx] u v ∧ v.gpr .rax = u.gpr .rax + u.gpr .r11 ∧ v.gpr .rdx = u.gpr .r10 - u.gpr .rax) ?_
    fun v ⟨k2, a2, d2⟩ => ?_
  · refine WP.mono (Q := fun (v : State) => GOnly [.rax, .rdx] u v ∧ v.gpr .rax = u.gpr .rax + u.gpr .r11 ∧ v.gpr .rdx = u.gpr .r10 - u.gpr .rax)
      (by vrund; gonlyd) fun v ⟨k, h⟩ => ⟨⟨k.keep, k.mem⟩, h⟩
  have k2' := k2
  have k2 := k1.step k2 (by decide)
  have es : v.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (8 * g) := by rw [k2.1.gpr (by decide), h.rsi]
  rw [WP.block_append_iff]
  refine WP.mono (store_ok fun o ho => ⟨⟨σ.gpr .rsi, 1024⟩, by rw [k2.1.2.2, h.wr, hwr]; simp, by
    have : o ≤ 768 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega_using [ho]
    rw [es, Offset.add_add]; exact Offset.contains_base _ (by omega_using [this, hg]) (by omega_using [this, hg])⟩) fun w ⟨g3, r3, w3, m3⟩ => ?_
  refine WP.mono (Q := fun (x : State) => GOnly [.rsi, .rcx] w x ∧ x.gpr .rsi = w.gpr .rsi + BitVec.ofNat 64 8 ∧ x.gpr .rcx = w.gpr .rcx - 1 ∧
      x.zf = some (w.gpr .rcx - 1 == 0)) (by vrund [show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 from rfl]; gonlyd) fun x ⟨k4, i4, c4, z4⟩ => ?_
  have hk : ∀ r ∉ [Reg.rax, .rdx, .rdi, .rsi, .rcx], x.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k4.keep.gpr (by simp [hr]), g3, k2.1.gpr (by simp [hr])]
  have ec : w.gpr .rcx = s.gpr .rcx := by rw [g3, k2.1.gpr (by decide)]
  refine ⟨⟨?_, ?_, ?_, fun i hi hj => ?_, ?_, ?_, ?_⟩, by rw [c4, ec], by rw [z4, ec]⟩
  · rw [k4.keep.gpr (by decide), g3, k2'.1.gpr (by decide), i1, h.rdi, Offset.add_add, Nat.mul_succ]
  · rw [i4, g3, es, Offset.add_add, Nat.mul_succ]
  · exact ⟨by rw [hk _ (by decide), h.cts.r8], by rw [hk _ (by decide), h.cts.r9], by rw [hk _ (by decide), h.cts.r10], by rw [hk _ (by decide), h.cts.r11]⟩
  · have hct : Cts η u := ⟨by rw [k1.1.gpr (by decide), h.cts.r8], by rw [k1.1.gpr (by decide), h.cts.r9], by rw [k1.1.gpr (by decide), h.cts.r10],
      by rw [k1.1.gpr (by decide), h.cts.r11]⟩
    rw [k4.mem, m3, es, k2.2, a2, d2]
    exact table_next hη hg hct.r11 hct.r10 (by rw [← h.rdi, ← hx]; exact b1) h.out i hi hj
  · rw [k4.mem, m3, es, k2.2]; exact put4_frame hg h.fr _ _
  · rw [k4.keep.2.1, r3, k2.1.2.1, h.rd]
  · rw [k4.keep.2.2, w3, k2.1.2.2, h.wr]

theorem stInit_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} :
    WP isa (.block ((bif η == 2 then [.movImm64 .r8 0x00000fff00000fff, .movImm64 .r9 0x003f003f003f003f, .movImm64 .r10 0x0707070707070707,
        .movImm64 .r11 0x0303030303030303]
      else [.movImm64 .r8 0x0000ffff0000ffff, .movImm64 .r9 0x00ff00ff00ff00ff, .movImm64 .r10 0x0f0f0f0f0f0f0f0f,
        .movImm64 .r11 0x0707070707070707]) ++ ([.mov32 .rcx (.imm 32)] : List Instr))) s fun s' => St η 0 s s' ∧ s'.gpr .rcx = BitVec.ofNat 64 32 := by
  refine WP.mono (Q := fun (u : State) => GOnly [.r8, .r9, .r10, .r11, .rcx] s u ∧ Cts η u ∧ u.gpr .rcx = BitVec.ofNat 64 32) ?_ fun u ⟨g, hc, h⟩ => ?_
  · rcases hη with rfl | rfl
    · simp only [beq_self_eq_true, Bool.cond_true, List.cons_append, List.nil_append]
      vrund
      exact ⟨by gonlyd, rfl, rfl, rfl, rfl⟩
    · rw [show ((4 : Nat) == 2) = false from rfl]
      simp only [Bool.cond_false, List.cons_append, List.nil_append]
      vrund
      exact ⟨by gonlyd, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨by rw [g.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm, by rw [g.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm, hc,
      fun i _ h => absurd h (Nat.not_lt_zero _), by rw [g.mem]; exact Frame.refl _ _, g.keep.2.1, g.keep.2.2⟩, h⟩

theorem smallTable_correct {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) (hs : (stK η).pre s) :
    ∃ t s', Exec isa (smallTable η) s t s' ∧ abiPreserved s s' ∧ (stK η).post s s' := by
  have hW : WP isa (smallTable η) s fun s' => (stK η).post s s' ∧ Frame [⟨s.gpr .rsi, 1024⟩] s.mem s'.mem :=
    WP.seq (WP.mono (stInit_ok hη) fun u ⟨h, hc⟩ => wp_countdown (cnt := .rcx) (by decide) (by decide) (fun i u => St η i s u)
      (fun i hi u hu _ => st_ok hη hs hi hu) (fun u hu => ⟨fun i hi => hu.out i hi (Nat.mod_lt _ (by decide)), hu.fr⟩) h hc)
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] hW (writesOnly_of (by rcases hη with rfl | rfl <;> decide +kernel))
  exact ⟨tr, s', he, abiPreserved_of_ctl (by rcases hη with rfl | rfl <;> decide +kernel) he
    (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2)), hP⟩

theorem st_agree (η : Nat) (s₁ s₂ : State) (_ : (stK η).pre s₁) (_ : (stK η).pre s₂) (hp : (stK η).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.1
    · exact hp.2

theorem smallTable_ct {η : Nat} (hη : η = 2 ∨ η = 4) : ConstantTime isa (stK η).pre (stK η).pub (smallTable η) := by
  rcases hη with rfl | rfl
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 2) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 4) (by taint_decide)

/-- Code that `stK` specifies, by the contract. -/
theorem smallTable_imp {η : Nat} (hη : η = 2 ∨ η = 4) {c : Prog isa}
    (h : ∀ s, (stK η).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (stK η).post s s') (ct : ConstantTime isa (stK η).pre (stK η).pub c) :
    Verified X86_64.target c (smallTableContract η X86_64.abi) :=
  Verified.of_correct h ct {
    pre := by sig_implies_pre [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨wsat (32 * dd η) 1024, ?_⟩
      sig_pre [smallTableContract, smallTableSig, stK, X86_64.abi, X86_64.argRegs]
      rcases hη with rfl | rfl
      all_goals
        and_intros
        all_goals first
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }

theorem smallTable_verified {η : Nat} (hη : η = 2 ∨ η = 4) : Verified X86_64.target (smallTable η) (smallTableContract η X86_64.abi) :=
  smallTable_imp hη (smallTable_correct hη) (smallTable_ct hη)

/-! ## With AVX2 -/

section
open VG.Proof.Sha3.X86_64 (WP.cons)
open VG.Proof.Sha3.X86_64.X4 (q4 VUpd qword_app qword_psllq qword_or qword_xor mod2_lt q4_ymm)
open VG.Proof.MlKem.X86_64.S4 (LUpd GUpd wp_vbin wp_vbcast128 wp_vtbl wp_vst256 wp_vshift wp_addi')
open VG.Proof.MlKem.X86_64.D12Y (yconst_ok' wp_mov32i wp_subi' wp_vzu)
open VG.Proof.MlDsa.X86_64.Pack (ea_at')
open VG.Impl.MlKem.X86_64 (yconst)

/-! ### Quadwords and their bytes -/

theorem upd_q {s s' : State} {d : XReg} {v : Nat → BitVec 128} (h : LUpd s s' d v) : VUpd s s' d fun k => qword (v (k / 2)) (k % 2) :=
  ⟨fun k hk => by rw [q4, h.val _ (by omega_using [hk])], fun r hr k hk => by rw [q4, q4, h.other r hr _ (by omega_using [hk])], h.gpr, h.mem, h.rd, h.wr, h.syms⟩

/-- Byte `k` of a quadword. -/
abbrev qb (x : BitVec 64) (k : Nat) : BitVec 8 := x.extractLsb' (8 * k) 8

theorem qb_qword (x : BitVec 128) {j k : Nat} (hk : k < 8) : qb (qword x j) k = byte x (8 * j + k) := by
  rw [qb, qword, extract_extract _ _ _ _ _ (by omega_using [hk]), byte, show 64 * j + 8 * k = 8 * (8 * j + k) by omega_using []]

theorem byte_ofBytes' (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (ofBytes f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  exact getLsbD_ofBytes f hi hr

theorem qb_paddb (a b : BitVec 128) {j k : Nat} (hj : j < 2) (hk : k < 8) :
    qb (qword (XBinOp.eval .paddb a b) j) k = qb (qword a j) k + qb (qword b j) k := by
  rw [qb_qword _ hk, qb_qword _ hk, qb_qword _ hk]
  simp only [reduceXBinOpEval]
  rw [byte_ofBytes' _ (show 8 * j + k < 16 by omega_using [hj, hk])]

theorem byte_readW128 (m : Mem) (a : Addr) {i : Nat} (hi : i < 16) : byte (m.readW a 128) i = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 16) hi]
  simp only [byte, Mem.readW]
  rfl

theorem ea_k (s : State) (b : Reg) (d : Nat) : s.ea (VG.Impl.MlKem.X86_64.at_ b d) = s.gpr b + BitVec.ofNat 64 d := ea_at' s b d

theorem qword_pand (x y : BitVec 128) (i : Nat) : qword (x &&& y) i = qword x i &&& qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [qword, hj]

/-- The bits of a quadword whose bytes are some of those of `x`. -/
theorem bits_shuf {P : Nat → Bool} {H : Nat → Nat} {p : Nat → Bool} {f : Nat → Nat} {r x : BitVec 64}
    (h : ∀ k < 8, qb r k = if P k then qb x (H k) else 0)
    (hc : ∀ i < 64, p i = P (i / 8) ∧ (P (i / 8) = true → f i = 8 * H (i / 8) + i % 8)) : Bits p f r x := fun i hi => by
  have hb := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega_using [hi]))
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [qb, BitVec.getLsbD_extractLsb', decide_eq_true h8, Bool.true_and, Nat.div_add_mod] at hb
  obtain ⟨e1, e2⟩ := hc i hi
  rw [hb, e1]
  cases c : P (i / 8)
  · rw [Bool.false_and, ifn (by decide)]; exact BitVec.getLsbD_zero
  · rw [Bool.true_and, ifp rfl, BitVec.getLsbD_extractLsb', decide_eq_true h8, Bool.true_and, e2 c]

/-- A step of the spreading, in a quadword. -/
theorem wp_sprY {n : Nat} {m : XReg} {is : List Instr} {s : State} {Q : State → Prop} (hn : n < 64) (hm : m ≠ .xmm0 ∧ m ≠ .xmm1)
    (k : ∀ s', (∀ t < 4, q4 s' .xmm0 t = (q4 s .xmm0 t ||| q4 s .xmm0 t <<< n) &&& q4 s m t) →
      (∀ r, r ≠ .xmm0 → r ≠ .xmm1 → ∀ t < 4, q4 s' r t = q4 s r t) → s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      WP isa (.block is) s' Q) : WP isa (.block (sprY n m ++ is)) s Q := by
  have e : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega_using [hn]
  simp only [sprY, List.cons_append, List.nil_append]
  refine wp_vshift fun s1 u1 => wp_vbin fun s2 u2 => wp_vbin fun s3 u3 => k s3 (fun t ht => ?_) (fun r h0 h1 t ht => ?_)
    (by rw [u3.gpr, u2.gpr, u1.gpr]) (by rw [u3.mem, u2.mem, u1.mem]) (by rw [u3.rd, u2.rd, u1.rd]) (by rw [u3.wr, u2.wr, u1.wr])
  · have h2 : t / 2 < 2 := by omega_using [ht]
    simp only [q4]
    rw [u3.val _ h2, u2.val _ h2, u1.val _ h2, u2.other m hm.1 _ h2, u1.other m hm.2 _ h2, u1.other .xmm0 (by decide) _ h2]
    show qword ((_ ||| _) &&& _) _ = _
    rw [qword_pand, qword_or, qword_psllq _ (by rw [e]; exact hn) (mod2_lt _), e]
  · rw [(upd_q u3).other r h0 t ht, (upd_q u2).other r h0 t ht, (upd_q u1).other r h1 t ht]

/-! ### The bytes of 32 coefficients -/

/-- The mask of half `h`, its first word in the table, where its 16 bytes are, and by how much the first group is after them. -/
def shR (η h : Nat) : XReg := if η = 2 ∧ h = 1 then .xmm5 else .xmm4
@[inherit_doc shR] def shW (η h : Nat) : Nat := if η = 2 then 4 * h else 8
@[inherit_doc shR] def vO (η h : Nat) : Nat := if η = 2 then 8 * h else 16 * h
@[inherit_doc shR] def dl (η h : Nat) : Nat := if η = 2 then 4 * h else 0

/-- Whether byte `k` of a quadword is loaded, and which of the group it is. -/
def shP (η k : Nat) : Bool := if η = 2 then decide (k < 3) else k % 2 == 0
@[inherit_doc shP] def shH (η k : Nat) : Nat := if η = 2 then k else k / 2

theorem shuf_byte {η h : Nat} (hη : η = 2 ∨ η = 4) (hh : h < 2) {l j k : Nat} (hl : l < 2) (hj : j < 2) (hk : k < 8) (X : BitVec 128) :
    byte (XBinOp.eval .pshufb X (smallTab.getD (shW η h + 2 * l + 1) 0 ++ smallTab.getD (shW η h + 2 * l) 0)) (8 * j + k) =
      if shP η k then byte X (dl η h + dd η * (2 * l + j) + shH η k) else 0 := by
  have hi : 8 * j + k < 16 := by omega_using [hj, hk]
  obtain ⟨e1, e2⟩ : (8 * j + k) / 8 = j ∧ (8 * j + k) % 8 = k := by omega_using [hk]
  have e : XBinOp.eval .pshufb X (smallTab.getD (shW η h + 2 * l + 1) 0 ++ smallTab.getD (shW η h + 2 * l) 0) =
      ofBytes fun i => if shP η (i % 8) then byte X (dl η h + dd η * (2 * l + i / 8) + shH η (i % 8)) else 0 := by
    rcases hη with rfl | rfl <;> rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl <;>
      rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> simp only [XBinOp.eval, ofBytes] <;> rfl
  rw [e, byte_ofBytes' _ hi, e1, e2]

/-- The number of the `n` bytes at `a`, in a quadword. -/
theorem num_byte (m : Mem) (a : Addr) {n i : Nat} (hn : n ≤ 8) (hi : i < n) : qb (BitVec.ofNat 64 (num m a n)) i = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a hi]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ← num_read,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (num_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega_using [hn])))]

/-- The constants of `smallTableY η`, and `C` in `xmm3`. -/
structure CtsY (η : Nat) (C : BitVec 64) (s : State) : Prop where
  m : ∀ t < 4, q4 s .xmm2 t = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f
  c : ∀ t < 4, q4 s .xmm3 t = C
  m20 : η = 2 → ∀ t < 4, q4 s .xmm6 t = 0x00000fff00000fff
  m10 : η = 2 → ∀ t < 4, q4 s .xmm7 t = 0x003f003f003f003f
  sh : ∀ h < 2, ∀ l < 2, s.lane (shR η h) l = smallTab.getD (shW η h + 2 * l + 1) 0 ++ smallTab.getD (shW η h + 2 * l) 0

/-- Of the vector registers, only `ymm0` and `ymm1` changed. -/
def KY (s s' : State) : Prop := ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → ∀ t < 4, q4 s' r t = q4 s r t

theorem KY.trans {s s' s'' : State} (h : KY s s') (h' : KY s' s'') : KY s s'' := fun r h0 h1 t ht => (h' r h0 h1 t ht).trans (h r h0 h1 t ht)

/-- The registers of the constants. -/
def ctR : List XReg := [.xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7]

theorem CtsY.congr {η : Nat} {C : BitVec 64} {s s' : State} (h : CtsY η C s) (k : ∀ r ∈ ctR, ∀ t < 4, q4 s' r t = q4 s r t) : CtsY η C s' where
  m t ht := by rw [k _ (by decide) t ht, h.m t ht]
  c t ht := by rw [k _ (by decide) t ht, h.c t ht]
  m20 e t ht := by rw [k _ (by decide) t ht, h.m20 e t ht]
  m10 e t ht := by rw [k _ (by decide) t ht, h.m10 e t ht]
  sh i hi l hl := by
    have hr : shR η i ∈ ctR := by unfold shR; split <;> decide
    have q : ∀ j < 2, qword (s'.lane (shR η i) l) j = qword (s.lane (shR η i) l) j := fun j hj => by
      have := k _ hr (2 * l + j) (by omega_using [hl, hj])
      rwa [q4, q4, show (2 * l + j) / 2 = l by omega_using [hj], show (2 * l + j) % 2 = j by omega_using [hj]] at this
    rw [← h.sh i hi l hl, ← qword_app (s'.lane _ l), q 0 (by decide), q 1 (by decide), qword_app]

theorem CtsY.keep {η : Nat} {C : BitVec 64} {s s' : State} (h : CtsY η C s) (k : KY s s') : CtsY η C s' :=
  h.congr fun r hr => k r (fun e => by subst e; revert hr; decide) fun e => by subst e; revert hr; decide

/-- What a load and the spreading change. -/
structure SpY (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  k : KY s s'

/-- The bits of 32 coefficients, each in a byte. -/
theorem spreadY_ok {η h v : Nat} {C : BitVec 64} (hη : η = 2 ∨ η = 4) (hh : h < 2) {is : List Instr} {s : State} {Q : State → Prop} (hc : CtsY η C s)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 v) 16)
    (k : ∀ s', (∀ t < 4, ∀ k < 8, (qb (q4 s' .xmm0 t) k).toNat =
        num s.mem (s.gpr .rdi + BitVec.ofNat 64 (v + dl η h + dd η * t)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η) → SpY s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (([.vbroadcasti128 .xmm0 (VG.Impl.MlKem.X86_64.at_ .rdi v), .vop (.vbin .vpshufb .l256 .xmm0 .xmm0 (shR η h))] : List Instr) ++
      ((bif η == 2 then sprY 20 .xmm6 ++ sprY 10 .xmm7 ++ sprY 5 .xmm2 else sprY 4 .xmm2) ++ is))) s Q := by
  have hr0 : shR η h ≠ .xmm0 := by unfold shR; split <;> decide
  have hd := tabB_cases hη
  have hd4 : dd η ≤ 4 := by omega_using [hd]
  have hdl : dl η h ≤ 4 := by unfold dl; split <;> omega_using [hh]
  have hdl' : dl η h + dd η * 4 ≤ 16 := by
    rcases hη with rfl | rfl <;> rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl <;> decide
  have hP : ∀ k < 8, shP η k = true → shH η k < dd η := by rcases hη with rfl | rfl <;> decide
  simp only [List.cons_append, List.nil_append]
  refine wp_vbcast128 (ea_k _ _ _) hr fun s1 u1 => wp_vbin fun s2 u2 => ?_
  have k2 : SpY s s2 := ⟨by rw [u2.gpr, u1.gpr], by rw [u2.mem, u1.mem], by rw [u2.rd, u1.rd], by rw [u2.wr, u1.wr], fun r h0 _ t ht => by
    rw [(upd_q u2).other r h0 t ht, (upd_q u1).other r h0 t ht]⟩
  obtain hx : ∀ t < 4, ∃ x : BitVec 64, x.toNat = num s.mem (s.gpr .rdi + BitVec.ofNat 64 (v + dl η h + dd η * t)) (dd η) ∧
      ∀ k < 8, qb (q4 s2 .xmm0 t) k = if shP η k then qb x (shH η k) else 0 := fun t ht => by
    refine ⟨BitVec.ofNat 64 (num s.mem (s.gpr .rdi + BitVec.ofNat 64 (v + dl η h + dd η * t)) (dd η)), ?_, fun k hk => ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (num_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega_using [hd4])))]
    · have h2 : t / 2 < 2 := by omega_using [ht]
      rw [q4, u2.val _ h2, u1.val _ h2, u1.other _ hr0 _ h2, hc.sh h hh _ h2, qb_qword _ hk]
      refine (shuf_byte hη hh h2 (mod2_lt t) hk _).trans ?_
      cases c : shP η k
      · rfl
      · have hH := hP k hk c
        rw [ifp rfl, ifp rfl, Nat.div_add_mod, num_byte _ _ (by omega_using [hd4]) hH, Offset.add_add]
        have hb : dl η h + dd η * t + shH η k < 16 := by
          have : dd η * t + dd η ≤ dd η * 4 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
          omega_using [this, hH, hdl']
        rw [byte_readW128 _ _ hb, Offset.add_add]
        exact congrArg (fun i => s.mem (s.gpr .rdi + BitVec.ofNat 64 i)) (by omega_using [])
  rcases hη with rfl | rfl
  · simp only [beq_self_eq_true, Bool.cond_true, List.append_assoc]
    refine wp_sprY (by decide) (by decide) fun s3 v3 o3 g3 m3 r3 w3 => wp_sprY (by decide) (by decide) fun s4 v4 o4 g4 m4 r4 w4 =>
      wp_sprY (by decide) (by decide) fun s5 v5 o5 g5 m5 r5 w5 => k s5 (fun t ht i hi => ?_)
        ⟨by rw [g5, g4, g3, k2.gpr], by rw [m5, m4, m3, k2.mem], by rw [r5, r4, r3, k2.rd], by rw [w5, w4, w3, k2.wr], ((k2.k.trans o3).trans o4).trans o5⟩
    obtain ⟨x, ex, hx⟩ := hx t ht
    have b2 : Bits (fp 3 64) (ff 3 64) (q4 s2 .xmm0 t) x := bits_shuf hx (by decide)
    have b3 : Bits (fp 3 32) (ff 3 32) (q4 s3 .xmm0 t) x := by
      rw [v3 t ht, k2.k .xmm6 (by decide) (by decide) t ht, hc.m20 rfl t ht]; exact spr_bits b2 (by decide)
    have b4 : Bits (fp 3 16) (ff 3 16) (q4 s4 .xmm0 t) x := by
      rw [v4 t ht, o3 .xmm7 (by decide) (by decide) t ht, k2.k _ (by decide) (by decide) t ht, hc.m10 rfl t ht]; exact spr_bits b3 (by decide)
    have b5 : Bits (fp 3 8) (ff 3 8) (q4 s5 .xmm0 t) x := by
      rw [v5 t ht, o4 .xmm2 (by decide) (by decide) t ht, o3 _ (by decide) (by decide) t ht, k2.k _ (by decide) (by decide) t ht, hc.m t ht]
      exact spr_bits b4 (by decide)
    rw [← ex]; exact fp_byte (by decide) b5 hi
  · rw [show ((4 : Nat) == 2) = false from rfl, Bool.cond_false]
    refine wp_sprY (by decide) (by decide) fun s3 v3 o3 g3 m3 r3 w3 => k s3 (fun t ht i hi => ?_)
        ⟨by rw [g3, k2.gpr], by rw [m3, k2.mem], by rw [r3, k2.rd], by rw [w3, k2.wr], k2.k.trans o3⟩
    obtain ⟨x, ex, hx⟩ := hx t ht
    have b2 : Bits (fp 4 16) (ff 4 16) (q4 s2 .xmm0 t) x := bits_shuf hx (by decide)
    have b3 : Bits (fp 4 8) (ff 4 8) (q4 s3 .xmm0 t) x := by
      rw [v3 t ht, k2.k .xmm2 (by decide) (by decide) t ht, hc.m t ht]; exact spr_bits b2 (by decide)
    rw [← ex]; exact fp_byte (by decide) b3 hi

/-! ### The stores -/

theorem put1Y (m : Mem) (e : Addr) (v : BitVec 256) {o i : Nat} (ho : o + 32 ≤ 1024) (hi : i < 1024) :
    (m.writeW (e + BitVec.ofNat 64 o) v) (e + BitVec.ofNat 64 i) =
      if o ≤ i ∧ i < o + 32 then v.extractLsb' (8 * (i - o)) 8 else m (e + BitVec.ofNat 64 i) := by
  have hd : (e + BitVec.ofNat 64 i - (e + BitVec.ofNat 64 o)).toNat = if o ≤ i then i - o else 2 ^ 64 + i - o := by
    rw [show e + BitVec.ofNat 64 i - (e + BitVec.ofNat 64 o) = BitVec.ofNat 64 i - BitVec.ofNat 64 o by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [],
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    split <;> omega_using [ho, hi, ‹_›]
  simp only [Mem.writeW, Mem.write, hd]
  by_cases h : o ≤ i ∧ i < o + 32
  · rw [ifp h, ifp h.1, ifp (show i - o < 256 / 8 by omega_using [h])]
    exact congrArg (BitVec.extractLsb' _ _) (BitVec.setWidth_eq v)
  · rw [ifn h]
    by_cases c : o ≤ i
    · rw [ifp c, ifn (show ¬ i - o < 256 / 8 by omega_using [h, c])]
    · rw [ifn c, ifn (show ¬ 2 ^ 64 + i - o < 256 / 8 by omega_using [ho])]

/-- The four stores. -/
def put4Y (m : Mem) (e : Addr) (o : Nat) (A B : BitVec 256) : Mem :=
  (((m.writeW (e + BitVec.ofNat 64 o) A).writeW (e + BitVec.ofNat 64 (o + 256)) B).writeW (e + BitVec.ofNat 64 (o + 512)) A).writeW
    (e + BitVec.ofNat 64 (o + 768)) B

theorem put4Y_get (m : Mem) (e : Addr) (A B : BitVec 256) {n i : Nat} (hn : n < 8) (hi : i < 1024) :
    (put4Y m e (32 * n) A B) (e + BitVec.ofNat 64 i) =
      if 32 * n ≤ i % 256 ∧ i % 256 < 32 * n + 32 then (if i / 256 % 2 = 0 then A else B).extractLsb' (8 * (i % 256 - 32 * n)) 8
      else m (e + BitVec.ofNat 64 i) := by
  rw [put4Y, put1Y _ _ _ (by omega_using [hn]) hi, put1Y _ _ _ (by omega_using [hn]) hi,
    put1Y _ _ _ (by omega_using [hn]) hi, put1Y _ _ _ (by omega_using [hn]) hi]
  rcases (by omega_using [hi] : i / 256 = 0 ∨ i / 256 = 1 ∨ i / 256 = 2 ∨ i / 256 = 3) with h | h | h | h
  all_goals
    have hd := Nat.div_add_mod i 256
    have hj := Nat.mod_lt i (show 0 < 256 by decide)
    rw [h] at hd ⊢
    generalize i % 256 = j at hd hj ⊢
    subst hd
    by_cases c : 32 * n ≤ j ∧ j < 32 * n + 32
    · simp (disch := omega_using [c, hn, hj]) only [ifp, ifn]
      exact congrArg (fun t => BitVec.extractLsb' (8 * t) 8 _) (by omega_using [c])
    · simp (disch := omega_using [c, hn, hj]) only [ifp, ifn]

/-- The bytes that are stored, from the bits `f` of a coefficient. -/
theorem storedY {η : Nat} (hη : η = 2 ∨ η = 4) {f a b : BitVec 8} (hf : f.toNat < 2 ^ dd η) (ha : a = bif η == 2 then 3 else 7)
    (hb : b = bif η == 2 then 7 else 15) : ((f + a).toNat : Int) = tabB η + (f.toNat - η) ∧ ((f ^^^ b).toNat : Int) = tabB η - (f.toNat - η) := by
  subst ha hb
  rcases hη with rfl | rfl <;> revert f <;> decide

/-- The table after the stores of 32 coefficients. -/
theorem tableY_next {η : Nat} {m₀ m : Mem} {v e : Addr} {n : Nat} (hn : n < 8) {A B : BitVec 256}
    (hAB : ∀ t < 4, ∀ k < 8, let F := num m₀ (v + BitVec.ofNat 64 (dd η * (4 * n + t))) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η
      ((A.extractLsb' (8 * (8 * t + k)) 8).toNat : Int) = tabB η + (F - η) ∧ ((B.extractLsb' (8 * (8 * t + k)) 8).toNat : Int) = tabB η - (F - η))
    (h : ∀ i < 1024, i % 256 < 32 * n → ((m (e + BitVec.ofNat 64 i)).toNat : Int) = tv η m₀ v i) :
    ∀ i < 1024, i % 256 < 32 * (n + 1) → (((put4Y m e (32 * n) A B) (e + BitVec.ofNat 64 i)).toNat : Int) = tv η m₀ v i := fun i hi hj => by
  rw [put4Y_get _ _ _ _ hn hi]
  split
  · rename_i c
    obtain ⟨t, k, ht, hk, ei⟩ : ∃ t k, t < 4 ∧ k < 8 ∧ i % 256 = 8 * (4 * n + t) + k :=
      ⟨(i % 256 - 32 * n) / 8, (i % 256 - 32 * n) % 8, by omega_using [c], by omega_using [], by omega_using [c]⟩
    have hv := group_val (η := η) m₀ v (show 4 * n + t < 32 by omega_using [hn, ht]) hk
    have hs := hAB t ht k hk
    rw [← ei] at hv
    rw [show i % 256 - 32 * n = 8 * t + k by omega_using [ei]]
    simp only [tv]
    rw [hv]
    split
    · rw [hs.1, Int.neg_sub]
    · rw [hs.2, Int.sub_eq_add_neg, Int.neg_sub]
  · rename_i c
    exact h i hi (by omega_using [c, hj])

theorem put4Y_frame {m₀ m : Mem} {e : Addr} {o : Nat} (ho : o ≤ 224) (h : Frame [⟨e, 1024⟩] m₀ m) (A B : BitVec 256) :
    Frame [⟨e, 1024⟩] m₀ (put4Y m e o A B) := by
  have hct (x : Nat) (hx : x ≤ 768) : Region.Contains ⟨e, 1024⟩ (e + BitVec.ofNat 64 (o + x)) (256 / 8) :=
    Offset.contains_base _ (by omega_using [ho, hx]) (by omega_using [ho, hx])
  exact (((h.writeW (List.mem_singleton_self _) _ (hct 0 (by decide))).writeW (List.mem_singleton_self _) _
    (hct 256 (by decide))).writeW (List.mem_singleton_self _) _ (hct 512 (by decide))).writeW (List.mem_singleton_self _) _ (hct 768 (by decide))

/-! ### The loop -/

/-- In iteration `n`, before half `h`. -/
structure SY (η n h : Nat) (σ s : State) : Prop where
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (dd η * (8 * n))
  rsi : s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (64 * n)
  cts : CtsY η (bif η == 2 then 0x0303030303030303 else 0x0707070707070707) s
  out : ∀ i < 1024, i % 256 < 32 * (2 * n + h) → ((s.mem (σ.gpr .rsi + BitVec.ofNat 64 i)).toNat : Int) = tv η σ.mem (σ.gpr .rdi) i
  fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem rep_byte {η : Nat} (hη : η = 2 ∨ η = 4) : ∀ k < 8,
    qb (bif η == 2 then 0x0303030303030303 else 0x0707070707070707) k = (bif η == 2 then 3 else 7) ∧
      qb (bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f) k = (bif η == 2 then 7 else 15) := by
  rcases hη with rfl | rfl <;> decide

theorem halfY_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {n h : Nat} (hn : n < 4) (hh : h < 2) {s : State} (H : SY η n h σ s) :
    WP isa (.block (halfY η (vO η h) (shR η h) (32 * h))) s fun s' => SY η n (h + 1) σ s' ∧ s'.gpr = s.gpr := by
  obtain ⟨hrd, hwr, d1, -⟩ := hp
  have hd := tabB_cases hη
  have hd4 : dd η ≤ 4 := by omega_using [hd]
  have hv : dd η * (8 * n) + vO η h + 16 ≤ 32 * dd η ∧ vO η h + dl η h = dd η * (4 * h) := by
    rcases hη with rfl | rfl
    · rw [show dd 2 = 3 by decide]; simp only [vO, dl, ifp]; omega_using [hn, hh]
    · rw [show dd 4 = 4 by decide]; simp only [vO, dl, show ¬ (4 = 2) by decide, ite_false]; omega_using [hn, hh]
  unfold halfY
  refine spreadY_ok hη hh H.cts ⟨⟨σ.gpr .rdi, 32 * dd η⟩, by rw [H.rd, hrd]; simp, by
    rw [H.rdi, Offset.add_add]; exact Offset.contains_base _ hv.1 (by omega_using [hv, hd4])⟩ fun u bu ku => ?_
  have hF : ∀ t < 4, ∀ k < 8, (qb (q4 u .xmm0 t) k).toNat =
      num σ.mem (σ.gpr .rdi + BitVec.ofNat 64 (dd η * (4 * (2 * n + h) + t))) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η := fun t ht k hk => by
    rw [bu t ht k hk, H.rdi, Offset.add_add, hv.2, ← Nat.mul_add, ← Nat.mul_add, show 8 * n + (4 * h + t) = 4 * (2 * n + h) + t by omega_using []]
    have hct : dd η * (4 * (2 * n + h) + t) + dd η ≤ 32 * dd η := by
      rw [← Nat.mul_succ, Nat.mul_comm 32]; exact Nat.mul_le_mul_left _ (by omega_using [hn, hh, ht])
    rw [num_read, num_read, H.fr.read (Offset.contains_base _ hct (by omega_using [hct, hd4])) (fun r hr => by rw [List.mem_singleton.mp hr]; exact d1)
      (by omega_using [hd4])]
  have hin : ∀ o, o ≤ 768 → InRegions σ.wr (σ.gpr .rsi + BitVec.ofNat 64 (32 * (2 * n + h) + o)) 32 := fun o ho =>
    ⟨_, by rw [hwr]; exact List.mem_singleton_self _, Offset.contains_base _ (by omega_using [ho, hn, hh]) (by omega_using [ho, hn, hh])⟩
  have ha : ∀ {w : State}, w.gpr = u.gpr → ∀ o, w.ea (VG.Impl.MlKem.X86_64.at_ .rsi (32 * h + o)) = σ.gpr .rsi + BitVec.ofNat 64 (32 * (2 * n + h) + o) := fun e o => by
    rw [ea_k, e, ku.gpr, H.rsi, Offset.add_add, show 64 * n + (32 * h + o) = 32 * (2 * n + h) + o by omega_using []]
  have ew : u.wr = σ.wr := by rw [ku.wr, H.wr]
  simp only [putY, List.cons_append, List.nil_append]
  refine wp_vbin fun s1 u1 => wp_vbin fun s2 u2 => ?_
  have g2 : s2.gpr = u.gpr := by rw [u2.gpr, u1.gpr]
  have w2 : s2.wr = σ.wr := by rw [u2.wr, u1.wr, ew]
  refine wp_vst256 (ha g2 0) (by rw [w2]; exact hin 0 (by decide)) fun s3 g3 l3 m3 r3 w3 =>
    wp_vst256 (ha (g3.trans g2) 256) (by rw [w3, w2]; exact hin 256 (by decide)) fun s4 g4 l4 m4 r4 w4 =>
    wp_vst256 (ha (g4.trans (g3.trans g2)) 512) (by rw [w4, w3, w2]; exact hin 512 (by decide)) fun s5 g5 l5 m5 r5 w5 =>
    wp_vst256 (ha (g5.trans (g4.trans (g3.trans g2))) 768) (by rw [w5, w4, w3, w2]; exact hin 768 (by decide)) fun s6 g6 l6 m6 r6 w6 => WP.block_nil ?_
  have eg : s6.gpr = s.gpr := by rw [g6, g5, g4, g3, g2, ku.gpr]
  have yl : ∀ {a b : State} (r : XReg), (∀ x l, a.lane x l = b.lane x l) → a.ymm r = b.ymm r := fun r e => by rw [State.ymm_eq, State.ymm_eq, e, e]
  have em : s6.mem = put4Y s.mem (σ.gpr .rsi) (32 * (2 * n + h)) (s2.ymm .xmm0) (s2.ymm .xmm1) := by
    rw [m6, m5, m4, m3, yl .xmm1 l5, yl .xmm1 l4, yl .xmm1 l3, yl .xmm0 l4, yl .xmm0 l3, u2.mem, u1.mem, ku.mem]; rfl
  have kk : KY s s6 := fun r h0 h1 t ht => by
    rw [q4, l6, l5, l4, l3, ← q4, (upd_q u2).other r h0 t ht, (upd_q u1).other r h1 t ht, ku.k r h0 h1 t ht]
  refine ⟨⟨by rw [eg, H.rdi], by rw [eg, H.rsi], H.cts.keep kk, ?_, ?_, by rw [r6, r5, r4, r3, u2.rd, u1.rd, ku.rd, H.rd], by rw [w6, w5, w4, w3, w2]⟩, eg⟩
  · rw [em, ← Nat.add_assoc]
    refine tableY_next (by omega_using [hn, hh]) (fun t ht k hk => ?_) H.out
    have hf := hF t ht k hk
    have h2 : t / 2 < 2 := by omega_using [ht]
    have e (r : XReg) : (s2.ymm r).extractLsb' (8 * (8 * t + k)) 8 = qb (q4 s2 r t) k := by
      rw [← q4_ymm _ _ ht, qb, extract_extract _ _ _ _ _ (by omega_using [hk]), show 64 * t + 8 * k = 8 * (8 * t + k) by omega_using []]
    have cu := H.cts.keep ku.k
    have hs := storedY hη (f := qb (q4 u .xmm0 t) k) (a := qb (q4 u .xmm3 t) k) (b := qb (q4 u .xmm2 t) k) (by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
      (by rw [cu.c t ht]; exact (rep_byte hη k hk).1) (by rw [cu.m t ht]; exact (rep_byte hη k hk).2)
    rw [hf] at hs
    have e0 : qb (q4 s2 .xmm0 t) k = qb (q4 u .xmm0 t) k + qb (q4 u .xmm3 t) k := by
      rw [q4, u2.val _ h2, u1.other .xmm0 (by decide) _ h2, u1.other .xmm3 (by decide) _ h2]; exact qb_paddb _ _ (mod2_lt t) hk
    have e1 : qb (q4 s2 .xmm1 t) k = qb (q4 u .xmm0 t) k ^^^ qb (q4 u .xmm2 t) k := by
      rw [(upd_q u2).other .xmm1 (by decide) t ht, q4, u1.val _ h2]
      show qb (qword (_ ^^^ _) _) k = _
      rw [qword_xor]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [qb, q4, hi]
    rw [e, e, e0, e1]
    exact hs
  · rw [em]; exact put4Y_frame (by omega_using [hn, hh]) H.fr _ _

theorem stY_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {n : Nat} (hn : n < 4) {s : State} (H : SY η n 0 σ s) :
    WP isa (.block (tabBodyY η)) s fun s' => SY η (n + 1) 0 σ s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have e : tabBodyY η = halfY η (vO η 0) (shR η 0) (32 * 0) ++ (halfY η (vO η 1) (shR η 1) (32 * 1) ++
      ([.alu .add .rdi (.imm (BitVec.ofNat 32 (dd η * 8))), .alu .add .rsi (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr)) := by
    rcases hη with rfl | rfl <;> kernel_rfl
  rw [e, WP.block_append_iff]
  refine WP.mono (halfY_ok hη hp hn (by decide) H) fun u ⟨h1, g1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (halfY_ok hη hp hn (by decide) h1) fun v ⟨h2, g2⟩ => ?_
  refine wp_addi' fun s1 u1 => wp_addi' fun s2 u2 => wp_subi' fun s3 u3 hz => WP.block_nil ?_
  have ec : s2.gpr .rcx = s.gpr .rcx := by rw [u2.other _ (by decide), u1.other _ (by decide), g2, g1]
  have em : s3.mem = v.mem := by rw [u3.mem, u2.mem, u1.mem]
  refine ⟨⟨?_, ?_, h2.cts.keep fun r _ _ t _ => by rw [q4, u3.lane, u2.lane, u1.lane, q4], ?_, by rw [em]; exact h2.fr,
    by rw [u3.rd, u2.rd, u1.rd, h2.rd], by rw [u3.wr, u2.wr, u1.wr, h2.wr]⟩, by rw [u3.gpr, ec]; rfl, by rw [hz, ec]; rfl⟩
  · rw [u3.other _ (by decide), u2.other _ (by decide), u1.gpr, h2.rdi, show (BitVec.ofNat 32 (dd η * 8)).signExtend 64 = BitVec.ofNat 64 (dd η * 8) by
      rcases hη with rfl | rfl <;> decide, Offset.add_add, ← Nat.mul_add]; rfl
  · rw [u3.other _ (by decide), u2.gpr, u1.other _ (by decide), h2.rsi, show (64 : BitVec 32).signExtend 64 = BitVec.ofNat 64 64 from rfl, Offset.add_add]; rfl
  · rw [em]; intro i hi hj; exact h2.out i hi (by omega_using [hj])

theorem dup_q (v : BitVec 32) {c : BitVec 64} (hc : qword (ofDwords v v v v) 0 = c ∧ qword (ofDwords v v v v) 1 = c) {s : State} {r : XReg}
    (h : ∀ l < 2, s.lane r l = ofDwords v v v v) : ∀ t < 4, q4 s r t = c := fun t ht => by
  rw [q4, h _ (by omega_using [ht])]
  rcases (by omega_using [] : t % 2 = 0 ∨ t % 2 = 1) with e | e <;> rw [e]
  · exact hc.1
  · exact hc.2

/-- The constants. -/
theorem cstY_ok {η : Nat} (hη : η = 2 ∨ η = 4) {c n : BitVec 32} {C : BitVec 64} (hC : qword (ofDwords c c c c) 0 = C ∧ qword (ofDwords c c c c) 1 = C) {s : State} :
    WP isa (.block (cstY η c n)) s fun s' => CtsY η C s' ∧ s'.gpr .rcx = n.setWidth 64 ∧ s'.mem = s.mem ∧ Keep [.rax, .rcx] s s' := by
  unfold cstY
  have u1 := GUpd.setReg s .rax (s.syms smallTabName)
  refine WP.cons (s' := s.setReg .rax (s.syms smallTabName)) rfl ?_
  generalize s.setReg .rax (s.syms smallTabName) = s1 at u1
  have hb : s1.gpr .rax = s1.syms smallTabName := by rw [u1.gpr, u1.syms]
  have ho : ∀ {w : State} (o : Nat), w.gpr .rax = w.syms smallTabName → o < 12 → (w.ea (VG.Impl.MlKem.X86_64.at_ .rax (8 * o)) - w.syms smallTabName).toNat = 8 * o := fun o e h => by
    rw [ea_k, e, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]; omega_using [h]
  rcases hη with rfl | rfl
  · simp only [beq_self_eq_true, Bool.cond_true, List.cons_append, List.nil_append]
    refine wp_vtbl (o := 0) hb (ho 0 hb (by decide)) (by decide) fun s2 u2 => ?_
    have hb2 : s2.gpr .rax = s2.syms smallTabName := by rw [u2.gpr, u2.syms]; exact hb
    refine wp_vtbl (o := 4) hb2 (ho 4 hb2 (by decide)) (by decide) fun s3 u3 =>
      yconst_ok' _ _ fun s4 a4 o4 g4 m4 r4 w4 => yconst_ok' _ _ fun s5 a5 o5 g5 m5 r5 w5 => yconst_ok' _ _ fun s6 a6 o6 g6 m6 r6 w6 =>
      yconst_ok' _ _ fun s7 a7 o7 g7 m7 r7 w7 => wp_mov32i fun s8 u8 => WP.block_nil ⟨⟨?_, ?_, fun _ => ?_, fun _ => ?_, fun h hh l hl => ?_⟩, u8.gpr,
        by rw [u8.mem, m7, m6, m5, m4, u3.mem, u2.mem, u1.mem], fun r hr => ?_, by rw [u8.rd, r7, r6, r5, r4, u3.rd, u2.rd, u1.rd],
        by rw [u8.wr, w7, w6, w5, w4, u3.wr, u2.wr, u1.wr]⟩
    · exact dup_q 0x07070707 (by decide) fun l hl => by rw [u8.lane, o7 _ (by decide) l hl, o6 _ (by decide) l hl, o5 _ (by decide) l hl, a4 l hl]
    · exact dup_q c hC fun l hl => by rw [u8.lane, o7 _ (by decide) l hl, o6 _ (by decide) l hl, a5 l hl]
    · exact dup_q 0x00000fff (by decide) fun l hl => by rw [u8.lane, o7 _ (by decide) l hl, a6 l hl]
    · exact dup_q 0x003f003f (by decide) fun l hl => by rw [u8.lane, a7 l hl]
    · rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl
      · show s8.lane .xmm4 l = _
        rw [u8.lane, o7 _ (by decide) l hl, o6 _ (by decide) l hl, o5 _ (by decide) l hl, o4 _ (by decide) l hl, u3.other _ (by decide) l hl, u2.val l hl]
        rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
      · show s8.lane .xmm5 l = _
        rw [u8.lane, o7 _ (by decide) l hl, o6 _ (by decide) l hl, o5 _ (by decide) l hl, o4 _ (by decide) l hl, u3.val l hl]
        rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u8.other _ hr.2, g7 _ hr.1, g6 _ hr.1, g5 _ hr.1, g4 _ hr.1, u3.gpr, u2.gpr, u1.other _ hr.1]
  · rw [show ((4 : Nat) == 2) = false from rfl]
    simp only [Bool.cond_false, List.cons_append, List.nil_append]
    refine wp_vtbl (o := 8) hb (ho 8 hb (by decide)) (by decide) fun s2 u2 =>
      yconst_ok' _ _ fun s4 a4 o4 g4 m4 r4 w4 => yconst_ok' _ _ fun s5 a5 o5 g5 m5 r5 w5 => wp_mov32i fun s8 u8 =>
        WP.block_nil ⟨⟨?_, ?_, fun e => absurd e (by decide), fun e => absurd e (by decide), fun h hh l hl => ?_⟩, u8.gpr,
        by rw [u8.mem, m5, m4, u2.mem, u1.mem], fun r hr => ?_, by rw [u8.rd, r5, r4, u2.rd, u1.rd], by rw [u8.wr, w5, w4, u2.wr, u1.wr]⟩
    · exact dup_q 0x0f0f0f0f (by decide) fun l hl => by rw [u8.lane, o5 _ (by decide) l hl, a4 l hl]
    · exact dup_q c hC fun l hl => by rw [u8.lane, a5 l hl]
    · have e : s8.lane .xmm4 l = smallTab.getD (8 + 2 * l + 1) 0 ++ smallTab.getD (8 + 2 * l) 0 := by
        rw [u8.lane, o5 _ (by decide) l hl, o4 _ (by decide) l hl, u2.val l hl]
        rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
      rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl <;> exact e
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u8.other _ hr.2, g5 _ hr.1, g4 _ hr.1, u2.gpr, u1.other _ hr.1]

theorem stInitY_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} :
    WP isa (.block (cstY η (bif η == 2 then 0x03030303 else 0x07070707) 4)) s fun s' => SY η 0 0 s s' ∧ s'.gpr .rcx = BitVec.ofNat 64 4 :=
  WP.mono (cstY_ok hη (C := bif η == 2 then 0x0303030303030303 else 0x0707070707070707) (by rcases hη with rfl | rfl <;> decide)) fun u ⟨hc, h, m, g⟩ =>
    ⟨⟨by rw [g.gpr (by decide)]; exact (add_ofNat_zero _).symm, by rw [g.gpr (by decide)]; exact (add_ofNat_zero _).symm, hc,
      fun i _ h => absurd h (Nat.not_lt_zero _), by rw [m]; exact Frame.refl _ _, g.2.1, g.2.2⟩, h⟩

theorem smallTableY_correct {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) (hs : (stK η).pre s) :
    ∃ t s', Exec isa (smallTableY η) s t s' ∧ abiPreserved s s' ∧ (stK η).post s s' := by
  have hW : WP isa (smallTableY η) s fun s' => (stK η).post s s' ∧ Frame [⟨s.gpr .rsi, 1024⟩] s.mem s'.mem :=
    WP.seq (WP.mono (stInitY_ok hη) fun u ⟨h, hc⟩ => WP.seq (wp_countdown
      (cnt := .rcx) (by decide) (by decide) (fun i u => SY η i 0 s u)
      (fun i hi u hu _ => stY_ok hη hs hi hu) (fun u hu => wp_vzu fun v _ m _ _ => WP.block_nil
        ⟨fun i hi => by rw [m]; exact hu.out i hi (Nat.mod_lt _ (by decide)), by rw [m]; exact hu.fr⟩) h hc))
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rsi, .rdi] hW (writesOnly_of (by rcases hη with rfl | rfl <;> decide +kernel))
  exact ⟨tr, s', he, abiPreserved_of_ctl (by rcases hη with rfl | rfl <;> decide +kernel) he
    (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2)), hP⟩

theorem smallTableY_ct {η : Nat} (hη : η = 2 ∨ η = 4) : ConstantTime isa (stK η).pre (stK η).pub (smallTableY η) := by
  rcases hη with rfl | rfl
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 2) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 4) (by taint_decide)

theorem smallTableY_verified {η : Nat} (hη : η = 2 ∨ η = 4) : Verified X86_64.target (smallTableY η) (smallTableContract η X86_64.abi) :=
  smallTable_imp hη (smallTableY_correct hη) (smallTableY_ct hη)

/-! ## The table of half-bytes -/

/-- The bits of coefficient `j`, `η` less it. -/
def fld (η : Nat) (m : Mem) (v : Addr) (j : Nat) : Nat := num m (v + BitVec.ofNat 64 (dd η * (j / 8))) (dd η) / 2 ^ (dd η * (j % 8)) % 2 ^ dd η

theorem fld_lt (η : Nat) (m : Mem) (v : Addr) (j : Nat) : fld η m v j < 2 ^ dd η := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem halfM_eq {η : Nat} (hη : η = 2 ∨ η = 4) : 2 ^ dd η = halfM η + 1 ∧ halfM η = tabB η + η ∧ halfM η ≤ 15 := by rcases hη with rfl | rfl <;> decide

/-- Coefficient `p` of the table. -/
def hv (η : Nat) (m : Mem) (v : Addr) (p : Nat) : Nat := if p / 256 % 2 = 0 then fld η m v (p % 256) else halfM η - fld η m v (p % 256)

theorem hv_le {η : Nat} (hη : η = 2 ∨ η = 4) (m : Mem) (v : Addr) (p : Nat) : hv η m v p ≤ halfM η := by
  have h := fld_lt η m v (p % 256)
  rw [(halfM_eq hη).1] at h
  unfold hv; split <;> omega_using [h]

theorem hv_val {η : Nat} (hη : η = 2 ∨ η = 4) (m : Mem) (v : Addr) (p : Nat) :
    (hv η m v p : Int) = halfV η (fun i => (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt m v (32 * dd η)) η η)[i]!) p := by
  have hj := Nat.mod_lt p (show 0 < 256 by decide)
  have h := fld_lt η m v (p % 256)
  obtain ⟨h1, h2, _⟩ := halfM_eq hη
  rw [h1] at h
  have g := group_val (η := η) m v (show p % 256 / 8 < 32 by omega_using [hj]) (Nat.mod_lt (p % 256) (show 0 < 8 by decide))
  rw [Nat.div_add_mod, ← fld] at g
  simp only [hv, halfV]
  rw [g]
  generalize fld η m v (p % 256) = f at h
  split
  · omega
  · rw [Int.ofNat_sub (Nat.le_of_lt_succ h), h2]; omega

/-- Byte `p` of the table. -/
def hb (η : Nat) (m : Mem) (v : Addr) (p : Nat) : Nat := hv η m v p + 16 * hv η m v (p + 128)

theorem halfOf {η : Nat} (hη : η = 2 ∨ η = 4) {m m' : Mem} {v e : Addr} (h : ∀ p < 896, (m' (e + BitVec.ofNat 64 p)).toNat = hb η m v p) :
    HalfOf m' e η fun i => (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt m v (32 * dd η)) η η)[i]! := fun p hp => by
  have a := hv_le hη m v p; have b := hv_le hη m v (p + 128); have c := (halfM_eq hη).2.2
  obtain ⟨e1, e2⟩ : (m' (e + BitVec.ofNat 64 p)).toNat % 16 = hv η m v p ∧ (m' (e + BitVec.ofNat 64 p)).toNat / 16 = hv η m v (p + 128) := by
    rw [h p hp, hb]; omega_using [a, c]
  rw [e1, e2]
  exact ⟨hv_val hη m v p, hv_val hη m v _, a, b⟩

/-! ### The stores -/

theorem nib2 : ∀ a < 16, ∀ b < 16, (BitVec.ofNat 8 a ||| BitVec.ofNat 8 b <<< 4).toNat = a + 16 * b := by decide

theorem hi0 : ∀ a < 16, ∀ i < 4, (BitVec.ofNat 8 a).getLsbD (4 + i) = false := by decide

theorem qb_nib {x y : BitVec 64} (hx : ∀ k < 8, (qb x k).toNat ≤ 15) (hy : ∀ k < 8, (qb y k).toNat ≤ 15) {k : Nat} (hk : k < 8) :
    (qb (y <<< 4 ||| x) k).toNat = (qb x k).toNat + 16 * (qb y k).toNat := by
  have e : qb (y <<< 4 ||| x) k = qb x k ||| qb y k <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h64 : 8 * k + i < 64 := by omega_using [hk, hi]
    simp only [qb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_true h64, Bool.true_and]
    rw [Bool.or_comm]
    by_cases c : i < 4
    · rw [decide_eq_true c, Bool.not_true, Bool.false_and]
      by_cases k0 : k = 0
      · rw [decide_eq_true (by omega_using [k0, c])]; simp
      · have h := hi0 _ (Nat.lt_succ_of_le (hy (k - 1) (by omega_using [hk]))) i c
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, qb, BitVec.getLsbD_extractLsb', decide_eq_true (by omega_using [c]), Bool.true_and] at h
        rw [show 8 * k + i - 4 = 8 * (k - 1) + (4 + i) by omega_using [k0], h, Bool.and_false]
    · rw [decide_eq_false c, decide_eq_false (by omega_using [c]), decide_eq_true (show i - 4 < 8 by omega_using [hi]), show 8 * k + i - 4 = 8 * k + (i - 4) by omega_using [c]]
      simp
  have h := nib2 _ (Nat.lt_succ_of_le (hx k hk)) _ (Nat.lt_succ_of_le (hy k hk))
  rw [e, ← h]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The bytes `P` of the table are written. -/
def OkH (η : Nat) (σ : State) (P : Nat → Prop) (m : Mem) : Prop := ∀ i < 896, P i → (m (σ.gpr .rsi + BitVec.ofNat 64 i)).toNat = hb η σ.mem (σ.gpr .rdi) i

/-- The next 32 bytes from `o` on, too. -/
def with32 (P : Nat → Prop) (o i : Nat) : Prop := P i ∨ (o ≤ i ∧ i < o + 32)

/-- What stores change. -/
structure StH (η : Nat) (σ : State) (P : Nat → Prop) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  lane : ∀ r, r ≠ .xmm1 → ∀ l < 2, s'.lane r l = s.lane r l
  ok : OkH η σ P s'.mem
  fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s'.mem

theorem storeH {η : Nat} {σ : State} {P : Nat → Prop} {r : XReg} {n o : Nat} {s : State} (hw : s.wr = [⟨σ.gpr .rsi, 1024⟩])
    (hr : s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (64 * n)) (ho : 64 * n + o + 32 ≤ 896)
    (hv : ∀ t < 4, ∀ k < 8, (qb (q4 s r t) k).toNat = hb η σ.mem (σ.gpr .rdi) (64 * n + o + (8 * t + k)))
    (ok : OkH η σ P s.mem) (fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem) {is : List Instr} {Q : State → Prop}
    (c : ∀ s', s'.gpr = s.gpr → s'.rd = s.rd → s'.wr = s.wr → (∀ x l, s'.lane x l = s.lane x l) → OkH η σ (with32 P (64 * n + o)) s'.mem →
      Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s'.mem → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquStore .l256 (VG.Impl.MlKem.X86_64.at_ .rsi o) r :: is)) s Q := by
  have hc : Region.Contains ⟨σ.gpr .rsi, 1024⟩ (σ.gpr .rsi + BitVec.ofNat 64 (64 * n + o)) 32 :=
    Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho])
  refine wp_vst256 (a := σ.gpr .rsi + BitVec.ofNat 64 (64 * n + o)) (by rw [ea_k, hr, Offset.add_add]) ⟨_, by rw [hw]; exact List.mem_singleton_self _, hc⟩
    fun s' g l m r' w => c s' g r' w l (fun i hi h => ?_) (by rw [m]; exact fr.writeW (w := 256) (List.mem_singleton_self _) _ hc)
  rw [m, put1Y _ _ _ (by omega_using [ho]) (by omega_using [hi])]
  split
  · rename_i h1
    obtain ⟨t, k, ht, hk, e⟩ : ∃ t k, t < 4 ∧ k < 8 ∧ i - (64 * n + o) = 8 * t + k :=
      ⟨(i - (64 * n + o)) / 8, (i - (64 * n + o)) % 8, by omega_using [h1], Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
    have := hv t ht k hk
    rw [← e, Nat.add_sub_cancel' h1.1, qb, ← q4_ymm _ _ ht, extract_extract _ _ _ _ _ (by omega_using [hk])] at this
    rw [e, show 8 * (8 * t + k) = 64 * t + 8 * k by omega_using []]
    exact this
  · rename_i h1
    exact ok i hi (h.resolve_right h1)

/-- A store of each offset. -/
theorem storesH {η : Nat} {σ : State} {r : XReg} {n : Nat} : ∀ (os : List Nat) {P : Nat → Prop} {s : State}, s.wr = [⟨σ.gpr .rsi, 1024⟩] →
    s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (64 * n) → (∀ o ∈ os, 64 * n + o + 32 ≤ 896 ∧
      ∀ t < 4, ∀ k < 8, (qb (q4 s r t) k).toNat = hb η σ.mem (σ.gpr .rdi) (64 * n + o + (8 * t + k))) →
    OkH η σ P s.mem → Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem →
    WP isa (.block (os.map fun o => .vmovdquStore .l256 (VG.Impl.MlKem.X86_64.at_ .rsi o) r)) s (StH η σ (fun i => P i ∨ ∃ o ∈ os, 64 * n + o ≤ i ∧ i < 64 * n + o + 32) s)
  | [], P, s, _, _, _, ok, fr => WP.block_nil ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl, fun i hi h => ok i hi (h.elim id fun ⟨_, h, _⟩ => absurd h List.not_mem_nil), fr⟩
  | o :: os, P, s, hw, hr, hv, ok, fr => by
    refine storeH hw hr (hv o (by simp)).1 (hv o (by simp)).2 ok fr fun s' g rd wr l ok' fr' => ?_
    refine WP.mono (storesH os (by rw [wr, hw]) (by rw [g, hr]) (fun o' ho' => ⟨(hv o' (by simp [ho'])).1, fun t ht k hk => ?_⟩) ok' fr') fun s'' h =>
      ⟨by rw [h.gpr, g], by rw [h.rd, rd], by rw [h.wr, wr], fun r hr l' hl => by rw [h.lane r hr l' hl, l], fun i hi hi' => h.ok i hi ?_, h.fr⟩
    · rw [q4, l, ← q4]; exact (hv o' (by simp [ho'])).2 t ht k hk
    · rcases hi' with hx | ⟨o', ho', hx⟩
      · exact .inl (.inl hx)
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · exact .inl (.inr hx)
        · exact .inr ⟨o', ho', hx⟩

/-- `a` in the lower halves of the bytes, and `b` in the upper. -/
theorem pairY_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} {a b : XReg} (ha : a ≠ .xmm1) {n : Nat} {os : List Nat} {P : Nat → Prop} {s : State}
    (hw : s.wr = [⟨σ.gpr .rsi, 1024⟩]) (hr : s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (64 * n))
    (hv : ∀ o ∈ os, 64 * n + o + 32 ≤ 896 ∧ ∀ t < 4, ∀ k < 8, (qb (q4 s a t) k).toNat = hv η σ.mem (σ.gpr .rdi) (64 * n + o + (8 * t + k)) ∧
      (qb (q4 s b t) k).toNat = SmallF.hv η σ.mem (σ.gpr .rdi) (64 * n + o + (8 * t + k) + 128))
    (ok : OkH η σ P s.mem) (fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem) :
    WP isa (.block (pairY a b os)) s (StH η σ (fun i => P i ∨ ∃ o ∈ os, 64 * n + o ≤ i ∧ i < 64 * n + o + 32) s) := by
  simp only [pairY, List.cons_append, List.nil_append]
  refine wp_vshift fun s1 u1 => wp_vbin fun s2 u2 => ?_
  have h15 := (halfM_eq hη).2.2
  refine WP.mono (storesH os (n := n) (P := P) (by rw [u2.wr, u1.wr, hw]) (by rw [u2.gpr, u1.gpr, hr]) (fun o ho => ⟨(hv o ho).1, fun t ht k hk => ?_⟩)
    (by rw [u2.mem, u1.mem]; exact ok) (by rw [u2.mem, u1.mem]; exact fr)) fun s3 h => ⟨by rw [h.gpr, u2.gpr, u1.gpr], by rw [h.rd, u2.rd, u1.rd], by rw [h.wr, u2.wr, u1.wr],
      fun r hr l hl => by rw [h.lane r hr l hl, u2.other r hr l hl, u1.other r hr l hl], h.ok, h.fr⟩
  have h2 : t / 2 < 2 := by omega_using [ht]
  have hv' := (hv o ho).2 t ht
  have e : q4 s2 .xmm1 t = q4 s b t <<< 4 ||| q4 s a t := by
    simp only [q4]
    rw [u2.val _ h2, u1.val _ h2, u1.other a ha _ h2]
    show qword (_ ||| _) _ = _
    rw [qword_or, qword_psllq _ (by decide) (mod2_lt _)]; rfl
  rw [e, qb_nib (fun k hk => by rw [(hv' k hk).1]; exact Nat.le_trans (hv_le hη ..) h15) (fun k hk => by rw [(hv' k hk).2]; exact Nat.le_trans (hv_le hη ..) h15) hk,
    (hv' k hk).1, (hv' k hk).2]
  rfl

/-! ### 64 coefficients -/

theorem wp_vmovY {d a : XReg} {is : List Instr} {s : State} {Q : State → Prop} (k : ∀ s', LUpd s s' d (s.lane a) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vmovdqa .l256 d a) :: is)) s Q :=
  WP.cons (s' := s.setV .l256 d (s.lane a 0) (s.lane a 1)) rfl (k _ (by
    have h := LUpd.setV256 s d (s.lane a 0) (s.lane a 1)
    exact ⟨fun l hl => by rw [h.val l hl]; rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl,
      h.other, h.gpr, h.mem, h.rd, h.wr, h.syms⟩))

/-- The bytes of a register are `F`. -/
def By (r : XReg) (F : Nat → Nat) (s : State) : Prop := ∀ t < 4, ∀ k < 8, (qb (q4 s r t) k).toNat = F (8 * t + k)

/-- Only the vector registers `rs` changed. -/
structure VO (rs : List XReg) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  other : ∀ r ∉ rs, ∀ t < 4, q4 s' r t = q4 s r t

theorem VO.trans {rs rs' : List XReg} {s s' s'' : State} (h : VO rs s s') (h' : VO rs' s' s'') : VO (rs ++ rs') s s'' :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, fun r hr t ht => by
    rw [List.mem_append, not_or] at hr; rw [h'.other r hr.2 t ht, h.other r hr.1 t ht]⟩

theorem VO.l {s s' : State} {d : XReg} {v : Nat → BitVec 128} (h : LUpd s s' d v) : VO [d] s s' :=
  ⟨h.gpr, h.mem, h.rd, h.wr, fun r hr t ht => (upd_q h).other r (by simpa using hr) t ht⟩

theorem By.keep {rs : List XReg} {r : XReg} {F : Nat → Nat} {s s' : State} (h : By r F s) (o : VO rs s s') (hr : r ∉ rs) : By r F s' :=
  fun t ht k hk => by rw [o.other r hr t ht]; exact h t ht k hk

/-- In iteration `n`, with the bytes `P` written. -/
structure TH (η n : Nat) (P : Nat → Prop) (σ s : State) : Prop where
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (dd η * (8 * n))
  rsi : s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (64 * n)
  cts : CtsY η 0 s
  ok : OkH η σ P s.mem
  fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem TH.v {η n : Nat} {P : Nat → Prop} {σ s s' : State} {rs : List XReg} (h : TH η n P σ s) (o : VO rs s s') (hr : ∀ r ∈ ctR, r ∉ rs) : TH η n P σ s' :=
  ⟨by rw [o.gpr, h.rdi], by rw [o.gpr, h.rsi], h.cts.congr fun r hr' => o.other r (hr r hr'), by rw [o.mem]; exact h.ok, by rw [o.mem]; exact h.fr,
    by rw [o.rd, h.rd], by rw [o.wr, h.wr]⟩

theorem TH.st {η n : Nat} {P P' : Nat → Prop} {σ s s' : State} (h : TH η n P σ s) (o : StH η σ P' s s') : TH η n P' σ s' :=
  ⟨by rw [o.gpr, h.rdi], by rw [o.gpr, h.rsi], h.cts.congr fun r hr t ht => by
    rw [q4, o.lane r (fun e => by subst e; revert hr; decide) _ (by omega_using [ht]), ← q4], o.ok, o.fr, by rw [o.rd, h.rd], by rw [o.wr, h.wr]⟩

theorem By.st {η : Nat} {P : Nat → Prop} {σ s s' : State} {r : XReg} {F : Nat → Nat} (h : By r F s) (o : StH η σ P s s') (hr : r ≠ .xmm1) : By r F s' :=
  fun t ht k hk => by rw [q4, o.lane r hr _ (by omega_using [ht]), ← q4]; exact h t ht k hk

/-- 32 coefficients' bits, from the coefficient `64 n + 32 h + 128 y` on. -/
theorem bitsY_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {n h y : Nat} (hn : n < 2) (hh : h < 2) (hy : y < 2) {d : XReg}
    {P : Nat → Prop} {s : State} (H : TH η n P σ s) : WP isa (.block (bitsY η (vO η h + 16 * dd η * y) (shR η h) d)) s fun s' =>
      By d (fun i => fld η σ.mem (σ.gpr .rdi) (128 * y + (64 * n + 32 * h + i))) s' ∧ VO [.xmm0, .xmm1, d] s s' := by
  obtain ⟨hrd, hwr, d1, -⟩ := hp
  have hd := tabB_cases hη
  have hd4 : dd η ≤ 4 := by omega_using [hd]
  have hv : dd η * (8 * n) + (vO η h + 16 * dd η * y) + 16 ≤ 32 * dd η ∧ vO η h + dl η h = dd η * (4 * h) := by
    rcases hη with rfl | rfl
    · rw [show dd 2 = 3 by decide]; simp only [vO, dl, ifp]; omega_using [hn, hh, hy]
    · rw [show dd 4 = 4 by decide]; simp only [vO, dl, show ¬ (4 = 2) by decide, ite_false]; omega_using [hn, hh, hy]
  unfold bitsY
  refine spreadY_ok hη hh H.cts ⟨⟨σ.gpr .rdi, 32 * dd η⟩, by rw [H.rd, hrd]; simp, by
    rw [H.rdi, Offset.add_add]; exact Offset.contains_base _ hv.1 (by omega_using [hv, hd4])⟩ fun u bu ku => wp_vmovY fun s1 u1 => WP.block_nil ⟨fun t ht k hk => ?_, ?_⟩
  · have h2 : t / 2 < 2 := by omega_using [ht]
    obtain ⟨e1, e2⟩ : (128 * y + (64 * n + 32 * h + (8 * t + k))) / 8 = 16 * y + (8 * n + (4 * h + t)) ∧ (128 * y + (64 * n + 32 * h + (8 * t + k))) % 8 = k := by
      omega_using [hk]
    rw [q4, u1.val _ h2, ← q4, bu t ht k hk]
    simp only [fld]
    rw [e1, e2, H.rdi, Offset.add_add, show dd η * (8 * n) + (vO η h + 16 * dd η * y + dl η h + dd η * t) = dd η * (16 * y + (8 * n + (4 * h + t))) by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← hv.2, show 16 * dd η * y = dd η * (16 * y) by rw [Nat.mul_comm 16, Nat.mul_assoc]]; omega_using []]
    have hct : dd η * (16 * y + (8 * n + (4 * h + t))) + dd η ≤ 32 * dd η := by
      rw [← Nat.mul_succ, Nat.mul_comm 32]; exact Nat.mul_le_mul_left _ (by omega_using [hn, hh, hy, ht])
    rw [num_read, num_read, H.fr.read (Offset.contains_base _ hct (by omega_using [hct, hd4])) (fun r hr => by rw [List.mem_singleton.mp hr]; exact d1)
      (by omega_using [hd4])]
  · have o : VO [.xmm0, .xmm1] s u := ⟨ku.gpr, ku.mem, ku.rd, ku.wr, fun r hr t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact ku.k r hr.1 hr.2 t ht⟩
    exact o.trans (VO.l u1)

theorem hv_b (η : Nat) (m : Mem) (v : Addr) {p b j : Nat} (hj : j < 128) (e : p = 128 * b + j) :
    hv η m v p = if b % 4 < 2 then fld η m v (128 * (b % 2) + j) else halfM η - fld η m v (128 * (b % 2) + j) := by
  subst e
  rw [hv, show (128 * b + j) % 256 = 128 * (b % 2) + j by omega_using [hj]]
  exact ite_congr (propext (by omega_using [hj])) (fun _ => rfl) fun _ => rfl

theorem xor_m {η : Nat} (hη : η = 2 ∨ η = 4) {f b : BitVec 8} (hf : f.toNat < 2 ^ dd η) (hb : b = bif η == 2 then 7 else 15) : (f ^^^ b).toNat = halfM η - f.toNat := by
  subst hb
  rcases hη with rfl | rfl <;> revert f <;> decide

theorem xorM {η : Nat} (hη : η = 2 ∨ η = 4) {s s' : State} {d a : XReg} {F : Nat → Nat} (hc : ∀ t < 4, q4 s .xmm2 t = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f)
    (h : By a F s) (hF : ∀ i, F i < 2 ^ dd η) (u : LUpd s s' d fun l => VBinOp.vpxor.sse.eval (s.lane a l) (s.lane .xmm2 l)) : By d (fun i => halfM η - F i) s' := fun t ht k hk => by
  have e : qb (q4 s' d t) k = qb (q4 s a t) k ^^^ qb (q4 s .xmm2 t) k := by
    rw [q4, u.val _ (by omega_using [ht])]
    show qb (qword (_ ^^^ _) _) k = _
    rw [qword_xor]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [qb, q4, hi]
  have hb := h t ht k hk
  rw [e, xor_m hη (by rw [hb]; exact hF _) (by rw [hc t ht]; exact (rep_byte hη k hk).2), hb]

/-- The bytes written in iteration `n` before half `h`. -/
def Pn (n h i : Nat) : Prop := i % 128 < 32 * (2 * n + h)

theorem halfH_eq {η : Nat} (hη : η = 2 ∨ η = 4) {h : Nat} (hh : h < 2) : halfH η h = bitsY η (vO η h + 16 * dd η * 0) (shR η h) .xmm8 ++
    (bitsY η (vO η h + 16 * dd η * 1) (shR η h) .xmm9 ++
      (([.vop (.vbin .vpxor .l256 .xmm10 .xmm8 .xmm2), .vop (.vbin .vpxor .l256 .xmm11 .xmm9 .xmm2)] : List Instr) ++
        (pairY .xmm8 .xmm9 [32 * h, 32 * h + 512] ++ (pairY .xmm9 .xmm10 [32 * h + 128, 32 * h + 640] ++
          (pairY .xmm10 .xmm11 [32 * h + 256, 32 * h + 768] ++ pairY .xmm11 .xmm8 [32 * h + 384]))))) := by
  rcases hη with rfl | rfl <;> rcases (by omega_using [hh] : h = 0 ∨ h = 1) with rfl | rfl <;> kernel_rfl

theorem halfH_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {n h : Nat} (hn : n < 2) (hh : h < 2) {s : State} (H : TH η n (Pn n h) σ s) :
    WP isa (.block (halfH η h)) s fun s' => TH η n (Pn n (h + 1)) σ s' ∧ s'.gpr = s.gpr := by
  have hw := hp.2.1
  rw [halfH_eq hη hh, WP.block_append_iff]
  refine WP.mono (bitsY_ok hη hp hn hh (y := 0) (by decide) H) fun s1 ⟨b1, o1⟩ => ?_
  have H1 := H.v o1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (bitsY_ok hη hp hn hh (y := 1) (by decide) H1) fun s2 ⟨b2, o2⟩ => ?_
  have H2 := H1.v o2 (by decide)
  have c1 := b1.keep o2 (by decide)
  simp only [List.cons_append, List.nil_append]
  refine wp_vbin fun s3 u3 => wp_vbin fun s4 u4 => ?_
  have o3 := VO.l u3
  have o4 := VO.l u4
  have H3 := H2.v o3 (by decide)
  have H4 := H3.v o4 (by decide)
  have x3 := (xorM hη H2.cts.m c1 (fun _ => fld_lt ..) u3).keep o4 (by decide)
  have x4 := xorM hη H3.cts.m (b2.keep o3 (by decide)) (fun _ => fld_lt ..) u4
  have r1 := (c1.keep o3 (by decide)).keep o4 (by decide)
  have r2 := (b2.keep o3 (by decide)).keep o4 (by decide)
  clear b1 b2 c1
  have hj : ∀ t < 4, ∀ k < 8, 64 * n + 32 * h + (8 * t + k) < 128 := fun t ht k hk => by omega_using [hn, hh, ht, hk]
  -- What each pair of registers holds
  have V : ∀ (u : State) (a b : XReg) (c e : Nat → Nat) (z : Nat), z ≤ 6 → By a c u → By b e u →
      (∀ j, c j = if z % 4 < 2 then fld η σ.mem (σ.gpr .rdi) (128 * (z % 2) + (64 * n + 32 * h + j)) else halfM η - fld η σ.mem (σ.gpr .rdi) (128 * (z % 2) + (64 * n + 32 * h + j))) →
      (∀ j, e j = if (z + 1) % 4 < 2 then fld η σ.mem (σ.gpr .rdi) (128 * ((z + 1) % 2) + (64 * n + 32 * h + j)) else halfM η - fld η σ.mem (σ.gpr .rdi) (128 * ((z + 1) % 2) + (64 * n + 32 * h + j))) →
      ∀ o, o = 32 * h + 128 * z → 64 * n + o + 32 ≤ 896 ∧ ∀ t < 4, ∀ k < 8, (qb (q4 u a t) k).toNat = hv η σ.mem (σ.gpr .rdi) (64 * n + o + (8 * t + k)) ∧
        (qb (q4 u b t) k).toNat = hv η σ.mem (σ.gpr .rdi) (64 * n + o + (8 * t + k) + 128) := fun u a b c e z hz ha hb hc he o ho => by
    refine ⟨by omega_using [ho, hz, hn, hh], fun t ht k hk => ⟨?_, ?_⟩⟩
    · rw [ha t ht k hk, hc, hv_b η _ _ (b := z) (hj t ht k hk) (by omega_using [ho])]
    · rw [hb t ht k hk, he, hv_b η _ _ (b := z + 1) (hj t ht k hk) (by omega_using [ho])]
  rw [WP.block_append_iff]
  refine WP.mono (pairY_ok hη (by decide) (by rw [H4.wr, hw]) H4.rsi (fun o ho => ?_) H4.ok H4.fr) fun s5 h5 => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ho | ho
    · exact V s4 .xmm8 .xmm9 _ _ 0 (by decide) r1 r2 (fun _ => rfl) (fun _ => rfl) o ho
    · exact V s4 .xmm8 .xmm9 _ _ 4 (by decide) r1 r2 (fun _ => rfl) (fun _ => rfl) o ho
  have H5 := H4.st h5
  have r1 := r1.st h5 (by decide); have r2 := r2.st h5 (by decide); have x3 := x3.st h5 (by decide); have x4 := x4.st h5 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (pairY_ok hη (by decide) (by rw [H5.wr, hw]) H5.rsi (fun o ho => ?_) H5.ok H5.fr) fun s6 h6 => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ho | ho
    · exact V s5 .xmm9 .xmm10 _ _ 1 (by decide) r2 x3 (fun _ => rfl) (fun _ => rfl) o ho
    · exact V s5 .xmm9 .xmm10 _ _ 5 (by decide) r2 x3 (fun _ => rfl) (fun _ => rfl) o ho
  have H6 := H5.st h6
  have r1 := r1.st h6 (by decide); have x3 := x3.st h6 (by decide); have x4 := x4.st h6 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (pairY_ok hη (by decide) (by rw [H6.wr, hw]) H6.rsi (fun o ho => ?_) H6.ok H6.fr) fun s7 h7 => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ho | ho
    · exact V s6 .xmm10 .xmm11 _ _ 2 (by decide) x3 x4 (fun _ => rfl) (fun _ => rfl) o ho
    · exact V s6 .xmm10 .xmm11 _ _ 6 (by decide) x3 x4 (fun _ => rfl) (fun _ => rfl) o ho
  have H7 := H6.st h7
  have r1 := r1.st h7 (by decide); have x4 := x4.st h7 (by decide)
  refine WP.mono (pairY_ok hη (by decide) (by rw [H7.wr, hw]) H7.rsi (fun o ho => ?_) H7.ok H7.fr) fun s8 h8 => ?_
  · rw [List.mem_singleton] at ho
    exact V s7 .xmm11 .xmm8 _ _ 3 (by decide) x4 r1 (fun _ => rfl) (fun _ => rfl) o ho
  have H8 := H7.st h8
  refine ⟨{ H8 with ok := fun i hi hP => H8.ok i hi ?_ }, by rw [h8.gpr, h7.gpr, h6.gpr, h5.gpr, o4.gpr, o3.gpr, o2.gpr, o1.gpr]⟩
  clear r1 r2 x3 x4 V
  simp only [Pn] at hP ⊢
  by_cases c : i % 128 < 32 * (2 * n + h)
  · exact .inl (.inl (.inl (.inl c)))
  · obtain ⟨z, hz, h1⟩ : ∃ z < 7, 64 * n + (32 * h + 128 * z) ≤ i ∧ i < 64 * n + (32 * h + 128 * z) + 32 := ⟨i / 128, by omega_using [hi], by omega_using [c, hP]⟩
    rcases (by omega_using [hz] : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl (.inr ⟨_, by simp, h1⟩)))
    · exact .inl (.inl (.inr ⟨_, by simp, h1⟩))
    · exact .inl (.inr ⟨_, by simp, h1⟩)
    · exact .inr ⟨_, by simp, h1⟩
    · exact .inl (.inl (.inl (.inr ⟨_, by simp, h1⟩)))
    · exact .inl (.inl (.inr ⟨_, by simp, h1⟩))
    · exact .inl (.inr ⟨_, by simp, h1⟩)

theorem bodyH_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {n : Nat} (hn : n < 2) {s : State} (H : TH η n (Pn n 0) σ s) :
    WP isa (.block (halfH η 0 ++ (halfH η 1 ++
      ([.alu .add .rdi (.imm (bif η == 2 then 24 else 32)), .alu .add .rsi (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr)))) s fun s' =>
        TH η (n + 1) (Pn (n + 1) 0) σ s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (halfH_ok hη hp hn (by decide) H) fun u ⟨h1, g1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (halfH_ok hη hp hn (by decide) h1) fun v ⟨h2, g2⟩ => ?_
  refine wp_addi' fun s1 u1 => wp_addi' fun s2 u2 => wp_subi' fun s3 u3 hz => WP.block_nil ?_
  have ec : s2.gpr .rcx = s.gpr .rcx := by rw [u2.other _ (by decide), u1.other _ (by decide), g2, g1]
  have em : s3.mem = v.mem := by rw [u3.mem, u2.mem, u1.mem]
  refine ⟨⟨?_, ?_, h2.cts.keep fun r _ _ t _ => by rw [q4, u3.lane, u2.lane, u1.lane, q4], ?_, by rw [em]; exact h2.fr,
    by rw [u3.rd, u2.rd, u1.rd, h2.rd], by rw [u3.wr, u2.wr, u1.wr, h2.wr]⟩, by rw [u3.gpr, ec]; rfl, by rw [hz, ec]; rfl⟩
  · rw [u3.other _ (by decide), u2.other _ (by decide), u1.gpr, h2.rdi, show (bif η == 2 then (24 : BitVec 32) else 32).signExtend 64 = BitVec.ofNat 64 (dd η * 8) by
      rcases hη with rfl | rfl <;> decide, Offset.add_add, ← Nat.mul_add]; rfl
  · rw [u3.other _ (by decide), u2.gpr, u1.other _ (by decide), h2.rsi, show (64 : BitVec 32).signExtend 64 = BitVec.ofNat 64 64 from rfl, Offset.add_add]; rfl
  · rw [em]; intro i hi hj; exact h2.ok i hi (by unfold Pn at hj ⊢; omega_using [hj])

theorem stInitH_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} :
    WP isa (.block (cstY η 0 2)) s fun s' => TH η 0 (Pn 0 0) s s' ∧ s'.gpr .rcx = BitVec.ofNat 64 2 :=
  WP.mono (cstY_ok hη (C := 0) (by decide)) fun u ⟨hc, h, m, g⟩ =>
    ⟨⟨by rw [g.gpr (by decide)]; exact (add_ofNat_zero _).symm, by rw [g.gpr (by decide)]; exact (add_ofNat_zero _).symm, hc,
      fun i _ h => absurd h (Nat.not_lt_zero _), by rw [m]; exact Frame.refl _ _, g.2.1, g.2.2⟩, h⟩

/-- `smallTableH η`. -/
def stHK (η : Nat) : Contract isa :=
  { stK η with post := fun s s' => HalfOf s'.mem (s.gpr .rsi) η fun i => (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt s.mem (s.gpr .rdi) (32 * dd η)) η η)[i]! }

theorem smallTableH_correct {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) (hs : (stK η).pre s) :
    ∃ t s', Exec isa (smallTableH η) s t s' ∧ abiPreserved s s' ∧ (stHK η).post s s' := by
  have hW : WP isa (smallTableH η) s fun s' => (stHK η).post s s' ∧ Frame [⟨s.gpr .rsi, 1024⟩] s.mem s'.mem :=
    WP.seq (WP.mono (stInitH_ok hη) fun u ⟨h, hc⟩ => WP.seq (wp_countdown
      (cnt := .rcx) (by decide) (by decide) (fun i u => TH η i (Pn i 0) s u)
      (fun i hi u hu _ => bodyH_ok hη hs hi hu) (fun u hu => wp_vzu fun v _ m _ _ => WP.block_nil
        ⟨halfOf hη fun i hi => by rw [m]; exact hu.ok i hi (Nat.mod_lt _ (by decide)), by rw [m]; exact hu.fr⟩) h hc))
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rsi, .rdi] hW (writesOnly_of (by rcases hη with rfl | rfl <;> decide +kernel))
  exact ⟨tr, s', he, abiPreserved_of_ctl (by rcases hη with rfl | rfl <;> decide +kernel) he
    (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2)), hP⟩

theorem smallTableH_ct {η : Nat} (hη : η = 2 ∨ η = 4) : ConstantTime isa (stK η).pre (stK η).pub (smallTableH η) := by
  rcases hη with rfl | rfl
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 2) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (st_agree 4) (by taint_decide)

theorem smallTableH_verified {η : Nat} (hη : η = 2 ∨ η = 4) : Verified X86_64.target (smallTableH η) (smallTableHalfContract η X86_64.abi) :=
  Verified.of_correct (k := stHK η) (smallTableH_correct hη) (smallTableH_ct hη) {
    pre := by sig_implies_pre [smallTableHalfContract, smallTableSig, stHK, stK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [smallTableHalfContract, smallTableSig, stHK, stK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [smallTableHalfContract, smallTableSig, stHK, stK, X86_64.abi, X86_64.argRegs]
    sat := (smallTable_verified hη).2.2 }

end

end VG.Proof.MlDsa.X86_64.Arith.SmallF
