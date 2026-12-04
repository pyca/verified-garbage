module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows

/-!
# ML-DSA on x86-64: `vg_mldsa_windows` and `vg_mldsa_small_table{2,4}`
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.SmallF

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Impl.MlDsa.X86_64.Arith.Small
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (Gp relCount taintEx)
open VG.Proof.MlKem.X86_64 (Keep ifp ifn GOnly wp_countdown ofNat64_pred read_zero WP.keep writesIn writesOnly_of gprPreserved_of Rel2 relInv relStart taintRel add_ofNat_zero)
open VG.Spec.MlDsa (q)
open VG.Proof.MlKem (digits)
open VG.Proof.MlDsa (coeffAt winOffs ChalAt windowsContract windowsSig TableOf tabB smallTableContract smallTableSig)

/-! ## `vg_mldsa_windows` -/

/-- `vg_mldsa_windows(c = rdi, w = rsi)`. -/
def wdK : Contract isa where
  pre s := s.rd = [pR (s.gpr .rdi)] ∧ s.wr = [⟨s.gpr .rsi, 244⟩] ∧ (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rsi, 244⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 244⟩ ∧
    ChalAt s.mem (s.gpr .rdi)
  post s s' := ∀ k < (winOffs (fun i => (coeffAt s.mem (s.gpr .rdi) i).toNat) 256).length,
    (coeffAt s'.mem (s.gpr .rsi) k).toNat = (winOffs (fun i => (coeffAt s.mem (s.gpr .rdi) i).toNat) 256).getD k 0
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .rdi) 1024) = Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .rdi) 1024)

/-- The offsets of the first `i` coefficients. -/
abbrev ofs (σ : State) (i : Nat) : List Nat := winOffs (fun i => (coeffAt σ.mem (σ.gpr .rdi) i).toNat) i

/-- Before coefficient `i`. -/
structure Wd (i : Nat) (σ s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr (σ.gpr .rdi) i
  rsi : s.gpr .rsi = coeffAddr (σ.gpr .rsi) (ofs σ i).length
  r8 : s.gpr .r8 = 0xffffffff
  rcx : s.gpr .rcx = BitVec.ofNat 64 (256 - i)
  out : ∀ k < (ofs σ i).length, (coeffAt s.mem (σ.gpr .rsi) k).toNat = (ofs σ i).getD k 0
  fr : Frame [⟨σ.gpr .rsi, 244⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem ofs_mono (c : Nat → Nat) (n : Nat) : ∀ k, (winOffs c n).length ≤ (winOffs c (n + k)).length
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (ofs_mono c n k) (by rw [← Nat.add_assoc, winOffs, List.length_append]; exact Nat.le_add_right _ _)

/-- What the code computes of a coefficient: the offset, and by how much `rsi` moves. -/
theorem off_val {x : BitVec 32} (hx : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = q - 1) {i : Nat} (hi : i < 256) :
    ((x.setWidth 64 >>> 14 &&& 256) + BitVec.ofNat 64 (256 - i)).toNat = 256 - i + (if x.toNat = 1 ∨ x.toNat = 0 then 0 else 256) ∧
    (x.setWidth 64 + 0xffffffff) >>> 30 &&& 4 = if x.toNat = 0 then 0 else 4 := by
  have e : x = 0 ∨ x = 1 ∨ x = 8380416 := by
    rcases hx with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases e with rfl | rfl | rfl
  · refine ⟨?_, by decide⟩
    rw [show (BitVec.setWidth 64 (0 : BitVec 32) >>> 14 &&& 256).toNat = 0 by decide, ifp (by decide)]; omega_using [hi]
  · refine ⟨?_, by decide⟩
    rw [show (BitVec.setWidth 64 (1 : BitVec 32) >>> 14 &&& 256).toNat = 0 by decide, ifp (by decide)]; omega_using [hi]
  · refine ⟨?_, by decide⟩
    rw [show (BitVec.setWidth 64 (8380416 : BitVec 32) >>> 14 &&& 256).toNat = 256 by decide, ifn (by decide)]; omega_using [hi]

/-- `offBody`, with `x` the coefficient. -/
theorem offBody_ok {s : State} {x : BitVec 32} (hx : s.mem.readW (s.gpr .rdi) 32 = x) (h8 : s.gpr .r8 = 0xffffffff)
    (r1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 4) (r2 : InRegions s.wr (s.gpr .rsi) 4) :
    WP isa (.block offBody) s fun s' => Keep [.rax, .rdi, .rdx, .rcx, .rsi] s s' ∧ s'.gpr .rdi = s.gpr .rdi + 4 ∧
      s'.gpr .rsi = s.gpr .rsi + ((x.setWidth 64 + 0xffffffff) >>> 30 &&& 4) ∧
      s'.mem = s.mem.writeW (s.gpr .rsi) (((x.setWidth 64 >>> 14 &&& 256) + s.gpr .rcx).setWidth 32) ∧
      s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  rw [show offBody = [.mov32 .rax (.mem (at_ .rdi 0)), .alu .add .rdi (.imm 4), .mov .rdx (.reg .rax), .shift .shr .rdx 14, .alu .and .rdx (.imm 256),
    .alu .add .rdx (.reg .rcx)] ++ ([.store32 (at_ .rsi 0) .rdx] ++ ([.alu .add .rax (.reg .r8), .shift .shr .rax 30,
    .alu .and .rax (.imm 4), .alu .add .rsi (.reg .rax), .alu .sub .rcx (.imm 1)] : List Instr)) from rfl, WP.block_append_iff]
  refine WP.mono (Q := fun (u : State) => GOnly [.rax, .rdi, .rdx] s u ∧ u.gpr .rax = x.setWidth 64 ∧ u.gpr .rdi = s.gpr .rdi + 4 ∧
      u.gpr .rdx = (x.setWidth 64 >>> 14 &&& 256) + s.gpr .rcx) ?_ fun u ⟨k1, a1, d1, x1⟩ => ?_
  · vrund [r1, hx, execShift, show BitVec.signExtend 64 (4 : BitVec 32) = 4 from rfl, show BitVec.signExtend 64 (256 : BitVec 32) = 256 from rfl]
    gonlyd
  have e1 : u.gpr .rsi = s.gpr .rsi := k1.keep.gpr (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun (w : State) => w.gpr = u.gpr ∧ w.rd = u.rd ∧ w.wr = u.wr ∧ w.mem = s.mem.writeW (s.gpr .rsi) ((u.gpr .rdx).setWidth 32)) ?_
    fun w ⟨k2, r2, w2, m2⟩ => ?_
  · have r2' : InRegions u.wr (s.gpr .rsi) 4 := by rw [k1.keep.2.2]; exact r2
    vrund [e1, r2', k1.mem]
  · refine WP.mono (Q := fun (v : State) => GOnly [.rax, .rsi, .rcx] w v ∧ v.gpr .rsi = w.gpr .rsi + ((w.gpr .rax + w.gpr .r8) >>> 30 &&& 4) ∧
      v.gpr .rcx = w.gpr .rcx - 1 ∧ v.zf = some (w.gpr .rcx - 1 == 0)) ?_ fun v ⟨k3, i3, c3, z3⟩ => ?_
    · vrund [execShift, show BitVec.signExtend 64 (4 : BitVec 32) = 4 from rfl]
      gonlyd
    · have ec : w.gpr .rcx = s.gpr .rcx := by rw [k2, k1.keep.gpr (by decide)]
      refine ⟨⟨fun r hr => ?_, by rw [k3.keep.2.1, r2, k1.keep.2.1], by rw [k3.keep.2.2, w2, k1.keep.2.2]⟩, ?_, ?_, ?_, by rw [c3, ec], by rw [z3, ec]⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [k3.keep.gpr (by simp [hr]), k2, k1.keep.gpr (by simp [hr])]
      · rw [k3.keep.gpr (by decide), k2, d1]
      · rw [i3, k2, e1, a1, k1.keep.gpr (r := .r8) (by decide), h8]
      · rw [k3.mem, m2, x1]

theorem off_ok {σ : State} (hp : wdK.pre σ) {i : Nat} (hi : i < 256) {s : State} (h : Wd i σ s) :
    WP isa (.block offBody) s fun s' => Wd (i + 1) σ s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain ⟨hrd, hwr, d1, d2, ⟨hc, hl⟩⟩ := hp
  have hL : (ofs σ i).length ≤ 60 := by
    have := ofs_mono (fun i => (coeffAt σ.mem (σ.gpr .rdi) i).toNat) i (256 - i)
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hi)] at this
    exact Nat.le_trans this hl
  have r1 : InRegions (s.rd ++ s.wr) (coeffAddr (σ.gpr .rdi) i) 4 :=
    ⟨pR (σ.gpr .rdi), by rw [h.rd, hrd]; simp, coeff_contains _ (by rw [n_eq]; exact hi)⟩
  have r2 : InRegions s.wr (coeffAddr (σ.gpr .rsi) (ofs σ i).length) 4 :=
    ⟨⟨σ.gpr .rsi, 244⟩, by rw [h.wr, hwr]; simp, Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL])⟩
  have ex : s.mem.readW (coeffAddr (σ.gpr .rdi) i) 32 = coeffAt σ.mem (σ.gpr .rdi) i :=
    h.fr.readW (coeff_contains _ (by rw [n_eq]; exact hi)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact d1) (by decide)
  have hv := off_val (hc i hi) hi
  refine WP.mono (offBody_ok (x := coeffAt σ.mem (σ.gpr .rdi) i) (by rw [h.rdi]; exact ex) h.r8 (by rw [h.rdi]; exact r1) (by rw [h.rsi]; exact r2))
    fun s' ⟨k, h1, h2, h3, h4, h5⟩ => ⟨?_, h4, h5⟩
  rw [hv.2, h.rsi] at h2
  rw [h.rsi, h.rcx] at h3
  have hL' : ofs σ (i + 1) = ofs σ i ++ if (coeffAt σ.mem (σ.gpr .rdi) i).toNat = 0 then [] else
    [256 - i + if (coeffAt σ.mem (σ.gpr .rdi) i).toNat = 1 then 0 else 256] := rfl
  have hn : (ofs σ (i + 1)).length = (ofs σ i).length + if (coeffAt σ.mem (σ.gpr .rdi) i).toNat = 0 then 0 else 1 := by
    rw [hL', List.length_append]; split <;> rfl
  refine ⟨?_, ?_, by rw [k.gpr (by decide), h.r8], ?_, fun j hj => ?_, ?_, k.2.1.trans h.rd, k.2.2.trans h.wr⟩
  · rw [h1, h.rdi]; exact coeffAddr_add _ i 1
  · rw [h2, hn]
    split
    · exact BitVec.add_zero _
    · exact coeffAddr_add _ _ 1
  · rw [h4, h.rcx, ofNat64_pred (by omega_using [hi]) (by omega_using [])]; rfl
  · rw [h3]
    by_cases e : j = (ofs σ i).length
    · subst e
      have hc0 : (coeffAt σ.mem (σ.gpr .rdi) i).toNat ≠ 0 := fun e => by rw [hn, ifp e] at hj; omega_using [hj]
      rw [coeffAt_writeW_self, hL', ifn hc0, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, BitVec.toNat_setWidth, hv.1,
        Nat.mod_eq_of_lt (by split <;> omega_using [hi])]
      exact congrArg (256 - i + ·) (ite_congr (propext ⟨fun h => h.resolve_right hc0, .inl⟩) (fun _ => rfl) fun _ => rfl)
    · have hj' : j < (ofs σ i).length := by rw [hn] at hj; split at hj <;> omega_using [hj, e, hL]
      rw [coeffAt_writeW_ne _ _ (by rw [n_eq]; omega_using [hj', hL]) (by rw [n_eq]; omega_using [hL]) e, h.out j hj', hL',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  · rw [h3]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL]))

theorem wdInit_ok {s : State} : WP isa (.block [.mov32 .r8 (.imm 0xffffffff), .mov32 .rcx (.imm 256)]) s fun s' =>
    Wd 0 s s' ∧ s'.gpr .rcx = BitVec.ofNat 64 256 := by
  refine WP.mono (Q := fun (u : State) => GOnly [.r8, .rcx] s u ∧ u.gpr .r8 = 0xffffffff ∧ u.gpr .rcx = BitVec.ofNat 64 256) (by vrund; gonlyd)
    fun u ⟨g, h8, hc⟩ => ?_
  exact ⟨⟨by rw [g.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm, by rw [g.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm, h8, hc,
    fun k hk => absurd hk (Nat.not_lt_zero k), by rw [g.mem]; exact Frame.refl _ _, g.keep.2.1, g.keep.2.2⟩, hc⟩

theorem windows_correct (s : State) (hs : wdK.pre s) : ∃ t s', Exec isa windows s t s' ∧ abiPreserved s s' ∧ wdK.post s s' := by
  have hW : WP isa windows s fun s' => wdK.post s s' ∧ Frame [⟨s.gpr .rsi, 244⟩] s.mem s'.mem :=
    WP.seq (WP.mono wdInit_ok fun u ⟨h, hc⟩ => wp_countdown (cnt := .rcx) (by decide) (by decide) (fun i u => Wd i s u)
      (fun i hi u hu _ => off_ok hs hi hu) (fun u hu => ⟨hu.out, hu.fr⟩) h hc)
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8] hW (writesOnly_of (by decide +kernel))
  exact ⟨tr, s', he, abiPreserved_of_ctl (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.1)), hP⟩

theorem ofs_pub {σ₁ σ₂ : State} (h : wdK.pub σ₁ σ₂) : ∀ i ≤ 256, ofs σ₁ i = ofs σ₂ i := by
  have hb := h.2.2
  rw [Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  rw [← h.1] at hb
  have hb := List.map_inj_left.mp hb
  have hc : ∀ i < 256, coeffAt σ₁.mem (σ₁.gpr .rdi) i = coeffAt σ₂.mem (σ₂.gpr .rdi) i := fun i hi => by
    rw [coeffAt_eq, coeffAt_eq, ← h.1]
    refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
    rw [coeffAddr, Offset.add_add]
    exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih => exact fun hi => by rw [ofs, ofs, winOffs, winOffs, hc i hi]; exact congrArg (· ++ _) (ih (Nat.le_of_lt hi))

theorem windows_ct : ConstantTime isa wdK.pre wdK.pub windows := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ s => Wd 0 σ s ∧ s.gpr .rcx = BitVec.ofNat 64 256)
    (fun σ s _ h => by rw [h]; exact wdInit_ok) (taintRel [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (by taint_decide)))
    (RelCT.mono (relCount (by decide) (by decide) Wd (fun i hi σ s hp h => off_ok hp hi h) fun i hi => ?_) (fun _ _ h => h) fun _ _ _ => trivial))
  refine taintRel [.rdi, .rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (by taint_decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [h₁.1.rdi, h₂.1.rdi, q.1]
  · rw [h₁.1.rsi, h₂.1.rsi, q.2.1, ofs_pub q i (Nat.le_of_lt hi)]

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

theorem coeffAt_zero (p : Addr) (i : Nat) : coeffAt (fun _ => 0) p i = 0 := by simp only [coeffAt, Mem.readW, read_zero]; rfl

theorem winOffs_zero : ∀ n, winOffs (fun _ => 0) n = []
  | 0 => rfl
  | n + 1 => by rw [winOffs, winOffs_zero n]; rfl

theorem windows_verified : Verified X86_64.target windows (windowsContract X86_64.abi) :=
  Verified.of_correct windows_correct windows_ct {
    pre := by sig_implies_pre [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨wsat 1024 244, ?_⟩
      sig_pre [windowsContract, windowsSig, wdK, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨fun i _ => .inl (by rw [coeffAt_zero]; rfl),
            by rw [show (fun i => (coeffAt (fun _ => 0) 0x1000 i).toNat) = fun _ => 0 from funext fun i => by rw [coeffAt_zero]; rfl, winOffs_zero]; decide⟩
        | decide }

/-! ## `vg_mldsa_small_table{2,4}` -/

/-- Bits `i` of `r` with `p i` are bits `f i` of `x`, the others 0. -/
def Bits (p : Nat → Bool) (f : Nat → Nat) (r x : BitVec 64) : Prop := ∀ i < 64, r.getLsbD i = (p i && x.getLsbD (f i))

/-- What `spr n` does to the bits. -/
def sprOk (n : Nat) (M : BitVec 64) (p p' : Nat → Bool) (f f' : Nat → Nat) : Bool := (List.range 64).all fun i =>
  let a := p i; let b := decide (n ≤ i) && p (i - n)
  if M.getLsbD i then (a && !b && p' i && f' i == f i) || (!a && b && p' i && f' i == f (i - n)) || (!a && !b && !p' i) else !p' i

theorem spr_bits {n : Nat} {M r x : BitVec 64} {p p' : Nat → Bool} {f f' : Nat → Nat} (h : Bits p f r x) (hc : sprOk n M p p' f f' = true) :
    Bits p' f' ((r ||| r <<< n) &&& M) x := fun i hi => by
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, h i hi, decide_eq_true hi, Bool.true_and]
  have hs : (!decide (i < n) && r.getLsbD (i - n)) = (decide (n ≤ i) && p (i - n) && x.getLsbD (f (i - n))) := by
    rw [h (i - n) (by omega_using [hi]), Bool.and_assoc]
    by_cases e : i < n <;> simp [e, Nat.not_le.mpr, Nat.le_of_not_lt]
  rw [hs]
  dsimp only at hc
  generalize (decide (n ≤ i) && p (i - n)) = b at hc ⊢
  cases hM : M.getLsbD i <;> cases ha : p i <;> cases b <;> cases hp : p' i <;> simp_all

/-- `d` bits from each `W`, of `x`'s bits in order. -/
abbrev fp (d W : Nat) (i : Nat) : Bool := decide (i % W < d * W / 8)
@[inherit_doc fp] abbrev ff (d W : Nat) (i : Nat) : Nat := d * W / 8 * (i / W) + i % W

/-- The bytes of a register with such bits. -/
theorem fp_byte {d : Nat} (hd : d ≤ 8) {r x : BitVec 64} (h : Bits (fp d 8) (ff d 8) r x) {k : Nat} (hk : k < 8) :
    (r.extractLsb' (8 * k) 8).toNat = x.toNat / 2 ^ (d * k) % 2 ^ d := by
  have : r.extractLsb' (8 * k) 8 = (x.extractLsb' (d * k) d).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', h _ (by omega_using [hk, hi]), BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true hi]
    simp only [fp, ff, Bool.true_and, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_div_cancel _ (show 0 < 8 by decide), Nat.mul_add_div (show 0 < 8 by decide),
      Nat.div_eq_of_lt hi, Nat.add_zero]
  rw [this, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.pow_le_pow_right (by decide) hd))

theorem spr_ok (n : Nat) (hn : n ≤ 63 ∧ 1 ≤ n) {m : Reg} (hm : m ≠ .rax ∧ m ≠ .rdx) (s : State) : WP isa (.block (spr n m)) s fun s' =>
    s'.gpr .rax = (s.gpr .rax ||| s.gpr .rax <<< n) &&& s.gpr m ∧ GOnly [.rax, .rdx] s s' := by
  simp only [spr]
  vrund [execShift, hn.1, hn.2, hm.1, hm.2]
  gonlyd

theorem byte_toNat (x : BitVec 64) (k : Nat) : (x.extractLsb' (8 * k) 8).toNat = x.toNat / 2 ^ (8 * k) % 256 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- A number from its bytes. -/
theorem bytes8 {X : Nat} (hX : X < 2 ^ 64) : ∃ a : Nat → Nat, (∀ k < 8, X / 2 ^ (8 * k) % 256 = a k) ∧ X = a 0 + 256 * (a 1 + 256 * (a 2 + 256 * (a 3 + 256 *
    (a 4 + 256 * (a 5 + 256 * (a 6 + 256 * a 7)))))) :=
  ⟨fun k => X / 2 ^ (8 * k) % 256, fun _ _ => rfl, by simp only [Nat.reduceMul, Nat.reducePow]; omega_using [hX]⟩

theorem of_bytes {a : Nat → Nat} (h : ∀ k < 8, a k < 256) : ∀ k < 8, (a 0 + 256 * (a 1 + 256 * (a 2 + 256 * (a 3 + 256 *
    (a 4 + 256 * (a 5 + 256 * (a 6 + 256 * a 7))))))) / 2 ^ (8 * k) % 256 = a k := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  intro k hk
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega_using [h0, h1, h2, h3, h4, h5, h6, h7]

/-- `c` in every byte. -/
abbrev rep (c : Nat) : Nat := c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * c))))))

theorem add_bytes {x C : BitVec 64} {c : Nat} (hC : C.toNat = rep c) (h : ∀ k < 8, (x.extractLsb' (8 * k) 8).toNat + c < 256) :
    ∀ k < 8, ((x + C).extractLsb' (8 * k) 8).toNat = (x.extractLsb' (8 * k) 8).toNat + c := fun k hk => by
  unfold rep at hC
  obtain ⟨a, ha, hX⟩ := bytes8 x.isLt
  have h' : ∀ k < 8, a k + c < 256 := fun k hk => by rw [← ha k hk, ← byte_toNat]; exact h k hk
  rw [byte_toNat, byte_toNat, ha k hk, BitVec.toNat_add, hC, hX]
  refine Eq.trans ?_ (of_bytes h' k hk)
  have h0 := h' 0 (by decide); have h1 := h' 1 (by decide); have h2 := h' 2 (by decide); have h3 := h' 3 (by decide)
  have h4 := h' 4 (by decide); have h5 := h' 5 (by decide); have h6 := h' 6 (by decide); have h7 := h' 7 (by decide)
  exact congrArg (· / 2 ^ (8 * k) % 256) (by omega_using [h0, h1, h2, h3, h4, h5, h6, h7])

theorem sub_bytes {x C : BitVec 64} {c : Nat} (hc : c < 256) (hC : C.toNat = rep c) (h : ∀ k < 8, (x.extractLsb' (8 * k) 8).toNat ≤ c) :
    ∀ k < 8, ((C - x).extractLsb' (8 * k) 8).toNat = c - (x.extractLsb' (8 * k) 8).toNat := fun k hk => by
  unfold rep at hC
  obtain ⟨a, ha, hX⟩ := bytes8 x.isLt
  have h' : ∀ k < 8, a k ≤ c := fun k hk => by rw [← ha k hk, ← byte_toNat]; exact h k hk
  rw [byte_toNat, byte_toNat, ha k hk, BitVec.toNat_sub, hC, hX]
  refine Eq.trans ?_ (of_bytes (a := fun k => c - a k) (fun k hk => Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc) k hk)
  have h0 := h' 0 (by decide); have h1 := h' 1 (by decide); have h2 := h' 2 (by decide); have h3 := h' 3 (by decide)
  have h4 := h' 4 (by decide); have h5 := h' 5 (by decide); have h6 := h' 6 (by decide); have h7 := h' 7 (by decide)
  exact congrArg (· / 2 ^ (8 * k) % 256) (by omega_using [hc, h0, h1, h2, h3, h4, h5, h6, h7])

/-- The number of the `n` bytes at `a`. -/
abbrev num (m : Mem) (a : Addr) (n : Nat) : Nat := digits 8 ((Spec.Sha3.bytesAt m a n).map (·.toNat))

theorem num_succ (m : Mem) (a : Addr) (n : Nat) : num m a (n + 1) = (m a).toNat + 2 ^ 8 * num m (a + 1) n := by
  unfold num Spec.Sha3.bytesAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_cons, MlKem.digits_cons, add_ofNat_zero, List.map_map, List.map_map, List.map_map]
  refine congrArg (fun f => _ + 2 ^ 8 * digits 8 (List.map f _)) (funext fun i => ?_)
  show (m (a + BitVec.ofNat 64 (i + 1))).toNat = (m (a + 1 + BitVec.ofNat 64 i)).toNat
  rw [BitVec.add_assoc, Nat.add_comm i 1, BitVec.ofNat_add]; rfl

theorem num_read (m : Mem) : ∀ (n : Nat) (a : Addr), num m a n = (m.read a n).toNat
  | 0, _ => rfl
  | n + 1, a => by rw [Mont.read_toNat_succ, ← num_read m n, num_succ]

theorem num3 (m : Mem) (a : Addr) : num m a 3 = (m.read a 2).toNat + 2 ^ 16 * (m (a + 2)).toNat := by
  rw [← num_read, num_succ, num_succ, num_succ, num_succ, num_succ, show a + 1 + 1 = a + 2 by rw [BitVec.add_assoc]; rfl]
  show _ + 2 ^ 8 * (_ + 2 ^ 8 * (_ + 2 ^ 8 * 0)) = _ + 2 ^ 8 * (_ + 2 ^ 8 * 0) + _
  omega_using []

theorem num4 (m : Mem) (a : Addr) : num m a 4 = (m.read a 4).toNat := num_read m 4 a

/-- The load of a group of bytes. -/
theorem bits2_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 3) : WP isa (.block (bits 2)) s fun s' =>
    (s'.gpr .rax).toNat = num s.mem (s.gpr .rdi) 3 ∧ s'.gpr .rdi = s.gpr .rdi + 3 ∧ GOnly [.rax, .rdx, .rdi] s s' := by
  have r1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 2 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, by have := AddWindows.contains_off h' (k := 0) (n := 2) (by decide); rwa [add_ofNat_zero] at this⟩
  have r2 : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 2) 1 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, AddWindows.contains_off h' (k := 2) (n := 1) (by decide)⟩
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

/-- The bits of a coefficient, which are also the bytes of eight coefficients. -/
abbrev dd (η : Nat) : Nat := Spec.MlDsa.bitlen (η + η)

/-- The constants of `smallTable η`. -/
structure Cts (η : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = bif η == 2 then 0x00000fff00000fff else 0x0000ffff0000ffff
  r9 : s.gpr .r9 = bif η == 2 then 0x003f003f003f003f else 0x00ff00ff00ff00ff
  r10 : s.gpr .r10 = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f
  r11 : s.gpr .r11 = bif η == 2 then 0x0303030303030303 else 0x0707070707070707

/-- The bits of eight coefficients, each in a byte. -/
abbrev spread (η : Nat) : List Instr :=
  bits η ++ (bif η == 2 then spr 20 .r8 ++ spr 10 .r9 ++ spr 5 .r10 else spr 16 .r8 ++ spr 8 .r9 ++ spr 4 .r10)

theorem bits_start {d : Nat} {x : BitVec 64} (h : x.toNat < 2 ^ (8 * d)) : Bits (fp d 64) (ff d 64) x x := fun i hi => by
  simp only [fp, ff, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.mul_zero, Nat.zero_add]
  by_cases e : i < d * 64 / 8
  · rw [decide_eq_true e, Bool.true_and]
  · rw [decide_eq_false e, Bool.false_and]
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega_using [e])))

theorem num_lt (m : Mem) (a : Addr) (n : Nat) : num m a n < 2 ^ (8 * n) := by rw [num_read]; exact BitVec.isLt _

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

/-- The four stores. -/
def put4 (m : Mem) (e : Addr) (A B : BitVec 64) : Mem :=
  (((m.writeW e A).writeW (e + BitVec.ofNat 64 256) B).writeW (e + BitVec.ofNat 64 512) A).writeW (e + BitVec.ofNat 64 768) B

theorem store_ok {s : State} (hr : ∀ o ∈ [0, 256, 512, 768], InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 o) 8) :
    WP isa (.block [.store (at_ .rsi 0) .rax, .store (at_ .rsi 256) .rdx, .store (at_ .rsi 512) .rax, .store (at_ .rsi 768) .rdx]) s fun s' =>
      s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.mem = put4 s.mem (s.gpr .rsi) (s.gpr .rax) (s.gpr .rdx) := by
  have h0 := hr 0 (by decide); have h1 := hr 256 (by decide); have h2 := hr 512 (by decide); have h3 := hr 768 (by decide)
  rw [add_ofNat_zero] at h0
  vrund [h0, h1, h2, h3]
  rfl

theorem put1 (m : Mem) (e : Addr) (v : BitVec 64) {o i : Nat} (ho : o < 1024) (hi : i < 1024) :
    (m.writeW (e + BitVec.ofNat 64 o) v) (e + BitVec.ofNat 64 i) =
      if o ≤ i ∧ i < o + 8 then v.extractLsb' (8 * (i - o)) 8 else m (e + BitVec.ofNat 64 i) := by
  split
  · rename_i h
    rw [show e + BitVec.ofNat 64 i = e + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) by rw [Offset.add_add, Nat.add_sub_cancel' h.1]]
    exact X86_64.writeW_byte _ _ _ (by omega_using [h]) (by decide)
  · rename_i h
    refine X86_64.writeW_byte_off _ _ _ _ ?_
    have e1 : e + BitVec.ofNat 64 i - (e + BitVec.ofNat 64 o) = BitVec.ofNat 64 i - BitVec.ofNat 64 o := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using []
    rw [e1, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [h, ho, hi]

/-- The bytes after the four stores. -/
theorem put4_get (m : Mem) (e : Addr) (A B : BitVec 64) {g i : Nat} (hg : g < 32) (hi : i < 1024) :
    (put4 m (e + BitVec.ofNat 64 (8 * g)) A B) (e + BitVec.ofNat 64 i) =
      if 8 * g ≤ i % 256 ∧ i % 256 < 8 * g + 8 then (if i / 256 % 2 = 0 then A else B).extractLsb' (8 * (i % 256 - 8 * g)) 8
      else m (e + BitVec.ofNat 64 i) := by
  rw [put4, Offset.add_add, Offset.add_add, Offset.add_add, put1 _ _ _ (by omega_using [hg]) hi, put1 _ _ _ (by omega_using [hg]) hi,
    put1 _ _ _ (by omega_using [hg]) hi, put1 _ _ _ (by omega_using [hg]) hi]
  rcases (by omega_using [hi] : i / 256 = 0 ∨ i / 256 = 1 ∨ i / 256 = 2 ∨ i / 256 = 3) with h | h | h | h
  all_goals
    have hd := Nat.div_add_mod i 256
    have hj := Nat.mod_lt i (show 0 < 256 by decide)
    rw [h] at hd ⊢
    generalize i % 256 = j at hd hj ⊢
    subst hd
    by_cases c : 8 * g ≤ j ∧ j < 8 * g + 8
    · simp (disch := omega_using [c, hg, hj]) only [ifp, ifn]
      exact congrArg (fun t => BitVec.extractLsb' (8 * t) 8 _) (by omega_using [c])
    · simp (disch := omega_using [c, hg, hj]) only [ifp, ifn]

/-! ### The loop -/

/-- `smallTable η`. -/
def stK (η : Nat) : Contract isa where
  pre s := s.rd = [⟨s.gpr .rdi, 32 * dd η⟩] ∧ s.wr = [⟨s.gpr .rsi, 1024⟩] ∧ Region.Disjoint ⟨s.gpr .rdi, 32 * dd η⟩ ⟨s.gpr .rsi, 1024⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 1024⟩
  post s s' := TableOf 1024 s'.mem (s.gpr .rsi) (tabB η) fun i => (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt s.mem (s.gpr .rdi) (32 * dd η)) η η)[i]!
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi

/-- What byte `i` of the table is. -/
abbrev tv (η : Nat) (σ : State) (i : Nat) : Int :=
  tabB η + if i / 256 % 2 = 0 then -(Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt σ.mem (σ.gpr .rdi) (32 * dd η)) η η)[i % 256]!
    else (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt σ.mem (σ.gpr .rdi) (32 * dd η)) η η)[i % 256]!

/-- Before group `g`. -/
structure St (η : Nat) (g : Nat) (σ s : State) : Prop where
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (dd η * g)
  rsi : s.gpr .rsi = σ.gpr .rsi + BitVec.ofNat 64 (8 * g)
  cts : Cts η s
  out : ∀ i < 1024, i % 256 < 8 * g → ((s.mem (σ.gpr .rsi + BitVec.ofNat 64 i)).toNat : Int) = tv η σ i
  fr : Frame [⟨σ.gpr .rsi, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

/-- The bytes of group `g`. -/
theorem group_val {η : Nat} (m : Mem) (v : Addr) {g k : Nat} (hg : g < 32) (hk : k < 8) :
    (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt m v (32 * dd η)) η η)[8 * g + k]! =
      η - (num m (v + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η : Nat) := by
  have hdg : dd η * g + dd η ≤ 32 * dd η := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
  rw [getElem!_pos _ _ (by rw [n_eq]; omega_using [hg, hk]), Pack.bitUnpack_get _ _ _ (by rw [n_eq]; omega_using [hg, hk]),
    ← Pack.digits_group (c := 8) (nb := dd η) (Nat.mul_comm _ _) (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact b.isLt) hk, ← List.map_drop, ← List.map_take, MlKem.bytesAt_slice m v hdg]

/-- The bytes that are stored. -/
theorem stored {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : Cts η s) {F : Nat → Nat} (h : ∀ k < 8, ((s.gpr .rax).extractLsb' (8 * k) 8).toNat = F k)
    (hF : ∀ k < 8, F k < 2 ^ dd η) {k : Nat} (hk : k < 8) :
    (((s.gpr .rax + s.gpr .r11).extractLsb' (8 * k) 8).toNat : Int) = tabB η + (F k - η) ∧
    (((s.gpr .r10 - s.gpr .rax).extractLsb' (8 * k) 8).toNat : Int) = tabB η - (F k - η) := by
  rcases hη with rfl | rfl
  · have hF : ∀ k < 8, F k < 8 := hF
    have hk' := hF k hk
    rw [add_bytes (c := 3) (by rw [hc.r11]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk,
      sub_bytes (c := 7) (by decide) (by rw [hc.r10]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk, h k hk, show tabB 2 = 5 from rfl]
    constructor <;> omega_using [hk']
  · have hF : ∀ k < 8, F k < 16 := hF
    have hk' := hF k hk
    rw [add_bytes (c := 7) (by rw [hc.r11]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk,
      sub_bytes (c := 15) (by decide) (by rw [hc.r10]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk, h k hk, show tabB 4 = 11 from rfl]
    constructor <;> omega_using [hk']

theorem tabB_cases {η : Nat} (hη : η = 2 ∨ η = 4) : (η = 2 ∧ dd η = 3 ∧ tabB η = 5) ∨ (η = 4 ∧ dd η = 4 ∧ tabB η = 11) := by
  rcases hη with rfl | rfl
  · exact .inl ⟨rfl, by decide, rfl⟩
  · exact .inr ⟨rfl, by decide, rfl⟩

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
    rw [k4.mem, m3, es, k2.2, put4_get _ _ _ _ hg hi, a2, d2]
    split
    · rename_i c
      have ek : i % 256 = 8 * g + (i % 256 - 8 * g) := (Nat.add_sub_cancel' c.1).symm
      have hv := group_val (η := η) σ.mem (σ.gpr .rdi) hg (show i % 256 - 8 * g < 8 by omega_using [c])
      rw [← ek, ← h.rdi, ← hx] at hv
      have hs := stored hη hct b1 (fun k _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (show i % 256 - 8 * g < 8 by omega_using [c])
      simp only [tv]
      rw [hv]
      split
      · rw [hs.1, Int.neg_sub]
      · rw [hs.2, Int.sub_eq_add_neg, Int.neg_sub]
    · rename_i c
      exact h.out i hi (by omega_using [c, hj])
  · rw [k4.mem, m3, es, k2.2, put4]
    have hct (o : Nat) (ho : o ≤ 768) : Region.Contains ⟨σ.gpr .rsi, 1024⟩ (σ.gpr .rsi + BitVec.ofNat 64 (8 * g) + BitVec.ofNat 64 o) (64 / 8) := by
      rw [Offset.add_add]; exact Offset.contains_base _ (by omega_using [ho, hg]) (by omega_using [ho, hg])
    exact (((h.fr.writeW (List.mem_singleton_self _) _ (by have := hct 0 (by decide); rwa [add_ofNat_zero] at this)).writeW (List.mem_singleton_self _) _
      (hct 256 (by decide))).writeW (List.mem_singleton_self _) _ (hct 512 (by decide))).writeW (List.mem_singleton_self _) _ (hct 768 (by decide))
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

theorem smallTable_verified {η : Nat} (hη : η = 2 ∨ η = 4) : Verified X86_64.target (smallTable η) (smallTableContract η X86_64.abi) :=
  Verified.of_correct (smallTable_correct hη) (smallTable_ct hη) {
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

end VG.Proof.MlDsa.X86_64.Arith.SmallF
