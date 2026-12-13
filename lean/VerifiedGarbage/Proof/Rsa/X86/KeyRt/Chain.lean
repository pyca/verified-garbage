module

public import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Base
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Power
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Rsa.X86.Chain
public import VerifiedGarbage.Proof.Mont.X86.Rt.Base
public import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Loops2
import VerifiedGarbage.Proof.Bignum.X86.CrtRt.In
import VerifiedGarbage.Proof.Bignum.X86.ArgumentFrame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.Mem

/-! # Sums and differences of the key workspace's arrays at a run-time width

`chain`: the setup of three pointers and the count, `CrtRt.chainLoop`, and
`edi` set back. A difference (`chainSub_ok`) or a sum (`chainAdd_ok`) of `K`
words, `K = w` or `w + 1`, any two arrays being the same or apart, with the
borrow or the carry as a mask in `ecx`.
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.KeyRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Rsa.X86.KeyRt VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86
open VG.Proof.Rsa.X86.Keys (Ws Keep KeepR RetFar arr num S arr_mono arr_end)

variable {L : Lay} {B : Addr} {Z len N : Nat}

/-- The words of an operation: `w`, or `w + 1` with `extra`. -/
abbrev kk (len : Nat) (extra : Bool) : Nat := kw len + extra.toNat

/-- An array's words start at or past another's, or end before it. -/
theorem arr_order (w o a : Nat) {K : Nat} (hK : K ≤ 4 * (w + 2)) : arr w o ≤ arr w a ∨ arr w a + K ≤ arr w o := by
  by_cases h : o ≤ a
  · exact .inl (arr_mono h)
  · have := arr_end (w := w) (j := a) (k := o) (by omega_arith); simp only [S] at this; exact .inr (by omega_arith)

theorem RtWs.rt {s : State} (h : RtWs L s B Z len N) : Rt.Ws s B Z :=
  ⟨h.ws.workspace.wr, h.ws.workspace.nowrap⟩

theorem RtWs.edi_eq {s : State} (h : RtWs L s B Z len N) : s.gpr .edi = BitVec.ofNat 32 B.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := h.ws.hdr_le
  have := h.ws.workspace.nowrap
  simp only [VG.Impl.Rsa.X86.Keys.hdr] at *
  rw [h.edi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]

theorem RtWs.kw_pos {s : State} (h : RtWs L s B Z len N) : 0 < kw len := h.ws.wpos

/-- The setup of `chain`: the pointers at `a`, `b` and `o`, the count, no carry. -/
theorem chainSetup_ok {s : State} (h : RtWs L s B Z len N)
    {o a b : Nat} (ho : o < N) (ha : a < N) (hb : b < N) (extra : Bool) :
    WP isa (.block (arrPtr L .ebp a .edx ++ arrPtr L .ebx b .edx ++ arrPtr L .edi o .edx ++ count L .edx extra ++
      ([.mov .ecx (.imm 0)] : List Instr))) s fun u =>
      Keeps [.ebx, .ecx, .edx, .ebp, .edi] s u ∧ u.mem = s.mem ∧ PtrAt u B .ebp (arr (kw len) a) ∧
      PtrAt u B .ebx (arr (kw len) b) ∧ PtrAt u B .edi (arr (kw len) o) ∧
      (u.gpr .edx).toNat = 4 * kk len extra ∧ u.gpr .ecx = cmask false := by
  have hn := h.ws.workspace.nowrap
  have fa := h.ws.arr_fit ha
  have fb := h.ws.arr_fit hb
  have fo := h.ws.arr_fit ho
  have hl := lenSrc h
  have hle := h.lenLe
  simp only [S] at fa fb fo
  simp only [List.append_assoc]
  refine arrPtr_ok hl hle h.edi (by decide) (by decide) (by omega_arith) fun u₁ K₁ m₁ p₁ _ => ?_
  have hl₁ := hl.keep K₁ (by decide) m₁
  have edi₁ : (u₁.gpr .edi).toNat = B.toNat := by rw [K₁.1 _ (by decide)]; exact h.edi
  refine arrPtr_ok hl₁ hle edi₁ (by decide) (by decide) (by omega_arith) fun u₂ K₂ m₂ p₂ _ => ?_
  have hl₂ := hl₁.keep K₂ (by decide) m₂
  have edi₂ : (u₂.gpr .edi).toNat = B.toNat := by rw [K₂.1 _ (by decide)]; exact edi₁
  refine arrPtr_ok hl₂ hle edi₂ (by decide) (by decide) (by omega_arith) fun u₃ K₃ m₃ p₃ _ => ?_
  have hl₃ := hl₂.keep K₃ (by decide) m₃
  refine count_ok hl₃ hle fun u₄ K₄ m₄ c₄ => wp_movS rfl fun u U _ => WP.block_nil ?_
  have K : Keeps [.ebx, .ecx, .edx, .ebp, .edi] s u :=
    ((((K₁.mono (by decide)).trans (K₂.mono (by decide))).trans (K₃.mono (by decide))).trans
      (K₄.mono (by decide))).trans (U.keeps.mono (by decide))
  refine ⟨K, by rw [U.mem, m₄, m₃, m₂, m₁], ?_, ?_, ?_, ?_, U.gpr⟩
  · rw [PtrAt, U.other _ (by decide), K₄.1 _ (by decide), K₃.1 _ (by decide), K₂.1 _ (by decide)]; exact p₁
  · rw [PtrAt, U.other _ (by decide), K₄.1 _ (by decide), K₃.1 _ (by decide)]; exact p₂
  · rw [PtrAt, U.other _ (by decide), K₄.1 _ (by decide)]; exact p₃
  · rw [U.other _ (by decide)]; exact c₄

/-- What `chain` keeps of the context, from the loop's frame and `edi` set back. -/
theorem chain_frame {s t : State} (h : RtWs L s B Z len N) {o : Nat} (ho : o < N) {K : Nat}
    (hK : 4 * K ≤ 4 * (kw len + 2)) (O : Outside B (arr (kw len) o) (4 * K) s.mem t.mem)
    (Kt : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .edi] s t) (edi : t.gpr .edi = BitVec.ofNat 32 B.toNat) :
    RtWs L t B Z len N ∧ Keep B (kw len) [o] [] s.mem t.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  have fo := h.ws.arr_fit ho
  have K' : Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t :=
    VG.Proof.Bignum.X86.PublicRt.Keeps.drop_edi (rs := [.eax, .ebx, .ecx, .edx, .ebp]) Kt (edi.trans h.edi_eq.symm)
  exact ⟨h.keep K' (by decide) (by decide) (O.mono (Nat.zero_le _) (by simp only [S] at fo; omega_arith)),
    Keep.of_arr (d := 0) (by simpa using O) (by simp only [S]; omega_arith) (by simp), K'⟩

/-- `[o] = [a] - [b]`, `K` words, the borrow as a mask in `ecx`. -/
theorem chainSubLoop_ok {s : State} (h : RtWs L s B Z len N) {o a b : Nat} (ho : o < N) (ha : a < N) (hb : b < N)
    (extra : Bool) :
    WP isa (chain L .sbb o a b extra (VG.Impl.Rsa.X86.Chain.loop .sbb)) s fun t =>
      RtWs L t B Z len N ∧ Keep B (kw len) [o] [] s.mem t.mem ∧
      (∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem B (arr (kw len) o) (kk len extra) + val32 s.mem B (arr (kw len) b) (kk len extra) =
          val32 s.mem B (arr (kw len) a) (kk len extra) + 2 ^ (32 * kk len extra) * c.toNat) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  have fa := h.ws.arr_fit ha
  have fb := h.ws.arr_fit hb
  have fo := h.ws.arr_fit ho
  have hK : 4 * kk len extra ≤ 4 * (kw len + 2) := by
    have := Bool.toNat_le extra; simp only [kk]; omega_arith
  simp only [S] at fa fb fo
  unfold VG.Impl.Rsa.X86.KeyRt.chain
  refine WP.seq (WP.mono (chainSetup_ok h ho ha hb extra) fun u ⟨K, m, pa, pb, po, e, c⟩ => ?_)
  refine WP.seq (WP.mono (VG.Proof.Rsa.X86.Chain.subLoop_ok (h.rt.of_keeps K) (n := kk len extra)
    (by have := h.kw_pos; simp only [kk]; omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (arr_order _ _ _ hK)
    (arr_order _ _ _ hK) pa pb po e c) fun t ⟨O, _, V, Kt⟩ => ?_)
  rw [m] at O V
  have KK : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .edi] s t := (K.mono (by decide)).trans Kt
  have O0 : Outside B 0 Z s.mem t.mem := O.mono (Nat.zero_le _) (by omega_arith)
  unfold restoreEdi
  refine wp_movS (h.wsArg.keep KK (by decide) O0).readSrc fun t₁ U _ => WP.block_nil ?_
  obtain ⟨F, Kp, Kr⟩ := chain_frame h ho hK (by rw [U.mem]; exact O) (KK.trans (U.keeps.mono (by decide))) U.gpr
  obtain ⟨c, ec, V⟩ := V
  exact ⟨F, Kp, ⟨c, by rw [U.other _ (by decide)]; exact ec, by rw [U.mem]; exact V⟩, Kr⟩

/-- `[o] = [a] + [b]`, `K` words, the carry as a mask in `ecx`. -/
theorem chainAddLoop_ok {s : State} (h : RtWs L s B Z len N) {o a b : Nat} (ho : o < N) (ha : a < N) (hb : b < N)
    (extra : Bool) :
    WP isa (chain L .adc o a b extra (VG.Impl.Rsa.X86.Chain.loop .adc)) s fun t =>
      RtWs L t B Z len N ∧ Keep B (kw len) [o] [] s.mem t.mem ∧
      (∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem B (arr (kw len) o) (kk len extra) + 2 ^ (32 * kk len extra) * c.toNat =
          val32 s.mem B (arr (kw len) a) (kk len extra) + val32 s.mem B (arr (kw len) b) (kk len extra)) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  have fa := h.ws.arr_fit ha
  have fb := h.ws.arr_fit hb
  have fo := h.ws.arr_fit ho
  have hK : 4 * kk len extra ≤ 4 * (kw len + 2) := by
    have := Bool.toNat_le extra; simp only [kk]; omega_arith
  simp only [S] at fa fb fo
  unfold VG.Impl.Rsa.X86.KeyRt.chain
  refine WP.seq (WP.mono (chainSetup_ok h ho ha hb extra) fun u ⟨K, m, pa, pb, po, e, c⟩ => ?_)
  refine WP.seq (WP.mono (VG.Proof.Rsa.X86.Chain.addLoop_ok (h.rt.of_keeps K) (n := kk len extra)
    (by have := h.kw_pos; simp only [kk]; omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (arr_order _ _ _ hK)
    (arr_order _ _ _ hK) pa pb po e c) fun t ⟨O, _, _, V, Kt⟩ => ?_)
  rw [m] at O V
  have KK : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .edi] s t := (K.mono (by decide)).trans Kt
  have O0 : Outside B 0 Z s.mem t.mem := O.mono (Nat.zero_le _) (by omega_arith)
  unfold restoreEdi
  refine wp_movS (h.wsArg.keep KK (by decide) O0).readSrc fun t₁ U _ => WP.block_nil ?_
  obtain ⟨F, Kp, Kr⟩ := chain_frame h ho hK (by rw [U.mem]; exact O) (KK.trans (U.keeps.mono (by decide))) U.gpr
  obtain ⟨c, ec, V⟩ := V
  exact ⟨F, Kp, ⟨c, by rw [U.other _ (by decide)]; exact ec, by rw [U.mem]; exact V⟩, Kr⟩

/-! ## The carry chain as a call

`chain L op o a b extra (Chain.call op)`: the loop run by a call of its internal function,
whose return address the call stores in the 4 bytes below `esp`, which the working space's
stack room keeps apart from the working space (`Scr.stk`), and from the stack arguments
above `esp`. The memory after the call is the memory after the inline chain, with that
word written: `Keep` from the state with it written (`withRet`). -/

/-- `s` with the 32-bit `v` stored in the 4 bytes below `esp`, where a call stores its
return address. -/
abbrev withRet (s : State) (v : BitVec 32) : State :=
  { s with mem := s.mem.writeW ((s.gpr .esp - 4).setWidth 64) v }

/-- A 4-byte write at `a` changes memory only at `a`'s offset from `B`. -/
theorem outs_writeW32 (m : Mem) (B a : Addr) (v : BitVec 32) (hk : ofs B a + 4 ≤ 2 ^ 64) :
    Outs B [(ofs B a, 4)] m (m.writeW a v) := by
  intro x hx
  have hx := hx _ (List.mem_singleton_self _)
  simp only at hx
  unfold Mem.writeW
  apply Mem.write_apply
  simp only [ofs, BitVec.toNat_sub] at hx hk ⊢
  have h1 := x.isLt
  have h2 := a.isLt
  have h3 := B.isLt
  omega

/-- The word below `esp` lies past the working space's end (modulo 2⁶⁴). -/
theorem Scr.ret_far {s : State} {B : Addr} {Z : Nat} (h : Scr s B Z) :
    Z ≤ ofs B ((s.gpr .esp - 4).setWidth 64) ∧ ofs B ((s.gpr .esp - 4).setWidth 64) + 4 ≤ 2 ^ 64 := by
  obtain ⟨sp20, apart⟩ := h.stk
  have nw := h.nowrap
  have esp := (s.gpr .esp).isLt
  have ea : ((s.gpr .esp - 4).setWidth 64).toNat = (s.gpr .esp).toNat - 4 := by bv_omega
  simp only [ofs, BitVec.toNat_sub, ea]
  have hB := B.isLt
  omega

/-- The 4 bytes below `esp` lie apart from the working space. -/
theorem Scr.room4 {s : State} {B : Addr} {Z : Nat} (h : Scr s B Z) :
    4 ≤ (s.gpr .esp).toNat ∧
      Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 4, 4⟩ ⟨B, Z⟩ := by
  obtain ⟨sp20, apart⟩ := h.stk
  have nw := h.nowrap
  have esp := (s.gpr .esp).isLt
  refine ⟨by omega, fun x h₁ h₂ => ?_⟩
  have ea : ((s.gpr .esp).setWidth 64 - BitVec.ofNat 64 4).toNat = (s.gpr .esp).toNat - 4 := by bv_omega
  simp only [Region.Contains, BitVec.toNat_sub, ea] at h₁ h₂
  have hx := x.isLt
  have hB := B.isLt
  omega

/-- The working space's words, through a write below `esp`. -/
theorem val32_withRet {s : State} {B : Addr} {Z : Nat} (h : Scr s B Z) (v : BitVec 32) {d k : Nat}
    (hd : d + 4 * k ≤ Z) : val32 (withRet s v).mem B d k = val32 s.mem B d k := by
  obtain ⟨far, far'⟩ := Scr.ret_far h
  exact Outs.val32 (outs_writeW32 s.mem B _ v far') (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact .inl (by dsimp only; omega)) (by have := h.nowrap; omega)

/-- A header word of the working space, through a write below `esp`. -/
theorem w32_withRet {s : State} {B : Addr} {Z : Nat} (h : Scr s B Z) (v : BitVec 32) {d : Nat}
    (hd : d + 4 ≤ Z) : w32 (withRet s v).mem B d = w32 s.mem B d := by
  have := val32_withRet h v (d := d) (k := 1) (by omega)
  simpa only [val32, Nat.mul_zero, Nat.add_zero] using this

/-- A stack argument lies apart from the 4 bytes below `esp`. -/
theorem stackArg_ret {s : State} {i : Nat} (sp4 : 4 ≤ (s.gpr .esp).toNat)
    (top : (s.gpr .esp).toNat + 4 + 4 * i + 4 ≤ 2 ^ 32) :
    Region.Disjoint ⟨VG.Proof.Dsa.X86.stackAddress s i, 4⟩ ⟨(s.gpr .esp - 4).setWidth 64, 4⟩ := by
  have ea : ((s.gpr .esp - 4).setWidth 64).toNat = (s.gpr .esp).toNat - 4 := by bv_omega
  have eb : (VG.Proof.Dsa.X86.stackAddress s i).toNat = (s.gpr .esp).toNat + (4 + 4 * i) := by
    simp only [VG.Proof.Dsa.X86.stackAddress, VG.X86.addr]
    bv_omega
  exact Region.disjoint_of_le (r₁ := ⟨(s.gpr .esp - 4).setWidth 64, 4⟩)
    (r₂ := ⟨VG.Proof.Dsa.X86.stackAddress s i, 4⟩) (.inl (by dsimp only; rw [ea, eb]; omega))
    (by dsimp only; rw [ea]; omega) (by dsimp only; rw [eb]; omega) |>.symm

/-- A call argument, through a write below `esp`. -/
theorem CallArgument.withRet {s : State} {B : Addr} {Z i : Nat} {v : BitVec 32} (h : CallArgument s B Z i v)
    (sp4 : 4 ≤ (s.gpr .esp).toNat) (top : (s.gpr .esp).toNat + 4 + 4 * i + 4 ≤ 2 ^ 32) (x : BitVec 32) :
    CallArgument (withRet s x) B Z i v := by
  refine h.frame (regs := []) (rs := [⟨(s.gpr .esp - 4).setWidth 64, 4⟩]) ⟨fun _ _ => rfl, rfl, rfl⟩ (by simp)
    ((Frame.refl _ _).writeW (List.mem_singleton_self _) x (by simp [Region.Contains])) fun r hr => ?_
  rw [List.mem_singleton.mp hr]
  have ea : ((s.gpr .esp - 4).setWidth 64).toNat = (s.gpr .esp).toNat - 4 := by bv_omega
  have eb : (VG.Proof.Dsa.X86.stackAddress s i).toNat = (s.gpr .esp).toNat + (4 + 4 * i) := by
    simp only [VG.Proof.Dsa.X86.stackAddress, VG.X86.addr]
    bv_omega
  exact (Region.disjoint_of_le (r₁ := ⟨(s.gpr .esp - 4).setWidth 64, 4⟩)
    (r₂ := ⟨VG.Proof.Dsa.X86.stackAddress s i, 4⟩) (.inl (by dsimp only; rw [ea, eb]; omega))
    (by dsimp only; rw [ea]; omega) (by dsimp only; rw [eb]; omega)).symm

/-- The workspace's facts, through a write below `esp`. -/
theorem RtWs.withRet {s : State} (h : RtWs L s B Z len N)
    (top : (s.gpr .esp).toNat + 4 + 4 * L.len + 4 ≤ 2 ^ 32 ∧ (s.gpr .esp).toNat + 4 + 4 * L.ws + 4 ≤ 2 ^ 32)
    (x : BitVec 32) : RtWs L (withRet s x) B Z len N := by
  have sp4 : 4 ≤ (s.gpr .esp).toNat := by have := h.ws.workspace.stk.1; omega
  exact ⟨h.ws.rest (rs := []) ⟨fun _ _ => rfl, rfl, rfl⟩,
    h.lenArg.imp fun _ ⟨a, l, c⟩ => ⟨a, l, CallArgument.withRet c sp4 top.1 x⟩,
    CallArgument.withRet h.wsArg sp4 top.2 x, h.lenLe, h.layLen⟩

/-- The stack arguments `n_len` and `scratch` that a call's return address stays below. -/
def RtTop (L : Lay) (s : State) : Prop :=
  (s.gpr .esp).toNat + 4 + 4 * L.len + 4 ≤ 2 ^ 32 ∧ (s.gpr .esp).toNat + 4 + 4 * L.ws + 4 ≤ 2 ^ 32

theorem RtTop.of_esp {s t : State} (h : RtTop L s) (e : t.gpr .esp = s.gpr .esp) : RtTop L t := by
  unfold RtTop; rw [e]; exact h

/-- The return address's bytes past the working space. -/
theorem Scr.retFar {s : State} {B : Addr} {Z : Nat} (h : Scr s B Z) : RetFar B (s.gpr .esp) Z :=
  Scr.ret_far h

theorem RtWs.retFar {s : State} (h : RtWs L s B Z len N) : RetFar B (s.gpr .esp) Z := Scr.retFar h.ws.workspace

/-- A write below `esp` is within `KeepR`'s frame. -/
theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.ofRet {s : State} (far : RetFar B (s.gpr .esp) Z) (v : BitVec 32) {w : Nat} {js ds : List Nat} :
    KeepR B w js ds (s.gpr .esp) s.mem (withRet s v).mem :=
  Outs.mono (outs_writeW32 s.mem B _ v far.2) fun _ hr => List.mem_append_right _ hr

/-- An array outside a `KeepR` frame from a workspace state. -/
theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.numW {s : State} (h : RtWs L s B Z len N) {js ds : List Nat} {m' : Mem}
    (k : KeepR B (kw len) js ds (s.gpr .esp) s.mem m') {j : Nat} (hj : ∀ x ∈ js, x ≠ j)
    (hd : ∀ d ∈ ds, d + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) (hjN : j < N) :
    num m' B (kw len) j = num s.mem B (kw len) j :=
  k.num h.retFar hj hd (h.ws.arr_fit hjN)

/-- A word of an array outside a `KeepR` frame from a workspace state. -/
theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.wordW {s : State} (h : RtWs L s B Z len N) {js ds : List Nat} {m' : Mem}
    (k : KeepR B (kw len) js ds (s.gpr .esp) s.mem m') {j i : Nat} (hi : 4 * i + 4 ≤ S (kw len))
    (hj : ∀ x ∈ js, x ≠ j) (hd : ∀ d ∈ ds, d + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) (hjN : j < N) :
    w32 m' B (arr (kw len) j + 4 * i) = w32 s.mem B (arr (kw len) j + 4 * i) :=
  k.word h.retFar hi hj hd (h.ws.arr_fit hjN)

/-- A header word outside a `KeepR` frame from a workspace state. -/
theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.slotW {s : State} (h : RtWs L s B Z len N) {js ds : List Nat} {m' : Mem}
    (k : KeepR B (kw len) js ds (s.gpr .esp) s.mem m') {e : Nat} (he : e + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr)
    (hd : ∀ d ∈ ds, e + 4 ≤ d ∨ d + 4 ≤ e) :
    VG.Proof.Rsa.X86.Keys.slot m' B e = VG.Proof.Rsa.X86.Keys.slot s.mem B e :=
  k.slot h.retFar he h.ws.hdr_le hd

/-- `KeepR`'s frame as regions: the working space and the 4 bytes below `sp`. -/
theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.frame {w : Nat} {js ds : List Nat} {sp : BitVec 32} {m m' : Mem}
    (k : KeepR B w js ds sp m m') (far : RetFar B sp Z)
    (hj : ∀ j ∈ js, arr w j + S w ≤ Z) (hd : ∀ d ∈ ds, d + 4 ≤ Z) :
    Frame [⟨B, Z⟩, ⟨(sp - 4).setWidth 64, 4⟩] m m' := by
  intro x hx
  have h1 := hx _ List.mem_cons_self
  have h2 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [Region.Contains] at h1 h2
  refine k x fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · simp only [VG.Proof.Rsa.X86.Keys.ranges, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨j, hj', rfl⟩ | ⟨d, hd', rfl⟩
    · have := hj j hj'; dsimp only; simp only [ofs]; omega
    · have := hd d hd'; dsimp only; simp only [ofs]; omega
  · rw [List.mem_singleton.mp hr]
    obtain ⟨f1, f2⟩ := far
    simp only [ofs, BitVec.toNat_sub] at f1 f2 h1 h2 ⊢
    have hx' := x.isLt
    have hB := B.isLt
    have ha := ((sp - 4).setWidth 64).isLt
    omega

/-- `KeepR` as the frame from a state with some word below `esp`: the word `t` holds there. -/
theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.toRet {w : Nat} {js ds : List Nat} {s : State} {m' : Mem}
    (k : KeepR B w js ds (s.gpr .esp) s.mem m') (far : RetFar B (s.gpr .esp) Z) :
    ∃ v, Keep B w js ds (withRet s v).mem m' := by
  refine ⟨m'.readW ((s.gpr .esp - 4).setWidth 64) 32, fun x hx => ?_⟩
  show m' x = (s.mem.writeW ((s.gpr .esp - 4).setWidth 64) (m'.readW ((s.gpr .esp - 4).setWidth 64) 32)) x
  unfold Mem.writeW Mem.write
  split
  · rename_i hlt
    rw [show 32 / 8 = 4 from rfl] at hlt
    rw [Mem.readW, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    rw [Mem.extractLsb'_read m' _ hlt]
    congr 1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  · rename_i hge
    rw [show 32 / 8 = 4 from rfl] at hge
    refine (k x fun r hr => ?_)
    rcases List.mem_append.mp hr with hr | hr
    · exact hx r hr
    · rw [List.mem_singleton.mp hr]
      obtain ⟨f1, f2⟩ := far
      simp only [ofs, BitVec.toNat_sub] at f1 f2 hge ⊢
      have hx' := x.isLt
      have hB := B.isLt
      have ha := ((s.gpr .esp - 4).setWidth 64).isLt
      omega

theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.sp {w : Nat} {js ds : List Nat} {sp sp' : BitVec 32} {m m' : Mem}
    (k : KeepR B w js ds sp m m') (e : sp = sp') : KeepR B w js ds sp' m m' := e ▸ k

/-- `[o] = [a] - [b]` by a call of the chain's loop (`chainSubLoop_ok`): the memory is the
inline chain's from `s` with a word `v` stored below `esp`. -/
theorem chainSubCall_ok {s : State} (h : RtWs L s B Z len N) {o a b : Nat} (ho : o < N) (ha : a < N)
    (hb : b < N) (extra : Bool)
    (top : (s.gpr .esp).toNat + 4 + 4 * L.len + 4 ≤ 2 ^ 32 ∧ (s.gpr .esp).toNat + 4 + 4 * L.ws + 4 ≤ 2 ^ 32) :
    WP isa (chain L .sbb o a b extra (VG.Impl.Rsa.X86.Chain.call .sbb)) s fun t =>
      RtWs L t B Z len N ∧ (∃ v, Keep B (kw len) [o] [] (withRet s v).mem t.mem) ∧
      (∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem B (arr (kw len) o) (kk len extra) + val32 s.mem B (arr (kw len) b) (kk len extra) =
          val32 s.mem B (arr (kw len) a) (kk len extra) + 2 ^ (32 * kk len extra) * c.toNat) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  have fa := h.ws.arr_fit ha
  have fb := h.ws.arr_fit hb
  have fo := h.ws.arr_fit ho
  have hK : 4 * kk len extra ≤ 4 * (kw len + 2) := by
    have := Bool.toNat_le extra; simp only [kk]; omega_arith
  obtain ⟨far, far'⟩ := Scr.ret_far h.ws.workspace
  have nw := h.ws.workspace.nowrap
  simp only [S] at fa fb fo
  unfold VG.Impl.Rsa.X86.KeyRt.chain VG.Impl.Rsa.X86.Chain.call
  refine WP.seq (WP.mono (chainSetup_ok h ho ha hb extra) fun u ⟨K, m, pa, pb, po, e, c⟩ => ?_)
  have uesp : u.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  have ce : u.callEntry.mem = (withRet s (u.unknowns 0)).mem := by
    rw [State.callEntry_mem, m, uesp]
  have h' := h.withRet top (u.unknowns 0)
  have wsE : VG.Proof.Mont.X86.Rt.Ws u.callEntry B Z :=
    (h.rt.of_keeps K).of_wr (State.callEntry_wr u)
  have pE : ∀ r : Reg, r ≠ .esp → u.callEntry.gpr r = u.gpr r := fun r hr => State.callEntry_gpr u hr
  refine WP.seq (WP.callBody (WP.mono (VG.Proof.Rsa.X86.Chain.subLoop_ok wsE (n := kk len extra)
    (a := arr (kw len) a) (b := arr (kw len) b) (d := arr (kw len) o)
    (by have := h.kw_pos; simp only [kk]; omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (arr_order _ _ _ hK) (arr_order _ _ _ hK)
    (by rw [PtrAt, pE _ (by decide)]; exact pa) (by rw [PtrAt, pE _ (by decide)]; exact pb)
    (by rw [PtrAt, pE _ (by decide)]; exact po) (by rw [pE _ (by decide)]; exact e)
    (by rw [pE _ (by decide)]; exact c)) fun t' ⟨O, _, V, Kt⟩ => ?_))
  rw [ce] at O V
  refine ⟨by rw [Kt.1 _ (by decide), State.callEntry_esp], ?_, ?_⟩
  · rw [show u.gpr .esp - 4 = s.gpr .esp - 4 by rw [uesp]]
    have hr : t'.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 =
        (withRet s (u.unknowns 0)).mem.readW ((s.gpr .esp - 4).setWidth 64) 32 :=
      Mem.readW_congr fun i hi => O _ (.inr (by
        have e : ofs B ((s.gpr .esp - 4).setWidth 64 + BitVec.ofNat 64 i) =
            ofs B ((s.gpr .esp - 4).setWidth 64) + i := by
          simp only [ofs] at far' ⊢; bv_omega
        rw [e]; omega_arith))
    rw [hr]
    exact Mem.readW_writeW_self32 _ _ _
  · have KK : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .edi] (withRet s (u.unknowns 0))
        (t'.setReg .esp (u.gpr .esp)) := by
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · by_cases hre : r = .esp
        · subst hre; rw [VG.X86.RegUpd.gpr_setReg_self, uesp]
        · have hrK : r ∉ [Reg.ebx, .ecx, .edx, .ebp, .edi] := fun hm => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with e | e | e | e | e <;> simp [e])
          rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ hre, Kt.1 _ hr, pE _ hre, K.1 _ hrK]
      · rw [VG.X86.RegUpd.rd_setReg, Kt.2.1, State.callEntry_rd, K.2.1]
      · rw [VG.X86.RegUpd.wr_setReg, Kt.2.2, State.callEntry_wr, K.2.2]
    have O' : Outside B (arr (kw len) o) (4 * kk len extra) (withRet s (u.unknowns 0)).mem
        (t'.setReg .esp (u.gpr .esp)).mem := by rw [VG.X86.RegUpd.mem_setReg]; exact O
    have O0 : Outside B 0 Z (withRet s (u.unknowns 0)).mem (t'.setReg .esp (u.gpr .esp)).mem :=
      O'.mono (Nat.zero_le _) (by omega_arith)
    unfold restoreEdi
    refine wp_movS (h'.wsArg.keep KK (by decide) O0).readSrc fun t₁ U _ => WP.block_nil ?_
    obtain ⟨F, Kp, Kr⟩ := chain_frame h' ho hK (by rw [U.mem]; exact O') (KK.trans (U.keeps.mono (by decide)))
      U.gpr
    obtain ⟨cv, ec, V⟩ := V
    have keepV : ∀ j, j < N → val32 (withRet s (u.unknowns 0)).mem B (arr (kw len) j) (kk len extra) =
        val32 s.mem B (arr (kw len) j) (kk len extra) := fun j hj => by
      have fj := h.ws.arr_fit hj
      simp only [S] at fj
      exact Outs.val32 (outs_writeW32 s.mem B _ _ far') (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact .inl (by dsimp only; omega_arith)) (by omega_arith)
    refine ⟨F, ⟨_, Kp⟩, ⟨cv, ?_, ?_⟩, Kr⟩
    · rw [U.other _ (by decide), VG.X86.RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact ec
    · rw [U.mem, VG.X86.RegUpd.mem_setReg, ← keepV a ha, ← keepV b hb]; exact V

/-- `[o] = [a] + [b]` by a call of the chain's loop (`chainAddLoop_ok`): the memory is the
inline chain's from `s` with a word `v` stored below `esp`. -/
theorem chainAddCall_ok {s : State} (h : RtWs L s B Z len N) {o a b : Nat} (ho : o < N) (ha : a < N)
    (hb : b < N) (extra : Bool)
    (top : (s.gpr .esp).toNat + 4 + 4 * L.len + 4 ≤ 2 ^ 32 ∧ (s.gpr .esp).toNat + 4 + 4 * L.ws + 4 ≤ 2 ^ 32) :
    WP isa (chain L .adc o a b extra (VG.Impl.Rsa.X86.Chain.call .adc)) s fun t =>
      RtWs L t B Z len N ∧ (∃ v, Keep B (kw len) [o] [] (withRet s v).mem t.mem) ∧
      (∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem B (arr (kw len) o) (kk len extra) + 2 ^ (32 * kk len extra) * c.toNat =
          val32 s.mem B (arr (kw len) a) (kk len extra) + val32 s.mem B (arr (kw len) b) (kk len extra)) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  have fa := h.ws.arr_fit ha
  have fb := h.ws.arr_fit hb
  have fo := h.ws.arr_fit ho
  have hK : 4 * kk len extra ≤ 4 * (kw len + 2) := by
    have := Bool.toNat_le extra; simp only [kk]; omega_arith
  obtain ⟨far, far'⟩ := Scr.ret_far h.ws.workspace
  have nw := h.ws.workspace.nowrap
  simp only [S] at fa fb fo
  unfold VG.Impl.Rsa.X86.KeyRt.chain VG.Impl.Rsa.X86.Chain.call
  refine WP.seq (WP.mono (chainSetup_ok h ho ha hb extra) fun u ⟨K, m, pa, pb, po, e, c⟩ => ?_)
  have uesp : u.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  have ce : u.callEntry.mem = (withRet s (u.unknowns 0)).mem := by
    rw [State.callEntry_mem, m, uesp]
  have h' := h.withRet top (u.unknowns 0)
  have wsE : VG.Proof.Mont.X86.Rt.Ws u.callEntry B Z :=
    (h.rt.of_keeps K).of_wr (State.callEntry_wr u)
  have pE : ∀ r : Reg, r ≠ .esp → u.callEntry.gpr r = u.gpr r := fun r hr => State.callEntry_gpr u hr
  refine WP.seq (WP.callBody (WP.mono (VG.Proof.Rsa.X86.Chain.addLoop_ok wsE (n := kk len extra)
    (a := arr (kw len) a) (b := arr (kw len) b) (d := arr (kw len) o)
    (by have := h.kw_pos; simp only [kk]; omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (arr_order _ _ _ hK) (arr_order _ _ _ hK)
    (by rw [PtrAt, pE _ (by decide)]; exact pa) (by rw [PtrAt, pE _ (by decide)]; exact pb)
    (by rw [PtrAt, pE _ (by decide)]; exact po) (by rw [pE _ (by decide)]; exact e)
    (by rw [pE _ (by decide)]; exact c)) fun t' ⟨O, _, _, V, Kt⟩ => ?_))
  rw [ce] at O V
  refine ⟨by rw [Kt.1 _ (by decide), State.callEntry_esp], ?_, ?_⟩
  · rw [show u.gpr .esp - 4 = s.gpr .esp - 4 by rw [uesp]]
    have hr : t'.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 =
        (withRet s (u.unknowns 0)).mem.readW ((s.gpr .esp - 4).setWidth 64) 32 :=
      Mem.readW_congr fun i hi => O _ (.inr (by
        have e : ofs B ((s.gpr .esp - 4).setWidth 64 + BitVec.ofNat 64 i) =
            ofs B ((s.gpr .esp - 4).setWidth 64) + i := by
          simp only [ofs] at far' ⊢; bv_omega
        rw [e]; omega_arith))
    rw [hr]
    exact Mem.readW_writeW_self32 _ _ _
  · have KK : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .edi] (withRet s (u.unknowns 0))
        (t'.setReg .esp (u.gpr .esp)) := by
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · by_cases hre : r = .esp
        · subst hre; rw [VG.X86.RegUpd.gpr_setReg_self, uesp]
        · have hrK : r ∉ [Reg.ebx, .ecx, .edx, .ebp, .edi] := fun hm => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with e | e | e | e | e <;> simp [e])
          rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ hre, Kt.1 _ hr, pE _ hre, K.1 _ hrK]
      · rw [VG.X86.RegUpd.rd_setReg, Kt.2.1, State.callEntry_rd, K.2.1]
      · rw [VG.X86.RegUpd.wr_setReg, Kt.2.2, State.callEntry_wr, K.2.2]
    have O' : Outside B (arr (kw len) o) (4 * kk len extra) (withRet s (u.unknowns 0)).mem
        (t'.setReg .esp (u.gpr .esp)).mem := by rw [VG.X86.RegUpd.mem_setReg]; exact O
    have O0 : Outside B 0 Z (withRet s (u.unknowns 0)).mem (t'.setReg .esp (u.gpr .esp)).mem :=
      O'.mono (Nat.zero_le _) (by omega_arith)
    unfold restoreEdi
    refine wp_movS (h'.wsArg.keep KK (by decide) O0).readSrc fun t₁ U _ => WP.block_nil ?_
    obtain ⟨F, Kp, Kr⟩ := chain_frame h' ho hK (by rw [U.mem]; exact O') (KK.trans (U.keeps.mono (by decide)))
      U.gpr
    obtain ⟨cv, ec, V⟩ := V
    have keepV : ∀ j, j < N → val32 (withRet s (u.unknowns 0)).mem B (arr (kw len) j) (kk len extra) =
        val32 s.mem B (arr (kw len) j) (kk len extra) := fun j hj => by
      have fj := h.ws.arr_fit hj
      simp only [S] at fj
      exact Outs.val32 (outs_writeW32 s.mem B _ _ far') (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact .inl (by dsimp only; omega_arith)) (by omega_arith)
    refine ⟨F, ⟨_, Kp⟩, ⟨cv, ?_, ?_⟩, Kr⟩
    · rw [U.other _ (by decide), VG.X86.RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact ec
    · rw [U.mem, VG.X86.RegUpd.mem_setReg, ← keepV a ha, ← keepV b hb]; exact V

/-- `[o] = [a] - [b]`, `K` words, the borrow as a mask in `ecx`, by a call of the chain's loop:
`chainSubCall_ok`, its frame `KeepR`. -/
theorem chainSub_ok {s : State} (h : RtWs L s B Z len N) {o a b : Nat} (ho : o < N) (ha : a < N) (hb : b < N)
    (extra : Bool) (top : RtTop L s) :
    WP isa (chain L .sbb o a b extra) s fun t =>
      RtWs L t B Z len N ∧ KeepR B (kw len) [o] [] (s.gpr .esp) s.mem t.mem ∧
      (∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem B (arr (kw len) o) (kk len extra) + val32 s.mem B (arr (kw len) b) (kk len extra) =
          val32 s.mem B (arr (kw len) a) (kk len extra) + 2 ^ (32 * kk len extra) * c.toNat) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t :=
  WP.mono (chainSubCall_ok h ho ha hb extra top) fun _ ⟨W, ⟨v, K⟩, V, R⟩ =>
    ⟨W, (KeepR.ofRet h.retFar v).trans K.keepR, V, R⟩

/-- `[o] = [a] + [b]`, `K` words, the carry as a mask in `ecx`, by a call of the chain's loop:
`chainAddCall_ok`, its frame `KeepR`. -/
theorem chainAdd_ok {s : State} (h : RtWs L s B Z len N) {o a b : Nat} (ho : o < N) (ha : a < N) (hb : b < N)
    (extra : Bool) (top : RtTop L s) :
    WP isa (chain L .adc o a b extra) s fun t =>
      RtWs L t B Z len N ∧ KeepR B (kw len) [o] [] (s.gpr .esp) s.mem t.mem ∧
      (∃ c : Bool, t.gpr .ecx = cmask c ∧
        val32 t.mem B (arr (kw len) o) (kk len extra) + 2 ^ (32 * kk len extra) * c.toNat =
          val32 s.mem B (arr (kw len) a) (kk len extra) + val32 s.mem B (arr (kw len) b) (kk len extra)) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t :=
  WP.mono (chainAddCall_ok h ho ha hb extra top) fun _ ⟨W, ⟨v, K⟩, V, R⟩ =>
    ⟨W, (KeepR.ofRet h.retFar v).trans K.keepR, V, R⟩

end VG.Proof.Rsa.X86.KeyRt
