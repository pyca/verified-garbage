module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
public import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

/-!
# P-384 on x86-64 with AVX512_IFMA: the entries of the comb of four rounds

The entry of digit `rbx` of `VG_P384_HCOMB64` (16 combs of 6 teeth 4 bits
apart, `Impl/Fe48/X86_64/P384HComb4.lean`), selected to `en` (`selBody`):
its words, and in `r9` the mask of its top tooth's being clear.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.HComb4

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384.HComb4
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.X25519.X86_64 (Keeps)

section
variable {base : Addr}

/-- The two halves of the entry that the low bit chooses, to `en`. -/
theorem selH_ok {s : State} (hs : Scr s base 8192) {e c en : Nat} (hc : c ≤ 32) (hen : en + 96 ≤ 8192) (hd : s.gpr .rdx = base + BitVec.ofNat 64 3776) (hM : Msk 10 5 e s) :
    WP isa (.block (tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (en + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(en + c, 64)] s.mem t.mem ∧ Msk 10 5 e t) ∧
      ∀ k < 8, word t.mem base (en + c + 8 * k) = word s.mem base (3776 + (e % 2 * 96 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := en + c) (e := e) (A := base + BitVec.ofNat 64 3776) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]) hd (hM.lo (a := 1) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 2) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3 <;> omega⟩

/-- The entry `e` of the table at `T` to `en`. -/
theorem selE_ok {s : State} (hs : Scr s base 8192) {en : Nat} (hen : en + 96 ≤ 3776 ∨ 3968 ≤ en) (hen' : en + 96 ≤ 8192) {T : Addr} {e : Nat} (he : e < 32)
    (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T) (hr : InRegions (s.rd ++ s.wr) T 3072) (hT : Far base T 3072) :
    WP isa (.seq (rowsN 5 1 3 E2) (.block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))] : List Instr) ++
      ([32, 0].flatMap fun c => tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (en + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr)))) s
      fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(en, 96), (3776, 192)] s.mem t.mem ∧
        ∀ i < 12, word t.mem base (en + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
  refine WP.seq (WP.mono (rowsN_ok (nb := 5) (a := 1) (c := 3) (d := 3776) (by decide) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
  have ht := hs.of_keepRegs kt (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 3776 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E2).signExtend 64 = BitVec.ofNat 64 3776 := by decide
    xrun [i1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl h3) fun u ⟨⟨⟨ud, um⟩, ku⟩, zu⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have mu : Msk 10 5 e u := mt.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (selH_ok hu (c := 32) (by decide) hen' (by rw [ud, ht.rdi]) mu) fun v ⟨⟨kv, uv, mv⟩, wv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (selH_ok hv (c := 0) (by decide) hen' (by rw [kv.gpr _ (by decide), ud, ht.rdi]) mv) fun x ⟨⟨kx, ux, _⟩, wx⟩ => ?_
  refine WP.mono (vz_ok x) fun y ⟨ym, ky⟩ => ?_
  have nw := hs.nowrap
  refine ⟨(((kt.trans (ku.mono (by decide))).trans (kv.mono (by decide))).trans (kx.mono (by decide))).trans (ky.mono (by decide)), ?_, fun i hi => ?_⟩
  · rw [ym]
    refine (((um ▸ ut).trans uv).trans ux).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by decide, by decide⟩
    · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩
  · have key (i : Nat) (hi : i < 12) : word u.mem base (3776 + (e % 2 * 96 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
      rw [um, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, vt _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 24) : word v.mem base (3776 + 8 * m) = word u.mem base (3776 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega]
    by_cases h : i < 8
    · have := wx i h
      rw [Nat.add_zero, Nat.add_zero, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, kv _ (by omega)] at this
      exact this
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      have := wv (i - 4) (by omega)
      rw [show en + 32 + 8 * (i - 4) = en + 8 * i by omega, show e % 2 * 96 + 32 + 8 * (i - 4) = 8 * (e % 2 * 12 + i) by omega] at this
      exact this

/-- `rdx` at the table of comb `j mod 16`. -/
theorem table4_ok {s : State} {j : Nat} (hj : j < 64) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table4) s fun t => (t.gpr .rdx = s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (3072 * (j % 16)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table4
  xrun [hb]
  have s15 : BitVec.signExtend 64 (15 : BitVec 32) = BitVec.ofNat 64 (2 ^ 4 - 1) := by decide
  have w : (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 := by decide
  have e : (BitVec.ofNat 64 j &&& BitVec.signExtend 64 (15 : BitVec 32)).toNat * (BitVec.setWidth 64 (3072 : BitVec 32)).toNat = 3072 * (j % 16) := by
    rw [BitVec.toNat_and, s15, w, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 ^ 4 - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
  rw [e]
  rfl

end

section
variable {base T : Addr}

/-- The table at `T`, readable and away from the working space. -/
structure HTab4 (base T : Addr) (s : State) : Prop where
  sym : s.syms "VG_P384_HCOMB64" = T
  rd : InRegions (s.rd ++ s.wr) T 49152
  far : Far base T 49152

/-- The bits that a pass reads, at `TB4`: bit `q` of `X`. -/
def Bits4 (X : Nat) (base : Addr) (m : Mem) : Prop := ∀ q < 768, m (off base (2240 + q)) = if X.testBit q then 1 else 0

theorem kw4 : K4.w = 6 := rfl
theorem kb4 : K4.bits = 2240 := rfl

theorem mov9 (s : State) : WP isa (.block [.mov .r9 (.reg .rcx)]) s fun t => (t.gpr .r9 = s.gpr .rcx ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- The entry of digit `j` to `en`: entry `hIdx X 6 4 j 0` of comb `j mod 16`, and `r9` the mask of its top tooth's being clear. -/
theorem selBody_ok {X : Nat} {s : State} (hs : Scr s base 8192) (hT : HTab4 base T s) (hB : Bits4 X base s.mem) {en : Nat} (hen : en + 96 ≤ 3776 ∨ 3968 ≤ en)
    (hen' : en + 96 ≤ 8192) {j : Nat} (hj : j < 32) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (selBody en) s fun t => KeepRegs Wide.eR s t ∧ Unch base [(en, 96), (3776, 192)] s.mem t.mem ∧ t.gpr .r12 = sg false ∧
      t.gpr .r9 = bmask (!hTop X 6 4 j 0) ∧ t.syms = s.syms ∧
      ∀ i < 12, word t.mem base (en + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (3072 * (j % 16) + 96 * hIdx X 6 4 j 0 + 8 * i)) 64 := by
  have nw := hs.nowrap
  have he : hIdx X 6 4 j 0 < 32 := hIdx_lt X 6 4 j 0
  unfold selBody
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (hsignMask_ok K4 hs (B := X) (st := 4) (i := 0) (c := j) (N := 768) (by decide) (by decide) (by decide) (by rw [kw4]; omega) (by decide) hb hB)
    fun a ⟨a1, ka⟩ sa => ?_
  have ha := hs.of_keepRegs (Keeps.regs ka) (by decide)
  refine WP.mono_syms (mov9 a) fun b ⟨⟨b9, bm⟩, kb⟩ sb => ?_
  have hb' := ha.of_keepRegs kb (by decide)
  have bbx : b.gpr .rbx = BitVec.ofNat 64 j := by rw [kb.gpr _ (by decide), ka.1 _ (by decide), hb]
  refine WP.mono_syms (hdigit_ok K4 hb' (B := X) (st := 4) (i := 0) (c := j) (N := 768) (by decide) (by decide) (by decide) (by decide) (by rw [kw4]; omega) (by decide) bbx
    (by rw [bm, ka.2.1]; exact hB)) fun c ⟨c1, c8, kc⟩ sc => ?_
  refine WP.mono_syms (index_ok (m := hIdx X 6 4 j 0 + 1) (by omega) c1) fun d ⟨⟨d8, d12, dm⟩, kd⟩ sd => ?_
  rw [ite_eq_right (by omega : ¬ hIdx X 6 4 j 0 + 1 = 0), Nat.add_sub_cancel] at d8
  rw [decide_eq_false (by omega)] at d12
  refine WP.mono_syms (table4_ok (j := j) (by omega) (by rw [kd.gpr _ (by decide), kc.1 _ (by decide), bbx])) fun f ⟨⟨fd, fm⟩, kf⟩ sf => ?_
  have k0 : KeepRegs Wide.eR s f := ((((Keeps.regs ka).mono (by decide)).trans (kb.mono (by decide))).trans (((Keeps.regs kc).mono (by decide)).trans (kd.mono (by decide)))).trans (kf.mono (by decide))
  have m0 : f.mem = s.mem := fm.trans (dm.trans (kc.2.1.trans (bm.trans ka.2.1)))
  have hc' := hs.of_keepRegs k0 (by decide)
  have o16 : 3072 * (j % 16) + 3072 ≤ 49152 := by have := Nat.mod_lt j (show 16 > 0 by decide); omega
  rw [sd, sc, sb, sa, hT.sym] at fd
  refine WP.mono_syms (selE_ok hc' hen hen' he (by rw [kf.gpr _ (by decide)]; exact d8) fd (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) o16)
    fun i hi => by rw [Offset.add_add]; exact hT.far _ (by omega)) fun g ⟨kg, ug, wg⟩ sg' => ?_
  refine ⟨k0.trans (kg.mono (by decide)), by rw [← m0]; exact ug, by rw [kg.gpr _ (by decide), kf.gpr _ (by decide)]; exact d12,
    by rw [kg.gpr _ (by decide), kf.gpr _ (by decide), kd.gpr _ (by decide), kc.1 _ (by decide), b9, a1, kw4], by rw [sg', sf, sd, sc, sb, sa], fun i hi => ?_⟩
  rw [wg i hi, m0, Offset.add_add]
  congr 3 <;> omega

end

end VG.Proof.Fe48.X86_64.P384.HComb4
