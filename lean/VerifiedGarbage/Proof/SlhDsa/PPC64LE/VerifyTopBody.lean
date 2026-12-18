module

-- separate module: the comparison and the whole body, which the constant-time proof does not need

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopLoop
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopHash
import VerifiedGarbage.Proof.Bignum.ByteDigits
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE, `verify`: the body

The comparison of the last root with `PK.root`, without a branch, and the
epilogue, which restores the return address and the caller's registers
(`tail_ok`); then the body as a whole, for any digest's hash `hD` that
leaves `H_msg` at `oDigest` and keeps `Ctx` (`bodyWith_ok`, which SHA2's
verification reuses), and SHAKE's (`body_ok`), from the entry state:
`BodyPost`, 1 if the root is `PK.root` and 0 if not (`vOk`). Then `verify`
meets `vgK` (`verify_correct`), given the correctness of `forsPk` and
`xmssPk`. As AArch64's (`Proof/SlhDsa/AArch64/VerifyTopBody.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.X25519.PPC64LE (Upd WP.cons wp_li wp_sub wp_xor wp_lsr)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_ld wp_or)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (untouched preserved_split topSaved_nodup topSaved_len)

/-! ## Words and bytes -/

theorem bytes8_eq (m : Mem) (A B : Addr) : bytesAt m A 8 = bytesAt m B 8 ↔ m.readW A 64 = m.readW B 64 := by
  constructor
  · intro h
    apply Proof.Bignum.ByteDigits.eq_of_bytes
    intro j hj
    rw [Blocks.byte_readW64 m A hj, Blocks.byte_readW64 m B hj]
    have := congrArg (fun l : List Byte => l[j]?) h
    simpa [bytesAt, hj] using this
  · intro h
    simp only [bytesAt]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [← Blocks.byte_readW64 m A hj', ← Blocks.byte_readW64 m B hj', h]

theorem bytes_eq_words (m : Mem) (A B : Addr) : ∀ w, bytesAt m A (8 * w) = bytesAt m B (8 * w) ↔
    ∀ i < w, m.readW (A + BitVec.ofNat 64 (8 * i)) 64 = m.readW (B + BitVec.ofNat 64 (8 * i)) 64
  | 0 => by simp [bytesAt]
  | w + 1 => by
    rw [show 8 * (w + 1) = 8 * w + 8 by omega, KeyGen.bytesAt_add', KeyGen.bytesAt_add']
    have iff : bytesAt m A (8 * w) ++ bytesAt m (A + BitVec.ofNat 64 (8 * w)) 8 =
        bytesAt m B (8 * w) ++ bytesAt m (B + BitVec.ofNat 64 (8 * w)) 8 ↔
        bytesAt m A (8 * w) = bytesAt m B (8 * w) ∧
          bytesAt m (A + BitVec.ofNat 64 (8 * w)) 8 = bytesAt m (B + BitVec.ofNat 64 (8 * w)) 8 :=
      ⟨fun h => List.append_inj h (by rw [bytesAt_len, bytesAt_len]), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    rw [iff, bytes_eq_words m A B w, bytes8_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h w (by omega)⟩

theorem nz_bit (x : BitVec 64) : ((0 - x) ||| x) >>> 63 = if x = 0 then 0 else 1 := by
  by_cases h : x = 0
  · subst h; rfl
  · simp only [h, ↓reduceIte]
    obtain hx : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    have hlt := x.isLt
    obtain hneg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [BitVec.toNat_sub, show (0 : BitVec 64).toNat = 0 from rfl]; omega
    obtain h1 : 2 ^ 63 ≤ ((0 - x) ||| x).toNat := by
      rw [BitVec.toNat_or]
      rcases Nat.lt_or_ge x.toNat (2 ^ 63) with h2 | h2
      · exact Nat.le_trans (by omega) (Nat.left_le_or (m := x.toNat))
      · exact Nat.le_trans h2 Nat.right_le_or
    obtain h2 := ((0 - x) ||| x).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : BitVec 64).toNat = 1 from rfl]
    omega

theorem or_xor_zero (a b c : BitVec 64) : (a ||| (b ^^^ c)) = 0 ↔ a = 0 ∧ b = c := by
  rw [← BitVec.xor_eq_zero_iff (x := b)]
  exact BitVec.or_eq_zero_iff

/-! ## The comparison and the epilogue -/

/-- After `w` words of the comparison. -/
def CI (S : Addr) (t : State) (w : Nat) (u : State) : Prop :=
  Only [.r9, .r10, .r11] t u ∧ u.lr = t.lr ∧ (u.gpr .r9 = 0 ↔
    ∀ i < w, t.mem.readW (at' S Layout.oMsg + BitVec.ofNat 64 (8 * i)) 64 =
      t.mem.readW (at' S Layout.oPkRoot + BitVec.ofNat 64 (8 * i)) 64)

/-- `ld t, off(n)`, the link register kept. -/
theorem wp_ldL {is : List Instr} {s : State} {Q : State → Prop} {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0)
    (ho : off < 2 ^ 15 ∧ off % 4 = 0) (ha : s.gpr n + BitVec.ofNat 64 off = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' t (s.mem.readW a 64) → s'.lr = s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  subst ha
  exact WP.cons (exec_load_d hn ho hin) (k _ (Upd.write _ _ _) rfl)

/-- An instruction that writes `d` with `v` and keeps the link register. -/
theorem wp_updL {is : List Instr} {s : State} {Q : State → Prop} {i : Instr} {d : Reg} {v : BitVec 64}
    (h : exec i s = some (s.write d v))
    (k : ∀ s', Upd s s' d v → s'.lr = s.lr → WP isa (.block is) s' Q) : WP isa (.block (i :: is)) s Q :=
  WP.cons h (k _ (Upd.write _ _ _) rfl)

theorem cmp_ok {p : Params} (hz : Sz p) {σ t : State} (hK : VG p σ) (hc : Ctx p σ t) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ u, Only [.r9, .r10, .r11] t u → u.lr = t.lr →
      u.gpr .r9 = (if bytesAt t.mem (at' (σ.gpr .r10) Layout.oMsg) p.n =
        bytesAt t.mem (at' (σ.gpr .r10) Layout.oPkRoot) p.n then 1 else 0) → WP isa (.block is) u Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.compareRoot p ++ is)) t Q := by
  have hn := hz.n32
  have h8 := hz.n8
  have hw : (⟨σ.gpr .r10, scratchLen⟩ : Region) ∈ t.rd ++ t.wr := by
    rw [hc.wr, hK.wr]; exact List.mem_append_right _ (by simp)
  unfold Impl.SlhDsa.PPC64LE.Verify.compareRoot
  simp only [List.cons_append, List.append_assoc]
  refine wp_updL (exec_li (by decide)) fun t₀ u₀ l₀ => ?_
  refine Top.wp_rangeFlatMap (P := CI (σ.gpr .r10) t) (p.n / 8)
    ⟨(Only.ofUpd u₀).mono (by decide), l₀, by rw [u₀.gpr]; exact ⟨fun _ _ h => absurd h (by omega), fun _ => rfl⟩⟩
    (fun w hw' u is' ⟨hu, lu, hz9⟩ k' => ?_) fun u ⟨hu, lu, hz9⟩ => ?_
  · have hin : ∀ {o : Nat}, o + 8 ≤ scratchLen → InRegions (u.rd ++ u.wr) (σ.gpr .r10 + BitVec.ofNat 64 o) 8 :=
      fun h => by rw [hu.rd, hu.wr]; exact ⟨_, hw, Offset.contains_base _ h (by simp only [scratchLen] at h; omega)⟩
    have h19 : u.gpr .r19 = σ.gpr .r10 := by rw [hu.get .r19 (by decide), hc.r19]
    simp only [List.cons_append, List.nil_append]
    refine wp_ldL (a := at' (σ.gpr .r10) (Layout.oMsg + 8 * w)) (by decide)
      ⟨by simp only [Layout.oMsg]; omega, by simp only [Layout.oMsg]; omega⟩ (by rw [h19])
      (hin (by simp only [Layout.oMsg, scratchLen]; omega)) fun u₁ o₁ l₁ => ?_
    refine wp_ldL (a := at' (σ.gpr .r10) (Layout.oPkRoot + 8 * w)) (by decide)
      ⟨by simp only [Layout.oPkRoot, Layout.oKeys]; omega, by simp only [Layout.oPkRoot, Layout.oKeys]; omega⟩
      (by rw [o₁.other _ (by decide), h19])
      (by rw [o₁.rd, o₁.wr]; exact hin (by simp only [Layout.oPkRoot, Layout.oKeys, scratchLen]; omega))
      fun u₂ o₂ l₂ => wp_updL exec_logic fun u₃ o₃ l₃ => wp_updL exec_logic fun u₄ o₄ l₄ => k' u₄ ⟨?_, ?_, ?_⟩
    · exact hu.trans ((((Only.ofUpd o₁).mono (by decide)).trans ((Only.ofUpd o₂).mono (by decide))).trans
        (((Only.ofUpd o₃).mono (by decide)).trans ((Only.ofUpd o₄).mono (by decide))))
    · rw [l₄, l₃, l₂, l₁, lu]
    · rw [o₄.gpr, o₃.other _ (by decide), o₂.other _ (by decide), o₁.other _ (by decide), o₃.gpr,
        o₂.other _ (by decide), o₁.gpr, o₂.gpr, o₁.mem, hu.mem]
      rw [or_xor_zero, hz9]
      simp only [at']
      rw [← KeyGen.addr_add, ← KeyGen.addr_add]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h1 i hi
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (by omega), h w (by omega)⟩
  · refine wp_updL (exec_li (by decide)) fun u₁ o₁ l₁ => wp_updL exec_sub fun u₂ o₂ l₂ =>
      wp_updL exec_logic fun u₃ o₃ l₃ => wp_updL (exec_lsr_d (by decide)) fun u₄ o₄ l₄ =>
      wp_updL (exec_li (by decide)) fun u₅ o₅ l₅ => wp_updL exec_sub fun u₆ o₆ l₆ => k u₆ ?_ ?_ ?_
    · exact hu.trans ((((((Only.ofUpd o₁).mono (by decide)).trans ((Only.ofUpd o₂).mono (by decide))).trans
        ((Only.ofUpd o₃).mono (by decide))).trans ((Only.ofUpd o₄).mono (by decide))).trans
        (((Only.ofUpd o₅).mono (by decide)).trans ((Only.ofUpd o₆).mono (by decide))))
    · rw [l₆, l₅, l₄, l₃, l₂, l₁, lu]
    · have e8 : 8 * (p.n / 8) = p.n := by omega
      have hw' := bytes_eq_words t.mem (at' (σ.gpr .r10) Layout.oMsg) (at' (σ.gpr .r10) Layout.oPkRoot) (p.n / 8)
      rw [e8] at hw'
      rw [o₆.gpr, o₅.gpr, o₅.other _ (by decide), o₄.gpr, o₃.gpr, o₂.gpr, o₂.other _ (by decide), o₁.gpr,
        o₁.other _ (by decide), show BitVec.ofNat 64 0 = (0 : BitVec 64) from rfl, nz_bit]
      by_cases hb : bytesAt t.mem (at' (σ.gpr .r10) Layout.oMsg) p.n =
          bytesAt t.mem (at' (σ.gpr .r10) Layout.oPkRoot) p.n
      · have h0 : u.gpr .r9 = 0 := hz9.mpr (hw'.mp hb)
        simp only [hb, h0, ↓reduceIte]; rfl
      · have h0 : u.gpr .r9 ≠ 0 := fun h => hb (hw'.mpr (hz9.mp h))
        simp only [hb, h0, ↓reduceIte]; rfl

/-- The comparison and the epilogue: the return address and the caller's
registers back, and the result. -/
theorem tail_ok {p : Params} (hz : Sz p) {σ t : State} (hK : VG p σ) (hc : Ctx p σ t) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.compareRoot p ++
      Impl.SlhDsa.PPC64LE.restoreRegsAt Layout.oTop Impl.SlhDsa.PPC64LE.Shake.topSaved ++
      [Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r9])) t fun w =>
      abiPreserved σ w ∧ w.gpr .r3 = (if bytesAt t.mem (at' (σ.gpr .r10) Layout.oMsg) p.n =
        bytesAt t.mem (at' (σ.gpr .r10) Layout.oPkRoot) p.n then 1 else 0) := by
  have hw : (⟨σ.gpr .r10, scratchLen⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  rw [List.append_assoc]
  refine cmp_ok hz hK hc fun u o _ e => ?_
  refine restoreRegsAt_ok topSaved_nodup ⟨by decide, by decide⟩
    (by rw [o.get .r19 (by decide), hc.r19, o.rd, o.wr]; exact KeyGen.in_scr' hw (by decide)) fun u' o' l' v => ?_
  refine wp_updL (exec_addi (by decide) (by decide)) fun w u'' l'' => WP.block_nil
    ⟨⟨fun r hr => ?_, by rw [u''.sp, o'.sp, o.sp, hc.sp], ?_⟩, ?_⟩
  · rw [u''.other r (by revert r hr; decide)]
    rcases preserved_split r hr with h | hu
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      rw [v i hi, o.get .r19 (by decide), hc.r19, o.mem, hc.saved i (by rw [topSaved_len] at hi; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    · rw [o'.get r (by revert r hu; decide), o.get r (by revert r hu; decide), hc.cs r hu]
  · rw [l'', l', o.get .r19 (by decide), hc.r19, o.mem, topSaved_len]
    exact hc.lr
  · rw [u''.gpr, BitVec.add_zero, o'.get .r9 (by decide), e]

/-! ## The body -/

theorem verifyBodyWith_eq (p : Params) (f : Impl.SlhDsa.PPC64LE.Shake.Fns) (g : Impl.SlhDsa.PPC64LE.Verify.VFns)
    (hD : Prog isa) :
    Impl.SlhDsa.PPC64LE.Verify.verifyBodyWith p f g hD =
      .seq (.block (proCode p)) (.seq hD (.seq f.prep
          (.seq (.block (fblock p))
            (.seq (.call g.forsPkName (Impl.SlhDsa.PPC64LE.Verify.forsPk p f))
              (.seq (.block (([.li .r21 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r20 .r24 (p.n + p.forsSigLen)))
                (.seq (.loop (Impl.SlhDsa.PPC64LE.Verify.layerBody p f g) (.nonzero .d .r9))
                  (.block (Impl.SlhDsa.PPC64LE.Verify.compareRoot p ++
                    Impl.SlhDsa.PPC64LE.restoreRegsAt Layout.oTop Impl.SlhDsa.PPC64LE.Shake.topSaved ++
                    [Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r9])))))))) := by
  simp only [Impl.SlhDsa.PPC64LE.Verify.verifyBodyWith, proCode, fblock, List.append_assoc, List.cons_append,
    List.nil_append]

/-- The body of `verify` with the digest's hash `hD`, given the correctness
of `forsPk` and `xmssPk`. -/
theorem bodyWith_ok {p : Params} (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) (hprep : TreeBase.PrepOk p f.prep)
    {σ s : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen) (hs : Only [.r11, .r12] σ s)
    (hlr : s.lr = σ.lr) {hD : Prog isa}
    (hDok : ∀ t, Ctx p σ t → HRegs σ t →
      WP isa hD t fun t' => Ctx p σ t' ∧ bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.verifyBodyWith p f g hD) s (BodyPost p σ) := by
  have hz := Sz.of_vpar hp
  rw [verifyBodyWith_eq]
  refine WP.seq (WP.mono (pro_ok hz hK hs hlr) fun t₁ ⟨c₁, r₁⟩ => ?_)
  refine WP.seq (WP.mono (hDok t₁ c₁ r₁) fun t₂ ⟨c₂, D₂⟩ => ?_)
  refine WP.seq (WP.mono (prep_step hz.n32 hprep hK c₂ D₂ hp.m64) fun t₃ ⟨c₃, D₃, T₃⟩ => ?_)
  refine WP.seq (WP.mono (fblock_ok hp hK c₃ D₃ T₃) fun u hu => ?_)
  refine WP.seq (WP.mono (fors_ok hp hfp hfn g.forsPkName hK hsl hu) fun s' hs' => ?_)
  refine WP.seq (WP.mono (init_wp hp hK hs') fun w hw => ?_)
  refine WP.seq (WP.mono (loop_ok hp hxp hxn g hK hsl hw) fun t₄ h₄ => ?_)
  refine WP.mono (tail_ok hz hK h₄.ctx) fun w ⟨habi, hret⟩ => ⟨habi, ?_⟩
  have hk1 := h₄.ctx.keys 1 (by decide)
  simp only [Nat.mul_one] at hk1
  rw [show Layout.oPkSeed + 32 = Layout.oPkRoot from rfl] at hk1
  rw [hret, h₄.msg, hk1]
  by_cases e : (htV p σ p.d).1 = PKr p σ
  · simp only [vOk, e, beq_self_eq_true, ↓reduceIte]; rfl
  · simp only [vOk, e, ↓reduceIte, beq_iff_eq]; rfl

/-- The body of `verify` (SHAKE), given the correctness of `forsPk` and `xmssPk`. -/
theorem body_ok {p : Params} (hp : VPar p) (hsh : p.family = .shake) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) (hpr : f.prep = .block [])
    {σ s : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen) (hs : Only [.r11, .r12] σ s)
    (hlr : s.lr = σ.lr) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.verifyBody p f g) s (BodyPost p σ) :=
  bodyWith_ok hp hfp hfn hxp hxn g (by rw [hpr]; exact TreeBase.prepOk_shake hsh) hK hsl hs hlr
    fun _ c r => hash_ok (Sz.of_vpar hp) hsh hp.m64 hK hsl c r

/-- `verify` meets `vgK`, given the correctness of `forsPk` and `xmssPk`. -/
theorem verify_correct {p : Params} (hp : VPar p) (hsh : p.family = .shake) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) (hpr : f.prep = .block []) :
    ∀ s, (vgK p).pre s → ∃ t s', Exec isa (Impl.SlhDsa.PPC64LE.Verify.verify p f g) s t s' ∧
      abiPreserved s s' ∧ (vgK p).post s s' := fun _ h => by
  obtain ⟨t, s', e, hq⟩ := verifyWith_wp hp
    (fun σ s hK _ h9 hs hl => body_ok hp hsh hfp hfn hxp hxn g hpr hK h9 hs hl) h
  exact ⟨t, s', e, hq.1, hq.2⟩

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
