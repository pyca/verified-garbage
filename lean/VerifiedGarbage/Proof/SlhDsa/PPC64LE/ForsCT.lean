module

-- separate module: `forsSign`'s frames, a state of its precondition, and `T_k` of the roots in two runs

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsCTLeaf
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsSubH
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE: `forsSign`'s frames, its precondition, and `T_k` in two runs

Its code makes no frames, if its `thash4` makes none (`fors_noFrames`); a
state satisfies its precondition (`forsSat_pre`); `T_k` of the roots and the
epilogue, in two runs (`pk_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Fors

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.PPC64LE.TreeBase

variable {p : Params}

/-! ## Frames -/

/-- `forsSign` makes no frames, if its `thash4` makes none. -/
theorem fors_noFrames (L : Layout) (a k : Nat) (t4name ln : String) {t4 : Prog isa} (h : t4.noFrames = true) :
    (Impl.SlhDsa.PPC64LE.Fors.forsSign L a k t4name ln t4).noFrames = true := by
  simp only [Impl.SlhDsa.PPC64LE.Fors.forsSign, Impl.SlhDsa.PPC64LE.Fors.treeBody,
    Impl.SlhDsa.PPC64LE.Fors.subtreeBody, Impl.SlhDsa.PPC64LE.Fors.leafBody,
    Impl.SlhDsa.PPC64LE.Fors.subtreeHeights, Impl.SlhDsa.PPC64LE.Fors.topHeights,
    Impl.SlhDsa.PPC64LE.Fors.pkFors, Impl.SlhDsa.PPC64LE.thashCall]
  split <;> simp [Code.noFrames, h, levels_nf L t4name h]

/-! ## A state satisfying the precondition -/

def fS : Addr := BitVec.ofNat 64 0x100000
def fSig : Addr := BitVec.ofNat 64 0x200000

/-- A state of the precondition: `scratch` and the signature apart, memory zero. -/
def forsSat (p : Params) : State where
  gpr r := match r with
    | .r3 => fS | .r4 => fSig | _ => 0
  lr := 0
  sp := BitVec.ofNat 64 0x80000
  mem := fun _ => 0
  rd := []
  wr := [⟨fS, scratchLen⟩, ⟨fSig, p.forsSigLen⟩]

theorem bytes_zeroF (a : Addr) (n : Nat) : bytesAt (fun _ => 0) a n = List.replicate n 0 := by
  simp [bytesAt, List.map_const']

theorem forsSat_pre (hz : Sz p) (hA : As p) : (forsContract p).pre (forsSat p) := by
  have hn32 := hz.n32
  obtain ⟨-, -, ha, -, hk, -, -⟩ := hA.facts
  have hSL : p.forsSigLen ≤ 35 * 15 * 32 := by
    simp only [Params.forsSigLen]
    exact Nat.mul_le_mul (Nat.mul_le_mul hk (by omega)) hn32
  have eS : fS.toNat = 0x100000 := rfl
  have eG : fSig.toNat = 0x200000 := rfl
  have eB : (below (BitVec.ofNat 64 0x80000) t4Stack).base.toNat = 0x80000 := by
    show (BitVec.ofNat 64 0x80000 - BitVec.ofNat 64 0 : Addr).toNat = _; decide
  refine ⟨⟨rfl, rfl, by show fS.toNat + scratchLen ≤ 2 ^ 64; rw [eS]; decide,
    by show fSig.toNat + p.forsSigLen ≤ 2 ^ 64; rw [eG]; omega, ?_,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    by show t4Stack ≤ (BitVec.ofNat 64 0x80000 : Addr).toNat; decide,
    Offset.disjoint_of_le (r₁ := below (BitVec.ofNat 64 0x80000) t4Stack) (r₂ := ⟨fS, scratchLen⟩)
      (by show _ + 0 ≤ fS.toNat; rw [eB, eS]; decide)
      (by show fS.toNat + scratchLen ≤ 2 ^ 64; rw [eS]; decide),
    Offset.disjoint_of_le (r₁ := below (BitVec.ofNat 64 0x80000) t4Stack) (r₂ := ⟨fSig, p.forsSigLen⟩)
      (by show _ + 0 ≤ fSig.toNat; rw [eB, eG]; decide)
      (by show fSig.toNat + p.forsSigLen ≤ 2 ^ 64; rw [eG]; omega),
    fun _ h => absurd h List.not_mem_nil⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, fun k _ => bytes_zeroF _ _, fun k _ => bytes_zeroF _ _,
      fun k _ => bytes_zeroF _ _, fun k _ => bytes_zeroF _ _⟩, by show (0 : BitVec 64).toNat < 2 ^ 32; decide⟩
  exact (Offset.disjoint_of_le (r₁ := ⟨fS, Layout.oSigTmp⟩) (r₂ := ⟨fSig, p.forsSigLen⟩)
    (by show fS.toNat + Layout.oSigTmp ≤ fSig.toNat; rw [eS, eG]; decide)
    (by show fSig.toNat + p.forsSigLen ≤ 2 ^ 64; rw [eG]; omega)).symm

/-! ## `T_k` of the roots, and the epilogue -/

/-- What `pkFors` needs. -/
structure PkPre (S : Addr) (sp₀ : BitVec 64) (t : State) : Prop where
  r19 : t.gpr .r19 = S
  kp : (t.gpr .r20).toNat < 2 ^ 32
  scr : (⟨S, 65536⟩ : Region) ∈ t.wr
  fit : S.toNat + 65536 ≤ 2 ^ 64
  sp : t.sp = sp₀
  sp_le : t4Stack ≤ sp₀.toNat
  stk : (below sp₀ t4Stack).Disjoint ⟨S, 65536⟩

theorem pkB_ok (hA : As p) : p.k * p.n + p.n + 32 ≤ Layout.strideB ∧ 0 < p.k := by
  rcases hA with ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ | ⟨hn, -, hk⟩ <;>
    rw [hn, hk] <;> decide

theorem PkPre.fields (hz : Sz p) {S : Addr} {sp : BitVec 64} {t : State} (h : PkPre S sp t) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0)) t
      (PkPre S sp) := by
  rw [← List.append_nil (_ ++ Impl.SlhDsa.PPC64LE.setField _ _ 0)]
  exact pkFields_ok hz.n32 h.r19 h.kp h.scr fun t₁ k₁ _ _ => WP.block_nil
    ⟨by rw [k₁.get .r19, h.r19], by rw [k₁.get .r20]; exact h.kp, by rw [k₁.wr]; exact h.scr, h.fit,
      by rw [k₁.sp, h.sp], h.sp_le, h.stk⟩

/-- `pkFors` and the epilogue, in two runs with `scratch` in `r19` and the
same stack pointer. -/
theorem pk_ct (hz : Sz p) (hA : As p) (T : Thash4Impl p.family p.n) (name : String) {S : Addr} {sp : BitVec 64} :
    RelCT isa (fun a b => PkPre S sp a ∧ PkPre S sp b)
      (.seq (Impl.SlhDsa.PPC64LE.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code)
        (.block (Impl.SlhDsa.PPC64LE.restoreRegs 2 Impl.SlhDsa.PPC64LE.Fors.saved))) fun _ _ => True := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  obtain ⟨hk, hk0⟩ := pkB_ok hA
  have eSB : Layout.strideB = 2208 := rfl
  have hB : ∀ t, PkPre S sp t → WP isa (Impl.SlhDsa.PPC64LE.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code) t
      fun w => w.gpr .r19 = S ∧ w.sp = sp := fun t ht =>
    pk_ok hz T name hk hk0 ht.r19 ht.kp ht.scr ht.fit (by rw [ht.sp]; exact ht.sp_le) (by rw [ht.sp]; exact ht.stk)
      fun t' _ _ hs g _ _ =>
      ⟨by rw [g .r19 (by decide), ht.r19], by rw [hs, ht.sp]⟩
  refine relSeq (B₁ := fun w => w.gpr .r19 = S ∧ w.sp = sp) (B₂ := fun w => w.gpr .r19 = S ∧ w.sp = sp) ?_ hB hB
    (ct_epi fun a b ⟨ha, hb⟩ => ⟨by rw [ha.2, hb.2], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.1, hb.1]⟩)
  unfold Impl.SlhDsa.PPC64LE.Fors.pkFors
  refine relSeq (B₁ := PkPre S sp) (B₂ := PkPre S sp)
    (ct_pkFields hz hA fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.r19, hb.r19]⟩)
    (fun t ht => ht.fields hz) (fun t ht => ht.fields hz) ?_
  have hw : ∀ t, PkPre S sp t → WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.code Layout.oB
      Layout.strideB (p.n + 32 + p.k * p.n)) t fun w => w.gpr .r19 = S ∧ w.sp = sp := fun t ht =>
    WP.mono (tcall_wp T name ⟨p.n, p.len⟩ rfl hn32 (hlo := hz.fok.lenK) (by decide) (by decide) (by decide) (by omega)
        (by rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod p.n]; simp [hn8]) (by omega) (by omega) ht.r19 ht.scr ht.fit
        (by rw [ht.sp]; exact ht.sp_le) (by rw [ht.sp]; exact ht.stk))
      fun w ⟨hs, _, g⟩ => ⟨by rw [g .r19 (by decide), ht.r19], by rw [hs, ht.sp]⟩
  refine relSeq (B₁ := fun w => w.gpr .r19 = S ∧ w.sp = sp) (B₂ := fun w => w.gpr .r19 = S ∧ w.sp = sp)
    ?_ hw hw (ct_pkCopy hz hA fun a b ⟨ha, hb⟩ => ⟨by rw [ha.2, hb.2], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.1, hb.1]⟩)
  by_cases hS : ∃ u, PkPre S sp u
  · obtain ⟨u₀, hu₀⟩ := hS
    exact tcall_ct T name ⟨p.n, p.len⟩ rfl hn32 (hlo := hz.fok.lenK) (fun h => ct_argsB hz hA h) (by decide)
      (by decide) (by decide) (by omega) (by rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod p.n]; simp [hn8]) (by omega)
      (by omega) hu₀.fit
      (fun a h => ⟨h.r19, h.scr⟩) (fun b h => ⟨h.r19, h.scr⟩) (fun a b h h' => by rw [h.sp, h'.sp])
      (fun a h => ⟨by rw [h.sp]; exact h.sp_le, by rw [h.sp]; exact h.stk⟩)
      (fun b h => ⟨by rw [h.sp]; exact h.sp_le, by rw [h.sp]; exact h.stk⟩)
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hS ⟨a, h⟩

end VG.Proof.SlhDsa.PPC64LE.Fors
