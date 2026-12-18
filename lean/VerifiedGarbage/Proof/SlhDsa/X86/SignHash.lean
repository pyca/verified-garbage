module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignSponge
public import VerifiedGarbage.Proof.SlhDsa.X86.SignPro
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.SlhDsa.Lemmas
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: the two hashes of the message (`R` and the digest), the longest proof of signing, built apart from the tree's

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: `R` and the digest

Untrusted: everything here is checked by Lean. `hashM' xs dst len`: from
the zeroed state, the `n`-byte strings `xs`, then the formatted message
`M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (`Mp`), absorbed one after the other, each from
the position the one before returned, which is public, as the lengths are;
padded, and `len` bytes squeezed to `dst`. `R = PRF_msg(SK.prf, addrnd, M′)`
to the signature's first `n` bytes (`hashR_piece`), and the digest
`H_msg(R, PK.seed, PK.root, M′)` to `oDigest` (`hashD_piece`), for SHAKE's
parameter sets (`Rv` and `Dv` are the specification's, of every family:
`Rv_shake`, `Dv_shake`). A fact `K` that writes to the sponge's regions and
the output keep, holds throughout.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt stateAt Repr)
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR Within)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (Arg kabs kpad ksqz zeroState hashM' aCtx aCtxLen aMsg aLen aRnd aSig oHdr)

section
variable (s₀ : State)

/-- The context string, the message, and the formatted message. -/
abbrev ctxB : List Byte := bytesAt s₀.mem ((arg s₀ 3).setWidth 64) (arg s₀ 4).toNat
abbrev msgB : List Byte := bytesAt s₀.mem ((arg s₀ 1).setWidth 64) (arg s₀ 2).toNat
abbrev Mp : List Byte := hdrB s₀ ++ ctxB s₀ ++ msgB s₀

end

section
variable {p : Params} {stack : Nat}

theorem ofNat_toNat32' {x : BitVec 32} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 32 n := by
  subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

/-- Bytes apart from `scratch`, the stack and the signature are as on entry. -/
theorem Ctx.ext {s₀ t : State} (hc : Ctx p stack s₀ t) (he : Ent p stack s₀) {a : Addr} {n : Nat}
    (hS : (SC s₀).Disjoint ⟨a, n⟩) (hK : (sStk s₀ stack).Disjoint ⟨a, n⟩) (hG : (SIG p s₀).Disjoint ⟨a, n⟩)
    (hn : n ≤ 2 ^ 64) : bytesAt t.mem a n = bytesAt s₀.mem a n := by
  rw [bytesAt_frame hc.fr (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hS.symm
    · exact (hK.sub_left he.stk_sub).symm
    · exact hG.symm) hn]
  exact p0_bytes he hK hn

/-- An argument of the function, as a call's argument. -/
theorem Ctx.argM {s₀ t : State} (hc : Ctx p stack s₀ t) {i : Nat} (hi : i < 8) :
    argVal t (.mem (Impl.SlhDsa.X86.argAt i)) = arg s₀ i := hc.argV hi

/-- The writes of the sponge's calls. -/
abbrev HF (s₀ : State) (O : Addr) (l : Nat) : List Region :=
  [⟨ST s₀, 200⟩, ⟨KS s₀, 640⟩, below (E1 s₀) 40, ⟨O, l⟩]

theorem hf_sub3 {s₀ : State} {O : Addr} {l : Nat} :
    ∀ r ∈ [⟨ST s₀, 200⟩, ⟨KS s₀, 640⟩, below (E1 s₀) 40], ∃ R ∈ HF s₀ O l, Region.Sub r R :=
  fun r hr => ⟨r, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h)), fun _ h => h⟩

/-- The state while hashing: `Ctx`, `K`, and the message so far. -/
abbrev HA (K : State → State → Prop) (P : State → List Byte) (s₀ s : State) : Prop :=
  Ctx p stack s₀ s ∧ K s₀ s ∧ Repr s.mem (ST s₀) 136 (P s₀)

section
variable {K : State → State → Prop} {O : State → Addr} {l : Nat}
  (hK : ∀ s₀ s s', Ent p stack s₀ → K s₀ s → Ctx p stack s₀ s' → Frame (HF s₀ (O s₀) l) s.mem s'.mem → K s₀ s')
include hK

/-- An absorb of `nl s₀` bytes at `dp s₀`, at the position `q s₀`, after the
message `P s₀` of length `q s₀`. -/
theorem absorb1_piece {A : State → State → Prop} (hn : p.n ≤ 32) (src len pos : Arg) (P : State → List Byte)
    (dp : State → BitVec 32) (nl q : State → Nat) (V : State → List Byte)
    (hA : ∀ s₀ s, Ent p stack s₀ → A s₀ s → HA (p := p) (stack := stack) K P s₀ s)
    (hok : argsOk (absArgs src len pos) = true)
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs (absArgs src len pos)))
      (.block [] 1024)).isSome = true)
    (hv : ∀ s₀ s, Ent p stack s₀ → A s₀ s → argVal s src = dp s₀ ∧
      argVal s len = BitVec.ofNat 32 (nl s₀) ∧ argVal s pos = BitVec.ofNat 32 (q s₀))
    (hdn : ∀ s₀ s₀', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → dp s₀ = dp s₀' ∧ nl s₀ = nl s₀' ∧
      q s₀ = q s₀')
    (hb : ∀ s₀, Ent p stack s₀ → q s₀ < 136 ∧ nl s₀ < 2 ^ 32 ∧ (dp s₀).toNat + nl s₀ ≤ 2 ^ 32 ∧
      Within ⟨(dp s₀).setWidth 64, nl s₀⟩ (s₀.rd ++ frameR s₀ :: s₀.wr) ∧
      Region.Disjoint ⟨(dp s₀).setWidth 64, nl s₀⟩ ⟨ST s₀, 200⟩ ∧
      Region.Disjoint ⟨(dp s₀).setWidth 64, nl s₀⟩ ⟨KS s₀, 640⟩ ∧
      (STK stack s₀).Disjoint ⟨(dp s₀).setWidth 64, nl s₀⟩)
    (hP : ∀ s₀, Ent p stack s₀ → (P s₀).length % 136 = q s₀)
    (hV : ∀ s₀ s, Ent p stack s₀ → HA (p := p) (stack := stack) K P s₀ s →
      bytesAt s.mem ((dp s₀).setWidth 64) (nl s₀) = V s₀) :
    Piece (Ent p stack) (SPub p) A
      (fun s₀ s => HA (p := p) (stack := stack) K (fun s₀ => P s₀ ++ V s₀) s₀ s ∧
        (s.gpr .eax).toNat = (q s₀ + nl s₀) % 136) (kabs src len pos) :=
  kabs_piece hn src len pos dp nl q hok tt (fun s₀ s h₀ h => (hA s₀ s h₀ h).1) hv hdn hb
    fun s₀ s s' h₀ h hc' fr hR he => by
      obtain h := hA s₀ s h₀ h
      exact ⟨⟨hc', hK s₀ s s' h₀ h.2.1 hc' (fr.sub hf_sub3),
        by show Repr _ _ _ (P s₀ ++ V s₀); rw [← hV s₀ s h₀ h]; exact hR _ h.2.2 (hP s₀ h₀).symm⟩, he⟩

/-- The two bytes, the context string and the message, the padding and the
squeeze, after the message `P s₀` of `p.n * k` bytes. -/
theorem tail_piece (hn : p.n ≤ 32) (k : Nat) (hk : p.n * k + 2 < 136) (P : State → List Byte)
    (hPl : ∀ s₀, Ent p stack s₀ → (P s₀).length = p.n * k) (dst : Arg) (hlen : l < 2 ^ 32)
    (op : State → BitVec 32) (hO : ∀ s₀, (op s₀).setWidth 64 = O s₀)
    (ttH : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.scr oHdr) (.imm 2) (.imm (p.n * k))))) (.block [] 1024)).isSome = true)
    (hokD : argsOk (sqzArgs dst l) = true)
    (ttD : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs (sqzArgs dst l)))
      (.block [] 1024)).isSome = true)
    (hvD : ∀ s₀ s, Ent p stack s₀ → Ctx p stack s₀ s → argVal s dst = op s₀)
    (hdnD : ∀ s₀ s₀', Ent p stack s₀ → Ent p stack s₀' → SPub p s₀ s₀' → op s₀ = op s₀')
    (hbD : ∀ s₀, Ent p stack s₀ → (op s₀).toNat + l ≤ 2 ^ 32 ∧
      Within ⟨(op s₀).setWidth 64, l⟩ (frameR s₀ :: s₀.wr) ∧ Free p stack s₀ ⟨(op s₀).setWidth 64, l⟩ ∧
      Region.Disjoint ⟨ST s₀, 200⟩ ⟨(op s₀).setWidth 64, l⟩ ∧
      Region.Disjoint ⟨(op s₀).setWidth 64, l⟩ ⟨KS s₀, 640⟩ ∧
      (STK stack s₀).Disjoint ⟨(op s₀).setWidth 64, l⟩) :
    Piece (Ent p stack) (SPub p) (HA (p := p) (stack := stack) K P)
      (fun s₀ s => Ctx p stack s₀ s ∧ K s₀ s ∧
        bytesAt s.mem (O s₀) l = Spec.Sha3.shake256 (P s₀ ++ Mp s₀) l)
      (.seq (kabs (.scr oHdr) (.imm 2) (.imm (p.n * k)))
        (.seq (kabs (.mem aCtx) (.mem aCtxLen) .ret)
          (.seq (kabs (.mem aMsg) (.mem aLen) .ret) (.seq (kpad .ret) (ksqz dst l))))) := by
  have hs : scrLen = 65536 := rfl
  have hH : oHdr = 2808 := rfl
  have : Layout.oStream = 30560 := rfl
  have : Impl.SlhDsa.X86.Shake.oKs = 32160 := rfl
  -- `0 ‖ ctx_len`
  refine Piece.seq (absorb1_piece hK hn (.scr oHdr) (.imm 2) (.imm (p.n * k)) P
    (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 oHdr) (fun _ => 2) (fun _ => p.n * k) hdrB (fun _ _ _ h => h) rfl ttH
    (fun s₀ s h₀ h => ⟨by simp only [argVal, h.1.ebx], rfl, rfl⟩) (fun s₀ s₀' h₀ h₀' hq => ⟨by
      simp only [hq.args 7 (by decide)], rfl, rfl⟩) (fun s₀ h₀ => ?_) (fun s₀ h₀ => by
      rw [hPl s₀ h₀]; exact Nat.mod_eq_of_lt (by omega_arith))
    (fun s₀ s h₀ h => by rw [scr_ea h₀ (by omega_arith)]; exact h.1.hdr)) ?_
  · refine ⟨by omega_arith, by decide, by rw [scr_toNat h₀ (by omega_arith)]; have := h₀.nScr; omega_arith,
      ?_, ?_, ?_, ?_⟩ <;> rw [scr_ea h₀ (by omega_arith)]
    · exact ⟨SC s₀, List.mem_append_right _ (by rw [h₀.pre.wr]; simp), oHdr, rfl, by show oHdr + 2 ≤ scrLen; omega_arith⟩
    · exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by decide)
    · exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by decide)
    · exact h₀.stk_sc.sub_right (Ent.scr_sub (by omega_arith))
  -- the context string
  refine Piece.seq (absorb1_piece hK hn (.mem aCtx) (.mem aCtxLen) .ret (fun s₀ => P s₀ ++ hdrB s₀)
    (fun s₀ => arg s₀ 3) (fun s₀ => (arg s₀ 4).toNat) (fun s₀ => (p.n * k + 2) % 136) ctxB (fun _ _ _ h => h.1) rfl rfl
    (fun s₀ s h₀ h => ⟨h.1.1.argM (i := 3) (by decide),
      ((h.1.1.argM (i := 4) (by decide)).trans (ofNat_toNat32' rfl)), ofNat_toNat32' h.2⟩)
    (fun s₀ s₀' h₀ h₀' hq => ⟨hq.args 3 (by decide), by rw [hq.args 4 (by decide)], rfl⟩) (fun s₀ h₀ => ?_)
    (fun s₀ h₀ => by simp only [List.length_append, hPl s₀ h₀, List.length_cons, List.length_nil])
    (fun s₀ s h₀ h => h.1.ext h₀ h₀.pre.ctxScr.symm h₀.pre.kCtx h₀.pre.ctxSig.symm
      (by have := h₀.pre.nCtx; omega_arith))) ?_
  · have := h₀.ctx
    refine ⟨Nat.mod_lt _ (by decide), (arg s₀ 4).isLt, h₀.pre.nCtx,
      ⟨ctxRg s₀, List.mem_append_left _ (by rw [h₀.pre.rd]; simp), 0, by simp, by simp⟩,
      (h₀.pre.ctxScr.sub_right (Ent.scr_sub (by decide))), (h₀.pre.ctxScr.sub_right (Ent.scr_sub (by decide))),
      h₀.pre.kCtx.sub_left h₀.stk_sub⟩
  -- the message
  refine Piece.seq (absorb1_piece hK hn (.mem aMsg) (.mem aLen) .ret (fun s₀ => P s₀ ++ hdrB s₀ ++ ctxB s₀)
    (fun s₀ => arg s₀ 1) (fun s₀ => (arg s₀ 2).toNat) (fun s₀ => ((p.n * k + 2) % 136 + (arg s₀ 4).toNat) % 136)
    msgB (fun _ _ _ h => h.1) rfl rfl
    (fun s₀ s h₀ h => ⟨h.1.1.argM (i := 1) (by decide),
      ((h.1.1.argM (i := 2) (by decide)).trans (ofNat_toNat32' rfl)), ofNat_toNat32' h.2⟩)
    (fun s₀ s₀' h₀ h₀' hq => ⟨hq.args 1 (by decide), by rw [hq.args 2 (by decide)], by rw [hq.args 4 (by decide)]⟩)
    (fun s₀ h₀ => ?_)
    (fun s₀ h₀ => by
      simp only [List.length_append, hPl s₀ h₀, List.length_cons, List.length_nil, Proof.MlKem.bytesAt_length]
      omega_arith)
    (fun s₀ s h₀ h => h.1.ext h₀ h₀.pre.msgScr.symm h₀.pre.kMsg h₀.pre.msgSig.symm
      (by have := h₀.pre.nMsg; omega_arith))) ?_
  · refine ⟨Nat.mod_lt _ (by decide), (arg s₀ 2).isLt, h₀.pre.nMsg,
      ⟨msgRg s₀, List.mem_append_left _ (by rw [h₀.pre.rd]; simp), 0, by simp, by simp⟩,
      (h₀.pre.msgScr.sub_right (Ent.scr_sub (by decide))), (h₀.pre.msgScr.sub_right (Ent.scr_sub (by decide))),
      h₀.pre.kMsg.sub_left h₀.stk_sub⟩
  -- pad
  refine Piece.seq (kpad_piece (B := fun s₀ s => Ctx p stack s₀ s ∧ K s₀ s ∧ stateAt s.mem (ST s₀) =
      Spec.Sha3.absorb 136 (Spec.Sha3.pad 136 Spec.Sha3.shakeSuffix (P s₀ ++ Mp s₀))) hn .ret
    (fun s₀ => (((p.n * k + 2) % 136 + (arg s₀ 4).toNat) % 136 + (arg s₀ 2).toNat) % 136) rfl rfl
    (fun _ _ _ h => h.1.1) (fun s₀ s h₀ h => ofNat_toNat32' h.2)
    (fun s₀ s₀' h₀ h₀' hq => by rw [hq.args 4 (by decide), hq.args 2 (by decide)])
    (fun _ _ => Nat.mod_lt _ (by decide)) fun s₀ s s' h₀ h hc' fr hS => ⟨hc', hK s₀ s s' h₀ h.1.2.1 hc'
      (fr.sub hf_sub3), by
        rw [hS _ h.1.2.2 (by simp only [List.length_append, hPl s₀ h₀, List.length_cons, List.length_nil,
          Proof.MlKem.bytesAt_length]; omega_arith)]
        simp only [Mp, List.append_assoc]⟩) ?_
  -- squeeze
  exact ksqz_piece (B := fun s₀ s => Ctx p stack s₀ s ∧ K s₀ s ∧
      bytesAt s.mem (O s₀) l = Spec.Sha3.shake256 (P s₀ ++ Mp s₀) l) hn dst l op hlen hokD ttD
    (fun _ _ _ h => h.1) (fun s₀ s h₀ h => hvD s₀ s h₀ h.1) hdnD hbD fun s₀ s s' h₀ h hc' fr hm =>
      ⟨hc', hK s₀ s s' h₀ h.2.1 hc' (by rw [← hO s₀]; exact fr), by
        rw [← hO s₀, hm, h.2.2, Proof.MlKem.shake256_eq]⟩

end

end


/-! ## `R` -/

section
variable (p : Params) (s₀ : State)

/-- `addrnd`. -/
abbrev rndB : List Byte := bytesAt s₀.mem ((arg s₀ 5).setWidth 64) p.n

/-- `R = PRF_msg(SK.prf, addrnd, M′)`. -/
abbrev Rv : List Byte := prfMsg p (chunk (SKb p s₀) p.n 1) (rndB p s₀) (Mp s₀)

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`. -/
abbrev Dv : List Byte := hMsg p (Rv p s₀) (chunk (SKb p s₀) p.n 2) (chunk (SKb p s₀) p.n 3) (Mp s₀)

end

/-- `R`, as SHAKE256. -/
theorem Rv_shake {p : Params} (hf : p.family = .shake) (s₀ : State) :
    Rv p s₀ = Spec.Sha3.shake256 (chunk (SKb p s₀) p.n 1 ++ rndB p s₀ ++ Mp s₀) p.n := by
  simp only [Rv, prfMsg, hf]

/-- The digest, as SHAKE256. -/
theorem Dv_shake {p : Params} (hf : p.family = .shake) (s₀ : State) :
    Dv p s₀ = Spec.Sha3.shake256 (Rv p s₀ ++ chunk (SKb p s₀) p.n 2 ++ chunk (SKb p s₀) p.n 3 ++ Mp s₀) p.m := by
  simp only [Dv, hMsg, hf]

theorem hashR_eq (p : Params) :
    hashM' p [.scr Layout.oSkPrf, .mem aRnd] (.mem aSig) p.n =
      .seq (.block zeroState) (.seq (kabs (.scr Layout.oSkPrf) (.imm p.n) (.imm (p.n * 0)))
        (.seq (kabs (.mem aRnd) (.imm p.n) (.imm (p.n * 1)))
          (.seq (kabs (.scr oHdr) (.imm 2) (.imm (p.n * 2)))
            (.seq (kabs (.mem aCtx) (.mem aCtxLen) .ret)
              (.seq (kabs (.mem aMsg) (.mem aLen) .ret) (.seq (kpad .ret) (ksqz (.mem aSig) p.n))))))) := rfl

theorem hashD_eq (p : Params) :
    hashM' p [.mem aSig, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m =
      .seq (.block zeroState) (.seq (kabs (.mem aSig) (.imm p.n) (.imm (p.n * 0)))
        (.seq (kabs (.scr Layout.oPkSeed) (.imm p.n) (.imm (p.n * 1)))
          (.seq (kabs (.scr Layout.oPkRoot) (.imm p.n) (.imm (p.n * 2)))
            (.seq (kabs (.scr oHdr) (.imm 2) (.imm (p.n * 3)))
              (.seq (kabs (.mem aCtx) (.mem aCtxLen) .ret)
                (.seq (kabs (.mem aMsg) (.mem aLen) .ret) (.seq (kpad .ret) (ksqz (.scr Layout.oDigest) p.m)))))))) :=
  rfl

section
variable {p : Params} {stack : Nat}

/-- A key in `scratch`, as a call's data. -/
theorem key_data {s₀ : State} (he : Ent p stack s₀) (hn : p.n ≤ 32) {c : Nat} (hc : c < 4) :
    (arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * c)).toNat + p.n ≤ 2 ^ 32 ∧
      Within ⟨(arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * c)).setWidth 64, p.n⟩ (s₀.rd ++ frameR s₀ :: s₀.wr) ∧
      Region.Disjoint ⟨(arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * c)).setWidth 64, p.n⟩ ⟨ST s₀, 200⟩ ∧
      Region.Disjoint ⟨(arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * c)).setWidth 64, p.n⟩ ⟨KS s₀, 640⟩ ∧
      (STK stack s₀).Disjoint ⟨(arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * c)).setWidth 64, p.n⟩ := by
  have hs : scrLen = 65536 := rfl
  have : Layout.oKeys = 3168 := rfl
  have : Layout.oStream = 30560 := rfl
  have : Impl.SlhDsa.X86.Shake.oKs = 32160 := rfl
  rw [scr_toNat he (by omega_arith), scr_ea he (by omega_arith)]
  exact ⟨by have := he.nScr; omega_arith,
    ⟨SC s₀, List.mem_append_right _ (by rw [he.pre.wr]; simp), Layout.oKeys + 32 * c, rfl,
      by show Layout.oKeys + 32 * c + p.n ≤ scrLen; omega_arith⟩,
    Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith),
    Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith),
    he.stk_sc.sub_right (Ent.scr_sub (by omega_arith))⟩

/-- `R` to the signature's first `n` bytes. -/
theorem hashR_piece (hP : PF p) (hf : p.family = .shake)
    (tt₁ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.scr Layout.oSkPrf) (.imm p.n) (.imm (p.n * 0))))) (.block [] 1024)).isSome = true)
    (tt₂ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.mem aRnd) (.imm p.n) (.imm (p.n * 1))))) (.block [] 1024)).isSome = true)
    (tt₃ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.scr oHdr) (.imm 2) (.imm (p.n * 2))))) (.block [] 1024)).isSome = true)
    (tt₄ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (sqzArgs (.mem aSig) p.n))) (.block [] 1024)).isSome = true) :
    Piece (Ent p stack) (SPub p) (Ctx p stack)
      (fun s₀ s => Ctx p stack s₀ s ∧ bytesAt s.mem (SIGA s₀) p.n = Rv p s₀)
      (hashM' p [.scr Layout.oSkPrf, .mem aRnd] (.mem aSig) p.n) := by
  have hn := hP.n32
  have hsig := hP.sigN
  have hsk : p.skLen = 4 * p.n := rfl
  have hs : scrLen = 65536 := rfl
  have : Layout.oKeys = 3168 := rfl
  have : Layout.oStream = 30560 := rfl
  have : Impl.SlhDsa.X86.Shake.oKs = 32160 := rfl
  have hK : ∀ s₀ s s' : State, Ent p stack s₀ → (fun _ _ => True) s₀ s → Ctx p stack s₀ s' →
      Frame (HF s₀ (SIGA s₀) p.n) s.mem s'.mem → (fun _ _ => True) s₀ s' := fun _ _ _ _ _ _ _ => trivial
  rw [hashR_eq]
  refine Piece.seq (zero_piece (B := HA (p := p) (stack := stack) (fun _ _ => True) fun _ => []) hn
    (fun _ _ _ h => h) fun s₀ s s' h₀ _ hc' _ hz => ⟨hc', trivial, Proof.MlKem.repr_nil hz⟩) ?_
  refine Piece.seq ((absorb1_piece hK hn (.scr Layout.oSkPrf) (.imm p.n) (.imm (p.n * 0)) (fun _ => [])
    (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * 1)) (fun _ => p.n) (fun _ => p.n * 0)
    (fun s₀ => chunk (SKb p s₀) p.n 1) (fun _ _ _ h => h) rfl tt₁
    (fun s₀ s h₀ h => ⟨by simp only [argVal, h.1.ebx]; rfl, rfl, rfl⟩) (fun s₀ s₀' h₀ h₀' hq => ⟨by
      simp only [hq.args 7 (by decide)], rfl, rfl⟩)
    (fun s₀ h₀ => ⟨by omega_arith, by omega_arith, key_data h₀ hn (by decide)⟩) (fun _ _ => by simp)
    (fun s₀ s h₀ h => by rw [scr_ea h₀ (by omega_arith)]; exact h.1.keys 1 (by decide))).mono
      (fun _ _ _ h => h) fun _ _ _ h => h.1) ?_
  refine Piece.seq ((absorb1_piece hK hn (.mem aRnd) (.imm p.n) (.imm (p.n * 1))
    (fun s₀ => [] ++ chunk (SKb p s₀) p.n 1) (fun s₀ => arg s₀ 5) (fun _ => p.n) (fun _ => p.n * 1)
    (fun s₀ => rndB p s₀) (fun _ _ _ h => h) rfl tt₂
    (fun s₀ s h₀ h => ⟨h.1.argM (i := 5) (by decide), rfl, rfl⟩)
    (fun s₀ s₀' h₀ h₀' hq => ⟨hq.args 5 (by decide), rfl, rfl⟩)
    (fun s₀ h₀ => ⟨by omega_arith, by omega_arith, h₀.pre.nRnd,
      ⟨aR s₀ 5 p.n, List.mem_append_left _ (by rw [h₀.pre.rd]; simp), 0, by simp, by simp⟩,
      h₀.pre.rndScr.sub_right (Ent.scr_sub (by decide)), h₀.pre.rndScr.sub_right (Ent.scr_sub (by decide)),
      h₀.pre.kRnd.sub_left h₀.stk_sub⟩)
    (fun s₀ h₀ => by simp only [List.nil_append, chunk, List.length_take, List.length_drop,
      Proof.MlKem.bytesAt_length]; omega_arith)
    (fun s₀ s h₀ h => h.1.ext h₀ h₀.pre.rndScr.symm h₀.pre.kRnd h₀.pre.rndSig.symm (by omega_arith))).mono
      (fun _ _ _ h => h) fun _ _ _ h => h.1) ?_
  refine (tail_piece hK hn 2 (by omega_arith) (fun s₀ => [] ++ chunk (SKb p s₀) p.n 1 ++ rndB p s₀)
    (fun s₀ h₀ => by simp only [List.nil_append, List.length_append, chunk, List.length_take, List.length_drop,
      Proof.MlKem.bytesAt_length]; omega_arith) (.mem aSig) (by omega_arith) (fun s₀ => arg s₀ 6) (fun _ => rfl)
    tt₃ rfl tt₄ (fun s₀ s _ hc => hc.argM (i := 6) (by decide))
    (fun s₀ s₀' _ _ hq => hq.args 6 (by decide)) (fun s₀ h₀ => ?_)).mono (fun _ _ _ h => h)
    fun s₀ s h₀ h => ⟨h.1, by rw [h.2.2, List.nil_append, Rv_shake hf]⟩
  have := h₀.nSig
  refine ⟨by omega_arith, ⟨SIG p s₀, by rw [h₀.pre.wr]; simp, 0, by simp, by simp; omega_arith⟩,
    .inr (.inr (Region.sub_prefix (by omega_arith))), ?_, ?_, ?_⟩
  · exact ((h₀.sig_sc.sub_left (Region.sub_prefix (by omega_arith))).sub_right (Ent.scr_sub (by decide))).symm
  · exact (h₀.sig_sc.sub_left (Region.sub_prefix (by omega_arith))).sub_right (Ent.scr_sub (by decide))
  · exact h₀.stk_sig.sub_right (Region.sub_prefix (by omega_arith))


/-- The digest to `oDigest`, keeping `R`. -/
theorem hashD_piece (hP : PF p) (hf : p.family = .shake)
    (tt₁ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.mem aSig) (.imm p.n) (.imm (p.n * 0))))) (.block [] 1024)).isSome = true)
    (tt₂ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.scr Layout.oPkSeed) (.imm p.n) (.imm (p.n * 1))))) (.block [] 1024)).isSome = true)
    (tt₃ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.scr Layout.oPkRoot) (.imm p.n) (.imm (p.n * 2))))) (.block [] 1024)).isSome = true)
    (tt₄ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (absArgs (.scr oHdr) (.imm 2) (.imm (p.n * 3))))) (.block [] 1024)).isSome = true)
    (tt₅ : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (Impl.SlhDsa.X86.Shake.setArgs
      (sqzArgs (.scr Layout.oDigest) p.m))) (.block [] 1024)).isSome = true) :
    Piece (Ent p stack) (SPub p) (fun s₀ s => Ctx p stack s₀ s ∧ bytesAt s.mem (SIGA s₀) p.n = Rv p s₀)
      (fun s₀ s => Ctx p stack s₀ s ∧ bytesAt s.mem (SIGA s₀) p.n = Rv p s₀ ∧
        bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = Dv p s₀)
      (hashM' p [.mem aSig, .scr Layout.oPkSeed, .scr Layout.oPkRoot] (.scr Layout.oDigest) p.m) := by
  have hn := hP.n32
  have hsig := hP.sigN
  have hm := hP.par.m64
  have hsk : p.skLen = 4 * p.n := rfl
  have hs : scrLen = 65536 := rfl
  have : Layout.oKeys = 3168 := rfl
  have : Layout.oStream = 30560 := rfl
  have : Impl.SlhDsa.X86.Shake.oKs = 32160 := rfl
  have : Layout.oDigest = 30304 := rfl
  have dS : ∀ {s₀ : State}, Ent p stack s₀ → ∀ {o l : Nat}, o + l ≤ scrLen →
      Region.Disjoint ⟨at' (SA s₀) o, l⟩ ⟨SIGA s₀, p.n⟩ := fun h₀ _ _ hl =>
    (h₀.sig_sc.sub_left (Region.sub_prefix (by omega_arith))).symm.sub_left (Ent.scr_sub hl)
  have hK : ∀ s₀ s s' : State, Ent p stack s₀ → (fun s₀ s => bytesAt s.mem (SIGA s₀) p.n = Rv p s₀) s₀ s →
      Ctx p stack s₀ s' → Frame (HF s₀ ((arg s₀ 7 + BitVec.ofNat 32 Layout.oDigest).setWidth 64) p.m) s.mem s'.mem →
      (fun s₀ s => bytesAt s.mem (SIGA s₀) p.n = Rv p s₀) s₀ s' := fun s₀ s s' h₀ hk _ fr => by
    show bytesAt s'.mem (SIGA s₀) p.n = Rv p s₀
    rw [bytesAt_frame fr (fun r hr => ?_) (by omega_arith)]; exact hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (dS h₀ (by omega_arith)).symm
    · exact (dS h₀ (by omega_arith)).symm
    · exact ((h₀.stk_sig.sub_left (kb_stk h₀ (by have := h₀.st; omega_arith))).sub_right
        (Region.sub_prefix (by omega_arith))).symm
    · rw [scr_ea h₀ (by omega_arith)]; exact (dS h₀ (by omega_arith)).symm
  rw [hashD_eq]
  refine Piece.seq (zero_piece (B := HA (p := p) (stack := stack) (fun s₀ s => bytesAt s.mem (SIGA s₀) p.n = Rv p s₀)
      fun _ => []) hn (fun _ _ _ h => h.1) fun s₀ s s' h₀ h hc' fr hz => ⟨hc', by
      show bytesAt s'.mem (SIGA s₀) p.n = Rv p s₀
      rw [bytesAt_frame fr (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact (dS h₀ (by omega_arith)).symm) (by omega_arith)]
      exact h.2, Proof.MlKem.repr_nil hz⟩) ?_
  refine Piece.seq ((absorb1_piece hK hn (.mem aSig) (.imm p.n) (.imm (p.n * 0)) (fun _ => [])
    (fun s₀ => arg s₀ 6) (fun _ => p.n) (fun _ => p.n * 0) (fun s₀ => Rv p s₀) (fun _ _ _ h => h) rfl tt₁
    (fun s₀ s h₀ h => ⟨h.1.argM (i := 6) (by decide), rfl, rfl⟩)
    (fun s₀ s₀' h₀ h₀' hq => ⟨hq.args 6 (by decide), rfl, rfl⟩)
    (fun s₀ h₀ => ⟨by omega_arith, by omega_arith, by have := h₀.nSig; omega_arith,
      ⟨SIG p s₀, List.mem_append_right _ (List.mem_cons_of_mem _ (by rw [h₀.pre.wr]; simp)), 0, by simp,
        by simp; omega_arith⟩, (dS h₀ (by omega_arith)).symm, (dS h₀ (by omega_arith)).symm,
      h₀.stk_sig.sub_right (Region.sub_prefix (by omega_arith))⟩) (fun _ _ => by simp)
    (fun s₀ s h₀ h => h.2.1)).mono (fun _ _ _ h => h) fun _ _ _ h => h.1) ?_
  refine Piece.seq ((absorb1_piece hK hn (.scr Layout.oPkSeed) (.imm p.n) (.imm (p.n * 1))
    (fun s₀ => [] ++ Rv p s₀) (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * 2)) (fun _ => p.n)
    (fun _ => p.n * 1) (fun s₀ => chunk (SKb p s₀) p.n 2) (fun _ _ _ h => h) rfl tt₂
    (fun s₀ s h₀ h => ⟨by simp only [argVal, h.1.ebx]; rfl, rfl, rfl⟩) (fun s₀ s₀' h₀ h₀' hq => ⟨by
      simp only [hq.args 7 (by decide)], rfl, rfl⟩)
    (fun s₀ h₀ => ⟨by omega_arith, by omega_arith, key_data h₀ hn (by decide)⟩)
    (fun _ _ => by simp only [List.nil_append, Rv_shake hf, Proof.SlhDsa.shake256_length]; omega_arith)
    (fun s₀ s h₀ h => by rw [scr_ea h₀ (by omega_arith)]; exact h.1.keys 2 (by decide))).mono
      (fun _ _ _ h => h) fun _ _ _ h => h.1) ?_
  refine Piece.seq ((absorb1_piece hK hn (.scr Layout.oPkRoot) (.imm p.n) (.imm (p.n * 2))
    (fun s₀ => [] ++ Rv p s₀ ++ chunk (SKb p s₀) p.n 2) (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 (Layout.oKeys + 32 * 3))
    (fun _ => p.n) (fun _ => p.n * 2) (fun s₀ => chunk (SKb p s₀) p.n 3) (fun _ _ _ h => h) rfl tt₃
    (fun s₀ s h₀ h => ⟨by simp only [argVal, h.1.ebx]; rfl, rfl, rfl⟩) (fun s₀ s₀' h₀ h₀' hq => ⟨by
      simp only [hq.args 7 (by decide)], rfl, rfl⟩)
    (fun s₀ h₀ => ⟨by omega_arith, by omega_arith, key_data h₀ hn (by decide)⟩)
    (fun _ _ => by
      simp only [List.nil_append, List.length_append, Rv_shake hf, Proof.SlhDsa.shake256_length, chunk, List.length_take,
        List.length_drop, Proof.MlKem.bytesAt_length]
      omega_arith)
    (fun s₀ s h₀ h => by rw [scr_ea h₀ (by omega_arith)]; exact h.1.keys 3 (by decide))).mono
      (fun _ _ _ h => h) fun _ _ _ h => h.1) ?_
  refine (tail_piece hK hn 3 (by omega_arith) (fun s₀ => [] ++ Rv p s₀ ++ chunk (SKb p s₀) p.n 2 ++
      chunk (SKb p s₀) p.n 3)
    (fun s₀ h₀ => by
      simp only [List.nil_append, List.length_append, Rv_shake hf, Proof.SlhDsa.shake256_length, chunk, List.length_take,
        List.length_drop, Proof.MlKem.bytesAt_length]
      omega_arith) (.scr Layout.oDigest) (by omega_arith) (fun s₀ => arg s₀ 7 + BitVec.ofNat 32 Layout.oDigest)
    (fun _ => rfl) tt₄ rfl tt₅ (fun s₀ s _ hc => by simp only [argVal, hc.ebx])
    (fun s₀ s₀' _ _ hq => by simp only [hq.args 7 (by decide)]) (fun s₀ h₀ => ?_)).mono (fun _ _ _ h => h)
    fun s₀ s h₀ h => ⟨h.1, h.2.1, by rw [← scr_ea h₀ (by omega_arith), h.2.2, List.nil_append, Dv_shake hf]⟩
  rw [scr_toNat h₀ (by omega_arith), scr_ea h₀ (by omega_arith)]
  have := h₀.nScr
  exact ⟨by omega_arith, ⟨SC s₀, by rw [h₀.pre.wr]; simp, Layout.oDigest, rfl,
      by show Layout.oDigest + p.m ≤ scrLen; omega_arith⟩,
    free_off hn (freeO_high hn (by decide) (by omega_arith)), Offset.disjoint _ (.inr (by omega_arith))
      (by omega_arith) (by omega_arith), Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith),
    h₀.stk_sc.sub_right (Ent.scr_sub (by omega_arith))⟩

end

end VG.Proof.SlhDsa.X86.Sign
