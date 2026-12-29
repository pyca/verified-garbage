module

-- separate module: SHA2 signing's prologue, a stage of its proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopPro
public import VerifiedGarbage.Proof.SlhDsa.X86_64.KeyGenSha2Pro
public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopHash
public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignTopCalls
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase

/-!
# SLH-DSA (SHA2) on x86-64, `sign`: the frame's prologue

Untrusted: everything here is checked by Lean. From the frame's push
(`Pushed`), SHAKE's prologue with no table (`pro_okT`), which leaves
`Ctx0`; then the block `PK.seed ‖ toByte(0, 48)` and SHA-256's initial hash
value (`midRaw_ok`), and the call of the compression function on them
(`midCall_ok`), which leaves the table of SHA2's `thash4`: `Ctx`
(`pro2_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignTop

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout savedRegs copyWords)
open VG.Impl.SlhDsa.X86_64.Shake (oKgSave kgSave seedLanes stk fHdr fScr fKey)
open VG.Impl.SlhDsa.X86_64.Sha2 (oMid oBlk oCScr midPrep signPro)
open VG.Proof.SlhDsa.X86_64.KeyGenSha2 (h0Byte blkByte midRaw_ok midCall_ok)
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk)

theorem signPro_nm (p : Params) : (signPro p).allInstrs (fun i => !loadsMxcsr i) = true := by
  simp [Code.allInstrs_eq, instrs, signPro, Impl.SlhDsa.X86_64.Shake.seedCall, Impl.SlhDsa.X86_64.Sha2.midCall, midPrep,
    kgSave, seedLanes, copyWords, List.all_flatMap, List.all_map, loadsMxcsr]

theorem signPro_eq (p : Params) : (signPro p).straight =
    (([.store8 (stk (fHdr + 1)) .r8, .mov .rdi (.mem (stk fScr))] : List Instr) ++ kgSave .rdi ++
      ([.mov .rbx (.reg .rdi), .mov .rsi (.mem (stk fKey))] : List Instr) ++ ([] : List Instr) ++
      (List.range 4).flatMap (fun c => copyWords .rbx (Layout.oKeys + 32 * c) .rsi (p.n * c) (p.n / 8)) ++
      seedLanes p) ++ midPrep p := by
  simp only [signPro, Impl.SlhDsa.X86_64.Shake.seedCall, Impl.SlhDsa.X86_64.Sha2.midCall, Code.straight, List.append_assoc,
    List.nil_append, List.cons_append]

variable {L : SL} {g : Reg → BitVec 64} {m₀ : Mem}

/-- After SHA2's prologue: `Ctx0`, the compression function's arguments,
and its block. -/
abbrev Pro2 (L : SL) (g : Reg → BitVec 64) (m₀ : Mem) (t : State) : Prop :=
  Ctx0 L g m₀ t ∧ t.gpr .rdi = at' L.S oMid ∧ t.gpr .rsi = at' L.S oBlk ∧ t.gpr .rdx = 1 ∧
    t.gpr .rcx = at' L.S oCScr ∧ Thash4Sha2.Cont t.mem (at' L.S oMid) h0Byte 32 ∧
    Thash4Sha2.Cont t.mem (at' L.S oBlk) (blkByte (bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n)) 64

/-- SHA2's prologue: `Pro2`. -/
theorem pro2Blk_ok {p : Params} (hL : L.Ok) (hn : L.n = p.n) (h16 : p.n = 16) {u : State}
    (hu : Pushed L g m₀ u) : WP isa (signPro p) u (Pro2 L g m₀) := by
  have hn16 : L.n = 16 := hn.trans h16
  have o' : oMid = 1600 := rfl
  have ob : oBlk = 30560 := rfl
  have oc : oCScr = 30624 := rfl
  refine wp_flat hL hu.rd hu.wr hu.rsp (Q' := Pro2 L g m₀) rfl (Setup.signPro_inl p) ?_
    fun _ hv u' ⟨h0, a, b, c, d, c1, c2⟩ => ⟨h0.patch hL hv u', a, b, c, d,
      KeyGenSha2.cont_patch hL.below8_scr (by omega) c1 hv u', KeyGenSha2.cont_patch hL.below8_scr (by omega) c2 hv u'⟩
  rw [signPro_eq]
  refine WP.block_append (WP.mono (pro_okT hL hn (tbl := []) (Tb := fun _ => True)
    (fun _ _ _ => WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, trivial, Frame.refl _ _⟩) (fun _ _ _ _ => trivial) hu)
    fun t ⟨h0, _⟩ => ?_)
  have hkey := h0.keys 2 (by decide)
  rw [show Layout.oKeys + 32 * 2 = Layout.oPkSeed from rfl, hn16] at hkey
  refine WP.mono (midRaw_ok h16 h0.rbx (by rw [h0.wr]; simp) (by simp [bytesAt]) hkey)
    fun u ⟨hr, hwr, gk, F, a1, a2, a3, a4, c1, c2⟩ => ⟨Ctx0.of_frame hL h0 hr hwr
      (gk _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (gk _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun r hr' _ _ => gk r (by intro e; subst e; revert hr'; decide) (by intro e; subst e; revert hr'; decide)
        (by intro e; subst e; revert hr'; decide) (by intro e; subst e; revert hr'; decide)
        (by intro e; subst e; revert hr'; decide)) F fun r hr' => ?_, a1, a2, a3, a4, c1, by rw [hn16]; exact c2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · exact .inr (Offset.sub L.S (by omega) (by omega))
  · exact .inl (free_hi hL (by decide) (by omega) (.inl (by decide)))

/-- The call of the compression function after SHA2's prologue: `Ctx`. -/
theorem pro2Call_ok (hL : L.Ok) (hn16 : L.n = 16) (hfam : L.fam = .sha2) {so : Nat} (hso : so ≤ 560)
    {name : String} {code : Prog isa} (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    {t₁ : State} (h₁ : Pro2 L g m₀ t₁) : WP isa (.call name code) t₁ (Ctx L g m₀) := by
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have hpkl : (bytesAt m₀ (L.sk + BitVec.ofNat 64 (L.n * 2)) L.n).length = 16 := by simp [bytesAt, hn16]
  have dS8 : (below L.SP 8).Disjoint ⟨L.S, 2 ^ 16⟩ := hL.cs_scr.sub_left (SL.Ok.below_cs L (by omega) hL)
  obtain ⟨h0, hdi, hsi, hdx, hcx, c0, cb⟩ := h₁
  refine midCall_ok hso hc (by rw [h0.wr]; simp) (by rw [h0.rsp]; exact dS8)
    hdi hsi hdx hcx hpkl c0 cb fun u' r' w' cs' f' mt' => Ctx.of0 (Ctx0.of_frame hL h0 r' w' (cs' _ (by decide))
      (cs' _ (by decide)) (fun r hr _ _ => cs' r hr) f' fun r hr => ?_) (by rw [hfam]; exact mt')
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr (Offset.sub L.S (by omega) (by omega))
  · exact .inl (free_hi hL (by decide) (by omega) (.inl (by rw [show oKgSave = 34080 from rfl]; omega)))
  · rw [h0.rsp]; exact .inl (free_below hL (by omega))

/-- The prologue and the call of the compression function, for SHA2: `Ctx`. -/
theorem pro2_ok {p : Params} (hL : L.Ok) (hn : L.n = p.n) (h16 : p.n = 16) (hfam : L.fam = .sha2)
    (_hst : 8 ≤ L.st) {so : Nat} (hso : so ≤ 560) {name : String} {code : Prog isa}
    (hc : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    (hcm : code.allInstrs (fun i => !loadsMxcsr i) = true) {u : State} (hu : Pushed L g m₀ u) :
    WP isa (.seq (signPro p) (.call name code)) u fun t => Ctx L g m₀ t ∧ MxEq u t :=
  WP.seq (WP.mono_mx (signPro_nm p) (pro2Blk_ok hL hn h16 hu) fun _ h₁ mx₁ =>
    WP.mono_mx (c := .call name code) hcm (pro2Call_ok hL (hn.trans h16) hfam hso hc h₁) fun _ h mx => ⟨h, MxEq.of_eq (mx.trans mx₁)⟩)

end VG.Proof.SlhDsa.X86_64.SignTop
