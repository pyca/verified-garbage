module

public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeWindow
public import VerifiedGarbage.Proof.Ffdh.X86.CheckDomain
public import VerifiedGarbage.Proof.Ffdh.X86.Entry
public import VerifiedGarbage.Proof.Ffdh.X86.EntryCT
public import VerifiedGarbage.Proof.Ffdh.X86.QPower
public import VerifiedGarbage.Proof.Ffdh.X86.Stages
public import VerifiedGarbage.Proof.Ffdh.X86.StagesCT
public import VerifiedGarbage.Proof.Mont.X86.StaticSquare.Shape
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimePower
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.TimeMul
import VerifiedGarbage.Proof.Dsa.PackedBytes
import VerifiedGarbage.Proof.Ffdh.X86.Checks
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86.AllocFrame
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Rsa.X86.StackTactic
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimePower
meta import VerifiedGarbage.Proof.Bignum.X86.PublicRt.TimeMul
meta import VerifiedGarbage.Proof.Dsa.PackedBytes
meta import VerifiedGarbage.Proof.Ffdh.X86.CheckDomain
meta import VerifiedGarbage.Proof.Ffdh.X86.Checks
meta import VerifiedGarbage.Proof.Ffdh.X86.Entry
meta import VerifiedGarbage.Proof.Ffdh.X86.EntryCT
meta import VerifiedGarbage.Proof.Ffdh.X86.QPower
meta import VerifiedGarbage.Proof.Ffdh.X86.Stages
meta import VerifiedGarbage.Proof.Ffdh.X86.StagesCT
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.X86.AllocFrame
meta import VerifiedGarbage.Proof.Framework.X86.CallBody
meta import VerifiedGarbage.Proof.Framework.X86.RelCT
meta import VerifiedGarbage.Proof.Mont.X86.StaticSquare.Shape
meta import VerifiedGarbage.Proof.Rsa.X86.StackTactic

/-!
# FFDH on i686: the traces of a power to q

The power to q runs over q's bytes from its first nonzero one, so its trace
depends on where that byte is. The domain is public: runs from states with
the same bytes of q (`QRun`, for a `bs` that fixes them) scan the same
bytes, which is the one piece the taint analysis cannot check, since it
branches on what it reads (`qScan_trace`: byte by byte, each run before the
same byte, the branch on `lead` of the same bytes). The callee's arguments
10 and 11, which `setQ` writes from the scan's words, are then the same in
both runs, and the load and the windowed power are checked from them as
from any public arguments (`winQCall_trace`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86.QPower

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.CrtRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.CrtRt VG.Proof.Ffdh.X86 VG.Proof.Ffdh
open VG.Proof.Bignum.X86.PublicRt (Both relCT_both)
open VG.Impl.Ffdh.X86

/-! ## The taint checks -/

theorem qScanInit_check : ACheck (.block qScanInit) := by dsimp only [ACheck]; taint_decide
theorem qScanStep_check : (VG.Taint.check taint τAs (.block qScanStep) (.block [])).isSome = true := by
  taint_decide
theorem qScanEnd_check : ACheck (.block qScanEnd) := by dsimp only [ACheck]; taint_decide
theorem setQ_check : (VG.Taint.check taint (τr [.esp, .edi]) (.block setQ) (.block [])).isSome = true := by
  taint_decide
theorem loadTopQ_check : ACheck (loadTop (.slot .wide 8) (one .wide) 10 11) := by
  dsimp only [ACheck]; taint_decide

section
variable {Ex : List Region → List Region → Prop} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
  {sp : BitVec 32} {bs : List Byte}

/-- A run before a power to q: the domain with q's bytes `bs`, apart from what a stage changes. -/
structure QRun (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat)
    (args : Nat → BitVec 32) (sp : BitVec 32) (bs : List Byte) (u : State) : Prop where
  run : Run Ex base bytes len args sp u
  room : RoomF sp base bytes
  geo : DomGeo args base bytes len (3 * len) u.rd u.wr
  hb40 : Region.Disjoint ⟨byteAddr (args 2), 3 * len⟩ (below sp 176)
  q : qBytes u.mem args len = bs

theorem QRun.step {u v : State} (A : QRun Ex base bytes len args sp bs u)
    (S : Step Ex base bytes len args u v) : QRun Ex base bytes len args sp bs v :=
  ⟨run_step A.run S, A.room, A.geo.keep ⟨rfl, rfl⟩ S.keeps, A.hb40,
    (qBytes_keep A.run.1 A.geo (by rw [A.run.2.2]; exact A.room) (by rw [A.run.2.2]; exact A.hb40) S.frame).trans
      A.q⟩

/-- A run with the domain `D` of three components: its q is `D`'s third. -/
theorem QRun.of_dom {D : List Byte} {u : State} (run : Run Ex base bytes len args sp u)
    (room : RoomF sp base bytes) (geo : DomGeo args base bytes len (3 * len) u.rd u.wr)
    (hb40 : Region.Disjoint ⟨byteAddr (args 2), 3 * len⟩ (below sp 176))
    (dom : Spec.Rsa.bytesAt u.mem (byteAddr (args 2)) (3 * len) = D) :
    QRun Ex base bytes len args sp ((D.drop (2 * len)).take len) u :=
  ⟨run, room, geo, hb40, by
    rw [← dom]
    exact (VG.Proof.Dsa.bytesAt_slice u.mem _ (total := 3 * len) (offset := 2 * len) (len := len)
      (by omega_arith)).symm⟩

/-! ## The scan -/

/-- The scan before byte `i`, from a run with q's bytes `bs`. -/
def SQ (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (bs : List Byte) (i : Nat) (u : State) : Prop :=
  ∃ s, QRun Ex base bytes len args sp bs s ∧ ScanAt s len i args u

theorem SQ.run {i : Nat} {u : State} (h : SQ Ex base bytes len args sp bs i u) :
    Run Ex base bytes len args sp u :=
  let ⟨_, A, I⟩ := h
  ⟨A.run.1.regs I.keeps I.mem, A.run.2.1.keep I.keeps, (I.keeps.1 _ (by decide)).trans A.run.2.2⟩

/-- Before the same byte, the runs' pointers into q are the same. -/
theorem SQ.agreeS {i : Nat} {u₁ u₂ : State} (h₁ : SQ Ex base bytes len args sp bs i u₁)
    (h₂ : SQ Ex base bytes len args sp bs i u₂) : VG.X86.Taint.Agree τAs u₁ u₂ := by
  obtain R₁ := h₁.run
  obtain R₂ := h₂.run
  obtain ⟨_, _, I₁⟩ := h₁
  obtain ⟨_, _, I₂⟩ := h₂
  exact agreeAs R₁.1 R₂.1 R₁.2.1 R₂.2.1 (R₁.2.2.trans R₂.2.2.symm) (I₁.esi.trans I₂.esi.symm)

/-- After byte `i`: before the next one, or still at `lead`, which ZF tells. -/
abbrev SQz (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (bs : List Byte) (i : Nat) (v : State) : Prop :=
  SQ Ex base bytes len args sp bs (if i < lead bs then i + 1 else i) v ∧
    v.zf = some (decide (¬ i < lead bs))

/-- The scan's runs over the same bytes leak the same traces: each byte is read at the same address, and
the loop ends at `lead` of the bytes in both. -/
theorem qScan_trace : RelCT isa (Both (QRun Ex base bytes len args sp bs)) qScan fun _ _ => True := by
  unfold qScan
  refine VG.RelCT.seq (R := fun a b => ∃ i, lead bs = lead bs - i ∧ i ≤ lead bs ∧
      SQ Ex base bytes len args sp bs i a ∧ SQ Ex base bytes len args sp bs i b) ?_ ?_
  · exact ((RelCT.taint (A := taint) τA (fun _ _ h => h.1.run.agree h.2.run) qScanInit_check).wp
      (F₁ := SQ Ex base bytes len args sp bs 0) (F₂ := SQ Ex base bytes len args sp bs 0)
      fun a b h => ⟨WP.mono (qScanInit_ok h.1.run.1 h.1.geo) fun _ I => ⟨a, h.1, I⟩,
        WP.mono (qScanInit_ok h.2.run.1 h.2.geo) fun _ I => ⟨b, h.2, I⟩⟩).mono (fun _ _ h => h)
      fun _ _ h => ⟨0, rfl, Nat.zero_le _, h.2.1, h.2.2⟩
  refine VG.RelCT.seq (R := Both (SQ Ex base bytes len args sp bs (lead bs)))
    (RelCT.loop (M := isa) (fun n (a b : State) => ∃ i, n = lead bs - i ∧ i ≤ lead bs ∧
      SQ Ex base bytes len args sp bs i a ∧ SQ Ex base bytes len args sp bs i b) (fun n => ?_) (lead bs))
    (RelCT.taint (A := taint) τA (fun _ _ h => h.1.run.agree h.2.run) qScanEnd_check)
  refine RelCT.exists_ (M := isa) (P := fun i (a b : State) => n = lead bs - i ∧ i ≤ lead bs ∧
      SQ Ex base bytes len args sp bs i a ∧ SQ Ex base bytes len args sp bs i b) fun i => ?_
  by_cases hn : n = lead bs - i ∧ i ≤ lead bs
  swap
  · exact RelCT.of_false fun _ _ h => hn ⟨h.1, h.2.1⟩
  obtain ⟨hn, hi⟩ := hn
  have w : ∀ a, SQ Ex base bytes len args sp bs i a →
      WP isa (.block qScanStep) a (SQz Ex base bytes len args sp bs i) := fun a ⟨s, A, I⟩ =>
    WP.mono (qScanStep_ok A.geo (by rw [A.q]; exact hi) I) fun v ⟨Iv, z⟩ =>
      ⟨⟨s, A, by rw [A.q] at Iv; exact Iv⟩, by rw [A.q] at z; exact z⟩
  have ev : ∀ v : State, v.zf = some (decide (¬ i < lead bs)) →
      isa.eval .ne v = some (!decide (¬ i < lead bs)) := fun v z => by
    show v.zf.map (!·) = _
    rw [z]; rfl
  refine ((RelCT.taint (A := taint) τAs (fun _ _ h => h.2.2.1.agreeS h.2.2.2) qScanStep_check).wp
    (F₁ := SQz Ex base bytes len args sp bs i) (F₂ := SQz Ex base bytes len args sp bs i)
    fun a b h => ⟨w a h.2.2.1, w b h.2.2.2⟩).mono (fun _ _ h => h) fun x y h => ?_
  obtain ⟨-, ⟨Sx, zx⟩, ⟨Sy, zy⟩⟩ := h
  refine ⟨(ev x zx).trans (ev y zy).symm, fun e => ?_, fun e => ?_⟩
  · rw [ev x zx] at e
    obtain nl : ¬ i < lead bs := by simpa using e
    rw [ite_eq_right nl] at Sx Sy
    obtain rfl : i = lead bs := by omega_arith
    exact ⟨Sx, Sy⟩
  · rw [ev x zx] at e
    obtain il : i < lead bs := by simpa using e
    rw [ite_eq_left il] at Sx Sy
    exact ⟨lead bs - (i + 1), by omega_arith, i + 1, rfl, by omega_arith, Sx, Sy⟩

/-- The scan, with what each run reaches: its two words. -/
theorem qScan_relCT {m : Nat} :
    RelCT isa (Both fun u => QRun Ex base bytes len args sp bs u ∧ sv u.mem base len .wide 9 = m) qScan
      (Both fun u => (QRun Ex base bytes len args sp bs u ∧ QAt base len args bs u.mem) ∧
        sv u.mem base len .wide 9 = m) :=
  relCT_both (qScan_trace.mono (fun _ _ h => ⟨h.1.1, h.2.1⟩) fun _ _ h => h) fun _ A =>
    WP.mono (qScan_ok A.1.run.1 A.1.geo) fun _ ⟨S, Q, k⟩ =>
      ⟨⟨A.1.step S, by rw [A.1.q] at Q; exact Q⟩, k.slot_eq.trans A.2⟩

/-! ## The power -/

/-- A fact each run keeps by its own correctness, through code whose runs leak the same traces. -/
theorem relCT_keep {P Q X : State → Prop} {c : Prog isa} (h : RelCT isa (Both P) c (Both Q))
    (hw : ∀ s, P s → X s → WP isa c s X) :
    RelCT isa (Both fun u => P u ∧ X u) c (Both fun u => Q u ∧ X u) :=
  ((h.mono (fun _ _ h => ⟨h.1.1, h.2.1⟩) fun _ _ h => h).wp (F₁ := X) (F₂ := X)
    fun a b h => ⟨hw a h.1.1 h.1.2, hw b h.2.1 h.2.2⟩).mono (fun _ _ h => h)
    fun _ _ h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

/-- Before `winQCall`: a prepared context, and the scan's words for q's bytes `bs`. -/
abbrev QPre (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (bs : List Byte) (u : State) : Prop :=
  WinPre Ex base bytes len args sp u ∧ QRun Ex base bytes len args sp bs u ∧ QAt base len args bs u.mem

/-- The callee's state after the copy of the arguments, from a run of `P`, with its frame. -/
def CalleeW (P : State → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32)
    (u : State) : Prop :=
  ∃ s, P s ∧ CalleeAt base bytes len args sp u ∧ Frame (frameF base sp []) s.mem u.mem ∧ CalleeIn s u ∧
    s.gpr .esp = sp

/-- The callee's state after `setQ`, for its arguments `A`: it may read what the caller may. -/
def CalleeQ (P : State → Prop) (base : Addr) (bytes len : Nat) (A : Nat → BitVec 32) (sp : BitVec 32)
    (v : State) : Prop :=
  ∃ s, P s ∧ CalleeAt base bytes len A sp v ∧ Frame (frameF base sp []) s.mem v.mem ∧
    ∀ r ∈ s.rd ++ s.wr, r ∈ v.rd ++ v.wr

/-- `winQCall`: the copy of the arguments checked by the taint analysis from `esp`, `setQ` from `esp` and
`edi`, after which both callees have the same arguments (the scan's words, of the same bytes), and the
load and the windowed power related on the callees' states narrowed to the working space. -/
theorem winQCall_trace :
    RelCT isa (Both (QPre Ex base bytes len args sp bs)) winQCall fun _ _ => True := by
  suffices key : lead bs < len → len ≤ 1024 →
      RelCT isa (Both (QPre Ex base bytes len args sp bs)) winQCall fun _ _ => True from
    fun _ _ _ _ _ _ hp e₁ e₂ => key (qTail hp.1.2.1.geo hp.1.2.1.q
      (A := qArgs args (args 6 + BitVec.ofNat 32 (lead bs)) 0) rfl).1 hp.1.2.1.geo.upper _ _ _ _ _ _ hp e₁ e₂
  intro hl up
  obtain lb := len_le_bc len
  generalize hA : qArgs args (args 6 + BitVec.ofNat 32 (lead bs)) (BitVec.ofNat 32 (len - lead bs)) = A
  obtain e10 : A 10 = args 6 + BitVec.ofNat 32 (lead bs) := by rw [← hA]; rfl
  obtain e11 : A 11 = BitVec.ofNat 32 (len - lead bs) := by rw [← hA]; rfl
  have hP : ∀ s, QPre Ex base bytes len args sp bs s → Run Ex base bytes len args sp s ∧ RoomF sp base bytes :=
    fun _ W => ⟨W.1.1.1.run, W.1.1.2⟩
  -- `setQ`, from the callee's state.
  have wq : ∀ u, CalleeW (QPre Ex base bytes len args sp bs) base bytes len args sp u →
      WP isa (.block setQ) u (CalleeQ (QPre Ex base bytes len args sp bs) base bytes len A sp) :=
    fun u ⟨s, Ps, C, Fs, CI, e⟩ => by
      obtain ⟨R, RF⟩ := hP s Ps
      rw [← e] at RF Fs
      refine WP.mono (setQ_ok R.1 RF C.1 CI) fun v ⟨Kv, Fv, hv⟩ => ?_
      rw [frameF_word R.1 RF Fs (d := qpOff) (by decide), Ps.2.2.ptr,
        frameF_word R.1 RF Fs (d := qlOff) (by decide), Ps.2.2.cnt, hA] at hv
      obtain vesp : v.gpr .esp = u.gpr .esp := Kv.1 _ (by decide)
      refine ⟨s, Ps, ⟨hv, vesp.trans C.2.1, by rw [vesp]; exact C.2.2⟩, ?_, fun r hr => ?_⟩
      · rw [← e]
        exact Fs.trans (frameF_of_sub Fv fun r hr => by rw [List.mem_singleton.mp hr]; exact CI.sub)
      · rw [Kv.2.1, Kv.2.2, CI.rd, CI.wr]
        rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ hr
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
  -- The callee past `setQ`, narrowed to the working space.
  have nar : ∀ v, CalleeQ (QPre Ex base bytes len args sp bs) base bytes len A sp v →
      (WSt (fun _ _ => True) base bytes len A (sp - BitVec.ofNat 32 80) .wide [3, 4] 0
          (v.withRegions (v.rd ++ v.wr) [⟨base, bytes⟩]) ∧
        InRegions ((v.rd ++ v.wr) ++ [⟨base, bytes⟩]) (byteAddr (A 10)) (len - lead bs) ∧
        (A 10).toNat + (len - lead bs) ≤ 2 ^ 32 ∧
        Region.Disjoint ⟨byteAddr (A 10), len - lead bs⟩ ⟨base, bytes⟩) ∧
      ∃ F, WP isa (.seq (loadTop (.slot .wide 8) (one .wide) 10 11) (windowPowerWith .wide (lenCount 11)))
        (v.withRegions (v.rd ++ v.wr) [⟨base, bytes⟩]) F :=
    fun v ⟨s, Ps, C, Fs, hrd⟩ => by
      obtain ⟨⟨⟨⟨M, Cs, Hk, -, -, e⟩, RF⟩, one, r2⟩, QR, -⟩ := Ps
      rw [← e] at RF Fs
      obtain ⟨-, fitq, -, qsub, rdq, -⟩ := qTail QR.geo QR.q e10
      have eq := fun j (hj : j ≤ 27) => frameF_sv Cs.inp RF Fs hj
      obtain Cn : CtxOk (fun _ _ => True) base bytes len A .wide M
          (v.withRegions (v.rd ++ v.wr) [⟨base, bytes⟩]) :=
        ⟨VG.Proof.Ffdh.X86.In.narrow C.1 trivial, by
          show sv v.mem _ _ _ _ = _
          rw [eq 0 (by decide)]; exact Cs.mod, Cs.gt, Cs.odd, by
          show (_ * w32 v.mem base invOff + 1) % _ = _
          rw [frameF_inv Cs.inp RF Fs]; exact Cs.inv⟩
      obtain rdn : InRegions ((v.rd ++ v.wr) ++ [⟨base, bytes⟩]) (byteAddr (A 10)) (len - lead bs) :=
        let ⟨r, hr, hc⟩ := rdq
        ⟨r, List.mem_append_left _ (hrd r hr), hc⟩
      obtain apart := QR.geo.apart.sub_left qsub
      obtain h3 : sv v.mem base len .wide 3 = 1 := by rw [eq 3 (by decide)]; exact one
      obtain h4 : sv v.mem base len .wide 4 = 2 ^ (16 * bc len .wide) % M := by
        rw [eq 4 (by decide), r2, Cs.mod]
      refine ⟨⟨⟨M, Cn, fun j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _),
        ⟨⟨C.1.top, fun r hr => by rw [List.mem_singleton.mp hr]; exact C.2.2⟩, Nat.le_trans (by decide) C.1.room.low,
          fun r hr => by rw [List.mem_singleton.mp hr]; exact CrtRt.room4_of_callRoom C.1.room⟩, C.2.1⟩, rdn, fitq, apart⟩, _,
        qRest_ok Cn h3 h4 e11 (by omega_arith) (by omega_arith) fitq rdn apart⟩
      have hj' : j ≤ 27 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega_arith
      show sv v.mem _ _ _ _ < _
      rw [eq j hj']; exact Hk j hj
  unfold winQCall argCall
  refine RelCT.callBody (R := fun a b => ∃ s₁ s₂, Both (QPre Ex base bytes len args sp bs) s₁ s₂ ∧
      a = s₁.callEntry ∧ b = s₂.callEntry) ?_
    (fun s t h => ⟨s, t, h, rfl, rfl⟩) (fun _ _ h => (hP _ h.1).1.2.2.trans (hP _ h.2).1.2.2.symm)
  refine RelCT.frameAlloc (R := fun _ _ => True)
    (VG.RelCT.seq (R := Both (CalleeW (QPre Ex base bytes len args sp bs) base bytes len args sp)) ?_
      (VG.RelCT.seq (R := Both (CalleeQ (QPre Ex base bytes len args sp bs) base bytes len A sp)) ?_ ?_))
  · refine ((RelCT.taint (A := taint) (τr [.esp]) (fun a b h => agree_regs fun r hr => ?_) (hc := .block [])
      (by rfl)).wp (F₁ := CalleeW (QPre Ex base bytes len args sp bs) base bytes len args sp)
        (F₂ := CalleeW (QPre Ex base bytes len args sp bs) base bytes len args sp)
        fun a b h => ?_).mono (fun _ _ h => h) fun _ _ h => h.2
    · obtain rfl := List.mem_singleton.mp hr
      obtain ⟨c₁, c₂, ⟨x₁, x₂, ⟨P₁, P₂⟩, rfl, rfl⟩, rfl, rfl⟩ := h
      rw [allocFrame_esp, allocFrame_esp, State.callEntry_esp, State.callEntry_esp, (hP _ P₁).1.2.2,
        (hP _ P₂).1.2.2]
    · obtain ⟨c₁, c₂, ⟨x₁, x₂, ⟨P₁, P₂⟩, rfl, rfl⟩, rfl, rfl⟩ := h
      obtain w : ∀ {x : State}, QPre Ex base bytes len args sp bs x →
          WP isa (.block ((List.range 18).flatMap copyArg)) (allocFrame argsFrame x.callEntry)
            (CalleeW (QPre Ex base bytes len args sp bs) base bytes len args sp) := fun {x} Px => by
        obtain ⟨R, F⟩ := hP x Px
        have e := R.2.2
        rw [← e] at F
        exact WP.mono (callee_atW R.1 F) fun u ⟨C, Fs, CI⟩ =>
          ⟨x, Px, by rw [← e]; exact C, by rw [← e]; exact Fs, CI, e⟩
      exact ⟨w P₁, w P₂⟩
  · refine ((RelCT.taint (A := taint) (τr [.esp, .edi]) (fun a b h => agree_regs fun r hr => ?_)
      setQ_check).wp (F₁ := CalleeQ (QPre Ex base bytes len args sp bs) base bytes len A sp)
        (F₂ := CalleeQ (QPre Ex base bytes len args sp bs) base bytes len A sp)
        fun a b h => ⟨wq a h.1, wq b h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2
    obtain ⟨⟨_, _, C₁, -⟩, ⟨_, _, C₂, -⟩⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [C₁.2.1, C₂.2.1]
    · exact BitVec.eq_of_toNat_eq (C₁.1.edi.trans C₂.1.edi.symm)
  · have cov : ∀ u, CalleeAt base bytes len A sp u →
        Covers ((u.rd ++ u.wr) ++ [⟨base, bytes⟩]) (u.rd ++ u.wr) ∧ Covers [⟨base, bytes⟩] u.wr := fun u C => by
      have c : Covers [⟨base, bytes⟩] u.wr :=
        Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr]; exact C.1.scratch.wr
      exact ⟨Covers.append_left (Covers.refl _) (Covers.right c), c⟩
    refine VG.Proof.Bignum.X86.PublicRt.relCT_narrow (fun u => u.rd ++ u.wr) (fun _ => [⟨base, bytes⟩])
      (Pn := Both fun w => WSt (fun _ _ => True) base bytes len A (sp - BitVec.ofNat 32 80) .wide [3, 4] 0 w ∧
        InRegions (w.rd ++ w.wr) (byteAddr (A 10)) (len - lead bs) ∧
        (A 10).toNat + (len - lead bs) ≤ 2 ^ 32 ∧
        Region.Disjoint ⟨byteAddr (A 10), len - lead bs⟩ ⟨base, bytes⟩)
      (fun f g ⟨Cf, Cg⟩ => ?_) ?_
    · obtain ⟨p₁, w₁⟩ := nar f Cf
      obtain ⟨p₂, w₂⟩ := nar g Cg
      obtain ⟨_, _, C₁, -⟩ := Cf
      obtain ⟨_, _, C₂, -⟩ := Cg
      exact ⟨(cov f C₁).1, (cov f C₁).2, (cov g C₂).1, (cov g C₂).2, w₁, w₂, p₁, p₂⟩
    · refine VG.RelCT.seq
        (R := Both (WSt (fun _ _ => True) base bytes len A (sp - BitVec.ofNat 32 80) .wide [3, 4] 0))
        (taint_both (fun _ _ W₁ W₂ => W₁.1.agree W₂.1) _ loadTopQ_check
          fun w ⟨⟨M, C, Hk, _, Aok, e⟩, rd, fit, apart⟩ => ?_)
        ((windowPowerWith_relCT (Ex := fun _ _ => True) (base := base) (bytes := bytes) (len := len) (args := A)
          (sp := sp - BitVec.ofNat 32 80) (winChecks .wide) (N := 2 * (len - lead bs)) (by omega_arith)
          (by omega_arith) lenCount_check fun _ W => lenCount_wst (by decide) e11 W).mono (fun _ _ h => h)
          fun _ _ _ => trivial)
      refine WP.mono (loadTopCtx_ok C (d := 8) (p := 10) (l := 11) (L := len - lead bs) (by decide) (by decide)
        (by decide) (by decide) e11 (by omega_arith) (by omega_arith) fit rd apart) fun u ⟨C', _, O, K⟩ =>
        ⟨M, C', fun j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _), Aok.keep K, (K.1 _ (by decide)).trans e⟩
      have hj' : j = 3 ∨ j = 4 := by simpa using hj
      rw [slotKeep C.inp (by omega_arith) (by omega_arith) O]; exact Hk j hj

/-- `winQCall`, with what each run reaches. -/
theorem winQCall_relCT :
    RelCT isa (Both (QPre Ex base bytes len args sp bs)) winQCall (Both (Run Ex base bytes len args sp)) := by
  refine relCT_both winQCall_trace fun x W => ?_
  obtain ⟨⟨⟨⟨M, C, -, -, Aok, e⟩, RF⟩, one, r2⟩, QR, Qat⟩ := W
  rw [← e] at RF
  exact WP.mono (winQCall_ok C QR.geo RF (by rw [e]; exact QR.hb40) one (by rw [r2, C.mod])
    (by rw [QR.q]; exact Qat)) fun u ⟨Cu, _, K, _⟩ => ⟨Cu.inp, Aok.keep K, (K.1 _ (by decide)).trans e⟩

/-- A power to q modulo p, after the scan, for runs with the same p (slot 9): the base in slot `b`. -/
theorem powQ_trace {b m : Nat} (hb9 : 9 ≤ b) (hb : b ≤ 17)
    (hcb : ACheck (copy (.slot .wide b) (.slot .wide 5) (one .wide))) :
    RelCT isa (Both fun u => (QRun Ex base bytes len args sp bs u ∧ QAt base len args bs u.mem) ∧
      sv u.mem base len .wide 9 = m) (powQ b) (Both (Run Ex base bytes len args sp)) := by
  unfold powQ
  refine VG.RelCT.seq (R := Both (QPre Ex base bytes len args sp bs)) ?_
    (VG.RelCT.seq (R := Both (QPre Ex base bytes len args sp bs)) ?_ winQCall_relCT)
  · refine ((relCT_keep (X := fun u => QRun Ex base bytes len args sp bs u ∧ QAt base len args bs u.mem)
      ctxPub_relCTF fun s R X => ?_).mono
        (fun _ _ h => ⟨⟨⟨⟨h.1.1.1.run, h.1.1.1.room⟩, h.1.2⟩, h.1.1⟩, ⟨⟨⟨h.2.1.1.run, h.2.1.1.room⟩, h.2.2⟩, h.2.1⟩⟩)
        fun _ _ h => ⟨⟨⟨⟨h.1.1.1, h.1.2.1.room⟩, h.1.1.2⟩, h.1.2⟩, ⟨⟨h.2.1.1, h.2.2.1.room⟩, h.2.1.2⟩, h.2.2⟩)
    obtain RF : RoomF (s.gpr .esp) base bytes := by rw [R.1.1.2.2]; exact R.1.2
    exact WP.mono (ctxPub_ok R.1.1.1 RF rfl) fun u ⟨_, _, _, F, k, K⟩ =>
      ⟨X.1.step (Step.opsF R.1.1.1 RF F K), X.2.kept k⟩
  · refine relCT_keep (X := fun u => QRun Ex base bytes len args sp bs u ∧ QAt base len args bs u.mem)
      (copyWin_relCT hb9 hb (.inl rfl) hcb) fun s W X => ?_
    have h := W.1.1.run.1
    exact WP.mono (copyIn_ok h (j := b) (d := 5) hb9 (by omega_arith) (by decide)) fun u ⟨O, _, K⟩ =>
      ⟨X.1.step (Step.slot h (by decide) O K), X.2.kept (kept_slot h (a := 5) O)⟩

end

end VG.Proof.Ffdh.X86.QPower

end

/-! ### `Ffdh.X86.CheckDomainTop`, which this module and modules that import it used -/

section

/-! # `vg_ffdh_check_domain` on i686 against its contract: the result -/

@[expose] public section

namespace VG.Proof.Ffdh.X86.CheckDomain

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Bignum.X86
open VG.Proof.Bignum.X86.CrtRt (In)
open VG.Proof.Ffdh.X86
open VG.Proof.Dsa.X86 (argumentPointer)
open VG.Impl.Ffdh.X86 (argsFrame)

theorem wrapABI {s : State} (A : CheckDomainABI s) : WrapABI Impl.Ffdh.X86.CheckDomain.args 5 s where
  below := ⟨(fun _ h => by cases h), by decide, by decide, by decide, (fun _ h => by cases h),
    (fun _ h => by cases h), by decide, (fun _ h => by cases h)⟩
  stackLow := A.stackLow
  stackBound := by have := A.stackBound; omega_using [this]
  argsIn := by rw [A.wr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  wsIn := by rw [A.wr]; exact List.mem_cons_self ..
  scratchArgs := A.scratchArgs
  retScratch := A.retScratch
  belowScratch := A.belowScratch
  scratchBound := A.scratchBound
  lower := A.pLen.1
  upper := A.pLen.2
  scratchLength := A.scratchLength

/-- The domain's bytes at entry. -/
abbrev entryDom (s : State) : List Byte := Spec.Rsa.bytesAt s.mem (argumentPointer s 0) (arg s 1).toNat

theorem frameBody_all :
    (Code.seq (.block (Impl.Ffdh.X86.fill Impl.Ffdh.X86.CheckDomain.args)) Impl.Ffdh.X86.CheckDomain.body :
      Prog isa).allInstrs VG.Proof.Mont.X86.StaticSquare.noSp = true := by
  rsa_stack_shape

/-- What the body may read: the domain. -/
abbrev Rd (s : State) : List Region → List Region → Prop :=
  fun rd wr => InRegions (rd ++ wr) (argumentPointer s 0) (arg s 1).toNat

/-- The domain and its components, as the synthetic arguments give them, for permissions that read it,
apart from the 176 bytes below the frame. -/
theorem frame_geo {s : State} (A : CheckDomainABI s) {sp : BitVec 32}
    (espf : sp = s.gpr .esp - BitVec.ofNat 32 argsFrame) {rd wr : List Region} (hrd : Rd s rd wr) :
    DomGeo (synth Impl.Ffdh.X86.CheckDomain.args (arg s)) (wsBase Impl.Ffdh.X86.CheckDomain.args s)
      (wsSize Impl.Ffdh.X86.CheckDomain.args s) (pLenOf Impl.Ffdh.X86.CheckDomain.args s) (arg s 1).toNat rd wr ∧
    Region.Disjoint ⟨byteAddr (synth Impl.Ffdh.X86.CheckDomain.args (arg s) 2), (arg s 1).toNat⟩ (below sp 176) := by
  have fb : argsFrame = 76 := rfl
  have hE := (s.gpr .esp).isLt
  have low := A.stackLow
  have st' : stack = 252 := rfl
  have FA : frameAt s = (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 argsFrame :=
    VG.X86.Taint.sub_setWidth (by omega_using [fb, low, st'])
  have espN : sp.toNat = (s.gpr .esp).toNat - 76 := by rw [espf]; exact VG.X86.sub_toNat (by omega_using [fb, low, st'])
  have ofn : ∀ x : BitVec 32, BitVec.ofNat 32 x.toNat = x := fun x => by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨(ofn _).symm, (ofn _).symm, (ofn _).symm, rfl, rfl, (ofn _).symm, A.dLen, A.domBound, hrd, A.domScratch,
    A.pLen.1, A.pLen.2⟩, ?_⟩
  refine (A.belowDom.sub_left ?_).symm
  simp only [below]
  rw [VG.X86.Taint.sub_setWidth (by rw [espN]; omega_using [low, st']), espf,
    show (s.gpr .esp - BitVec.ofNat 32 argsFrame).setWidth 64 = frameAt s from rfl, FA,
    ← VG.Offset.sub_add_eq, show BitVec.ofNat 64 argsFrame + 176#64 = BitVec.ofNat 64 252 from rfl]
  exact Region.sub_prefix (by decide)

/-- The domain's bytes, kept by the entry and the frame's filling. -/
theorem frame_dom {s : State} (A : CheckDomainABI s) {m : Mem}
    (Ft : Frame [⟨wsBase Impl.Ffdh.X86.CheckDomain.args s, wsSize Impl.Ffdh.X86.CheckDomain.args s⟩,
      ⟨frameAt s, argsFrame⟩] s.mem m) :
    domBytes m (synth Impl.Ffdh.X86.CheckDomain.args (arg s)) (arg s 1).toNat = entryDom s := by
  have hE := (s.gpr .esp).isLt
  have low := A.stackLow
  have st' : stack = 252 := rfl
  have FA : frameAt s = (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 argsFrame :=
    VG.X86.Taint.sub_setWidth (by simp only [argsFrame]; omega_using [low, st'])
  have frameDom : Region.Disjoint ⟨argumentPointer s 0, (arg s 1).toNat⟩ ⟨frameAt s, argsFrame⟩ := by
    refine (A.belowDom.sub_left ?_).symm
    rw [FA]; exact Offset.sub_below _ (by decide) (by decide)
  exact frame_bytes Ft (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact A.domScratch
    · exact frameDom) (by have := A.domBound; omega_using [])

/-- The body, from the frame's state. -/
theorem frame_ok {s : State} (A : CheckDomainABI s) (f : State)
    (I : In (Rd s) (wsBase Impl.Ffdh.X86.CheckDomain.args s) (wsSize Impl.Ffdh.X86.CheckDomain.args s)
      (pLenOf Impl.Ffdh.X86.CheckDomain.args s) (synth Impl.Ffdh.X86.CheckDomain.args (arg s)) f)
    (espf : f.gpr .esp = s.gpr .esp - BitVec.ofNat 32 argsFrame)
    (Ft : Frame [⟨wsBase Impl.Ffdh.X86.CheckDomain.args s, wsSize Impl.Ffdh.X86.CheckDomain.args s⟩,
      ⟨frameAt s, argsFrame⟩] s.mem f.mem) :
    WP isa Impl.Ffdh.X86.CheckDomain.body f fun t =>
      (t.gpr .eax).toNat = (if Spec.Ffdh.domainValid (arg s 2).toNat (entryDom s) then 1 else 0) ∧
      Frame ([] ++ frameF (wsBase Impl.Ffdh.X86.CheckDomain.args s) (f.gpr .esp)
        (fR (pLenOf Impl.Ffdh.X86.CheckDomain.args s))) f.mem t.mem ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] f t := by
  obtain ⟨G, hb40⟩ := frame_geo A espf I.extra
  obtain RF := (wrapABI A).roomF espf
  refine WP.mono (body_ok I G RF hb40) fun t ⟨E, F, K⟩ => ⟨?_, by rw [List.nil_append]; exact F, K⟩
  rw [E, frame_dom A Ft, show pLenOf Impl.Ffdh.X86.CheckDomain.args s = (arg s 2).toNat from rfl]
  cases Spec.Ffdh.domainValid (arg s 2).toNat (entryDom s) <;> rfl

theorem operation_ok {s : State} (A : CheckDomainABI s) :
    WP isa Impl.Ffdh.X86.CheckDomain.code s fun u =>
      (u.gpr .eax).toNat = (if Spec.Ffdh.domainValid (arg s 2).toNat (entryDom s) then 1 else 0) ∧
        abiPreserved s u := by
  have hx : Rd s s.rd (⟨frameAt s, argsFrame⟩ :: s.wr) := by
    show InRegions (s.rd ++ _) _ _
    rw [A.rd]; exact ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩
  exact wrap_ok (wrapABI A) (NoSp.of_all frameBody_all) (by lit_decide) hx (Out := []) (fun _ h => by cases h)
    (fun _ h => by cases h) (P := fun _ e => e.toNat = if Spec.Ffdh.domainValid (arg s 2).toNat (entryDom s) then 1 else 0)
    (hP := fun _ _ _ _ h => h)
    fun f I espf _ Ft => frame_ok A f I espf Ft

end VG.Proof.Ffdh.X86.CheckDomain

end

end

/-!
# `vg_ffdh_check_domain` on i686 in time that depends on the domain only

The contract releases the domain: runs from the same arguments and domain
leak the same traces. Their bodies, narrowed to the working space
(`narrow_body`), run from states with the same domain (`DomAt`), and each
branch tests a condition on it (a `Gate`): that p is a valid modulus, that
g is out of range, whether there is a q, whether q is out of range, whether
q does not divide `p − 1`. Every piece between them is checked by the taint
analysis, but for the calls of a multiplication and the power to q, over
q's bytes from its first nonzero one, which the domain fixes
(`Proof/Ffdh/X86/QPowerCT.lean`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86.CheckDomain

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.CrtRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.CrtRt VG.Proof.Ffdh.X86
open VG.Proof.Bignum.X86.PublicRt (Both relCT_both)
open VG.Proof.Dsa.X86 (argumentPointer)
open VG.Impl.Ffdh.X86 (argsFrame ret testMask)
open VG.Impl.Ffdh.X86.CheckDomain (subgroup divides withQ checked)

/-! ## The taint checks -/

theorem front_check : ACheck (.seq (.block PublicFn.modulusArgs) (.block modulusCheck)) := by
  dsimp only [ACheck]; taint_decide
theorem checkedFront_check : ACheck (Prog.chain checkedFront (.block [])) := by dsimp only [ACheck]; taint_decide
theorem qTest_check : ACheck (.block Impl.Ffdh.X86.qTest) := by dsimp only [ACheck]; taint_decide
theorem ret0_check : ACheck (ret 0) := by dsimp only [ACheck]; taint_decide
theorem ret1_check : ACheck (ret 1) := by dsimp only [ACheck]; taint_decide
theorem withQFront_check : ACheck (Prog.chain withQFront (.block [])) := by dsimp only [ACheck]; taint_decide
theorem dividesHead_check : ACheck (copy (.slot .wide 11) (.slot .wide 0) (one .wide)) := by
  dsimp only [ACheck]; taint_decide
theorem dividesCopy_check : ACheck (copy (.slot .wide 15) (.slot .wide 5) (one .wide)) := by
  dsimp only [ACheck]; taint_decide
theorem dividesTail_check : ACheck (Prog.chain [zero (.slot .wide 17) (one .wide),
    equal (.slot .wide 6) (.slot .wide 17) (one .wide), testMask] (.block [])) := by dsimp only [ACheck]; taint_decide
theorem mul653_check : MulCheck .wide 6 5 3 := by dsimp only [MulCheck]; taint_decide
theorem copy10_check : ACheck (copy (.slot .wide 10) (.slot .wide 5) (one .wide)) := by
  dsimp only [ACheck]; taint_decide
theorem eqStatus_check : ACheck (Impl.Ffdh.X86.eqStatus 6 3) := by dsimp only [ACheck]; taint_decide
theorem fill_check :
    (VG.Taint.check taint (τr [.esp]) (.block (Impl.Ffdh.X86.fill Impl.Ffdh.X86.CheckDomain.args)) (.block [])).isSome =
      true := by
  taint_decide

/-! ## The runs of the body -/

section
variable {Ex : List Region → List Region → Prop} {base : Addr} {bytes len dlen : Nat} {args : Nat → BitVec 32}
  {sp : BitVec 32} {D : List Byte}

/-- A run of the body, with the domain `D`. -/
structure DomAt (Ex : List Region → List Region → Prop) (base : Addr) (bytes len dlen : Nat)
    (args : Nat → BitVec 32) (sp : BitVec 32) (D : List Byte) (u : State) : Prop where
  run : Run Ex base bytes len args sp u
  geo : DomGeo args base bytes len dlen u.rd u.wr
  room : RoomF sp base bytes
  hb40 : Region.Disjoint ⟨byteAddr (args 2), dlen⟩ (below sp 176)
  dom : domBytes u.mem args dlen = D

theorem DomAt.step {u v : State} (A : DomAt Ex base bytes len dlen args sp D u)
    (S : Step Ex base bytes len args u v) : DomAt Ex base bytes len dlen args sp D v := by
  refine ⟨⟨S.inp, A.run.2.1.keep S.keeps, S.esp.trans A.run.2.2⟩, A.geo.keep ⟨rfl, rfl⟩ S.keeps, A.room, A.hb40, ?_⟩
  show Spec.Rsa.bytesAt v.mem (byteAddr (args 2)) dlen = D
  rw [dom_keep A.run.1 A.geo (by rw [A.run.2.2]; exact A.room) (by rw [A.run.2.2]; exact A.hb40) S.frame]
  exact A.dom

/-- p, g and q, of the domain `D`. -/
abbrev pD (len : Nat) (D : List Byte) : Nat := (Spec.Ffdh.domainOf len D).p
abbrev gD (len : Nat) (D : List Byte) : Nat := (Spec.Ffdh.domainOf len D).g
abbrev qD (len : Nat) (D : List Byte) : Nat := ((Spec.Ffdh.domainOf len D).q).getD 0

theorem DomAt.comp0 {u : State} (A : DomAt Ex base bytes len dlen args sp D u) :
    comp u.mem args len 0 = pD len D := by
  have := A.geo.dl
  rw [comp_p u.mem args (dlen := dlen) (by omega_using [this])]
  exact congrArg (fun d => (Spec.Ffdh.domainOf len d).p) A.dom

theorem DomAt.comp1 {u : State} (A : DomAt Ex base bytes len dlen args sp D u) :
    comp u.mem args len 1 = gD len D := by
  have := A.geo.dl
  rw [comp_g u.mem args (dlen := dlen) (by omega_using [this])]
  exact congrArg (fun d => (Spec.Ffdh.domainOf len d).g) A.dom

theorem DomAt.comp2 {u : State} (A : DomAt Ex base bytes len dlen args sp D u) (h3 : dlen = 3 * len) :
    comp u.mem args len 2 = qD len D := by
  have hq := comp_q (len := len) u.mem args
  have hD : Spec.Rsa.bytesAt u.mem (byteAddr (args 2)) (3 * len) = D := by rw [← h3]; exact A.dom
  rw [hD] at hq
  simp only [qD, hq, Option.getD_some]

/-- Past `bodyFront`. -/
def B1 (Ex : List Region → List Region → Prop) (base : Addr) (bytes len dlen : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (D : List Byte) (u : State) : Prop :=
  DomAt Ex base bytes len dlen args sp D u ∧ Gate u (Spec.Rsa.modulusValid (pD len D) len = true)

/-- Past `checkedFront`. -/
def C1 (Ex : List Region → List Region → Prop) (base : Addr) (bytes len dlen : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (D : List Byte) (u : State) : Prop :=
  DomAt Ex base bytes len dlen args sp D u ∧ Gate u (¬ (1 < gD len D ∧ gD len D < pD len D - 1)) ∧
    sv u.mem base len .wide 9 = pD len D ∧ sv u.mem base len .wide 10 = gD len D ∧
    sv u.mem base len .wide 15 = pD len D - 1

/-- Past `qTest`. -/
def QT (Ex : List Region → List Region → Prop) (base : Addr) (bytes len dlen : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (D : List Byte) (u : State) : Prop :=
  DomAt Ex base bytes len dlen args sp D u ∧ sv u.mem base len .wide 9 = pD len D ∧
    sv u.mem base len .wide 10 = gD len D ∧ sv u.mem base len .wide 15 = pD len D - 1 ∧ Gate u (dlen = 2 * len)

/-- Past `withQFront`. -/
def W1 (Ex : List Region → List Region → Prop) (base : Addr) (bytes len dlen : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (D : List Byte) (u : State) : Prop :=
  DomAt Ex base bytes len dlen args sp D u ∧
    Gate u (¬ (qD len D % 2 = 1 ∧ 2 < qD len D ∧ qD len D < pD len D - 1)) ∧
    sv u.mem base len .wide 11 = qD len D ∧ sv u.mem base len .wide 15 = pD len D - 1 ∧
    sv u.mem base len .wide 9 = pD len D

/-- A run with a domain of three components, before the power to q: its q is the domain's third. -/
theorem DomAt.qrun {u : State} (A : DomAt Ex base bytes len (3 * len) args sp D u) :
    QPower.QRun Ex base bytes len args sp ((D.drop (2 * len)).take len) u :=
  QPower.QRun.of_dom A.run A.room A.geo A.hb40 A.dom

/-- The power to q runs over q's bytes from its first nonzero one, which the runs' domain fixes, in the
context of p (slot 9), which the runs share. -/
theorem subgroup_trace {m : Nat} (h3 : dlen = 3 * len) :
    RelCT isa (Both fun u => DomAt Ex base bytes len dlen args sp D u ∧ sv u.mem base len .wide 9 = m) subgroup
      fun _ _ => True := by
  subst h3
  exact (VG.RelCT.seq QPower.qScan_relCT (VG.RelCT.seq (QPower.powQ_trace (b := 10) (by decide) (by decide)
    copy10_check) (RelCT.taint (A := taint) τA (fun _ _ h => h.1.agree h.2) eqStatus_check))).mono
    (fun _ _ h => ⟨⟨h.1.1.qrun, h.1.2⟩, ⟨h.2.1.qrun, h.2.2⟩⟩) fun _ _ h => h

theorem dividesFront_trace :
    RelCT isa (Both fun s => Run Ex base bytes len args sp s ∧ RoomF sp base bytes)
      (Prog.chain dividesFront (.block [])) fun _ _ => True := by
  show RelCT isa _ (.seq (copy (.slot .wide 11) (.slot .wide 0) (one .wide)) (.seq Impl.Ffdh.X86.prepCall
    (.seq (copy (.slot .wide 15) (.slot .wide 5) (one .wide)) (.seq (CrtRt.mul .wide 6 5 3)
      (Prog.chain [zero (.slot .wide 17) (one .wide), equal (.slot .wide 6) (.slot .wide 17) (one .wide), testMask]
        (.block [])))))) _
  refine VG.RelCT.seq (taint_both (P := fun s => Run Ex base bytes len args sp s ∧ RoomF sp base bytes)
    (F := fun s => Run Ex base bytes len args sp s ∧ RoomF sp base bytes)
    (fun _ _ R₁ R₂ => R₁.1.agree R₂.1) _ dividesHead_check fun _ R =>
      WP.mono (copyDown_run (j := 11) (d := 0) (by decide) (by decide) (by decide) R.1) fun _ h => ⟨h, R.2⟩) ?_
  refine VG.RelCT.seq prepCall_relCT ?_
  refine VG.RelCT.seq (taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ dividesCopy_check fun _ W =>
    copyDown_wst (j := 15) (d := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) W) ?_
  refine VG.RelCT.seq (mul_wst_relCT0 (o := 6) (a := 5) (b := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) mul653_check (ks := [3, 4]) (ks' := []) (by decide) (by decide) (by decide)) ?_
  exact RelCT.taint (A := taint) τA (fun _ _ h => h.1.agree h.2) dividesTail_check

theorem divides_relCT (h3 : dlen = 3 * len) :
    RelCT isa (Both fun u => W1 Ex base bytes len dlen args sp D u ∧
      ¬ ¬ (qD len D % 2 = 1 ∧ 2 < qD len D ∧ qD len D < pD len D - 1)) divides fun _ _ => True := by
  rw [divides_eq]
  apply VG.RelCT.chain
  refine VG.RelCT.seq (relCT_both (F := fun u => (DomAt Ex base bytes len dlen args sp D u ∧
      sv u.mem base len .wide 9 = pD len D) ∧ Gate u (¬ (pD len D - 1) % qD len D = 0)) (dividesFront_trace.mono
        (fun _ _ h => ⟨⟨h.1.1.1.run, h.1.1.1.room⟩, ⟨h.2.1.1.run, h.2.1.1.room⟩⟩) fun _ _ h => h) fun x h => ?_) ?_
  · obtain ⟨⟨A, _, h11, h15, h9⟩, c⟩ := h
    have c := Classical.not_not.mp c
    exact WP.mono (dividesFront_ok A.run.1 (by rw [A.run.2.2]; exact A.room) h11 h15 c.1 c.2.1)
      fun u ⟨S, G, kk⟩ => ⟨⟨A.step S, by rw [kk 9 (by decide) (by decide) (by decide), h9]⟩, G⟩
  · exact gate_relCT (fun _ h => h.2) (aEnd (fun _ h => h.1.1.1.run) ret0_check)
      ((subgroup_trace h3).mono (fun _ _ h => ⟨h.1.1.1, h.2.1.1⟩) fun _ _ h => h)

theorem withQ_relCT :
    RelCT isa (Both fun u => QT Ex base bytes len dlen args sp D u ∧ ¬ dlen = 2 * len) withQ fun _ _ => True := by
  by_cases h3 : dlen = 3 * len
  swap
  · exact RelCT.of_false fun _ _ h => h3 (h.1.1.1.geo.dl.resolve_left h.1.2)
  rw [withQ_eq]
  apply VG.RelCT.chain
  refine VG.RelCT.seq (aRel (F := W1 Ex base bytes len dlen args sp D) (fun _ h => h.1.1.run) withQFront_check
    fun x h => ?_) ?_
  · obtain ⟨⟨A, h9, _, h15, _⟩, n2⟩ := h
    have h3 : dlen = 3 * len := by have := A.geo.dl; omega_using [n2, this]
    have G3 : DomGeo args base bytes len (3 * len) x.rd x.wr := h3 ▸ A.geo
    refine WP.mono (withQFront_ok A.run.1 G3 h15) fun u ⟨S, Gt, q11, kk⟩ => ⟨A.step S, ?_, ?_, ?_, ?_⟩
    · rw [A.comp2 h3] at Gt; exact Gt
    · rw [q11, A.comp2 h3]
    · rw [kk 15 (by decide) (by decide) (by decide) (by decide), h15]
    · rw [kk 9 (by decide) (by decide) (by decide) (by decide), h9]
  · exact gate_relCT (fun _ h => h.2.1) (aEnd (fun _ h => h.1.1.run) ret0_check) (divides_relCT h3)

theorem checked_relCT :
    RelCT isa (Both fun u => B1 Ex base bytes len dlen args sp D u ∧ Spec.Rsa.modulusValid (pD len D) len = true)
      checked fun _ _ => True := by
  rw [checked_eq]
  apply VG.RelCT.chain
  refine VG.RelCT.seq (aRel (F := C1 Ex base bytes len dlen args sp D) (fun _ h => h.1.1.run) checkedFront_check
    fun x h => ?_) ?_
  · obtain ⟨⟨A, _⟩, valid⟩ := h
    refine WP.mono (checkedFront_ok A.run.1 A.geo (by rw [A.run.2.2]; exact A.room) (by rw [A.run.2.2]; exact A.hb40) (by rw [A.comp0]; exact valid))
      fun u ⟨S, Gt, V9, V10, V15⟩ => ⟨A.step S, ?_, ?_, ?_, ?_⟩
    · rw [A.comp0, A.comp1] at Gt; exact Gt
    · rw [V9, A.comp0]
    · rw [V10, A.comp1]
    · rw [V15, A.comp0]
  · refine gate_relCT (fun _ h => h.2.1) (aEnd (fun _ h => h.1.1.run) ret0_check) ?_
    refine VG.RelCT.seq (aRel (F := QT Ex base bytes len dlen args sp D) (fun _ h => h.1.1.run) qTest_check
      fun x h => ?_) ?_
    · obtain ⟨⟨A, _, V9, V10, V15⟩, _⟩ := h
      exact WP.mono (qTest_ok A.run.1 A.geo.e3 A.geo.e12 A.geo.dl) fun u ⟨z, m, K⟩ =>
        ⟨A.step (Step.regs A.run.1 m K), by rw [m]; exact V9, by rw [m]; exact V10, by rw [m]; exact V15,
          Gate.of_eval z decide_eq_true_iff⟩
    · exact gate_relCT (fun _ h => h.2.2.2.2) (aEnd (fun _ h => h.1.1.run) ret1_check) withQ_relCT

theorem body_relCT :
    RelCT isa (Both (DomAt Ex base bytes len dlen args sp D)) Impl.Ffdh.X86.CheckDomain.body fun _ _ => True := by
  unfold Impl.Ffdh.X86.CheckDomain.body
  apply VG.RelCT.assoc
  refine VG.RelCT.seq (aRel (F := B1 Ex base bytes len dlen args sp D) (fun _ A => A.run) front_check
    fun x A => WP.mono (bodyFront_ok A.run.1 A.geo) fun v ⟨S, _, G⟩ => ⟨A.step S, by rw [A.comp0] at G; exact G⟩) ?_
  exact gate_relCT (fun _ h => h.2) checked_relCT (aEnd (fun _ h => h.1.1.run) ret0_check)

end

/-! ## Against the contract -/

theorem pub_facts {s t : State} (H : (Spec.Ffdh.checkDomainContract abi stack).pub s t) :
    s.gpr .esp = t.gpr .esp ∧ (∀ i < 5, arg s i = arg t i) ∧ entryDom s = entryDom t := by
  sig_pub [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argSlots, argVal, argBytes] at H
  obtain ⟨SP, L, a0, a1, a2, a3, a4⟩ := H
  refine ⟨SP, fun i hi => ?_, (List.map_inj_right (fun x y h => BitVec.eq_of_toNat_eq h)).mp L⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega_using [hi]) with rfl | rfl | rfl | rfl | rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4

theorem narrowRd {s : State} {rd wr : List Region} (h : Rd s rd wr) (x : Region) : Rd s (rd ++ wr) [x] :=
  let ⟨r, hr, hc⟩ := h
  ⟨r, List.mem_append_left _ hr, hc⟩

/-- The narrowed state the body runs from: a run with the domain at entry. -/
theorem domAt_of {s f : State} (A : CheckDomainABI s) (Bf : BodyAt (Rd s) Impl.Ffdh.X86.CheckDomain.args s f) :
    DomAt (Rd s) (wsBase Impl.Ffdh.X86.CheckDomain.args s) (wsSize Impl.Ffdh.X86.CheckDomain.args s)
      (pLenOf Impl.Ffdh.X86.CheckDomain.args s) (arg s 1).toNat (synth Impl.Ffdh.X86.CheckDomain.args (arg s))
      (s.gpr .esp - BitVec.ofNat 32 argsFrame) (entryDom s)
      (narrowed (wsBase Impl.Ffdh.X86.CheckDomain.args s) (wsSize Impl.Ffdh.X86.CheckDomain.args s) f) := by
  have hx := narrowRd Bf.1.extra ⟨wsBase Impl.Ffdh.X86.CheckDomain.args s, wsSize Impl.Ffdh.X86.CheckDomain.args s⟩
  obtain ⟨G, hb⟩ := frame_geo A (sp := s.gpr .esp - BitVec.ofNat 32 argsFrame) rfl hx
  exact ⟨⟨VG.Proof.Ffdh.X86.In.narrow Bf.1 hx, Bf.argsOk (wrapABI A), Bf.2.1⟩, G, (wrapABI A).room, hb, frame_dom A Bf.2.2.2.2⟩

theorem constantTime : ConstantTime isa (Spec.Ffdh.checkDomainContract abi stack).pre
    (Spec.Ffdh.checkDomainContract abi stack).pub Impl.Ffdh.X86.CheckDomain.code := by
  intro s t tr ur sf tf S T H E F
  have A := checkDomainABI_of S
  have B := checkDomainABI_of T
  obtain ⟨SP, args, dom⟩ := pub_facts H
  have hws : wsBase Impl.Ffdh.X86.CheckDomain.args s = wsBase Impl.Ffdh.X86.CheckDomain.args t := by
    show (arg s 3).setWidth 64 = (arg t 3).setWidth 64
    rw [args 3 (by decide)]
  have hwz : wsSize Impl.Ffdh.X86.CheckDomain.args s = wsSize Impl.Ffdh.X86.CheckDomain.args t := by
    show (arg s 4).toNat * 8 = (arg t 4).toNat * 8
    rw [args 4 (by decide)]
  have hpl : pLenOf Impl.Ffdh.X86.CheckDomain.args s = pLenOf Impl.Ffdh.X86.CheckDomain.args t := by
    show (arg s 2).toNat = (arg t 2).toNat
    rw [args 2 (by decide)]
  have hsy : synth Impl.Ffdh.X86.CheckDomain.args (arg t) = synth Impl.Ffdh.X86.CheckDomain.args (arg s) :=
    synth_congr (wrapABI A).below fun i hi => (args i hi).symm
  have hRd : Rd t = Rd s := by
    show (fun rd wr => InRegions (rd ++ wr) ((arg t 0).setWidth 64) (arg t 1).toNat) =
      fun rd wr => InRegions (rd ++ wr) ((arg s 0).setWidth 64) (arg s 1).toNat
    rw [args 0 (by decide), args 1 (by decide)]
  have hl : (arg t 1).toNat = (arg s 1).toNat := by rw [args 1 (by decide)]
  have hx : ∀ {x : State}, CheckDomainABI x → Rd x x.rd (⟨frameAt x, argsFrame⟩ :: x.wr) := fun {x} X => by
    show InRegions (x.rd ++ _) _ _
    rw [X.rd]; exact ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩
  refine wrap_trace (wrapABI A) (wrapABI B) args SP (hx A) (hx B) fill_check
    (fun f Bf => WP.mono (frame_ok A f Bf.1 Bf.2.1 Bf.2.2.2.2) fun _ h => h.2.2)
    (fun f Bf => WP.mono (frame_ok B f Bf.1 Bf.2.1 Bf.2.2.2.2) fun _ h => h.2.2)
    (narrow_body hws hwz (fun f Bf => ⟨_, body_ok (domAt_of A Bf).run.1 (domAt_of A Bf).geo
        (by rw [(domAt_of A Bf).run.2.2]; exact (domAt_of A Bf).room)
        (by rw [(domAt_of A Bf).run.2.2]; exact (domAt_of A Bf).hb40)⟩)
      (fun g Bg => ⟨_, body_ok (domAt_of B Bg).run.1 (domAt_of B Bg).geo
        (by rw [(domAt_of B Bg).run.2.2]; exact (domAt_of B Bg).room)
        (by rw [(domAt_of B Bg).run.2.2]; exact (domAt_of B Bg).hb40)⟩)
      (fun f g Bf Bg => ⟨domAt_of A Bf, ?_⟩) body_relCT) E F
  have D₂ := domAt_of B Bg
  rw [hRd, ← hws, ← hwz, ← hpl, hsy, hl, ← SP, ← dom] at D₂
  rw [← hws, ← hwz]
  exact D₂

end VG.Proof.Ffdh.X86.CheckDomain
