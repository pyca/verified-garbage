module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Impl.Frame.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
public meta import VerifiedGarbage.Proof.Framework.UnfoldStep

/-!
# Instructions that never name a register (x86-64)

`Instr.regFree q`: an instruction that neither reads nor writes the register
`q`, which runs from a state with another `q` as from the state itself
(`exec_setQ`), with the same addresses (`addrs_setQ`). `Instr.rspFree` is
this for `rsp`; frame records (`Proof/Framework/X86_64/Recorded.lean`) need it
for `rbp` too.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Frame.X86_64

/-! ## Code that never names a register `q` -/

/-- `Instr.regFree q` unfolded on a constructor (see `unfoldStep?`). -/
dsimproc reduceRegFree (Instr.regFree _ _) := fun e => do
  let some e' ← unfoldStep? e | return .continue
  return .visit e'

section
variable {q : Reg} {s : State} {x : BitVec 64}

theorem setQ_gpr {r : Reg} (h : r ≠ q) : (s.setReg q x).gpr r = s.gpr r := by
  simp [State.setReg, h]

theorem setReg_setQ {d : Reg} (h : d ≠ q) (v : BitVec 64) :
    (s.setReg q x).setReg d v = (s.setReg d v).setReg q x := by
  simp only [State.setReg, State.mk.injEq, and_true]
  funext r; by_cases hr : r = d <;> by_cases hs : r = q <;> simp_all

theorem setFlags_setQ (a b c d : Option Bool) :
    (s.setReg q x).setFlags a b c d = (s.setFlags a b c d).setReg q x := rfl

theorem arithFlags_setQ {w : Nat} (r : BitVec w) (c o : Bool) :
    arithFlags (s.setReg q x) r c o = (arithFlags s r c o).setReg q x := rfl

theorem ea_setQ {m : MemOp} (h : m.noReg q = true) : (s.setReg q x).ea m = s.ea m := by
  simp only [MemOp.noReg, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  unfold State.ea
  cases hi : m.index with
  | none => simp [setQ_gpr h.1]
  | some i =>
    have : i ≠ q := fun e => h.2 (by rw [hi, e])
    simp [setQ_gpr h.1, setQ_gpr this]

theorem readSrc_setQ {src : Src} (h : src.noReg q = true) : readSrc (s.setReg q x) src = readSrc s src := by
  cases src with
  | reg r => simp only [Src.noReg, bne_iff_ne, ne_eq] at h; simp [readSrc, setQ_gpr h]
  | imm _ => rfl
  | mem m => simp only [readSrc]; rw [ea_setQ h]; rfl

theorem readSrc32_setQ {src : Src} (h : src.noReg q = true) :
    readSrc32 (s.setReg q x) src = readSrc32 s src := by
  cases src with
  | reg r => simp only [Src.noReg, bne_iff_ne, ne_eq] at h; simp [readSrc32, setQ_gpr h]
  | imm _ => rfl
  | mem m => simp only [readSrc32]; rw [ea_setQ h]; rfl

theorem store64_setQ (a : Addr) (v : BitVec 64) :
    (s.setReg q x).store64 a v = (s.store64 a v).map (·.setReg q x) := by
  simp only [State.store64, show (s.setReg q x).wr = s.wr from rfl]
  by_cases h : InRegions s.wr a 8 <;> simp only [h, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem store128_setQ (a : Addr) (v : BitVec 128) :
    (s.setReg q x).store128 a v = (s.store128 a v).map (·.setReg q x) := by
  simp only [State.store128, show (s.setReg q x).wr = s.wr from rfl]
  by_cases h : InRegions s.wr a 16 <;> simp only [h, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem store8_setQ (a : Addr) (v : Byte) :
    (s.setReg q x).store8 a v = (s.store8 a v).map (·.setReg q x) := by
  simp only [State.store8, show (s.setReg q x).wr = s.wr from rfl]
  by_cases h : InRegions s.wr a 1 <;> simp only [h, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem store16_setQ (a : Addr) (v : BitVec 16) :
    (s.setReg q x).store16 a v = (s.store16 a v).map (·.setReg q x) := by
  simp only [State.store16, show (s.setReg q x).wr = s.wr from rfl]
  by_cases h : InRegions s.wr a 2 <;> simp only [h, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem store32_setQ (a : Addr) (v : BitVec 32) :
    (s.setReg q x).store32 a v = (s.store32 a v).map (·.setReg q x) := by
  simp only [State.store32, show (s.setReg q x).wr = s.wr from rfl]
  by_cases h : InRegions s.wr a 4 <;> simp only [h, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem store512_setQ (a : Addr) (v : BitVec 512) :
    (s.setReg q x).store512 a v = (s.store512 a v).map (·.setReg q x) := by
  simp only [State.store512, show (s.setReg q x).wr = s.wr from rfl]
  by_cases h : InRegions s.wr a 64 <;> simp only [h, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem storeMasked512B_setQ (a : Addr) (k : BitVec 64) (v : BitVec 512) :
    (s.setReg q x).storeMasked512B a k v = (s.storeMasked512B a k v).map (·.setReg q x) := by
  simp only [State.storeMasked512B, show (s.setReg q x).wr = s.wr from rfl]
  split <;> rfl

theorem store256_setQ (a : Addr) (v : BitVec 256) :
    (s.setReg q x).store256 a v = (s.store256 a v).map (·.setReg q x) := by
  simp only [State.store256, show (s.setReg q x).wr = s.wr from rfl]
  by_cases h : InRegions s.wr a 32 <;> simp only [h, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem eval_setQ (c : Cond) : eval c (s.setReg q x) = eval c s := by cases c <;> rfl

theorem bind_map_setQ {α : Type} (o : Option α) (f : α → Option State) :
    (o.bind f).map (·.setReg q x) = o.bind fun a => (f a).map (·.setReg q x) := by
  cases o <;> rfl

theorem vy_setQ (r : VReg) : (s.setReg q x).vy r = s.vy r := by cases r <;> rfl

theorem setK_setQ (k : KReg) (v : BitVec 64) :
    (s.setReg q x).setK k v = (s.setK k v).setReg q x := rfl

theorem setVy_setQ (r : VReg) (v : BitVec 256) :
    (s.setReg q x).setVy r v = (s.setVy r v).setReg q x := by cases r <;> rfl

theorem vz_setQ (r : VReg) (i : Nat) : (s.setReg q x).vz r i = s.vz r i := by cases r <;> rfl

theorem vz_setQ' (r : VReg) : (s.setReg q x).vz r = s.vz r := funext (vz_setQ r)

theorem vzdword_setQ (r : VReg) : (s.setReg q x).vzdword r = s.vzdword r := by
  funext j; unfold State.vzdword; rw [vz_setQ' r]

theorem vperm2Dword_setQ (d a b : VReg) (j : Nat) :
    (s.setReg q x).vperm2Dword d a b j = s.vperm2Dword d a b j := by
  unfold State.vperm2Dword State.vzdword; rw [vz_setQ' a, vz_setQ' d, vz_setQ' b]

theorem vperm2Dword_setQ' (d a b : VReg) : (s.setReg q x).vperm2Dword d a b = s.vperm2Dword d a b :=
  funext (vperm2Dword_setQ d a b)

theorem vzqword_setQ (r : VReg) : (s.setReg q x).vzqword r = s.vzqword r := by
  funext j; unfold State.vzqword; rw [vz_setQ' r]

theorem vperm2Qword_setQ' (d a b : VReg) : (s.setReg q x).vperm2Qword d a b = s.vperm2Qword d a b := by
  funext j; unfold State.vperm2Qword; rw [vzqword_setQ a, vzqword_setQ d, vzqword_setQ b]

theorem setVz_setQ (r : VReg) (a b c d : BitVec 128) :
    (s.setReg q x).setVz r a b c d = (s.setVz r a b c d).setReg q x := by cases r <;> rfl

/-- `i` reads or writes `q` without naming it. -/
def _root_.VG.X86_64.Instr.implicit (q : Reg) : Instr → Bool
  | .shiftCl .. => q == .rcx
  | .mul _ => q == .rax || q == .rdx
  | .mulx .. => q == .rdx
  | _ => false

/-- An instruction that does not touch `q` runs from `s` with another
`q` as from `s`. -/
theorem exec_setFree {i : Instr} (hq : i.implicit q = false) (hi : i.regFree q = true) :
    exec i (s.setReg q x) = (exec i s).map (·.setReg q x) := by
  cases i with
  | mov d src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, readSrc_setQ hi.2, Option.map_map, Function.comp_def, setReg_setQ hi.1]
  | mov32 d src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, readSrc32_setQ hi.2, Option.map_map, Function.comp_def, State.setReg32,
      setReg_setQ hi.1]
  | alu op d src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execAlu, readSrc_setQ hi.2, bind_map_setQ, setQ_gpr hi.1]
    congr 1; funext b
    cases op <;> simp only [Option.map_some, Option.map_map, Function.comp_def, arithFlags_setQ,
      setReg_setQ hi.1] <;> rfl
  | alu32 op d src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execAlu32, readSrc32_setQ hi.2, bind_map_setQ, setQ_gpr hi.1]
    congr 1; funext b
    cases op <;> simp only [Option.map_some, Option.map_map, Function.comp_def, arithFlags_setQ,
      State.setReg32, setReg_setQ hi.1] <;> rfl
  | store m r =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, ea_setQ hi.1, setQ_gpr hi.2, store64_setQ]
  | store32 m r =>
    simp only [reduceRegFree,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
    simp only [reduceExec,ea_setQ hi.1,setQ_gpr hi.2,store32_setQ]
  | shiftCl op d =>
    simp only [reduceRegFree,bne_iff_ne,ne_eq] at hi
    simp only [reduceExec,execShiftCl,setQ_gpr hi,setQ_gpr (show Reg.rcx ≠ q by rintro rfl; simp [Instr.implicit] at hq),Option.map_some,
      setFlags_setQ,setReg_setQ hi]
    rfl
  | shift op d n =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execShift, setQ_gpr hi]
    split
    · cases op <;> simp only [Option.map_some, setFlags_setQ, setReg_setQ hi] <;> rfl
    · rfl
  | shift32 op d n =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execShift32, setQ_gpr hi]
    split
    · cases op <;> simp only [Option.map_some, setFlags_setQ, State.setReg32, setReg_setQ hi] <;> rfl
    · rfl
  | mul r =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execMul, Option.map_some, setQ_gpr hi, setQ_gpr (show Reg.rax ≠ q by rintro rfl; simp [Instr.implicit] at hq),
      setFlags_setQ, setReg_setQ (show Reg.rax ≠ q by rintro rfl; simp [Instr.implicit] at hq),
      setReg_setQ (show Reg.rdx ≠ q by rintro rfl; simp [Instr.implicit] at hq)]
  | imul d r =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execImul, Option.map_some, setQ_gpr hi.1, setQ_gpr hi.2, setFlags_setQ,
      setReg_setQ hi.1]
  | imul3 d r k =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execImul3, Option.map_some, setQ_gpr hi.2, setFlags_setQ,
      setReg_setQ hi.1]
  | shld d r n =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execShld, setQ_gpr hi.1, setQ_gpr hi.2]
    split
    · simp only [Option.map_some, setFlags_setQ, setReg_setQ hi.1]
    · rfl
  | mulx hi' lo src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execMulx]
    cases src with
    | imm _ => rfl
    | _ => simp only [readSrc_setQ hi.2, Option.map_map, Function.comp_def,
        setQ_gpr (show Reg.rdx ≠ q by rintro rfl; simp [Instr.implicit] at hq), setReg_setQ hi.1.1, setReg_setQ hi.1.2]
  | adcx d src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execAdcx]
    cases src with
    | imm _ => rfl
    | _ =>
      simp only [readSrc_setQ hi.2, bind_map_setQ, setQ_gpr hi.1]
      congr 1; funext b
      simp only [Option.map_map, Function.comp_def, setFlags_setQ, setReg_setQ hi.1]; rfl
  | adox d src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execAdox]
    cases src with
    | imm _ => rfl
    | _ =>
      simp only [readSrc_setQ hi.2, bind_map_setQ, setQ_gpr hi.1]
      congr 1; funext b
      simp only [Option.map_map, Function.comp_def, setFlags_setQ, setReg_setQ hi.1]; rfl
  | cmov cc d src =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execCmov]
    cases src with
    | imm _ => rfl
    | _ =>
      simp only [readSrc_setQ hi.2, bind_map_setQ, eval_setQ]
      congr 1; funext b
      simp only [Option.map_map, Function.comp_def, apply_ite (fun t : State => t.setReg q x), setReg_setQ hi.1]
  | movImm64 d v =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setReg_setQ hi]
  | bswap d =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setQ_gpr hi, setReg_setQ hi]
  | bswap32 d =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setQ_gpr hi, State.setReg32, setReg_setQ hi]
  | vpmovmskb len d r =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setReg_setQ hi]; rfl
  | rorx32 d r n =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execRorx32, setQ_gpr hi.2]
    split
    · simp only [Option.map_some, State.setReg32, setReg_setQ hi.1]
    · rfl
  | rorx d r n =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execRorx, setQ_gpr hi.2]
    split
    · simp only [Option.map_some, setReg_setQ hi.1]
    · rfl
  | andn32 d a b =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execAndn32, Option.map_some, setQ_gpr hi.1.2, setQ_gpr hi.2, arithFlags_setQ,
      State.setReg32, setReg_setQ hi.1.1]
  | andn d a b =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execAndn, Option.map_some, setQ_gpr hi.1.2, setQ_gpr hi.2, arithFlags_setQ,
      setReg_setQ hi.1.1]
  | xop op =>
    simp only [reduceExec, Option.map_some]; congr 1
    cases op with
    | movq d r =>
      simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
      simp only [XOp.exec, setQ_gpr hi]; rfl
    | _ => rfl
  | movqR d r =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setReg_setQ hi]; rfl
  | movdquLoad d m =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, Option.map_map]; rw [ea_setQ hi]; rfl
  | movdquStore m r =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, ea_setQ hi, store128_setQ]; rfl
  | movzx8 d m =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_map]; rw [ea_setQ hi.2]
    simp only [Function.comp_def, setReg_setQ hi.1]; rfl
  | movzx16 d m =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_map]; rw [ea_setQ hi.2]
    simp only [Function.comp_def, setReg_setQ hi.1]; rfl
  | store8 m r =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, ea_setQ hi.1, setQ_gpr hi.2, store8_setQ]
  | store16 m r =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, ea_setQ hi.1, setQ_gpr hi.2, store16_setQ]
  | leaSym d n =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setReg_setQ hi]; rfl
  | storeImm m v =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, ea_setQ hi, store64_setQ]
  | storeImm8 m v =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, ea_setQ hi, store8_setQ]
  | lea d m =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, ea_setQ hi.2, setReg_setQ hi.1]
  | inc d =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execInc, Option.map_some, setQ_gpr hi, setFlags_setQ, setReg_setQ hi]; rfl
  | dec d =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execDec, Option.map_some, setQ_gpr hi, setFlags_setQ, setReg_setQ hi]; rfl
  | vop op =>
    simp only [reduceExec, Option.map_some]; congr 1
    cases op <;> simp only [reduceRegFree, VOp.regFree, bne_iff_ne, ne_eq] at hi
    case vmovq d r => simp only [VOp.exec, setQ_gpr hi]; rfl
    case vmovd d r => simp only [VOp.exec, setQ_gpr hi]; rfl
    case vinserti128 d a b n => simp only [VOp.exec]; split <;> rfl
    all_goals rfl
  | vbinLoad op len d a m =>
    simp only [reduceRegFree] at hi
    cases len <;> simp only [reduceExec, Option.map_map] <;> rw [ea_setQ hi] <;> rfl
  | vmovdquStore len m r =>
    simp only [reduceRegFree] at hi
    cases len
    · simp only [reduceExec, ea_setQ hi, store128_setQ]; rfl
    · simp only [reduceExec, ea_setQ hi, store256_setQ]; rfl
  | eop op =>
    simp only [reduceExec, Option.map_some]; congr 1
    cases op <;> simp only [reduceRegFree, EOp.regFree, bne_iff_ne, ne_eq] at hi
    case vmovq d r => simp only [EOp.exec, setQ_gpr hi, setVy_setQ]
    all_goals simp only [EOp.exec, vy_setQ, setVy_setQ]
  | evCmpUq gt d a b =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, State.setReg32, setReg_setQ hi]
    rfl
  | evMaskAddQ k d a b =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setQ_gpr hi, vy_setQ, setVy_setQ, setK_setQ]
  | kAddSub _ d k a b =>
    cases k <;> simp only [reduceExec, Option.map_some, Option.map_none, vy_setQ, setVy_setQ] <;> rfl
  | kAddSubBcst _ d k a m =>
    simp only [reduceRegFree] at hi
    cases k <;> simp only [reduceExec, Option.map_map, Option.map_none] <;> rw [ea_setQ hi] <;>
      simp only [Function.comp_def, vy_setQ, setVy_setQ] <;> rfl
  | evLoad d m | evBroadcastLoad d m =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, Option.map_map]; rw [ea_setQ hi]
    simp only [Function.comp_def, setVy_setQ]; rfl
  | evStore m r =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, ea_setQ hi, vy_setQ, store256_setQ]
  | evMadd52Load hi' d a m =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, Option.map_map]; rw [ea_setQ hi]
    simp only [Function.comp_def, vy_setQ, setVy_setQ]; rfl
  | e5op op =>
    simp only [reduceExec, Option.map_some]; congr 1
    cases op <;> simp only [reduceRegFree, E5Op.regFree, bne_iff_ne, ne_eq] at hi
    case vpbroadcastr z d r => simp only [E5Op.exec, setQ_gpr hi, setVz_setQ]
    all_goals
      simp only [E5Op.exec, vperm2Dword_setQ, vperm2Dword_setQ', vzdword_setQ, vperm2Qword_setQ', vzqword_setQ,
        vz_setQ, vz_setQ', vy_setQ, setVz_setQ]
  | e5InsertLoad d a m n =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, Option.map_map]; rw [ea_setQ hi]
    simp only [Function.comp_def, vz_setQ', setVz_setQ]; rfl
  | e5Load d m | e5Broadcast d m =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, Option.map_map]; rw [ea_setQ hi]
    simp only [Function.comp_def, setVz_setQ]; rfl
  | e5Store m r =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, ea_setQ hi, vz_setQ, store512_setQ]
  | e5ExtractStore m r n =>
    simp only [reduceRegFree] at hi
    simp only [reduceExec, ea_setQ hi, vz_setQ, store256_setQ]
  | zop op =>
    simp only [reduceExec,Option.map_some]; congr 1; cases op <;> rfl
  | movdquTbl d m name ws | vmovdquTbl d m name ws | vmovdqu32Tbl d m name ws =>
    have hb : m.base ≠ q := by
      simp only [reduceRegFree,MemOp.noReg,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
      exact hi.1
    simp only [reduceExec, ea_setQ hi, setQ_gpr hb, show (s.setReg q x).syms = s.syms from rfl]
    split <;> rfl
  | ememTbl op d m name ws =>
    have hb : m.base ≠ q := by
      simp only [reduceRegFree,MemOp.noReg,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
      exact hi.1
    simp only [reduceExec, ea_setQ hi, setQ_gpr hb, show (s.setReg q x).syms = s.syms from rfl]
    split
    · cases op <;> simp only [Option.map_some, EMemOp.lane, vz_setQ, setVz_setQ]
    · rfl
  | aluTbl op d m name ws =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    have hb : m.base ≠ q := by
      have := hi.2
      simp only [MemOp.noReg,Bool.and_eq_true,bne_iff_ne,ne_eq] at this
      exact this.1
    simp only [reduceExec, ea_setQ hi.2, setQ_gpr hb, show (s.setReg q x).syms = s.syms from rfl]
    split
    · simp only [execAluW, setQ_gpr hi.1]
      cases op <;> simp only [Option.map_some, Option.map_map, Function.comp_def, arithFlags_setQ,
        setReg_setQ hi.1] <;> rfl
    · rfl
  | vpcmpltuw d a b =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, State.setReg32, setReg_setQ hi]; rfl
  | vpcompressw d k r =>
    simp only [reduceRegFree, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_some, setQ_gpr hi]; rfl
  | popcnt d r =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execPopcnt, Option.map_some, setQ_gpr hi.2, arithFlags_setQ, setReg_setQ hi.1]
  | bitScan op d r =>
    simp only [reduceRegFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, execBitScan, setQ_gpr hi.2]
    cases op <;> simp only <;> (try split) <;>
      simp only [Option.map_some, Option.map_none, setFlags_setQ, setReg_setQ hi.1]
  | vmovdquLoad len d m =>
    cases len <;> simp only [reduceExec,ea_setQ hi,Option.map_map] <;> rfl
  | vmovdqu32Load d m | vmovshdupLoad d m | vbroadcasti32x4 d m | vbroadcasti32x4H d m | vbroadcasti128 d m | vmovqLoad d m | vpbroadcastqLoad d m | vpbroadcastdZ d m =>
    simp only [reduceExec,ea_setQ hi,Option.map_map]; rfl
  | zbcst op d a m | zbcstd op d a m =>
    simp only [reduceExec,ea_setQ hi,Option.map_map]; rfl
  | vmovdqu32Store m r =>
    simp only [reduceExec, ea_setQ hi, store512_setQ]; rfl
  | kLoad8 r d m =>
    simp only [reduceRegFree,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
    simp only [reduceExec,ea_setQ hi.1,setQ_gpr hi.2,Option.map_map]; rfl
  | kStore8 m r d =>
    simp only [reduceRegFree,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
    simp only [reduceExec,ea_setQ hi.1,setQ_gpr hi.2,storeMasked512B_setQ,Option.map_map]; rfl
  | _ => cases hi

/-- `exec_setFree` of a register no instruction reads or writes unnamed. -/
theorem exec_setQ {i : Instr} (hq : q = .rsp ∨ q = .rbp) (hi : i.regFree q = true) :
    exec i (s.setReg q x) = (exec i s).map (·.setReg q x) :=
  exec_setFree (by rcases hq with rfl | rfl <;> cases i <;> rfl) hi

theorem srcAddrs_setQ {src : Src} (h : src.noReg q = true) : srcAddrs (s.setReg q x) src = srcAddrs s src := by
  cases src with
  | mem m => simp only [srcAddrs]; rw [ea_setQ h]
  | _ => rfl

theorem addrs_setQ {i : Instr} (hi : i.regFree q = true) : addrs i (s.setReg q x) = addrs i s := by
  cases i
  case mov | mov32 | alu | alu32 | adcx | adox | cmov | mulx =>
    simp only [reduceRegFree, Bool.and_eq_true] at hi; simp only [addrs]; rw [srcAddrs_setQ hi.2]
  case store | store32 | store8 | store16 =>
    simp only [reduceRegFree, Bool.and_eq_true] at hi; simp only [addrs]; rw [ea_setQ hi.1]
  case storeImm | storeImm8 | movdquLoad | movdquStore | vbinLoad | vmovdquStore | evLoad | evStore | evMadd52Load | vmovdquLoad | vmovdqu32Load | vmovdqu32Store | vbroadcasti32x4
      | vbroadcasti32x4H | vbroadcasti128 | vmovqLoad | vpbroadcastqLoad | zbcst | zbcstd | vpbroadcastdZ | vmovshdupLoad | evBroadcastLoad | e5InsertLoad | e5ExtractStore | e5Load
      | e5Store | e5Broadcast =>
    simp only [reduceRegFree] at hi; simp only [addrs]; rw [ea_setQ hi]
  case kAddSubBcst =>
    simp only [reduceRegFree] at hi; simp only [addrs]; rw [ea_setQ hi]; rfl
  case movzx8 | movzx16 =>
    simp only [reduceRegFree, Bool.and_eq_true] at hi; simp only [addrs]; rw [ea_setQ hi.2]
  case kLoad8 | kStore8 =>
    simp only [reduceRegFree,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
    simp only [addrs,ea_setQ hi.1,setQ_gpr hi.2]
  case vpcompressw =>
    simp only [reduceRegFree,bne_iff_ne,ne_eq] at hi
    simp only [addrs, setQ_gpr hi]; rfl
  case popcnt | bitScan =>
    simp only [reduceRegFree,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
    simp only [addrs, setQ_gpr hi.2]
  case aluTbl =>
    simp only [reduceRegFree,Bool.and_eq_true,bne_iff_ne,ne_eq,MemOp.noReg] at hi
    simp only [addrs]; rw [ea_setQ (by simp [MemOp.noReg, hi.2]), setQ_gpr hi.2.1]
  case movdquTbl d m name ws | vmovdquTbl d m name ws | vmovdqu32Tbl d m name ws | ememTbl _ d m name ws =>
    have hb : m.base ≠ q := by
      simp only [reduceRegFree,MemOp.noReg,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
      exact hi.1
    simp only [addrs, ea_setQ hi, setQ_gpr hb]
  all_goals first | rfl | cases hi

end


end VG.X86_64
