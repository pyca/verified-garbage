module

public import VerifiedGarbage.Impl.Outline.X86_64.Words
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Window

/-!
# The shared functions of P-384's repeated code, on x86-64

P-384's six-word copies and masked selections (`copy`, `sel`) take 80 and 180
bytes each, and the curve code has over a hundred of them. `Code.shareP384`
makes them calls of the functions here (`Code.outline`), which take the
operands' offsets in registers. Longer pieces that several functions contain
with the same operands (`pieces`) become calls without arguments.
-/

@[expose] public section

namespace VG.Impl.P384.X86_64.Shared

open VG.X86_64 VG.Impl.Outline.X86_64

/-! ## Pieces that are the same wherever they stand -/

section
open VG.Impl.Ecdh.X86_64 (QY W1)
open VG.Impl.Ecdh.X86_64.Cfg (checkLtP checkZero select consts jwinCfgO)
open VG.Impl.Mont.X86_64 (sc chainW csub)
open VG.Impl.Weierstrass.X86_64 (JacWinCfg nzMask sel setConst)
open VG.Impl.Fe48.X86_64 (ST SE)
open VG.Impl.Fe48.X86_64.P384

/-- What the pieces depend on of the curve's configurations, `Impl.Ecdsa.X86_64.p384` and those from it. -/
def c : Ecdsa.X86_64.Cfg := { n := 6, C := Spec.P384.curve }

/-- The window method's slots. -/
def K : JacWinCfg := jwinCfgO c

/-- The registers of a sum before its last subtraction of the modulus. -/
def ts : List Reg := [.r8, .r9, .r10, .r11, .r12, .r13]

/-- The vectors' result as words. -/
def resultWords : List Instr :=
  Fe48.X86_64.vzOut ++ pack K.M 0 K.R.x ++ pack K.M 1 K.R.y ++ pack K.M 2 K.R.z

/-- The point that the table of odd multiples starts from. -/
def tableFirst : List Instr :=
  ptr ++ zeroE .avx2 ++ entry K.R.x ++ [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax]

/-- The vectors carried and stored. -/
def carrySave : List Instr := Avx2.car ++ save ST .avx2

/-- `R² mod p` and `b`. -/
def curveConsts : List Instr := (consts c).flatMap fun (i, x) => setConst c.n (c.sl i) x

/-- The arguments of the inversion modulo `p` that are constants. -/
def invConstsP : List Instr := c.invConsts c.MP' ((c.invCfgS c.MP' c.C.p).seedOf c.C.p)

/-- `invConstsP` modulo `n`. -/
def invConstsN : List Instr := c.invConsts c.MN' ((c.invCfgS c.MN' c.C.n).seedOf c.C.n)

/-- The check of a peer's `x`. -/
def checkX : List Instr := checkLtP c (c.sl Ecdsa.X86_64.E)

/-- The check of a peer's `y`. -/
def checkY : List Instr := checkLtP c (c.sl QY)

/-- The check that a peer's point is on the curve, and the point to go on with. -/
def checkCurve : List Instr := checkZero c (c.sl W1) ++ select c

/-- The check of a scalar. -/
def checkScalar : List Instr := c.checkRange (c.sl Ecdsa.X86_64.K)

/-- The scalar added to the window method's offset. -/
def addScalar : List Instr :=
  chainW .add .adc c.n c.winK c.winK (c.sl Ecdsa.X86_64.K) ++
    [.mov .r8 (.mem (sc (c.winK + 8 * c.n))), .alu .adc .r8 (.imm 0), .store (sc (c.winK + 8 * c.n)) .r8]

/-- `p` subtracted from a sum if that is at least `p`. -/
def reduceP : List Instr := csub c.MP' ts .r14

/-- `reduceP` for `n`. -/
def reduceN : List Instr := csub c.MN' ts .r14

/-- `Y = 1` where `Z = 0`. -/
def outFixY : List Instr :=
  K.tc.outFix.drop (nzMask c.n K.tc.A.z ++ sel c.n K.tc.A.y K.tc.zero K.tc.A.y).length

/-- The table's entry stored. -/
def tableStore : List Instr := K.storeEntry

end

/-! ## The functions -/

/-- The copy and the selection. -/
def words : List X86_64.Shared := [copyShared "vg_p384_copy" .r9 .r8 6, selShared "vg_p384_select" .r9 .r8 .r11 6]

abbrev shResultWords := fixed "vg_p384_result_words" resultWords
abbrev shTableFirst := fixed "vg_p384_table_first_avx2" tableFirst
abbrev shCarrySave := fixed "vg_p384_carry_save_avx2" carrySave
abbrev shTableStore := fixed "vg_p384_table_store" tableStore
abbrev shCurveConsts := fixed "vg_p384_curve_consts" curveConsts
abbrev shInvConstsP := fixed "vg_p384_inv_consts_p" invConstsP
abbrev shInvConstsN := fixed "vg_p384_inv_consts_n" invConstsN
abbrev shCheckX := fixed "vg_p384_check_x" checkX
abbrev shCheckY := fixed "vg_p384_check_y" checkY
abbrev shCheckCurve := fixed "vg_p384_check_curve" checkCurve
abbrev shCheckScalar := fixed "vg_p384_check_scalar" checkScalar
abbrev shAddScalar := fixed "vg_p384_add_scalar" addScalar
abbrev shReduceP := fixed "vg_p384_reduce_p" reduceP
abbrev shReduceN := fixed "vg_p384_reduce_n" reduceN
abbrev shOutFixY := fixed "vg_p384_out_fix" outFixY

/-- The functions that contain pieces, and those that call nothing here: they run too often, or other curves call them
too. A piece is only looked for where it is, as the kernel compares each with every instruction. -/
def table : List (String × List X86_64.Shared) := [
  ("vg_inv6", []), ("vg_inv6_ifma", []), ("vg_p384_add", []), ("vg_p384_double_in", []),
  ("vg_p384_result_avx2", shCarrySave :: shResultWords :: words),
  ("vg_p384_mul_base_avx2_noadx", shCarrySave :: shResultWords :: words),
  ("vg_p384_mul_base_ifma", shResultWords :: words),
  ("vg_p384_table_entry_avx2", shCarrySave :: shReduceP :: words),
  ("vg_p384_table_z_avx2", shCarrySave :: shReduceP :: words),
  ("vg_p384_comb6_ifma", shAddScalar :: shReduceP :: words),
  ("vg_p384_mul_base", shOutFixY :: words),
  ("vg_p384_peer", shCurveConsts :: words),
  ("vg_p384_check_point", shCheckX :: shCheckY :: shCheckCurve :: words),
  ("vg_p384_check_point_adx", shCheckX :: shCheckY :: shCheckCurve :: words),
  ("vg_ecdsa_p384_verify_scalars", shCheckScalar :: words),
  ("vg_ecdsa_p384_verify_scalars_adx", shCheckScalar :: words),
  ("vg_ecdsa_p384_sign_checks", shCheckScalar :: words),
  ("vg_ecdsa_p384_sign_middle", shReduceN :: words),
  ("vg_ecdsa_p384_sign_scalar", shReduceN :: words),
  ("vg_ecdsa_p384_sign_k_ifma", shReduceN :: words),
  ("vg_ecdsa_p384_sign_k", shInvConstsP :: shInvConstsN :: words),
  ("vg_ecdsa_p384_verify", shInvConstsN :: words),
  ("vg_ecdsa_p384_verify_avx2", shTableFirst :: shInvConstsP :: shInvConstsN :: words),
  ("vg_ec_p384_public_key", shInvConstsP :: words),
  ("vg_ec_p384_decompress_public_key", shCurveConsts :: shCheckX :: words),
  ("vg_ecdh_p384", shTableStore :: shAddScalar :: shOutFixY :: shInvConstsP :: words),
  ("vg_ecdh_p384_avx2", shTableFirst :: shAddScalar :: shOutFixY :: shInvConstsP :: words)]

/-- Those that the function `n` calls. -/
def fnsOf (n : String) : List X86_64.Shared :=
  match table.find? fun e => e.1 == n with
  | some e => e.2
  | none => words

end VG.Impl.P384.X86_64.Shared

/-- `c`, the function `n` or one that shares its line of `table`, with P-384's repeated code as calls of shared
functions. -/
abbrev VG.Code.shareP384 (c : Prog VG.X86_64.isa) (n : String := "") : Prog VG.X86_64.isa :=
  c.outline VG.Impl.P384.X86_64.Shared.fnsOf (fun _ => false) (VG.Impl.P384.X86_64.Shared.fnsOf n)
