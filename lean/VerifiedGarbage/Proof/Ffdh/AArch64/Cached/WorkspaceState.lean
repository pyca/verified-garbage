module

public import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.Copy
public import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.PowerState
import VerifiedGarbage.Proof.Framework.Omega


/-! A comb tooth's reduced Montgomery residue in array 5. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Impl.Ffdh.AArch64.Cached
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

structure Basis (p : Parameters) (E : Nat) (s : State) : Prop extends ModState p s where
 bound : wv s.mem p.B (slot p.w 5) p.w<p.P
 value : wv s.mem p.B (slot p.w 5) p.w=Spec.Rsa.powMod p.G E p.P*2^(64*p.w)%p.P

theorem Basis.after_arrays {p : Parameters} {E : Nat} {s t : State} {js : List Nat}
 (h : Basis p E s) (good : Good t p.B p.Z p.w p.mi) (frame : Arrays p.B p.w js s.mem t.mem)
 (zero : 0∉js) (one : 7∉js) (r2 : 4∉js) (basis : 5∉js) : Basis p E t := by
 have nowrap : p.B.toNat+slot p.w 8≤2^64 := by have := h.good.scr.nowrap;have := p.room;omega_arith
 have same := frame.wv_of_not_mem (by decide : 5<8) basis nowrap
 exact ⟨h.toModState.after_arrays good frame zero one r2,same ▸ h.bound,same.trans h.value⟩

theorem basis_to_power {p : Parameters} {E : Nat} {s : State} (h : Basis p E s) :
 WP isa (copy 6 5) s fun t => Power p E t ∧ Basis p E t ∧ Arrays p.B p.w [6] s.mem t.mem ∧ Keep mmRegs s t := by
 refine WP.mono (copy_ok h.good p.room (by have := p.positive;omega_using [this]) p.width
  (by decide : 6<8) (by decide : 5<8) (by decide)) ?_
 rintro t ⟨good,value,frame,rest⟩
 have mod := h.toModState.after_arrays good frame (by decide) (by decide) (by decide)
 refine ⟨⟨mod,?_,value.trans h.value⟩,h.after_arrays good frame (by decide) (by decide) (by decide) (by decide),frame,rest⟩
 rw [value];exact h.bound

theorem power_to_basis {p : Parameters} {E : Nat} {s : State} (h : Power p E s) :
 WP isa (copy 5 6) s fun t => Basis p E t ∧ Power p E t ∧ Arrays p.B p.w [5] s.mem t.mem ∧ Keep mmRegs s t := by
 refine WP.mono (copy_ok h.good p.room (by have := p.positive;omega_using [this]) p.width
  (by decide : 5<8) (by decide : 6<8) (by decide)) ?_
 rintro t ⟨good,value,frame,rest⟩
 have mod := h.toModState.after_arrays good frame (by decide) (by decide) (by decide)
 refine ⟨⟨mod,?_,value.trans h.value⟩,h.after_arrays good frame (by decide) (by decide) (by decide) (by decide),frame,rest⟩
 rw [value];exact h.bound

end VG.Proof.Ffdh.AArch64.Cached

end

/-! Context stores preserve every arithmetic value inside the separate workspace. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64

theorem workspace_word {B : Addr} {Z d : Nat} {m m' : Mem}
 (size : Z≤2^64) (same : ∀ x,ofs B x<Z→m' x=m x) (inside : d+8≤Z) : word m' B d=word m B d := by
 apply Mem.readW_congr
 intro i hi
 apply same
 rw [ofs_off B (by omega_using [size, inside, hi])]
 omega_using [inside, hi]

theorem workspace_array {p : Parameters} {s t : State} {j : Nat}
 (good : Good s p.B p.Z p.w p.mi) (same : ∀ x,ofs p.B x<p.Z→t.mem x=s.mem x) (inside : j<8) :
 wv t.mem p.B (slot p.w j) p.w=wv s.mem p.B (slot p.w j) p.w := by
 have arrayRoom := Nat.le_trans (slot_le (w:=p.w) inside) p.room
 apply wv_congr
 intro i hi
 exact workspace_word (by have := good.scr.nowrap;omega_using [this]) same (by omega_using [arrayRoom, hi])

theorem ModState.after_workspace {p : Parameters} {s t : State} (h : ModState p s)
 (good : Good t p.B p.Z p.w p.mi) (same : ∀ x,ofs p.B x<p.Z→t.mem x=s.mem x) : ModState p t := by
 have inverseWord : word t.mem p.B (slot p.w 0)=word s.mem p.B (slot p.w 0) :=
  workspace_word (by have := h.good.scr.nowrap;omega_using [this]) same
   (by have := slot_le (w:=p.w) (by decide : 0<8);have := p.room;have := p.positive;omega_arith)
 refine ⟨good,(workspace_array h.good same (by decide)).trans h.modulus,?_,
  (workspace_array h.good same (by decide)).trans h.one,(workspace_array h.good same (by decide)).trans h.r2⟩
 rw [inverseWord]
 exact h.inverse

theorem Basis.after_workspace {p : Parameters} {E : Nat} {s t : State} (h : Basis p E s)
 (good : Good t p.B p.Z p.w p.mi) (same : ∀ x,ofs p.B x<p.Z→t.mem x=s.mem x) : Basis p E t := by
 have array := workspace_array h.good same (by decide : 5<8)
 exact ⟨h.toModState.after_workspace good same,by rw [array];exact h.bound,array.trans h.value⟩

theorem Power.after_workspace {p : Parameters} {E : Nat} {s t : State} (h : Power p E s)
 (good : Good t p.B p.Z p.w p.mi) (same : ∀ x,ofs p.B x<p.Z→t.mem x=s.mem x) : Power p E t := by
 have array := workspace_array h.good same (by decide : 6<8)
 exact ⟨h.toModState.after_workspace good same,by rw [array];exact h.bound,array.trans h.value⟩

theorem Basis.after_header {p : Parameters} {E : Nat} {s t : State} {i : Nat}
 (h : Basis p E s) (good : Good t p.B p.Z p.w p.mi)
 (frame : Outside p.B (8*i) 8 s.mem t.mem) (hi : i<32) : Basis p E t := by
 have nowrap : slot p.w 8≤2^64 := by have := h.good.scr.nowrap;have := p.room;omega_arith
 have same : wv t.mem p.B (slot p.w 5) p.w=wv s.mem p.B (slot p.w 5) p.w :=
  frame.wv (Or.inr (hdr_lt_slot _ _ hi)) (by have := slot_le (w:=p.w) (by decide : 5<8);omega_using [nowrap, this])
 exact ⟨h.toModState.after_header good frame hi,by rw [same];exact h.bound,same.trans h.value⟩

theorem workspace_header {p : Parameters} {s t : State} {i : Nat} (good : Good s p.B p.Z p.w p.mi)
 (same : ∀ x,ofs p.B x<p.Z→t.mem x=s.mem x) (inside : i<32) : word t.mem p.B (8*i)=word s.mem p.B (8*i) :=
 workspace_word (by have := good.scr.nowrap;omega_using [this]) same (by have := hdr_lt_slot p.w 8 inside;have := p.room;omega_arith)

end VG.Proof.Ffdh.AArch64.Cached
