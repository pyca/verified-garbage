module

public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.TCB.X86_64.Isa
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# The masked 512-bit moves

A masked store (`State.storeMasked512`, of quadwords, or
`State.storeMasked512B`, of bytes) writes only within its 64 bytes, so its
memory is a write of 64 bytes at its address: what the analyses and frames
know of a store of 64 bytes holds for it too.
-/

@[expose] public section

namespace VG.X86_64

/-- A memory that differs from `m` only in the `n` bytes at `a` is `m` with
those bytes written. -/
theorem Mem.eq_write_read {m m' : Mem} {a : Addr} {n : Nat}
    (h : ∀ x, n ≤ (x - a).toNat → m' x = m x) : m' = m.write a n (m'.read a n) := by
  funext x
  simp only [Mem.write]
  split
  · rename_i hx
    rw [Mem.extractLsb'_read _ _ hx, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel]
  · exact h x (by omega_arith)

/-- Writes of quadwords `j < 8` of the 64 bytes at `a` change no byte
outside them. -/
theorem foldl_qwrites {a : Addr} (f : Nat → BitVec 64) :
    ∀ (l : List Nat), (∀ j ∈ l, j < 8) → ∀ (m : Mem) x, 64 ≤ (x - a).toNat →
      l.foldl (fun m j => m.writeW (State.qAddr a j) (f j)) m x = m x
  | [], _, _, _, _ => rfl
  | j :: l, hl, m, x, hx => by
    simp only [List.foldl_cons]
    rw [foldl_qwrites f l (fun j h => hl j (List.mem_cons_of_mem _ h)) _ x hx]
    have hj := hl j List.mem_cons_self
    simp only [Mem.writeW, Mem.write]
    by_cases h : (x - State.qAddr a j).toNat < 64 / 8
    · exfalso
      have e : x - a = (x - State.qAddr a j) + BitVec.ofNat 64 (8 * j) := by
        simp only [State.qAddr]; bv_omega
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] at hx
      have : 8 * j % 2 ^ 64 = 8 * j := Nat.mod_eq_of_lt (by omega_using [hj])
      rw [this, Nat.mod_eq_of_lt (by omega_using [hx, hj])] at hx
      omega_using [hx, hj, h]
    · simp only [h, ↓reduceIte]

theorem qOn_lt (k : BitVec 64) : ∀ j ∈ State.qOn k, j < 8 := fun _ h =>
  List.mem_range.mp (List.mem_filter.mp h).1

/-- A masked store is a write of the 64 bytes at its address. -/
theorem State.storeMasked512_eq {s s' : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (h : s.storeMasked512 a k v = some s') : ∃ V, s' = { s with mem := s.mem.write a 64 V } := by
  simp only [State.storeMasked512] at h
  split at h
  · cases h
    exact ⟨_, congrArg (fun m => { s with mem := m })
      (Mem.eq_write_read fun x hx => foldl_qwrites _ _ (qOn_lt k) _ x hx)⟩
  · cases h

/-- Writes of quadwords each within one of `rs` change memory only within them. -/
theorem foldl_qwrites_frame {rs : List Region} {a : Addr} (f : Nat → BitVec 64) :
    ∀ (l : List Nat), (∀ j ∈ l, InRegions rs (State.qAddr a j) 8) → ∀ {m₀ m : Mem}, Frame rs m₀ m →
      Frame rs m₀ (l.foldl (fun m j => m.writeW (State.qAddr a j) (f j)) m)
  | [], _, _, _, h => h
  | j :: l, hl, _, _, h => by
    obtain ⟨r, hr, hc⟩ := hl j List.mem_cons_self
    exact foldl_qwrites_frame f l (fun j h => hl j (List.mem_cons_of_mem _ h)) (h.writeW hr _ hc)

/-- A masked store writes only within the writable regions. -/
theorem State.storeMasked512_frame {s s' : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (h : s.storeMasked512 a k v = some s') : Frame s.wr s.mem s'.mem := by
  simp only [State.storeMasked512] at h
  split at h
  · rename_i hi; cases h
    exact foldl_qwrites_frame _ _ hi (Frame.refl _ _)
  · cases h

/-- A masked load from states with the same memory, the second permitting
at least what the first does. -/
theorem State.loadMasked512_mono {s t : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (hc : ∀ a n, InRegions (s.rd ++ s.wr) a n → InRegions (t.rd ++ t.wr) a n) (hm : t.mem = s.mem)
    (h : s.loadMasked512 a k = some v) : t.loadMasked512 a k = some v := by
  simp only [State.loadMasked512] at h ⊢
  split at h
  · rename_i hi
    split
    · rw [hm]; exact h
    · rename_i hn; exact absurd (fun j hj => hc _ _ (hi j hj)) hn
  · cases h

/-- A masked store from states with the same memory, the second permitting
at least the writes the first does. -/
theorem State.storeMasked512_mono {s s' t : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (hc : ∀ a n, InRegions s.wr a n → InRegions t.wr a n) (hm : t.mem = s.mem)
    (h : s.storeMasked512 a k v = some s') : t.storeMasked512 a k v = some { t with mem := s'.mem } := by
  simp only [State.storeMasked512] at h ⊢
  split at h
  · rename_i hi; cases h
    split
    · rw [hm]
    · rename_i hn; exact absurd (fun j hj => hc _ _ (hi j hj)) hn
  · cases h

/-- Writes of bytes `j < 64` of the 64 bytes at `a` change no byte outside
them. -/
theorem foldl_bwrites {a : Addr} (f : Nat → BitVec 8) :
    ∀ (l : List Nat), (∀ j ∈ l, j < 64) → ∀ (m : Mem) x, 64 ≤ (x - a).toNat →
      l.foldl (fun m j => m.writeW (a + BitVec.ofNat 64 j) (f j)) m x = m x
  | [], _, _, _, _ => rfl
  | j :: l, hl, m, x, hx => by
    simp only [List.foldl_cons]
    rw [foldl_bwrites f l (fun j h => hl j (List.mem_cons_of_mem _ h)) _ x hx]
    have hj := hl j List.mem_cons_self
    simp only [Mem.writeW, Mem.write]
    by_cases h : (x - (a + BitVec.ofNat 64 j)).toNat < 8 / 8
    · exfalso
      have e : x - a = (x - (a + BitVec.ofNat 64 j)) + BitVec.ofNat 64 j := by bv_omega
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] at hx
      have : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega_using [hj])
      rw [this, Nat.mod_eq_of_lt (by omega_using [hx, hj])] at hx
      omega_using [hx, hj, h]
    · simp only [h, ↓reduceIte]

theorem bOn_lt (k : BitVec 64) : ∀ j ∈ State.bOn k, j < 64 := fun _ h =>
  List.mem_range.mp (List.mem_filter.mp h).1

/-- A byte-masked store is a write of the 64 bytes at its address. -/
theorem State.storeMasked512B_eq {s s' : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (h : s.storeMasked512B a k v = some s') : ∃ V, s' = { s with mem := s.mem.write a 64 V } := by
  simp only [State.storeMasked512B] at h
  split at h
  · cases h
    exact ⟨_, congrArg (fun m => { s with mem := m })
      (Mem.eq_write_read fun x hx => foldl_bwrites _ _ (bOn_lt k) _ x hx)⟩
  · cases h

/-- Writes of bytes each within one of `rs` change memory only within them. -/
theorem foldl_bwrites_frame {rs : List Region} {a : Addr} (f : Nat → BitVec 8) :
    ∀ (l : List Nat), (∀ j ∈ l, InRegions rs (a + BitVec.ofNat 64 j) 1) → ∀ {m₀ m : Mem}, Frame rs m₀ m →
      Frame rs m₀ (l.foldl (fun m j => m.writeW (a + BitVec.ofNat 64 j) (f j)) m)
  | [], _, _, _, h => h
  | j :: l, hl, _, _, h => by
    obtain ⟨r, hr, hc⟩ := hl j List.mem_cons_self
    exact foldl_bwrites_frame f l (fun j h => hl j (List.mem_cons_of_mem _ h)) (h.writeW hr _ hc)

/-- A byte-masked store writes only within the writable regions. -/
theorem State.storeMasked512B_frame {s s' : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (h : s.storeMasked512B a k v = some s') : Frame s.wr s.mem s'.mem := by
  simp only [State.storeMasked512B] at h
  split at h
  · rename_i hi; cases h
    exact foldl_bwrites_frame _ _ hi (Frame.refl _ _)
  · cases h

/-- A byte-masked load from states with the same memory, the second
permitting at least what the first does. -/
theorem State.loadMasked512B_mono {s t : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (hc : ∀ a n, InRegions (s.rd ++ s.wr) a n → InRegions (t.rd ++ t.wr) a n) (hm : t.mem = s.mem)
    (h : s.loadMasked512B a k = some v) : t.loadMasked512B a k = some v := by
  simp only [State.loadMasked512B] at h ⊢
  split at h
  · rename_i hi
    split
    · rw [hm]; exact h
    · rename_i hn; exact absurd (fun j hj => hc _ _ (hi j hj)) hn
  · cases h

/-- A byte-masked store from states with the same memory, the second
permitting at least the writes the first does. -/
theorem State.storeMasked512B_mono {s s' t : State} {a : Addr} {k : BitVec 64} {v : BitVec 512}
    (hc : ∀ a n, InRegions s.wr a n → InRegions t.wr a n) (hm : t.mem = s.mem)
    (h : s.storeMasked512B a k v = some s') : t.storeMasked512B a k v = some { t with mem := s'.mem } := by
  simp only [State.storeMasked512B] at h ⊢
  split at h
  · rename_i hi; cases h
    split
    · rw [hm]
    · rename_i hn; exact absurd (fun j hj => hc _ _ (hi j hj)) hn
  · cases h

/-! ## The instructions of `EPubOp` and `EPubLoadOp`

What they change, and that they read only the vector registers, the opmask
registers and the memory at their operand. -/

theorem exec_epub {op : EPubOp} {d : VReg} {s s' : State}
    (h : exec (.epub op d) s = some s') : ∃ l0 l1 l2 l3, s' = s.setVz d l0 l1 l2 l3 := by
  simp only [reduceExec] at h
  split at h <;> cases h; exact ⟨_, _, _, _, rfl⟩

theorem exec_epubLoad {op : EPubLoadOp} {d : VReg} {m : MemOp} {s s' : State}
    (h : exec (.epubLoad op d m) s = some s') : ∃ l0 l1 l2 l3, s' = s.setVz d l0 l1 l2 l3 := by
  simp only [reduceExec] at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, _, _, _, rfl⟩

theorem EPubOp.lane_congr {s t : State} (hv : ∀ r i, t.vz r i = s.vz r i) (hk : t.kreg = s.kreg)
    (op : EPubOp) (d : VReg) (i : Nat) : op.lane t d i = op.lane s d i := by
  have e : ∀ r, t.vz r = s.vz r := fun r => funext (hv r)
  cases op <;> simp only [EPubOp.lane, e, hk]

theorem EPubLoadOp.lane_congr {s t : State} (hv : ∀ r i, t.vz r i = s.vz r i) (hk : t.kreg = s.kreg)
    (op : EPubLoadOp) (v : BitVec 512) (i : Nat) : op.lane t v i = op.lane s v i := by
  cases op <;> simp only [EPubLoadOp.lane, hv, hk]

theorem EPubLoadOp.bytes_le (op : EPubLoadOp) (s : State) : op.bytes s ≤ 64 := by
  cases op with
  | ypermb _ => exact (by decide : 32 ≤ 64)
  | vpexpandb k => exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)

theorem EPubLoadOp.load_eq {op : EPubLoadOp} {s : State} {a : Addr} {v : BitVec 512}
    (h : op.load s a = some v) : v = (s.mem.readW a (8 * op.bytes s)).setWidth 512 := by
  cases op <;> simp only [EPubLoadOp.load, State.loadZ, State.loadZEach] at h <;>
    (split at h <;> cases h; rfl)

/-- `epub` from a state `t` with the registers it reads as in `s`. -/
theorem exec_epub_congr {s t : State} (f : State → State) (hv : ∀ r i, t.vz r i = s.vz r i)
    (hk : t.kreg = s.kreg) (hf : ∀ r l0 l1 l2 l3, t.setVz r l0 l1 l2 l3 = f (s.setVz r l0 l1 l2 l3))
    (op : EPubOp) (d : VReg) : exec (.epub op d) t = (exec (.epub op d) s).map f := by
  simp only [reduceExec]
  split
  · rfl
  · simp only [Option.map_some, EPubOp.lane_congr hv hk, hf]

/-- `epubLoad` from a state `t` with the registers and the memory it reads as in `s`. -/
theorem exec_epubLoad_congr {op : EPubLoadOp} {s t : State} (f : State → State) (hv : ∀ r i, t.vz r i = s.vz r i)
    (hk : t.kreg = s.kreg) (hl : ∀ a, op.load t a = op.load s a)
    (hf : ∀ r l0 l1 l2 l3, t.setVz r l0 l1 l2 l3 = f (s.setVz r l0 l1 l2 l3))
    (d : VReg) {m : MemOp} (he : t.ea m = s.ea m) :
    exec (.epubLoad op d m) t = (exec (.epubLoad op d m) s).map f := by
  simp only [reduceExec, he, hl]
  split
  · rfl
  · simp only [Option.map_map, EPubLoadOp.lane_congr hv hk, hf]; rfl

/-! ## The instructions of `EKOp` and `EMemOp`, and the masked moves of bytes

What they change, and that they read only the vector registers, the opmask
registers and the memory at their operand. -/

theorem exec_ekop {op : EKOp} {d : VReg} {k : KReg} {z : Bool} {s s' : State}
    (h : exec (.ekop op d k z) s = some s') : ∃ l0 l1 l2 l3, s' = s.setVz d l0 l1 l2 l3 := by
  cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
    (obtain ⟨_, -, rfl⟩ := h; exact ⟨_, _, _, _, rfl⟩)

theorem exec_emem {op : EMemOp} {d : VReg} {m : MemOp} {s s' : State}
    (h : exec (.emem op d m) s = some s') : ∃ l0 l1 l2 l3, s' = s.setVz d l0 l1 l2 l3 := by
  simp only [reduceExec] at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, _, _, _, rfl⟩
  · cases h

theorem exec_ememTbl {op : EMemOp} {d : VReg} {m : MemOp} {n : String} {ws : List (BitVec 64)} {s s' : State}
    (h : exec (.ememTbl op d m n ws) s = some s') : ∃ l0 l1 l2 l3, s' = s.setVz d l0 l1 l2 l3 := by
  simp only [reduceExec] at h
  split at h
  · cases h; exact ⟨_, _, _, _, rfl⟩
  · cases h

theorem exec_evMaskLoad8 {wide : Bool} {d : VReg} {k : KReg} {m : MemOp} {s s' : State}
    (h : exec (.evMaskLoad8 wide d k m) s = some s') : ∃ l0 l1 l2 l3, s' = s.setVz d l0 l1 l2 l3 := by
  cases k <;> simp only [reduceExec, reduceCtorEq, Option.map_eq_some_iff] at h <;>
    (obtain ⟨_, -, rfl⟩ := h; exact ⟨_, _, _, _, rfl⟩)

theorem exec_evMaskStore8 {m : MemOp} {k : KReg} {r : VReg} {s s' : State}
    (h : exec (.evMaskStore8 m k r) s = some s') :
    ∃ v, s.storeMasked512B (s.ea m) (s.kreg k) v = some s' := by
  cases k <;> simp only [reduceExec, reduceCtorEq] at h <;> exact ⟨_, h⟩

theorem EKOp.on_congr {s t : State} (h : ∀ r i, t.vz r i = s.vz r i) (op : EKOp) (i : Nat) :
    op.on t i = op.on s i := by
  cases op <;> simp only [EKOp.on, h]

theorem EKOp.off_congr {s t : State} (h : ∀ r i, t.vz r i = s.vz r i) (op : EKOp) (d : VReg) (i : Nat) :
    op.off t d i = op.off s d i := by
  cases op <;> simp only [EKOp.off, h]

theorem EMemOp.lane_congr {s t : State} (h : ∀ r i, t.vz r i = s.vz r i) (op : EMemOp) (d : VReg)
    (v : BitVec 512) (i : Nat) : op.lane t d v i = op.lane s d v i := by
  cases op <;> simp only [EMemOp.lane, h]

/-- `ekop` from a state `t` with the registers it reads as in `s`. -/
theorem exec_ekop_congr {s t : State} (f : State → State) (hv : ∀ r i, t.vz r i = s.vz r i)
    (hk : t.kreg = s.kreg) (hf : ∀ r l0 l1 l2 l3, t.setVz r l0 l1 l2 l3 = f (s.setVz r l0 l1 l2 l3))
    (op : EKOp) (d : VReg) (k : KReg) (z : Bool) :
    exec (.ekop op d k z) t = (exec (.ekop op d k z) s).map f := by
  cases k <;> simp only [reduceExec, Option.map_none, Option.map_map, hk, EKOp.on_congr hv,
    EKOp.off_congr hv, hf] <;> rfl

/-- `emem` from a state `t` with the registers and the memory it reads as in `s`. -/
theorem exec_emem_congr {op : EMemOp} {s t : State} (f : State → State) (hv : ∀ r i, t.vz r i = s.vz r i)
    (hl : ∀ a, t.loadZ a op.bytes = s.loadZ a op.bytes)
    (hf : ∀ r l0 l1 l2 l3, t.setVz r l0 l1 l2 l3 = f (s.setVz r l0 l1 l2 l3))
    (d : VReg) {m : MemOp} (he : t.ea m = s.ea m) :
    exec (.emem op d m) t = (exec (.emem op d m) s).map f := by
  simp only [reduceExec, he, hl]
  split
  · simp only [Option.map_map, EMemOp.lane_congr hv, hf]; rfl
  · rfl

/-- `ememTbl` from a state `t` with the registers it reads as in `s`. -/
theorem exec_ememTbl_congr {op : EMemOp} {s t : State} (f : State → State) (hv : ∀ r i, t.vz r i = s.vz r i)
    (hf : ∀ r l0 l1 l2 l3, t.setVz r l0 l1 l2 l3 = f (s.setVz r l0 l1 l2 l3))
    (d : VReg) {m : MemOp} {n : String} {ws : List (BitVec 64)} (he : t.ea m = s.ea m)
    (hb : t.gpr m.base = s.gpr m.base) (hs : t.syms n = s.syms n) :
    exec (.ememTbl op d m n ws) t = (exec (.ememTbl op d m n ws) s).map f := by
  simp only [reduceExec, he, hb, hs]
  split
  · simp only [Option.map_some, EMemOp.lane_congr hv, hf]
  · rfl

end VG.X86_64
