module

public import VerifiedGarbage.Proof.Argon2.X86_64.Initialize
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Argon2.Contract

/-! # XOR the permuted block with R and write the output -/

@[expose] public section

namespace VG.Proof.Argon2.X86_64

open VG VG.X86_64 VG.Spec.Argon2

/-- A prefix of the output block has been written. -/
def Written (m : Mem) (out : Addr) (r : Block) (n : Nat) : Prop :=
  ∀ i : Fin 128, i.val < n → m.readW (off out (8 * i.val)) 64 = r[i]

theorem written_step {m : Mem} {out : Addr} {r : Block} {n : Nat}
    (hn : n < 128) (h : Written m out r n) :
    Written (m.writeW (off out (8 * n)) r[n]) out r (n + 1) := by
  intro i hi
  by_cases he : i.val = n
  · subst n
    exact Mem.readW_writeW_self64 _ _ _
  · rw [Mem.readW_writeW_sep (Offset.sep out (by omega_using [he]) (by omega_using []) (by omega_using [hn])) (by decide)]
    exact h i (by omega_using [hi, he])

theorem scratch_unchanged {m m' : Mem} {out p : Addr} (hf : Frame [⟨out, 1024⟩] m m')
    (hd : (⟨p, 4096⟩ : Region).Disjoint ⟨out, 1024⟩) {d : Nat} (hd' : d + 8 ≤ 4096) :
    m'.readW (off p d) 64 = m.readW (off p d) 64 :=
  hf.readW (r := ⟨p, 4096⟩) (Offset.contains_base p hd' (by omega_using [hd']))
    (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hd) (by decide)

/-- Finish a run of words from the current cursors. -/
theorem finish_range (n : Nat) {offset : Nat} (hn : offset + n ≤ 128) (s : State) {p out : Addr}
    (hs : Scratch s p offset) (ho : s.gpr .rdi = cursor out offset)
    (hw : (⟨out, 1024⟩ : Region) ∈ s.wr) (hd : (⟨p, 4096⟩ : Region).Disjoint ⟨out, 1024⟩)
    {m : Mem} (hi : Written s.mem out (xorBlock (working m p) (blockAt m p)) offset)
    (frame : Frame [⟨out, 1024⟩] m s.mem) :
    WP isa (.block ((List.range' offset n).flatMap (fun i => Impl.Argon2.X86_64.finishWord i offset))) s fun t =>
      Written t.mem out (xorBlock (working m p) (blockAt m p)) (offset + n) ∧
      Frame [⟨out, 1024⟩] m t.mem ∧ CopyKeeps s t := by
  induction n with
  | zero => exact WP.block_nil ⟨hi, frame, CopyKeeps.refl s⟩
  | succ n ih =>
    simp only [← List.range'_append_1, List.flatMap_append]
    apply WP.block_append
    refine (ih (by omega_using [hn])).mono ?_
    rintro t ⟨ht, hf, hk⟩
    let j : Fin 128 := ⟨offset + n, by omega_using [hn]⟩
    have lo : offset ≤ j.val := Nat.le_add_right _ _
    have addr : off (t.gpr .rdi) (8 * (j.val - offset)) = off out (8 * j.val) := by
      rw [hk.1 _ (by decide), ho]; simpa only [Nat.zero_add] using cursor_word out lo 0
    have inside : (⟨out, 1024⟩ : Region).Contains (off out (8 * j.val)) 8 :=
      Offset.contains_base out (by omega_using [j.isLt]) (by omega_using [j.isLt])
    refine (finishWord_ok t (hs.of_copy hk) j lo (by rw [addr, hk.2.2]; exact ⟨_, hw, inside⟩)).mono ?_
    rintro u ⟨hm, hreg, hr, hw'⟩
    have hv : word t.mem p j.val ^^^ t.mem.readW (off p (8 * j.val)) 64 =
        (xorBlock (working m p) (blockAt m p))[j] := by
      rw [xorBlock_get, working_get, blockAt_get]
      simp only [word, scratch_unchanged hf hd (d := 1024 + 8 * j.val) (by omega_using [j.isLt]),
        scratch_unchanged hf hd (d := 8 * j.val) (by omega_using [j.isLt])]
    refine ⟨?_, ?_, hk.trans ⟨hreg, hr, hw'⟩⟩
    · rw [hm, addr, hv]
      exact written_step j.isLt ht
    · rw [hm, addr]
      exact hf.writeW (r := ⟨out, 1024⟩) (by simp) _ inside

theorem written_block {m : Mem} {out : Addr} {r : Block} (h : Written m out r 128) :
    blockAt m out = r := by
  apply Vector.ext
  intro i hi
  have he := h ⟨i, hi⟩ hi
  rw [← blockAt_get m out ⟨i, hi⟩] at he
  exact he

end VG.Proof.Argon2.X86_64
