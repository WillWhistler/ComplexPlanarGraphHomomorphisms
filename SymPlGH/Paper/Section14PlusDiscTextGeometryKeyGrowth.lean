module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeysP

/-!
# Polynomial bounds for the detached tree fold

The bound for a program on a pair uses the sum of the two input sizes.
The factor of two in the encoding of the first component is absorbed
into the coefficient of the bound.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- A numerical function bounded by a single power of the input size plus one. -/
def dPoly (f : ℕ → ℕ) : Prop := ∃ C e : ℕ, ∀ n, f n ≤ C * (n + 1) ^ e

theorem dPoly_const (a : ℕ) : dPoly (fun _ => a) :=
  ⟨a, 0, fun _ => by simp⟩

theorem dPoly_id : dPoly (fun n => n) :=
  ⟨1, 1, fun _ => by simp⟩

theorem dPoly.add {f g : ℕ → ℕ} (hf : dPoly f) (hg : dPoly g) : dPoly (fun n => f n + g n) := by
  obtain ⟨a, k, ha⟩ := hf
  obtain ⟨b, l, hb⟩ := hg
  refine ⟨a + b, max k l, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
    ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

theorem dPoly.mul {f g : ℕ → ℕ} (hf : dPoly f) (hg : dPoly g) : dPoly (fun n => f n * g n) := by
  obtain ⟨a, k, ha⟩ := hf
  obtain ⟨b, l, hb⟩ := hg
  refine ⟨a * b, k + l, fun n => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (ha n) (hb n)

theorem dPoly.pow {f : ℕ → ℕ} (hf : dPoly f) (k : ℕ) : dPoly (fun n => f n ^ k) := by
  obtain ⟨a, e, ha⟩ := hf
  refine ⟨a ^ k, e * k, fun n => ?_⟩
  rw [pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (ha n) k

theorem dPoly.comp {f g : ℕ → ℕ} (hf : dPoly f) (hg : dPoly g) : dPoly (fun n => f (g n)) := by
  obtain ⟨a, e, ha⟩ := hf
  obtain ⟨C, k, h⟩ := (dPoly_const a).mul ((hg.add (dPoly_const 1)).pow e)
  exact ⟨C, k, fun n => (ha (g n)).trans (h n)⟩

private theorem dPoly_bound (C e : ℕ) :
    dPoly (fun n => C * (n + 1) ^ e) ∧ Monotone (fun n : ℕ => C * (n + 1) ^ e) :=
  ⟨⟨C, e, fun _ => le_rfl⟩, fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) e)⟩

/-- A monotone polynomial bound on the output of one step in terms of both input sizes. -/
theorem dPoly_step {Y : Type} {eY : BitEncoding Y}
    (p : Program (DJ Y) (List DItem × KeyList) (prodBitEncoding dstB eY) dstB) :
    ∃ B : ℕ → ℕ, dPoly B ∧ Monotone B ∧ ∀ (st : List DItem × KeyList) y,
      dstB.size (p.run (st, y)) ≤ B (dstB.size st + eY.size y) := by
  obtain ⟨C, e, h⟩ := p.outputSize
  obtain ⟨hp, hm⟩ := dPoly_bound (C * 2 ^ e) e
  refine ⟨_, hp, hm, fun st y => (h (st, y)).trans ?_⟩
  have hi : (prodBitEncoding dstB eY).size (st, y) + 1 ≤ 2 * (dstB.size st + eY.size y + 1) := by
    rw [prodBitEncoding_size dstB eY]
    dsimp only
    omega
  rw [Nat.mul_assoc C, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left hi e)

/-- A monotone polynomial bound on the word program read from the context. -/
theorem dPoly_ws {Y : Type} {eY : BitEncoding Y} (p : Program Y WordProgram eY programBits) :
    ∃ W : ℕ → ℕ, dPoly W ∧ Monotone W ∧ ∀ y, programBits.size (p.run y) ≤ W (eY.size y) := by
  obtain ⟨C, e, h⟩ := p.outputSize
  obtain ⟨hp, hm⟩ := dPoly_bound C e
  exact ⟨_, hp, hm, h⟩

end SymPlGH.Paper.Section14Composite
