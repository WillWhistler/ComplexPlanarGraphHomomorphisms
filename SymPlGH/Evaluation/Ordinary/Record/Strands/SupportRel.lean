module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TransitionCoords

/-!
# Supports of strand programs

The words where a state can be nonzero (`SuppIn`) are carried through each move by the support
relation of its letter: a matrix letter changes one coordinate along a nonzero entry, a cup inserts a
pair with a nonzero kernel entry, a cap removes one, a crossing exchanges two coordinates
(`suppIn_mat`, `suppIn_cup`, `suppIn_cap`, `suppIn_cross`). The kernel of a program from the word
`x` is supported where the run from the point state at `x` is (`suppIn_delta`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {K : Type} [Field K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- A state is supported in a set of words. -/
def SuppIn (ψ : List (Fin d) → K) (S : List (Fin d) → Prop) : Prop := ∀ w, ψ w ≠ 0 → S w

/-- The delta state at `x` is supported on `{x}`. -/
theorem suppIn_delta (x : List (Fin d)) : SuppIn (delta (K := K) x) (fun w => w = x) := by
  intro w h
  by_contra hw
  exact h (by simp [delta, hw])

/-- A matrix step preserves supports along the step. -/
theorem suppIn_mat {ψ : List (Fin d) → K} {S : List (Fin d) → Prop} (hψ : SuppIn ψ S) (i : ℕ)
    (A : Matrix (Fin d) (Fin d) K) :
    SuppIn (step par (.mat i A) ψ) fun w => i < w.length ∧ ∃ x, A (at' w i) x ≠ 0 ∧ S (w.set i x) := by
  intro w h
  simp only [step] at h
  split_ifs at h with hi
  · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨hi, x, left_ne_zero_of_mul hx, hψ _ (right_ne_zero_of_mul hx)⟩
  · exact absurd rfl h

/-- A cup step preserves supports along the step. -/
theorem suppIn_cup {ψ : List (Fin d) → K} {S : List (Fin d) → Prop} (hψ : SuppIn ψ S) (i : ℕ)
    (A : Matrix (Fin d) (Fin d) K) :
    SuppIn (step par (.cup i A) ψ) fun w => i + 1 < w.length ∧ A (at' w (i + 1)) (at' w i) ≠ 0 ∧
      S (eraseTwo w i) := by
  intro w h
  simp only [step] at h
  split_ifs at h with hi
  · exact ⟨hi, left_ne_zero_of_mul h, hψ _ (right_ne_zero_of_mul h)⟩
  · exact absurd rfl h

/-- A cap step preserves supports along the step. -/
theorem suppIn_cap {ψ : List (Fin d) → K} {S : List (Fin d) → Prop} (hψ : SuppIn ψ S) (i : ℕ)
    (A : Matrix (Fin d) (Fin d) K) :
    SuppIn (step par (.cap i A) ψ) fun w => i ≤ w.length ∧ ∃ x y, A y x ≠ 0 ∧ S (insertTwo w i x y) := by
  intro w h
  simp only [step] at h
  split_ifs at h with hi
  · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨hi, x, y, left_ne_zero_of_mul hy, hψ _ (right_ne_zero_of_mul hy)⟩
  · exact absurd rfl h

/-- A crossing step preserves supports along the step. -/
theorem suppIn_cross {ψ : List (Fin d) → K} {S : List (Fin d) → Prop} (hψ : SuppIn ψ S) (i : ℕ) :
    SuppIn (step par (.cross i) ψ) fun w => i + 1 < w.length ∧ S (swapAt w i) := by
  intro w h
  simp only [step] at h
  split_ifs at h with hi
  · exact ⟨hi, hψ _ (right_ne_zero_of_mul h)⟩
  · exact absurd rfl h

/-- Supports are preserved under enlarging the support set. -/
theorem suppIn_mono {ψ : List (Fin d) → K} {S S' : List (Fin d) → Prop} (hψ : SuppIn ψ S)
    (h : ∀ w, S w → S' w) : SuppIn ψ S' := fun w hw => h w (hψ w hw)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
