module

public import SymPlGH.Evaluation.Odd.Record.Words

/-!
# The passage through a word of one letter

The passage through the word `[a]` is the passage through the letter `a`, read on the coordinates of the word
(`wordC_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- The passage through a word of one letter is the passage of the letter. -/
theorem wordC_single {n : ℕ} {dim : Fin n → ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
    (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜) (a : Fin n) (y : WordIdx dim [a]) (v u : Λ)
    (z : WordIdx dim [a]) : wordC c [a] (y, v) (u, z) = c a (y.1, v) (u, z.1) := by
  simp only [wordC, Matrix.of_apply]
  rw [Fintype.sum_eq_single v (fun t ht => by simp [Ne.symm ht])]
  simp

end SymPlGH.Evaluation.Odd.Record
