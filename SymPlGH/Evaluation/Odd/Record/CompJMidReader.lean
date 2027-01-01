module

public import SymPlGH.Evaluation.Odd.Record.CompJMiddleSquare
public import SymPlGH.Evaluation.Odd.Record.CompReaderAssembly
public import SymPlGH.Evaluation.Odd.Record.Notation
/-!
# The passed partition as a composite with the inverse passage (Lemma 15.17)

Lemma 15.17 (bring X from the exterior past V^v by its half-passage act in the middle),
Lemma 15.17 (the reader and its adjoint are actual).

The passed partition `Θ_x = Σ_l Q_l (S_(ι l, x) ⊗ 1)` of reference points acting in the middle, commuting with the
self-adjoint blocks of the passage `S` of the code through the first letter, is the inverse passage `Sᴴ` beside the
rest of the pair after the matrix `R` placing the action of the reference points in the middle
(`refPassedPartition_eq_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {U H Λ Y : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H] [Fintype Λ] [DecidableEq Λ]
  [Fintype Y] [DecidableEq Y]

/-- **The matrix of an action in the middle**: its entry at an output `y` and an input `((y₁, w), u₂)` is the entry
`(y, (y₁, u₂))` of `Act_w`. -/
def midActMatrix {X : Type} (Act : X → Matrix (U × Y) (U × Y) ℂ) : Matrix (U × Y) ((U × X) × Y) ℂ :=
  fun y w => Act w.1.2 y (w.1.1, w.2)

end Generic

end SymPlGH.Evaluation.Odd.Record
