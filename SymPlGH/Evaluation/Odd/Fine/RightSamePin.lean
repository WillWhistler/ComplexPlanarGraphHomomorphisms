module

public import SymPlGH.Evaluation.Odd.Fine.AssocWhiskerBlock

/-!
# The action in the middle against a right action at one pin (Lemmas 15.17 and 13.19)

Lemma 15.17, Lemmas 13.19 and 15.17 (the tensor rules; for a word take successive passages).

At a pin `s`, let `Θ` be the block of an action in the middle out of `(M ⊗ X) ⊗ N` into `M ⊗ N`, `G` the block of
the right action `α ≫ (M ◁ A)` of a word `B` on `M ⊗ N`, and `Φ` the block of `α ≫ ((M ⊗ X) ◁ A)`, whose entries
are `∑_t B^(M⊗X)_(t s) ⊗ A_t` (the pin of the action passes `M ⊗ X`). If the square `G (Θ ⊗ 1) = Θ Φ` holds, the
blocks `B^(M⊗X)_(t s) = ∑_y B^M_(y s) ⊗ B^X_(t y)` are successive and the blocks `B^M_(y s)` multiply as columns of a
magic passage, then the slices `Mid_h = Θ(·, (·, h, ·))` with the pin moved past `M` to `x` satisfy
`G ((Mid_h (B^M_(x s) ⊗ 1)) ⊗ 1) = ∑_(t, h') B^X_(t x)[h', h] • Mid_h' (B^M_(x s) ⊗ A_t)` (`rightSlice_samePin`).
Where the word of `X` is crossed literally at `x` this is the plain commutation
`G ((Mid_h (B^M_(x s) ⊗ 1)) ⊗ 1) = (Mid_h (B^M_(x s) ⊗ 1)) G` (`rightSlice_comm_of_literal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {Mc Xc Nc Bc MN MX U T Z : Type} [Fintype Mc] [DecidableEq Mc] [Fintype Xc] [DecidableEq Xc]
  [Fintype Nc] [DecidableEq Nc] [Fintype Bc] [DecidableEq Bc] [Fintype MN] [DecidableEq MN] [Fintype MX]
  [DecidableEq MX] [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T] [Fintype Z]

/-- The slice of a block out of `(M ⊗ X) ⊗ N` at the coordinate `h` of `X`. -/
def midSlice (eMN : MN ≃ Mc × Nc) (eMX : MX ≃ Mc × Xc) (eU : U ≃ MX × Nc) (Θ : Matrix MN U ℂ) (h : Xc) :
    Matrix MN MN ℂ :=
  Matrix.of fun w v => Θ w (eU.symm (eMX.symm ((eMN v).1, h), (eMN v).2))

end SymPlGH.Evaluation.Odd.Fine
