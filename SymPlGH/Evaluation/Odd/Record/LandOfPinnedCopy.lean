module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaderCopy
/-!
# A block lands on a refined piece from the pinned form of its turned operator (Lemma 15.17)

Lemma 15.17 (the copy at slot `i` read through the bundle columns of the centre),
Lemma 15.17 (the outer copy lands on the middle summand at the copied pin).

The turned operator of a block on the cut unit has the pinned form `T = c Σ_((h, h'), t) α (F_t w(h, h') R_h) β ⊗
Q_(h', t)`, with `β α = 1` (the slot twist and its inverse), the pins `F_t`, the right multiplications `R_h` and the
pinned readings `Q_(h', t)` of the columns. If on the copy `M K₀ = (L ⊗ (A ⊗ B)) K₀` of the old-place cut the twisted
pins select `t_a`, the column `h'` at `t_a` reads through `A` as the part `σ'_(h')` of the slice `σ_(h')`, the rest of
the slice vanishes on `K₀`, the twisted right multiplications commute with `L` and `K₀`, the slices with `K₀`, and the
place cut `D = Σ w(h, h') (R'_h ⊗ 1)(1 ⊗ (σ_(h') ⊗ 1))` is idempotent, then `T` (extended by the identity of the
second letter) fixes `M K₀ D` (`land_of_pinnedCopy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r Y₁ Y₂ T H : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype T] [DecidableEq T] [Fintype H]

/-- The place cut of a refined piece from the twisted right multiplications and the slices:
`D = Σ_(h, h') w(h, h') (α R_h β ⊗ 1)(1 ⊗ (σ_(h') ⊗ 1))`. -/
def pinnedPlaceCut (α β : Matrix r r ℂ) (w : H × H → ℂ) (Rr : H → Matrix r r ℂ) (σ : H → Matrix Y₁ Y₁ ℂ) :
    Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ :=
  ∑ h, ∑ h', w (h, h') • (((α * Rr h * β) ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) *
    ((1 : Matrix r r ℂ) ⊗ₖ (σ h' ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))))

end SymPlGH.Evaluation.Odd.Record
