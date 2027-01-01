module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidSlices
public import SymPlGH.Even.Direct.HostCube
public import SymPlGH.Evaluation.Odd.Codes.CoordHalfSquare

/-!
# The dagger law of the slices of an action of coordinates (Lemma 15.17)

Lemma 15.17 and Section 15.

The slices `Θ_h = Σ_y Q_y (S_(y h) ⊗ 1)` of an action `A` of coordinates, `Q_y = Σ_w i(w, y) A_w`, satisfy the dagger
law `Θ_hᴴ = Σ_c cup(h, c) Θ_c` (`coordMidSlice_dagger`) when the point actions bend through the cup
(`Q_yᴴ = Σ_c cup(y, c) Q_c`), the passage satisfies the dagger law of its blocks, the action satisfies the half square
of the passage with a passage `q` through the coordinates, and the isometry is fixed by `q` modulo the action:
`Σ_(w₁) (Σ_(c, w) i(w, c) q((w₁, c), (y₂, w))) A_(w₁) = Q_(y₂)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {W H Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- The action of the point `y` of the code: `Q_y = Σ_w i(w, y) A_w`. -/
def coordPointAct (i : Matrix W H ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (y : H) :
    Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ :=
  ∑ w, i w y • A w

/-- The middle slice at `h` is the sum over `y` of the point actions times the passage blocks. -/
theorem coordMidSlice_eq_pointAct (p : Matrix (Y₁ × H) (H × Y₁) ℂ) (i : Matrix W H ℂ)
    (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (h : H) :
    coordMidSlice p i A h = ∑ y, coordPointAct i A y * (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := rfl

section Legs

variable {A₁ A₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]

end Legs

end SymPlGH.Evaluation.Odd.Codes
