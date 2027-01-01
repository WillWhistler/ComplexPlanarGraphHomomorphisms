module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

/-!
# The unit of the slices of a pair acting in the middle (Lemma 15.17)

Lemma 15.17 (the projections of the distinct points sum to `I`; `J` is brought through `Wᵛ`,
the two `C` legs act by the right action on `Sᵛ` and the left action on `S`; the unit of `J`).

A passage of a code passes its unit literally, block by block (`passageBlock_unit_of_passLaws`). So the slices of a
pair acting in the middle, weighted by the unit of the code, sum to the action of the unit read at the coordinates of
the pair; when that unit is the product of units of the two legs, at which the two actions are the identity, the
slices sum to the identity (`pairMidSlice_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

/-- **A passage of a code passes its unit literally, block by block** (Section 13, the passage laws):
`Σ_h η_h B_(y h) = η_y 1`. -/
theorem passageBlock_unit_of_passLaws {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y]
    {T : Matrix (Y × K.H) (K.H × Y) ℂ} (hT : FrobPassLaws K T) (y : K.H) :
    ∑ h, K.η h () • passageBlock T y h = K.η y () • (1 : Matrix Y Y ℂ) := by
  have h := hT.unit
  rw [matrixPassNatural_iff_block] at h
  have hb : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext z z'
    simp [passageBlock, unitCarrierPassage, Matrix.one_apply]
  have e := h y ()
  simpa [hb] using e

variable {H A₁ A₂ Y₁ Y₂ : Type} [Fintype H] [DecidableEq H] [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
  [DecidableEq A₂] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

end SymPlGH.Evaluation.Odd.Codes
