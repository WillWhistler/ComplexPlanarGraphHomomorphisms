module

public import SymPlGH.Evaluation.Odd.Record.DensityBridge2

/-!
# The spinor list of the phase data

See Section 15.

The block spinors of the shared data, read back in `L′` through `j⁻¹` (`VerShared.phaseSpinors`); when the image of
`j` contains the field of the block coefficients, `j` reads their coordinates as the block coefficients
(`VerShared.j_phaseSpinors_coeff`). Those of the verification data are the block spinors of its shared part
(`phaseSpinors`, `j_phaseSpinors_coeff`). The densities of the spinors are entries of the spinor densities with their
signs (`spinorDensity_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix SpinorList densityVector sgn signOf ActualCollection)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The entries of the spinor density are the sign times the product of a spinor entry and the
conjugate of another. -/
theorem spinorDensity_apply {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2}
    (U : List (Fin p)) (ψ : Spinor spin U) (y : Overlap.WordSiteIdx (pieceSites spin parity) U) (u) :
    spinorDensity (parity := parity) U ψ y u =
      sgn ℂ (spinorDensity.signExp y) *
        (ψ (spinorDensity.rowOf y) * star (ψ (spinorDensity.colOf y))) := by
  cases U with
  | nil => simp [spinorDensity, spinorDensity.signExp, sgn]
  | cons a U => rfl

namespace VerShared

variable (S : VerShared R laws) {L' : ExactFieldPresentation} (j : L'.K →+* ℂ)

/-- **The block spinors of the shared data read in `L′`.** -/
abbrev phaseSpinors : SpinorList L' (pieceSites S.spin S.parity) :=
  ⟨S.blockCount, S.blockSites, fun k l => Function.invFun j (S.blockCoeff k l)⟩

variable {S j} (hfield : (blockScalarField L S.blockCoeff : Set ℂ) ⊆ Set.range j)

include hfield in
/-- The image of a phase spinor coefficient is the block coefficient. -/
theorem j_phaseSpinors_coeff (k : Fin S.blockCount) (l : List ℕ) :
    j ((S.phaseSpinors j).coeff k l) = S.blockCoeff k l :=
  Function.invFun_eq (hfield (Subfield.subset_closure (Or.inl (Or.inr ⟨(k, l), rfl⟩))))

end VerShared

variable (V : VerificationData R laws) {L' : ExactFieldPresentation} (j : L'.K →+* ℂ)

/-- **The block spinors read in `L′`.** -/
abbrev phaseSpinors : SpinorList L' (pieceSites V.spin V.parity) :=
  V.toShared.phaseSpinors j

variable {V j} (hfield : (blockScalarField L V.blockCoeff : Set ℂ) ⊆ Set.range j)

include hfield in
/-- The image of a phase spinor coefficient is the block coefficient. -/
theorem j_phaseSpinors_coeff (k : Fin V.blockCount) (l : List ℕ) :
    j ((phaseSpinors V j).coeff k l) = V.blockCoeff k l :=
  VerShared.j_phaseSpinors_coeff hfield k l

end SymPlGH.Evaluation.Odd.Record
