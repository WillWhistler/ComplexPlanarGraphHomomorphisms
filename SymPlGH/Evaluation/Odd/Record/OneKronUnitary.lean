module

public import SymPlGH.Evaluation.Odd.Record.OneKronIsometry
public import SymPlGH.Evaluation.Odd.Fine.CellTurnTools

@[expose] public section

attribute [local simp] Function.swap

/-!
# A map read as `1 ⊗ U` with an isometric reading between words of the same size has `U` unitary (Lemma 15.17)

See Lemma 15.17.

If an opened map `φ : u → v` is read at the unit as `1 ⊗ U` and `φ† φ = 1`, then `U` is an isometry
(`RecordDatum.isometry_of_unitValC_one_kron`); when the coordinates of the two words have the same size it is unitary,
`U U† = 1` (`RecordDatum.unitary_of_unitValC_one_kron`, from `Fine.unitary_of_isometry_equiv`); a coisometric reading
`φ φ† = 1` gives `U U† = 1` directly (`RecordDatum.coisometry_of_unitValC_one_kron`): the isometry of a selected piece
of the fused letters is unitary, its reading being an isometry and a coisometry (`pieceφ_iso`, `pieceφ_coiso`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A map read as `1 ⊗ U` with a coisometric reading has `U` a coisometry**: from `φ φ† = 1` and
`unitValC φ = 1 ⊗ U`, at any coordinate `r` of the reference, `U U† = 1`. -/
theorem coisometry_of_unitValC_one_kron {u v : List (Fin R.letters)} (φ : R.OMap u v)
    (hcoiso : ocomp laws φ (oadj laws φ) = oid laws v)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) (r : R.Reg) : U * Uᴴ = 1 := by
  have h1 : R.unitValC laws (oid laws v) = 1 := congrArg mat (R.openedHom_oid laws v)
  have h := congrArg (R.unitValC laws) hcoiso
  rw [unitValC_ocomp, unitValC_oadj, hU, h1, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul] at h
  ext i j
  have e := congrFun (congrFun h (r, i)) (r, j)
  simpa only [kroneckerMap_apply, one_apply_eq, one_mul, Matrix.one_apply, Prod.mk.injEq, true_and] using e

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
