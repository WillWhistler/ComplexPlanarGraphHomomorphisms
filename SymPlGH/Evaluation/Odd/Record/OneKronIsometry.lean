module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Evaluation.Odd.Record.RecordChainRead
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedReadings

@[expose] public section

attribute [local simp] Function.swap

/-!
# A map read as `1 ⊗ U` with an isometric reading has `U` an isometry (Lemma 15.17)

See Lemma 15.17.

If an opened map `φ` is read at the unit as `1 ⊗ U` and `φ† φ = 1`, then `U† U = 1`
(`RecordDatum.isometry_of_unitValC_one_kron`). With the isometric reading of a piece of the fused letters
(`RecordDatum.RecordVacua.FusedLetters.pieceφ_iso`) and its reading `1 ⊗ U` (`RNatCell.CellBentData.unitValC_pieceφ`)
this makes the matrix `U` of a selected piece an isometry: the premise `Uᴴ U = 1` of the factoring of the slices.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A map read as `1 ⊗ U` with an isometric reading has `U` an isometry**: from `φ† φ = 1` and
`unitValC φ = 1 ⊗ U`, at any coordinate `r` of the reference, `U† U = 1`. -/
theorem isometry_of_unitValC_one_kron {u v : List (Fin R.letters)} (φ : R.OMap u v)
    (hiso : ocomp laws (oadj laws φ) φ = oid laws u)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) (r : R.Reg) : Uᴴ * U = 1 := by
  have h1 : R.unitValC laws (oid laws u) = 1 := congrArg mat (R.openedHom_oid laws u)
  have h := congrArg (R.unitValC laws) hiso
  rw [unitValC_ocomp, unitValC_oadj, hU, h1, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul] at h
  ext i j
  have e := congrFun (congrFun h (r, i)) (r, j)
  simpa only [kroneckerMap_apply, one_apply_eq, one_mul, Matrix.one_apply, Prod.mk.injEq, true_and] using e

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
