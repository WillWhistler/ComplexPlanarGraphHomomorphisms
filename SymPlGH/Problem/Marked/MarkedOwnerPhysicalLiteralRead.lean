module

public import SymPlGH.Problem.Marked.MarkedOwnerLiteralPayment
public import SymPlGH.Problem.Native.NativeBankPayments

/-!
# Read a literal paid rectangle in physical port coordinates
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH CategoryTheory
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {A B : MarkedOwnerCut.Category R embed}

local notation "Colour" => Fin l ⊕ Fin r

/-- The same occupied chart in the order of its marked ports. -/
def Chart.physicalMatrix (J : Chart R embed A) (a : MeasuredCut A) :
    Matrix (Fin a.ports.length → Colour) J.Index ℂ :=
  J.matrix.submatrix (a.ports.numbering Colour).symm id

/-- Reading the original port numbering is an isometry. -/
theorem Chart.physicalMatrix_isometry (J : Chart R embed A) (a : MeasuredCut A) :
    (J.physicalMatrix a)ᴴ * J.physicalMatrix a = 1 := by
  unfold Chart.physicalMatrix
  rw [Matrix.conjTranspose_submatrix]
  change J.matrixᴴ.submatrix (Equiv.refl J.Index) (a.ports.numbering Colour).symm *
    J.matrix.submatrix (a.ports.numbering Colour).symm (Equiv.refl J.Index) = _
  rw [Matrix.submatrix_mul_equiv]
  exact J.isometry

/-- The literal marked table reads the same normalized map
with the exact original cut-length ratio and field payment. -/
theorem LiteralPayment.table_inPhysicalCharts {a : MeasuredCut A} {b : MeasuredCut B} {f : A ⟶ B}
    (pay : LiteralPayment a b f) (J : Chart R embed A) (K : Chart R embed B) :
    pay.marked.table.map embed = a.multiplier b pay.payment •
      (K.physicalMatrix b * J.read K f * (J.physicalMatrix a)ᴴ) := by
  let e := a.ports.numbering Colour
  let d := b.ports.numbering Colour
  have read := pay.read
  change (pay.marked.table.map embed).submatrix d e = a.multiplier b pay.payment • fullRead R embed f at read
  rw [J.fullRead_eq K f] at read
  have table := congrArg (fun M => M.submatrix d.symm e.symm) read
  have restore : ((pay.marked.table.map embed).submatrix d e).submatrix d.symm e.symm =
      pay.marked.table.map embed := by
    ext y x
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  rw [restore,Matrix.submatrix_smul] at table
  rw [table]
  congr 1

end SymPlGH.TwoSorted.MarkedOwnerCut
