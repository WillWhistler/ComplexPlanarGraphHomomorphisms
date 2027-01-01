module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthHorizontalMachine
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalIdentifyLast
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Uniform inverse-curl code from one fixed one-wire gadget

The one-wire inverse diagonal is the only palette-dependent curl code.
The standard TM2 places it after any unary number of identity wires.
This removes the need to supply a fresh actual inverse-curl gadget at
each shrinking identification width, once this fixed local gadget is
available. Its projective scalar remains explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- One fixed physical one-wire inverse-curl code is padded on the
left by actual identity wires. -/
noncomputable def actualFixedInverseCurlWriter
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1) :
    Program ℕ (ActualPaletteAnyWidthOperator palette)
      unaryNatBitEncoding
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let U := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let identity := actualPaletteAnyWidthIdentityProgramRawBacked
    palette signatureEncoding
  let curl := constant U A inverseCurl.asAnyWidth
  exact (actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked
    palette signatureEncoding).comp
      (identity.fanout curl)

/-- The inverse-curl writer prints the inverse curl gadget built from the fixed one-wire gadget. -/
@[simp] theorem actualFixedInverseCurlWriter_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1)
    (left : ℕ) :
    ((actualFixedInverseCurlWriter palette signatureEncoding
      inverseCurl).run left).val =
      AnyWidthOperator.horizontalJuxtapose
        (⟨left, OrderedGadget.identity F d left⟩ :
          AnyWidthOperator F d) inverseCurl.asAnyWidth.val := by
  rfl

/-- The fixed one-wire reciprocal diagonal produces the exact
projective inverse curl at every width. -/
theorem actualFixedInverseCurlWriter_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (weight : Domain d → Domain d → F)
    (inverseCurl : ActualPaletteFixedWidthOperator palette 1)
    (scalar : Fˣ)
    (hinverseCurl : inverseCurl.val.operatorMatrix =
      (scalar : F) • Matrix.diagonal
        (fun assignment : Fin 1 → Domain d =>
          (weight (assignment 0) (assignment 0))⁻¹))
    (left : ℕ) :
    ∃ wide : ActualPaletteFixedWidthOperator palette (left + 1),
      (actualFixedInverseCurlWriter palette signatureEncoding
        inverseCurl).run left = wide.asAnyWidth ∧
      wide.val.operatorMatrix =
        (scalar : F) • Matrix.diagonal
          (fun assignment : Fin (left + 1) → Domain d =>
            (adjacentCurlTable left weight assignment)⁻¹) := by
  let output := (actualFixedInverseCurlWriter palette
    signatureEncoding inverseCurl).run left
  have hwidth : output.val.1 = left + 1 := by
    rw [actualFixedInverseCurlWriter_run_val]
    rfl
  let wide : ActualPaletteFixedWidthOperator palette (left + 1) :=
    ⟨hwidth ▸ output.val.2, by
      cases hwidth
      exact output.property⟩
  refine ⟨wide, ?_, ?_⟩
  · apply Subtype.ext
    cases hwidth
    rfl
  · classical
    ext row column
    have hmatrix :=
      actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked_matrix
        palette signatureEncoding
        ((actualPaletteAnyWidthIdentityProgramRawBacked palette
          signatureEncoding).run left)
        inverseCurl.asAnyWidth row column
    change output.val.2.operatorMatrix row column = _ at hmatrix
    change wide.val.operatorMatrix row column = _
    rw [show wide.val.operatorMatrix row column =
      output.val.2.operatorMatrix row column from by
        cases hwidth
        rfl]
    rw [hmatrix]
    change (OrderedGadget.identity F d left).operatorMatrix
        (row ∘ Fin.castAdd 1) (column ∘ Fin.castAdd 1) *
      inverseCurl.val.operatorMatrix
        (row ∘ Fin.natAdd left) (column ∘ Fin.natAdd left) = _
    rw [OrderedGadget.operatorMatrix_identity, hinverseCurl]
    simp only [Matrix.one_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hleft : row ∘ Fin.castAdd 1 =
        column ∘ Fin.castAdd 1
    · by_cases hright : row ∘ Fin.natAdd left =
          column ∘ Fin.natAdd left
      · have hrow : row = column := by
          calc
            row = Fin.append (row ∘ Fin.castAdd 1)
                (row ∘ Fin.natAdd left) :=
              Fin.append_castAdd_natAdd.symm
            _ = Fin.append (column ∘ Fin.castAdd 1)
                (column ∘ Fin.natAdd left) := by
              rw [hleft, hright]
            _ = column := Fin.append_castAdd_natAdd
        subst column
        simp [adjacentCurlTable, Fin.last, Fin.natAdd]
      · have hrow : row ≠ column := by
          intro heq
          exact hright (by rw [heq])
        simp [hleft, hright, hrow]
    · have hrow : row ≠ column := by
        intro heq
        exact hleft (by rw [heq])
      simp [hleft, hrow]

end SymPlGH.Bridge
