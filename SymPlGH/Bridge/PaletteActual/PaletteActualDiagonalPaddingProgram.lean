module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthHorizontalMachine
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix
public import SymPlGH.Complexity.Structured.Product

/-!
# Source-paid padding of an actual diagonal operator

A standard TM2 attaches the actual identity on a supplied unary number
of wires to the right of a complete actual operator code. For a
diagonal operator this gives the diagonal of the original table on the
first block of wires, with no scalar or new palette signature.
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

/-- Juxtapose a complete actual operator with an identity whose width
is paid for in unary by the source. -/
noncomputable def actualDiagonalRightPaddingProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette × ℕ)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        unaryNatBitEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let N := unaryNatBitEncoding
  let source : Program _ _ (prodBitEncoding A N) A := projectFirst A N
  let width : Program _ _ (prodBitEncoding A N) N := projectSecond A N
  let identity :=
    (actualPaletteAnyWidthIdentityProgramRawBacked palette
      signatureEncoding).comp width
  exact (actualPaletteAnyWidthHorizontalJuxtaposeProgramRawBacked
    palette signatureEncoding).comp (source.fanout identity)

/-- The diagonal padding program writes the padded boundary. -/
theorem actualDiagonalRightPaddingProgram_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : ActualPaletteAnyWidthOperator palette)
    (padding : ℕ) :
    ((actualDiagonalRightPaddingProgram palette
      signatureEncoding).run (source, padding)).val =
      source.val.horizontalJuxtapose
        (⟨padding, OrderedGadget.identity F d padding⟩ :
          AnyWidthOperator F d) := by
  rfl

/-- A supplied actual width-`width` diagonal becomes the exact
diagonal table on the first `width` wires of a larger cable. -/
theorem actualDiagonalRightPaddingProgram_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width padding : ℕ)
    (table : (Fin width → Domain d) → F)
    (source : ActualPaletteFixedWidthOperator palette width)
    (hsource : source.val.operatorMatrix = Matrix.diagonal table) :
    ∃ result : ActualPaletteFixedWidthOperator palette (width + padding),
      (actualDiagonalRightPaddingProgram palette
        signatureEncoding).run (source.asAnyWidth, padding) =
          result.asAnyWidth ∧
      result.val.operatorMatrix = Matrix.diagonal
        (fun input : Fin (width + padding) → Domain d =>
          table (input ∘ Fin.castAdd padding)) := by
  let padded := (actualDiagonalRightPaddingProgram palette
    signatureEncoding).run (source.asAnyWidth, padding)
  have hpadded : padded.val =
      (⟨width + padding,
        source.val.horizontalJuxtapose
          (OrderedGadget.identity F d padding)⟩ :
            AnyWidthOperator F d) :=
    actualDiagonalRightPaddingProgram_run_val palette
      signatureEncoding source.asAnyWidth padding
  have hactual : source.val.horizontalJuxtapose
      (OrderedGadget.identity F d padding) ∈
      (paletteRectangularGadgetClass palette).allowed
        (width + padding) (width + padding) := by
    have h := padded.property
    rw [hpadded] at h
    exact h
  let result : ActualPaletteFixedWidthOperator palette
      (width + padding) :=
    ⟨source.val.horizontalJuxtapose
      (OrderedGadget.identity F d padding), hactual⟩
  refine ⟨result, ?_, ?_⟩
  · apply Subtype.ext
    exact hpadded
  · classical
    change (source.val.horizontalJuxtapose
      (OrderedGadget.identity F d padding)).operatorMatrix = _
    ext row column
    rw [OrderedGadget.operatorMatrix_horizontalJuxtapose,
      hsource, OrderedGadget.operatorMatrix_identity]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hleft : row ∘ Fin.castAdd padding =
        column ∘ Fin.castAdd padding
    · by_cases hright : row ∘ Fin.natAdd width =
          column ∘ Fin.natAdd width
      · have hrow : row = column := by
          calc
            row = Fin.append (row ∘ Fin.castAdd padding)
                (row ∘ Fin.natAdd width) :=
              Fin.append_castAdd_natAdd.symm
            _ = Fin.append (column ∘ Fin.castAdd padding)
                (column ∘ Fin.natAdd width) := by
              rw [hleft, hright]
            _ = column := Fin.append_castAdd_natAdd
        simp [hleft, hright, hrow]
      · have hrow : row ≠ column := by
          intro heq
          exact hright (by rw [heq])
        simp [hleft, hright, hrow]
    · have hrow : row ≠ column := by
        intro heq
        exact hleft (by rw [heq])
      simp [hleft, hrow]

end SymPlGH.Bridge
