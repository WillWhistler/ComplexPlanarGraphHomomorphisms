module

public import SymPlGH.Statement.FieldLedgerOutputLength
public import SymPlGH.Problem.PaperBOAlgorithm
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedOutputSize
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode

/-!
# Recover a fielded answer from its compressed native value

The original marked graph and its fixed number-field encoding
pay for the output. The bound includes the unary field occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Statement SymPlGH.Bridge PlanarCounting.Statement
open scoped NumberField

variable {l r d k : ℕ} (P : Presentation l r)

abbrev FieldedLedgerOutput.Q (P : Presentation l r) := P.field.toMatrixValuePresentation d
open FieldedLedgerOutput

/-- Transport the fielded answer length bound to the coordinate
encoding used by the scalar ledger. -/
theorem fieldedValue_coordinateOutputSize :
    PolynomialOutputSize (fieldedInputBits P) (Q (d := d) P).bitEncoding (fieldedValue P) := by
  let value := (PlanarHomFieldAnswerRecode.source_to_presentation_bits P.field.planarHomBasis (Q (d := d) P)
    (LinearMap.id : P.field.K →ₗ[ℚ] P.field.K)).toLocalProgram (Q (d := d) P).bitEncoding (fun _ => rfl)
  exact value.outputSize.comp (fieldedValue_polynomialOutputSize P)

end SymPlGH.TwoSorted
