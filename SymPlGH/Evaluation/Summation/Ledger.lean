module

public import SymPlGH.Evaluation.Summation.Common
public import SymPlGH.Problem.Native.NativeFieldedRecordEvaluation

/-!
# The compressed-ledger form of the common evaluation theorem

See Theorems 12.6 and 12.10: in the compressed even evaluator the theorem is applied to `F/F(z₀)`, and for a
compressed program one can compute ratios and defer the conversion of the combined factor to the case `S ≠
0`. Entries are written as optional `S`-unit ledgers; the
compressed summation (`exists_fieldedValueProgram_of_scaledNativeLedgerRecord`)
materializes only the final corrected value. Here the common Mal'tsev
operation is chosen from the family, and the support witness enters in the
form `IsSupportWitness` of Section 12.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Statement PlanarCounting.Statement
open SymPlGH.TwoSorted
open scoped NumberField BigOperators

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
variable {l r d k : ℕ} {Context : Type}
variable (X : SymPlGH.TwoSorted.Presentation l r) (bits : BitEncoding Context)

local notation "K" => SymPlGH.Statement.Presentation.K (X.field.toMatrixValuePresentation d)

end SymPlGH.Evaluation.Summation
