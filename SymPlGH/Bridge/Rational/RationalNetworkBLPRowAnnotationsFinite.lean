module

public import SymPlGH.Complexity.Structured.RationalNetworkBLPRowAnnotationsProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPMatrixProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPOccurrenceRowProgram
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Complexity.Structured.RationalNetworkBLPMarginalRowProgram
/-!
# Finite readout of compact network BLP annotations

The compact input has one occurrence index per allowed tuple and one
wire record carrying endpoint indices and tuple labels. The physical
expander produces the row annotations used by the BLP matrix printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

variable {v e n a : ℕ}

/-- One compact finite-table input for BLP row annotation expansion. -/
def rationalNetworkBLPCompactInput
    (D : FiniteNetworkBasicLP v e n a) :
    (List Unit × List ℕ) ×
      (List Unit ×
        List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))) :=
  ((List.ofFn fun _ : Fin v => (),
      List.ofFn fun tuple : Fin n => (D.occurrence tuple).val),
    (List.ofFn fun _ : Fin a => (),
      List.ofFn (fun wire : Fin e =>
        (((D.positiveEnd wire).val,
            (D.negativeEnd wire).val),
          List.ofFn fun tuple : Fin n =>
            (((D.occurrence tuple).val,
                (D.positiveLabel wire tuple).val),
              (D.negativeLabel wire tuple).val)))))

end SymPlGH.Bridge
