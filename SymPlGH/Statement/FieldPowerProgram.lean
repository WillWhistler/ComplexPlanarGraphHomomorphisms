module

public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import Mathlib.Tactic

/-!
# Unary exponentiation in a fixed presented field

One physical unit marker pays for each multiplication factor. A
standard retained-word row writes the base value once per marker; the
costed fixed-field list-product machine multiplies that row.
The complete repeated row and every prefix power have explicit
source-paid bit-size bounds.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Standard TM2 program for a field power with a unary marker-list
exponent. The base value is retained while the row machine reads each
marker, then the exact field-list product program multiplies the row. -/
noncomputable def Presentation.fieldPowerMarkersProgram :
    Program (P.K × List Unit) P.K
      (prodBitEncoding P.bitEncoding
        (listBitEncoding unitBitEncoding))
      P.bitEncoding :=
  P.fieldListProduct.comp
    (retainedWordRow
      (projectFirst P.bitEncoding unitBitEncoding))

/-- The power program raises a field element to the number of unary markers. -/
@[simp] theorem Presentation.fieldPowerMarkersProgram_run
    (value : P.K) (markers : List Unit) :
    P.fieldPowerMarkersProgram.run (value, markers) =
      value ^ markers.length := by
  simp [Presentation.fieldPowerMarkersProgram,
    List.prod_replicate]

end SymPlGH.Statement
