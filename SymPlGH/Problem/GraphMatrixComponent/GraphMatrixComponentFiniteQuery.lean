module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentPrintedConnected
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOutputSize
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Costed reduction to connected graph-matrix queries

The component writer supplies one positive connected public query per
canonical component. The fixed presented field's arbitrary-list
product machine recovers the original value from the ordered oracle
answers. Both programs are standard costed TM2 programs; this module
uses no graph-homomorphism hardness premise.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

variable {d : ℕ}

/-- Multiply all connected-oracle responses using the fixed-field
list-product machine. The source code is available but unused. -/
noncomputable def connectedComponentRecoveryProgram
    (P : Presentation d) :
    Program (Code × List P.K) P.K
      (prodBitEncoding bitEncoding
        (listBitEncoding P.bitEncoding)) P.bitEncoding :=
  P.fieldListProduct.comp
    (projectSecond bitEncoding (listBitEncoding P.bitEncoding))

/-- The recovery program multiplies the answers. -/
@[simp] theorem connectedComponentRecoveryProgram_run
    (P : Presentation d) (input : Code × List P.K) :
    (connectedComponentRecoveryProgram P).run input =
      input.2.prod := by
  simp [connectedComponentRecoveryProgram]

/-- Every public graph-matrix value reduces to the same matrix on
positive connected public graph codes, under a fixed exact field
presentation. The query writer and product recovery are both costed. -/
noncomputable def connectedComponentStructuredFiniteQuery
    (P : Presentation d) (M : Fin d → Fin d → P.K) :
    StructuredFiniteQuery bitEncoding connectedPositiveBitEncoding
      P.bitEncoding P.bitEncoding
      (value M) (fun input => value M input.val.val) where
  queries := compactConnectedComponentList
  recover := fun _ answers => answers.prod
  correct input := by
    exact (value_eq_prod_compactConnectedComponents M input).symm
  queryProgram := compactConnectedComponentListProgram
  recoveryProgram := connectedComponentRecoveryProgram P
  queryProgram_run _ := rfl
  recoveryProgram_run input := by
    exact connectedComponentRecoveryProgram_run P input

/-- The component finite query asks for the compact connected components. -/
@[simp] theorem connectedComponentStructuredFiniteQuery_queries
    (P : Presentation d) (M : Fin d → Fin d → P.K)
    (code : Code) :
    (connectedComponentStructuredFiniteQuery P M).queries code =
      compactConnectedComponentList code := rfl

/-- The component finite query recovers the value as the product of the answers. -/
@[simp] theorem connectedComponentStructuredFiniteQuery_recover
    (P : Presentation d) (M : Fin d → Fin d → P.K)
    (code : Code) (answers : List P.K) :
    (connectedComponentStructuredFiniteQuery P M).recover
        code answers = answers.prod := rfl

end SymPlGH.Problem.GraphMatrix
