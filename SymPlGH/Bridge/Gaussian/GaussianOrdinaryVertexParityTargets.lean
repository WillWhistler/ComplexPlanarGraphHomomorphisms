module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryAffineKoszulPhase
public import SymPlGH.Bridge.PlaneNumericMapTables
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Costed vertex-parity targets for ordinary matchgate charts

Each supplied chart fixes the parity of its nonzero coefficients by
its auxiliary count. The official row label selects that parity from
a fixed finite table. The program prints all left targets followed by
all right targets in the public row order, using exact framed Boolean
output. Malformed labels receive `false`; validity is a separate
semantic property.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.Matching

abbrev N_gaussianOrdinaryVertexParityTargets := natBitEncoding
abbrev B_gaussianOrdinaryVertexParityTargets := boolBitEncoding
abbrev GaussianOrdinaryVertexParityTargets.LB := listBitEncoding B_gaussianOrdinaryVertexParityTargets
open GaussianOrdinaryVertexParityTargets
variable {P : Presentation 2}

/-- A fixed table of auxiliary parities for each label on one shore. -/
def ordinaryChartParityTable
    {P : Presentation 2}
    {side : List (Statement.Signature P.K 2)}
    (charts : ∀ i : Fin side.length,
      OrdinaryBorderedMatchgateChart P (side.get i)) :
    List Bool :=
  List.ofFn fun i => decide ((charts i).auxiliaryCount % 2 = 1)

/-- Total Boolean target for one numeric row label. -/
def numericOrdinaryRowParityTarget
    (table : List Bool) (row : NumericRow) : Bool :=
  table[row.1]?.getD false

/-- A standard TM2 selecting one fixed chart parity bit. -/
noncomputable def numericOrdinaryRowParityTargetProgram
    (table : List Bool) :
    Program NumericRow Bool numericRowBitEncoding B_gaussianOrdinaryVertexParityTargets := by
  let label : Program NumericRow ℕ numericRowBitEncoding N_gaussianOrdinaryVertexParityTargets :=
    projectFirst N_gaussianOrdinaryVertexParityTargets (listBitEncoding N_gaussianOrdinaryVertexParityTargets)
  let fixed : Program NumericRow (List Bool)
      numericRowBitEncoding LB :=
    constant numericRowBitEncoding LB table
  exact (selectFramedListGetD B_gaussianOrdinaryVertexParityTargets false).comp
    (label.fanout fixed)

/-- The row target program computes the parity target of a row. -/
@[simp] theorem numericOrdinaryRowParityTargetProgram_run
    (table : List Bool) (row : NumericRow) :
    (numericOrdinaryRowParityTargetProgram table).run row =
      numericOrdinaryRowParityTarget table row := rfl


/-- A complete proof-free numeric code gets one target bit per row,
left shore first. -/
def numericOrdinaryVertexTargets
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : NumericCode) : List Bool :=
  code.2.1.map
      (numericOrdinaryRowParityTarget
        (ordinaryChartParityTable tables.left)) ++
    code.2.2.map
      (numericOrdinaryRowParityTarget
        (ordinaryChartParityTable tables.right))

/-- Costed target list with the public row and shore order. -/
noncomputable def numericOrdinaryVertexTargetsProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program NumericCode (List Bool)
      numericCodeBitEncoding LB := by
  let side (shore : Bool) (table : List Bool) :
      Program NumericCode (List Bool)
        numericCodeBitEncoding LB :=
    (mapFramedList
      (numericOrdinaryRowParityTargetProgram table)).comp
        (numericSideProgram shore)
  exact (appendFramedList B_gaussianOrdinaryVertexParityTargets).comp
    ((side false (ordinaryChartParityTable tables.left)).fanout
      (side true (ordinaryChartParityTable tables.right)))

/-- The vertex targets program computes the parity targets of all rows. -/
@[simp] theorem numericOrdinaryVertexTargetsProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : NumericCode) :
    (numericOrdinaryVertexTargetsProgram tables).run code =
      numericOrdinaryVertexTargets tables code := by
  simp [numericOrdinaryVertexTargetsProgram,
    numericOrdinaryVertexTargets,
    numericSideProgram]
  congr 1

/-- There is one vertex target per row. -/
@[simp] theorem numericOrdinaryVertexTargets_length
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : NumericCode) :
    (numericOrdinaryVertexTargets tables code).length =
      code.2.1.length + code.2.2.length := by
  simp [numericOrdinaryVertexTargets]

end SymPlGH.Bridge.Gaussian
