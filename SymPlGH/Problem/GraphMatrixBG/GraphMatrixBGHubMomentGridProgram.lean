module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubCandidateRows
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.FramedUnaryIndices
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid nested grid of unpinned hub graph queries

All three index rows are unary-encoded. The loop order is third
axis outside, second in the middle, first inside, as required by the
checked three-axis inverse. Every generated exponent is positive.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Statement
open SymPlGH.Problem.CSP

noncomputable section

abbrev U_graphMatrixBGHubMomentGridProgram := unaryNatBitEncoding
abbrev GraphMatrixBGHubMomentGridProgram.UL := listBitEncoding U_graphMatrixBGHubMomentGridProgram
open GraphMatrixBGHubMomentGridProgram
abbrev C_graphMatrixBGHubMomentGridProgram := bitEncoding
abbrev CL_graphMatrixBGHubMomentGridProgram := listBitEncoding C_graphMatrixBGHubMomentGridProgram
abbrev CLL := listBitEncoding CL_graphMatrixBGHubMomentGridProgram
abbrev CLLL := listBitEncoding CLL

abbrev OneContext := prodBitEncoding C_graphMatrixBGHubMomentGridProgram (prodBitEncoding U_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram)
abbrev OneInput := prodBitEncoding OneContext U_graphMatrixBGHubMomentGridProgram

/-- One sample at zero-based indices `u,t,h`. -/
noncomputable def bgHubMomentGridCellProgram :
    Program ((Code × (ℕ × ℕ)) × ℕ) Code OneInput C_graphMatrixBGHubMomentGridProgram := by
  let context := projectFirst OneContext U_graphMatrixBGHubMomentGridProgram
  let h := projectSecond OneContext U_graphMatrixBGHubMomentGridProgram
  let source :=
    (projectFirst C_graphMatrixBGHubMomentGridProgram (prodBitEncoding U_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram)).comp context
  let tu :=
    (projectSecond C_graphMatrixBGHubMomentGridProgram (prodBitEncoding U_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram)).comp context
  let u := (projectFirst U_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram).comp tu
  let t := (projectSecond U_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram).comp tu
  let exponents := (successorUnary.comp h).fanout
    ((successorUnary.comp t).fanout (successorUnary.comp u))
  exact bgUnpinnedHubMomentCodeProgram.comp (source.fanout exponents)

/-- The cell program returns the unpinned hub moment code for the given indices. -/
@[simp] theorem bgHubMomentGridCellProgram_run
    (source : Code) (u t h : ℕ) :
    bgHubMomentGridCellProgram.run ((source, (u, t)), h) =
      bgUnpinnedHubMomentCode source (h + 1) (t + 1) (u + 1) := by
  simp [bgHubMomentGridCellProgram]

abbrev MiddleContext :=
  prodBitEncoding (prodBitEncoding C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram) UL
abbrev MiddleInput := prodBitEncoding MiddleContext U_graphMatrixBGHubMomentGridProgram

/-- One middle-axis sample row, retaining the full first-axis list. -/
noncomputable def bgHubMomentGridMiddleCellProgram :
    Program (((Code × ℕ) × List ℕ) × ℕ) (List Code)
      MiddleInput CL_graphMatrixBGHubMomentGridProgram := by
  let context := projectFirst MiddleContext U_graphMatrixBGHubMomentGridProgram
  let t := projectSecond MiddleContext U_graphMatrixBGHubMomentGridProgram
  let sourceU :=
    (projectFirst (prodBitEncoding C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram) UL).comp context
  let firstIndices :=
    (projectSecond (prodBitEncoding C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram) UL).comp context
  let source := (projectFirst C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram).comp sourceU
  let u := (projectSecond C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram).comp sourceU
  let oneContext := source.fanout (u.fanout t)
  exact (retainedWordRow bgHubMomentGridCellProgram).comp
    (oneContext.fanout firstIndices)

/-- The middle cell program maps the cell program over the first indices. -/
@[simp] theorem bgHubMomentGridMiddleCellProgram_run
    (source : Code) (u : ℕ) (firstIndices : List ℕ) (t : ℕ) :
    bgHubMomentGridMiddleCellProgram.run
      (((source, u), firstIndices), t) =
    firstIndices.map fun h =>
      bgUnpinnedHubMomentCode source (h + 1) (t + 1) (u + 1) := by
  simp [bgHubMomentGridMiddleCellProgram, retainedWordRow_run]

abbrev OuterContext :=
  prodBitEncoding (prodBitEncoding C_graphMatrixBGHubMomentGridProgram UL) UL
abbrev OuterInput := prodBitEncoding OuterContext U_graphMatrixBGHubMomentGridProgram

/-- One outer-axis slab, retaining the first and second index rows. -/
noncomputable def bgHubMomentGridOuterCellProgram :
    Program (((Code × List ℕ) × List ℕ) × ℕ)
      (List (List Code)) OuterInput CLL := by
  let context := projectFirst OuterContext U_graphMatrixBGHubMomentGridProgram
  let u := projectSecond OuterContext U_graphMatrixBGHubMomentGridProgram
  let sourceFirst :=
    (projectFirst (prodBitEncoding C_graphMatrixBGHubMomentGridProgram UL) UL).comp context
  let secondIndices :=
    (projectSecond (prodBitEncoding C_graphMatrixBGHubMomentGridProgram UL) UL).comp context
  let source := (projectFirst C_graphMatrixBGHubMomentGridProgram UL).comp sourceFirst
  let firstIndices := (projectSecond C_graphMatrixBGHubMomentGridProgram UL).comp sourceFirst
  let middleContext := (source.fanout u).fanout firstIndices
  exact (retainedWordRow bgHubMomentGridMiddleCellProgram).comp
    (middleContext.fanout secondIndices)

/-- The outer cell program maps the middle cell program over the second indices. -/
@[simp] theorem bgHubMomentGridOuterCellProgram_run
    (source : Code) (firstIndices secondIndices : List ℕ) (u : ℕ) :
    bgHubMomentGridOuterCellProgram.run
      (((source, firstIndices), secondIndices), u) =
    secondIndices.map fun t =>
      firstIndices.map fun h =>
        bgUnpinnedHubMomentCode source (h + 1) (t + 1) (u + 1) := by
  simp [bgHubMomentGridOuterCellProgram, retainedWordRow_run]

/-- Complete polynomial-time standard-TM2 grid printer on physically
unary index lists. Empty axes print empty nested rows. -/
noncomputable def bgHubMomentGridProgram :
    Program ((((Code × List ℕ) × List ℕ) × List ℕ))
      (List (List (List Code)))
      (prodBitEncoding OuterContext UL) CLLL :=
  retainedWordRow bgHubMomentGridOuterCellProgram

/-- The grid program maps the outer cell program over the third indices. -/
@[simp] theorem bgHubMomentGridProgram_run
    (source : Code)
    (firstIndices secondIndices thirdIndices : List ℕ) :
    bgHubMomentGridProgram.run
      (((source, firstIndices), secondIndices), thirdIndices) =
    thirdIndices.map fun u =>
      secondIndices.map fun t =>
        firstIndices.map fun h =>
          bgUnpinnedHubMomentCode source (h + 1) (t + 1) (u + 1) := by
  simp [bgHubMomentGridProgram, retainedWordRow_run]

/-- Unary source vertex count extracted from the checked graph word. -/
noncomputable def bgHubSourceVertexCountProgram :
    Program Code ℕ C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram := by
  have hpoly : PolytimeComputable C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram
      (fun source : Code => source.val.variableCount) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source.val)
      (function := fun source : Code => source.val.variableCount)
      (raw := RawInstance.variableCountUnaryProgram.polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime C_graphMatrixBGHubMomentGridProgram U_graphMatrixBGHubMomentGridProgram
    (fun source => source.val.variableCount) hpoly

/-- `bgHubSourceVertexCountProgram` returns the number of variables of the source. -/
@[simp] theorem bgHubSourceVertexCountProgram_run
    (source : Code) :
    bgHubSourceVertexCountProgram.run source =
      source.val.variableCount := rfl

abbrev GraphMatrixBGHubMomentGridProgram.FL {e : ℕ} (P : Presentation e) :=
  listBitEncoding P.bitEncoding
abbrev NodeRows {e : ℕ} (P : Presentation e) :=
  prodBitEncoding (FL P) (prodBitEncoding (FL P) (FL P))

/-- All three candidate rows are printed from the original checked
graph word. Their dimensions are fixed by the matrix, and their
variable length is paid for by the unary vertex count. -/
noncomputable def BGHubClassChart.candidateRowsProgram
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) :
    Program Code (List P.K × (List P.K × List P.K))
      C_graphMatrixBGHubMomentGridProgram (NodeRows P) := by
  let first := constant C_graphMatrixBGHubMomentGridProgram (FL P) (chart.firstNodes P)
  let n := bgHubSourceVertexCountProgram
  let second :=
    (P.fixedPaletteProductNodesProgram (chart.secondEntries P)).comp n
  let third :=
    (P.fixedPaletteProductNodesProgram (chart.thirdEntries P)).comp n
  exact first.fanout (second.fanout third)

/-- The candidate rows program returns the three candidate node lists for the source. -/
@[simp] theorem BGHubClassChart.candidateRowsProgram_run
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (source : Code) :
    (chart.candidateRowsProgram P).run source =
      (chart.firstNodes P,
        (chart.secondNodes P source.val.variableCount,
          chart.thirdNodes P source.val.variableCount)) := by
  simp [BGHubClassChart.candidateRowsProgram,
    BGHubClassChart.firstNodes,
    BGHubClassChart.secondNodes,
    BGHubClassChart.thirdNodes]

/-- Read each candidate row's frame, print unary positions, and
invoke the exact nested graph grid printer. -/
noncomputable def BGHubClassChart.gridFromRowsProgram
    {d e : ℕ} (_chart : BGHubClassChart d)
    (P : Presentation e) :
    Program (Code × (List P.K × (List P.K × List P.K)))
      (List (List (List Code)))
      (prodBitEncoding C_graphMatrixBGHubMomentGridProgram (NodeRows P)) CLLL := by
  let source := projectFirst C_graphMatrixBGHubMomentGridProgram (NodeRows P)
  let rows := projectSecond C_graphMatrixBGHubMomentGridProgram (NodeRows P)
  let first := (projectFirst (FL P)
    (prodBitEncoding (FL P) (FL P))).comp rows
  let tail := (projectSecond (FL P)
    (prodBitEncoding (FL P) (FL P))).comp rows
  let second := (projectFirst (FL P) (FL P)).comp tail
  let third := (projectSecond (FL P) (FL P)).comp tail
  let i := (framedUnaryIndices P.bitEncoding).comp first
  let j := (framedUnaryIndices P.bitEncoding).comp second
  let k := (framedUnaryIndices P.bitEncoding).comp third
  exact bgHubMomentGridProgram.comp
    (((source.fanout i).fanout j).fanout k)

/-- The grid-from-rows program builds the moment code grid indexed by the three node lists. -/
@[simp] theorem BGHubClassChart.gridFromRowsProgram_run
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (source : Code)
    (first second third : List P.K) :
    (chart.gridFromRowsProgram P).run
      (source, (first, (second, third))) =
    (List.range third.length).map fun u =>
      (List.range second.length).map fun t =>
        (List.range first.length).map fun h =>
          bgUnpinnedHubMomentCode source (h + 1) (t + 1) (u + 1) := by
  simp [BGHubClassChart.gridFromRowsProgram]

/-- Candidate generation and the nested physical query grid are one
standard-TM2 program from the original graph. -/
noncomputable def BGHubClassChart.gridProgram
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) :
    Program Code (List (List (List Code))) C_graphMatrixBGHubMomentGridProgram CLLL :=
  (chart.gridFromRowsProgram P).comp
    ((Program.identity C_graphMatrixBGHubMomentGridProgram).fanout (chart.candidateRowsProgram P))

/-- The grid program builds the moment code grid indexed by the candidate node lists of the source. -/
@[simp] theorem BGHubClassChart.gridProgram_run
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (source : Code) :
    (chart.gridProgram P).run source =
    (List.range (chart.thirdNodes P source.val.variableCount).length).map
      fun u =>
      (List.range (chart.secondNodes P source.val.variableCount).length).map
        fun t =>
        (List.range (chart.firstNodes P).length).map fun h =>
          bgUnpinnedHubMomentCode source (h + 1) (t + 1) (u + 1) := by
  simp [BGHubClassChart.gridProgram]

/-- The oracle query word is the twofold flattening of the checked
third/second/first-axis grid. -/
noncomputable def BGHubClassChart.flatGridProgram
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) :
    Program Code (List Code) C_graphMatrixBGHubMomentGridProgram CL_graphMatrixBGHubMomentGridProgram :=
  (flattenFramedList C_graphMatrixBGHubMomentGridProgram).comp
    ((flattenFramedList CL_graphMatrixBGHubMomentGridProgram).comp (chart.gridProgram P))

/-- The flat grid program computes the moment grid. -/
@[simp] theorem BGHubClassChart.flatGridProgram_run
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (source : Code) :
    (chart.flatGridProgram P).run source =
      (((chart.gridProgram P).run source).flatten).flatten := by
  simp [BGHubClassChart.flatGridProgram]

end
end SymPlGH.Problem.GraphMatrix
