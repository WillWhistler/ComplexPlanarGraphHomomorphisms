module

public import SymPlGH.Source.Numeric.NumericSelectedChildTourProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed child rows at all physical dart positions

The vertex-ID table contains one entry per public dart. A retained
rotation and tree context is scanned once per entry. Root entries
emit an empty row; nonroot entries compute their own parent-last
start and ordered child list from the physical tables.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericSelectedChildRowsProgram := natBitEncoding
abbrev LN_numericSelectedChildRowsProgram := listBitEncoding N_numericSelectedChildRowsProgram
abbrev Rows_numericSelectedChildRowsProgram := (List ℕ × List ℕ) × (List ℕ × ℕ)
abbrev RowsEncoding_numericSelectedChildRowsProgram :=
  prodBitEncoding (prodBitEncoding LN_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram)
    (prodBitEncoding LN_numericSelectedChildRowsProgram N_numericSelectedChildRowsProgram)
abbrev NumericSelectedChildRowsProgram.Host := Rows_numericSelectedChildRowsProgram × List ℕ
open NumericSelectedChildRowsProgram
abbrev HostEncoding := prodBitEncoding RowsEncoding_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram
abbrev NumericSelectedChildRowsProgram.CellEncoding := prodBitEncoding HostEncoding N_numericSelectedChildRowsProgram

/-- One child row from an encoded physical context and canonical
vertex ID. A root position has no parent edge and supplies `[]`. -/
noncomputable def numericSelectedChildRowAtVertexProgram :
    Program (Host × ℕ) (List ℕ) CellEncoding LN_numericSelectedChildRowsProgram := by
  let host : Program _ _ CellEncoding HostEncoding :=
    projectFirst HostEncoding N_numericSelectedChildRowsProgram
  let context : Program _ _ CellEncoding RowsEncoding_numericSelectedChildRowsProgram :=
    (projectFirst RowsEncoding_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram).comp host
  let rootRows : Program _ _ CellEncoding
      (prodBitEncoding LN_numericSelectedChildRowsProgram N_numericSelectedChildRowsProgram) :=
    (projectSecond (prodBitEncoding LN_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram)
      (prodBitEncoding LN_numericSelectedChildRowsProgram N_numericSelectedChildRowsProgram)).comp context
  let root : Program _ _ CellEncoding N_numericSelectedChildRowsProgram :=
    (projectSecond LN_numericSelectedChildRowsProgram N_numericSelectedChildRowsProgram).comp rootRows
  let vertex : Program _ _ CellEncoding N_numericSelectedChildRowsProgram :=
    projectSecond HostEncoding N_numericSelectedChildRowsProgram
  let isRoot : Program _ _ CellEncoding boolBitEncoding :=
    equal.comp (vertex.fanout root)
  let empty : Program _ _ CellEncoding LN_numericSelectedChildRowsProgram :=
    constant CellEncoding LN_numericSelectedChildRowsProgram []
  let nonroot : Program _ _ CellEncoding LN_numericSelectedChildRowsProgram :=
    numericNonrootSelectedChildrenAtVertexProgram.comp
      (associateRightProduct RowsEncoding_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram N_numericSelectedChildRowsProgram)
  exact (selectByBool LN_numericSelectedChildRowsProgram).comp
    (isRoot.fanout (empty.fanout nonroot))

/-- The child row at the root is empty, and elsewhere lists the selected children. -/
@[simp] theorem numericSelectedChildRowAtVertexProgram_run
    (context : Rows_numericSelectedChildRowsProgram) (rotation : List ℕ)
    (vertex : ℕ) :
    numericSelectedChildRowAtVertexProgram.run
        ((context, rotation), vertex) =
      if vertex = context.2.2 then [] else
        numericNonrootSelectedChildrenAtVertexProgram.run
          (context, (rotation, vertex)) := by
  simp [numericSelectedChildRowAtVertexProgram]

/-- Print one ordered child-ID row per physical vertex-ID table entry.
The loop is paid by that source table, with no binary-controlled count. -/
noncomputable def numericSelectedChildRowsProgram :
    Program Host (List (List ℕ)) HostEncoding
      (listBitEncoding LN_numericSelectedChildRowsProgram) := by
  let context : Program _ _ HostEncoding RowsEncoding_numericSelectedChildRowsProgram :=
    projectFirst RowsEncoding_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram
  let pair_rows : Program _ _ HostEncoding
      (prodBitEncoding LN_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram) :=
    (projectFirst (prodBitEncoding LN_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram)
      (prodBitEncoding LN_numericSelectedChildRowsProgram N_numericSelectedChildRowsProgram)).comp context
  let vertexIds : Program _ _ HostEncoding LN_numericSelectedChildRowsProgram :=
    (projectSecond LN_numericSelectedChildRowsProgram LN_numericSelectedChildRowsProgram).comp pair_rows
  exact (retainedWordRow
      numericSelectedChildRowAtVertexProgram).comp
    ((Program.identity HostEncoding).fanout vertexIds)

/-- The child rows give the root no children and every other vertex its selected children. -/
@[simp] theorem numericSelectedChildRowsProgram_run
    (context : Rows_numericSelectedChildRowsProgram) (rotation : List ℕ) :
    numericSelectedChildRowsProgram.run
        (context, rotation) =
      context.1.2.map fun vertex =>
        if vertex = context.2.2 then [] else
          numericNonrootSelectedChildrenAtVertexProgram.run
            (context, (rotation, vertex)) := by
  simp [numericSelectedChildRowsProgram]

end SymPlGH.Source
