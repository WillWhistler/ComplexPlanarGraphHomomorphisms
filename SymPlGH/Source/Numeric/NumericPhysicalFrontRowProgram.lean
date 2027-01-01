module

public import SymPlGH.Source.Numeric.NumericOrbitTourProgram
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Physical front row at one numeric vertex

The root tour starts at its own canonical identifier. A nonroot tour
starts just after the selected parent dart's paired end. Both tours
drop their final slot, which belongs to the vertex charge condition
rather than a local prefix variable.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericPhysicalFrontRowProgram.N := natBitEncoding
open NumericPhysicalFrontRowProgram
abbrev NumericPhysicalFrontRowProgram.LN := listBitEncoding N
abbrev NumericPhysicalFrontRowProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalFrontRowProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N
abbrev NumericPhysicalFrontRowProgram.TailEncoding := prodBitEncoding LN N
abbrev NumericPhysicalFrontRowProgram.InputEncoding :=
  prodBitEncoding HeaderEncoding TailEncoding

/-- A source-paid front rotation row, total also on malformed tables. -/
noncomputable def numericPhysicalFrontRowAtVertexProgram :
    Program (Header × (List ℕ × ℕ)) (List ℕ)
      InputEncoding LN := by
  let header : Program _ _ InputEncoding HeaderEncoding :=
    projectFirst HeaderEncoding TailEncoding
  let physicalRows : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) N).comp header
  let pairings : Program _ _ InputEncoding LN :=
    (projectFirst LN LN).comp physicalRows
  let selected : Program _ _ InputEncoding LN :=
    (projectSecond LN LN).comp physicalRows
  let root : Program _ _ InputEncoding N :=
    (projectSecond (prodBitEncoding LN LN) N).comp header
  let tail : Program _ _ InputEncoding TailEncoding :=
    projectSecond HeaderEncoding TailEncoding
  let rotation : Program _ _ InputEncoding LN :=
    (projectFirst LN N).comp tail
  let vertex : Program _ _ InputEncoding N :=
    (projectSecond LN N).comp tail
  let selectedDart : Program _ _ InputEncoding N :=
    (selectFramedListGetD N 0).comp
      (vertex.fanout selected)
  let pairedDart : Program _ _ InputEncoding N :=
    (selectFramedListGetD N 0).comp
      (selectedDart.fanout pairings)
  let nonrootStart : Program _ _ InputEncoding N :=
    (selectFramedListGetD N 0).comp
      (pairedDart.fanout rotation)
  let isRoot : Program _ _ InputEncoding boolBitEncoding :=
    equal.comp (vertex.fanout root)
  let start : Program _ _ InputEncoding N :=
    (selectByBool N).comp
      (isRoot.fanout (vertex.fanout nonrootStart))
  let tour : Program _ _ InputEncoding LN :=
    numericOrbitTourProgram.comp (rotation.fanout start)
  exact (dropLastFramedList N).comp tour

/-- The front row at a vertex is its orbit tour from its start dart, without the last entry. -/
@[simp] theorem numericPhysicalFrontRowAtVertexProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) (vertex : ℕ) :
    numericPhysicalFrontRowAtVertexProgram.run
      (((pairings, selected), root), (rotation, vertex)) =
    (numericOrbitTour rotation
      (if vertex = root then vertex else
        rotation.getD (pairings.getD
          (selected.getD vertex 0) 0) 0)).dropLast := by
  simp [numericPhysicalFrontRowAtVertexProgram]

end SymPlGH.Source
