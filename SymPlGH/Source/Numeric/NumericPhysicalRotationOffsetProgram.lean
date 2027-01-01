module

public import SymPlGH.Source.Numeric.NumericOrbitTourProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid physical row rotation offset

The physical first dart is the root dart or the successor of the
paired selected-parent dart. The canonical tour begins at the vertex
identifier. A standard-TM2 first-occurrence scan finds the physical
first dart's index in that canonical tour.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericPhysicalRotationOffsetProgram.N := natBitEncoding
open NumericPhysicalRotationOffsetProgram
abbrev NumericPhysicalRotationOffsetProgram.LN := listBitEncoding N
abbrev NumericPhysicalRotationOffsetProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalRotationOffsetProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N
abbrev NumericPhysicalRotationOffsetProgram.TailEncoding := prodBitEncoding LN N
abbrev NumericPhysicalRotationOffsetProgram.InputEncoding :=
  prodBitEncoding HeaderEncoding TailEncoding

/-- The first physical dart is the root dart, or the successor of the
paired selected-parent dart at a nonroot vertex. -/
noncomputable def numericPhysicalVertexStartProgram :
    Program (Header × (List ℕ × ℕ)) ℕ InputEncoding N := by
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
  exact (selectByBool N).comp
    (isRoot.fanout (vertex.fanout nonrootStart))

/-- The start dart of a vertex is the vertex itself at the root, and otherwise the rotation of the
    mate of its selected dart. -/
@[simp] theorem numericPhysicalVertexStartProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) (vertex : ℕ) :
    numericPhysicalVertexStartProgram.run
      (((pairings, selected), root), (rotation, vertex)) =
      if vertex = root then vertex else
        rotation.getD (pairings.getD
          (selected.getD vertex 0) 0) 0 := by
  simp [numericPhysicalVertexStartProgram]

/-- Compute the canonical-tour position of the physical first dart.
The program is total also on malformed numeric tables. -/
noncomputable def numericPhysicalRotationOffsetProgram :
    Program (Header × (List ℕ × ℕ)) ℕ
      InputEncoding N := by
  let tail : Program _ _ InputEncoding TailEncoding :=
    projectSecond HeaderEncoding TailEncoding
  let rotation : Program _ _ InputEncoding LN :=
    (projectFirst LN N).comp tail
  let vertex : Program _ _ InputEncoding N :=
    (projectSecond LN N).comp tail
  let start : Program _ _ InputEncoding N :=
    numericPhysicalVertexStartProgram
  let canonicalTour : Program _ _ InputEncoding LN :=
    numericOrbitTourProgram.comp (rotation.fanout vertex)
  exact (firstIndexFramedList N).comp
    (start.fanout canonicalTour)

/-- The rotation offset of a vertex is the position of its start dart in its orbit tour. -/
@[simp] theorem numericPhysicalRotationOffsetProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) (vertex : ℕ) :
    numericPhysicalRotationOffsetProgram.run
      (((pairings, selected), root), (rotation, vertex)) =
      (numericOrbitTour rotation vertex).idxOf
        (if vertex = root then vertex else
          rotation.getD (pairings.getD
            (selected.getD vertex 0) 0) 0) := by
  simp [numericPhysicalRotationOffsetProgram]

end SymPlGH.Source
