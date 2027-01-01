module

public import SymPlGH.Source.Numeric.NumericPhysicalRotationOffsetProgram
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceIdentifierProgram

/-!
# Source-paid initial face at a physical vertex

The physical start dart is computed from the selected parent edge.
The face-identifier machine then computes the face before
that dart from the public rotation and pairing tables.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericPhysicalInitialFaceProgram := natBitEncoding
abbrev NumericPhysicalInitialFaceProgram.LN := listBitEncoding N_numericPhysicalInitialFaceProgram
open NumericPhysicalInitialFaceProgram
abbrev NumericPhysicalInitialFaceProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalInitialFaceProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N_numericPhysicalInitialFaceProgram
abbrev NumericPhysicalInitialFaceProgram.TailEncoding := prodBitEncoding LN N_numericPhysicalInitialFaceProgram
abbrev NumericPhysicalInitialFaceProgram.InputEncoding :=
  prodBitEncoding HeaderEncoding TailEncoding

/-- Compute the least-numbered dart of the face before the physical
start dart. The program is total on malformed source tables. -/
noncomputable def numericPhysicalInitialFaceProgram :
    Program (Header × (List ℕ × ℕ)) ℕ InputEncoding N_numericPhysicalInitialFaceProgram := by
  let header : Program _ _ InputEncoding HeaderEncoding :=
    projectFirst HeaderEncoding TailEncoding
  let pairingsSelected : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) N_numericPhysicalInitialFaceProgram).comp header
  let pairings : Program _ _ InputEncoding LN :=
    (projectFirst LN LN).comp pairingsSelected
  let tail : Program _ _ InputEncoding TailEncoding :=
    projectSecond HeaderEncoding TailEncoding
  let rotation : Program _ _ InputEncoding LN :=
    (projectFirst LN N_numericPhysicalInitialFaceProgram).comp tail
  let start : Program _ _ InputEncoding N_numericPhysicalInitialFaceProgram :=
    numericPhysicalVertexStartProgram
  exact numericMapFaceIdentifierProgram.comp
    ((rotation.fanout pairings).fanout start)

/-- The initial face of a vertex is the face of its start dart. -/
@[simp] theorem numericPhysicalInitialFaceProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) (vertex : ℕ) :
    numericPhysicalInitialFaceProgram.run
      (((pairings, selected), root), (rotation, vertex)) =
      numericMapFaceIdentifierProgram.run
        ((rotation, pairings),
          numericPhysicalVertexStartProgram.run
            (((pairings, selected), root),
              (rotation, vertex))) := by
  rfl

end SymPlGH.Source
