module

public import SymPlGH.Source.Numeric.NumericSelectedChildRowsProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram

/-!
# Physical symbolic charge dependencies

This standard-TM2 program prints the ordered child-ID table from
physical pairing, selected-parent-dart, root, and rotation tables.
It does not read any group charge values. Its output is the shared
dependency graph for every finite group used by the charge sweep.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalChargeDependencyProgram := natBitEncoding
abbrev LN_numericPhysicalChargeDependencyProgram := listBitEncoding N_numericPhysicalChargeDependencyProgram
abbrev NumericPhysicalChargeDependencyProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram) N_numericPhysicalChargeDependencyProgram
open NumericPhysicalChargeDependencyProgram
abbrev InputEncoding_numericPhysicalChargeDependencyProgram :=
  prodBitEncoding HeaderEncoding LN_numericPhysicalChargeDependencyProgram

/-- Print all ordered physical child-ID rows without charge values. -/
noncomputable def numericPhysicalChargeDependencyProgram :
    Program (((List ℕ × List ℕ) × ℕ) × List ℕ)
      (List (List ℕ)) InputEncoding_numericPhysicalChargeDependencyProgram (listBitEncoding LN_numericPhysicalChargeDependencyProgram) := by
  let header : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram HeaderEncoding :=
    projectFirst HeaderEncoding LN_numericPhysicalChargeDependencyProgram
  let physicalRows : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram
      (prodBitEncoding LN_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram) :=
    (projectFirst (prodBitEncoding LN_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram) N_numericPhysicalChargeDependencyProgram).comp header
  let pairings : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram :=
    (projectFirst LN_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram).comp physicalRows
  let selected : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram :=
    (projectSecond LN_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram).comp physicalRows
  let root : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram N_numericPhysicalChargeDependencyProgram :=
    (projectSecond (prodBitEncoding LN_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram) N_numericPhysicalChargeDependencyProgram).comp header
  let rotation : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram :=
    projectSecond HeaderEncoding LN_numericPhysicalChargeDependencyProgram
  let vertexIds : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram :=
    numericVertexAllIdentifiers.comp rotation
  let context : Program _ _ InputEncoding_numericPhysicalChargeDependencyProgram
      (prodBitEncoding (prodBitEncoding LN_numericPhysicalChargeDependencyProgram LN_numericPhysicalChargeDependencyProgram)
        (prodBitEncoding LN_numericPhysicalChargeDependencyProgram N_numericPhysicalChargeDependencyProgram)) :=
    (pairings.fanout vertexIds).fanout
      (selected.fanout root)
  exact numericSelectedChildRowsProgram.comp
    (context.fanout rotation)

/-- The charge dependency rows are the selected child rows of the vertex identifiers. -/
@[simp] theorem numericPhysicalChargeDependencyProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) :
    numericPhysicalChargeDependencyProgram.run
      (((pairings, selected), root), rotation) =
      numericSelectedChildRowsProgram.run
        (((pairings,
            numericVertexAllIdentifiers.run rotation),
          (selected, root)), rotation) := by
  simp [numericPhysicalChargeDependencyProgram]

end SymPlGH.Source
