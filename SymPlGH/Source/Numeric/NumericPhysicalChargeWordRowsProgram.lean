module

public import SymPlGH.Source.Numeric.NumericPhysicalChargeDependencyProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Physical rows for symbolic charge-word rounds

Each public dart contributes its ordered child-ID row and the
canonical vertex identifier of that dart. Both columns come from
the supplied numeric pairing, selected-dart, root and rotation
tables through standard-TM2 programs.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalChargeWordRowsProgram := natBitEncoding
abbrev LN_numericPhysicalChargeWordRowsProgram := listBitEncoding N_numericPhysicalChargeWordRowsProgram
abbrev NumericPhysicalChargeWordRowsProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalChargeWordRowsProgram LN_numericPhysicalChargeWordRowsProgram) N_numericPhysicalChargeWordRowsProgram
open NumericPhysicalChargeWordRowsProgram
abbrev InputEncoding_numericPhysicalChargeWordRowsProgram :=
  prodBitEncoding HeaderEncoding LN_numericPhysicalChargeWordRowsProgram

/-- Zip ordered physical child rows with canonical vertex IDs in
public dart order. -/
noncomputable def numericPhysicalChargeWordRowsProgram :
    Program (((List ℕ × List ℕ) × ℕ) × List ℕ)
      (List (List ℕ × ℕ)) InputEncoding_numericPhysicalChargeWordRowsProgram
      (listBitEncoding (prodBitEncoding LN_numericPhysicalChargeWordRowsProgram N_numericPhysicalChargeWordRowsProgram)) := by
  let rotation : Program _ _ InputEncoding_numericPhysicalChargeWordRowsProgram LN_numericPhysicalChargeWordRowsProgram :=
    projectSecond HeaderEncoding LN_numericPhysicalChargeWordRowsProgram
  let children : Program _ _ InputEncoding_numericPhysicalChargeWordRowsProgram
      (listBitEncoding LN_numericPhysicalChargeWordRowsProgram) :=
    numericPhysicalChargeDependencyProgram
  let vertices : Program _ _ InputEncoding_numericPhysicalChargeWordRowsProgram LN_numericPhysicalChargeWordRowsProgram :=
    numericVertexAllIdentifiers.comp rotation
  exact (zipFramedListsWithDefault LN_numericPhysicalChargeWordRowsProgram N_numericPhysicalChargeWordRowsProgram 0).comp
    (children.fanout vertices)

/-- The charge word rows pair each dependency row with its vertex identifier. -/
@[simp] theorem numericPhysicalChargeWordRowsProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) :
    numericPhysicalChargeWordRowsProgram.run
      (((pairings, selected), root), rotation) =
    (numericPhysicalChargeDependencyProgram.run
      (((pairings, selected), root), rotation)).mapIdx
        (fun index children =>
          (children,
            (numericVertexAllIdentifiers.run rotation).getD
              index 0)) := by
  simp [numericPhysicalChargeWordRowsProgram]

end SymPlGH.Source
