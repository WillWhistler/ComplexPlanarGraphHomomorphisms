module

public import SymPlGH.Problem.Degree.DegreeTwoProjectedBareArcs
public import SymPlGH.Problem.Projected.ProjectedAddressedExterior

/-!
# Addressed exterior at the numbered degree-two control

Use the measured live index both to resolve the cut and to
read its unexpanded source row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_degreeTwoAddressedExterior := natBitEncoding
abbrev DegreeTwoAddressedExterior.Step := fieldedCheckerboardStepBits
open DegreeTwoAddressedExterior
abbrev DegreeTwoAddressedExterior.Tape := listBitEncoding projectedHostTokenBits
abbrev Row_degreeTwoAddressedExterior := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_degreeTwoAddressedExterior := listBitEncoding Row_degreeTwoAddressedExterior
abbrev DegreeTwoAddressedExterior.Banks := prodBitEncoding Rows_degreeTwoAddressedExterior Rows_degreeTwoAddressedExterior
abbrev DegreeTwoAddressedExterior.Clock := prodBitEncoding Step Banks

/-- The measured index and the addressed exterior of the same live row. -/
def degreeTwoSelectedAddressedExteriorProgram :
    Program (FieldedCheckerboardStep × (List (List ProjectedHostLocalInstruction) ×
        List (List ProjectedHostLocalInstruction)))
      (ℕ × Option (List ProjectedHostLocalInstruction)) Clock (prodBitEncoding N_degreeTwoAddressedExterior (optionBitEncoding Row_degreeTwoAddressedExterior)) :=
  let step := projectFirst Step Banks
  let marks := (originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)).fanout
    (originalProjectedHostMarkProgram.comp (degreeTwoStepAnchorProgram.comp step))
  let banks := projectSecond Step Banks
  let index := (projectFirst N_degreeTwoAddressedExterior _).comp degreeTwoProjectedLiveSelectProgram
  let tape := (selectFramedListGetD Tape []).comp (index.fanout (projectedLiveHostTapesProgram.comp banks))
  let saved := (projectFirst Rows_degreeTwoAddressedExterior Rows_degreeTwoAddressedExterior).comp banks
  let current := (projectSecond Rows_degreeTwoAddressedExterior Rows_degreeTwoAddressedExterior).comp banks
  let row := (selectFramedListGetD Row_degreeTwoAddressedExterior []).comp (index.fanout current)
  let sources := tape.fanout ((projectedHostPostordersProgram.comp saved).fanout row)
  index.fanout (projectedAddressedExteriorProgram.comp (marks.fanout sources))

attribute [local irreducible] degreeTwoSelectedAddressedExteriorProgram degreeTwoProjectedLiveSelectProgram
  projectedLiveHostTapesProgram projectedHostPostordersProgram projectedAddressedExteriorProgram

end SymPlGH.Record
