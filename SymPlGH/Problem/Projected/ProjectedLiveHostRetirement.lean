module

public import SymPlGH.Problem.Projected.ProjectedLiveHostSelect
public import SymPlGH.Problem.Degree.DegreeTwoProjectedHostReads
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster
public import SymPlGH.Problem.BlackBigon.BlackBigonLiveHostRetirement
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Retire a host at its printed original flag

The shared projected archive locates a flag even in a paid
passage. Both rosters erase the resulting position. The surviving
trees retain their old placements at the compressed indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured Equiv.Perm

abbrev N_projectedLiveHostRetirement := natBitEncoding
abbrev Row_projectedLiveHostRetirement := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_projectedLiveHostRetirement := listBitEncoding Row_projectedLiveHostRetirement
abbrev ProjectedLiveHostRetirement.Banks := prodBitEncoding Rows_projectedLiveHostRetirement Rows_projectedLiveHostRetirement
open ProjectedLiveHostRetirement
abbrev State_projectedLiveHostRetirement := boundHostStateBits
abbrev ProjectedLiveHostRetirement.Phys := boundHostRosterBits
abbrev ProjectedLiveHostRetirement.Store := hostOccurrenceStorageBits
abbrev ProjectedLiveHostRetirement.Step := fieldedCheckerboardStepBits
abbrev ProjectedLiveHostRetirement.Core := numericCheckerboardScheduleStateBits
abbrev Choice_projectedLiveHostRetirement := optionBitEncoding numericCheckerboardPhysicalMoveBits
abbrev Input_projectedLiveHostRetirement := prodBitEncoding Step (prodBitEncoding State_projectedLiveHostRetirement Banks)

/-- The printed selected name chooses the same position in the
physical roster and the projected roster. -/
def projectedLiveHostRetirementProgram :
    Program (FieldedCheckerboardStep × (BoundHostState ×
        (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))))
      (ℕ × (BoundHostState × List (List ProjectedHostLocalInstruction)))
      Input_projectedLiveHostRetirement (prodBitEncoding N_projectedLiveHostRetirement (prodBitEncoding State_projectedLiveHostRetirement Rows_projectedLiveHostRetirement)) := by
  let request := projectFirst Step (prodBitEncoding State_projectedLiveHostRetirement Banks)
  let before := projectSecond Step (prodBitEncoding State_projectedLiveHostRetirement Banks)
  let banks := (projectSecond State_projectedLiveHostRetirement Banks).comp before
  let current := (projectSecond Rows_projectedLiveHostRetirement Rows_projectedLiveHostRetirement).comp banks
  let physical := (projectFirst State_projectedLiveHostRetirement Banks).comp before
  let selected := (projectFirst Choice_projectedLiveHostRetirement Core).comp
    ((projectSecond (prodBitEncoding Core physicalCornerTurnRowsBits) (prodBitEncoding Choice_projectedLiveHostRetirement Core)).comp request)
  let original := (projectSecond N_projectedLiveHostRetirement N_projectedLiveHostRetirement).comp
    ((projectSecond (finBitEncoding 5) (prodBitEncoding N_projectedLiveHostRetirement N_projectedLiveHostRetirement)).comp
      ((optionGetD numericCheckerboardPhysicalMoveBits (0,0,0)).comp selected))
  let mark := originalProjectedHostMarkProgram.comp original
  let index := projectedLiveHostIndexProgram.comp (banks.fanout mark)
  let erasePhysical := (eraseFramedList boundHostWordBits).comp
    (index.fanout ((projectSecond Store Phys).comp physical))
  let eraseProjected := (eraseFramedList Row_projectedLiveHostRetirement).comp (index.fanout current)
  exact index.fanout ((((projectFirst Store Phys).comp physical).fanout erasePhysical).fanout eraseProjected)

/-- Read the old projected tree at the position corresponding
to a surviving index after erasing one live row. -/
def projectedLiveTreeAfterErase {count : ℕ} (retired : Fin count) (trees : ℕ → ProjectedHostTree)
    (i : ℕ) : ProjectedHostTree :=
  if inside : i < count-1 then
    trees (((Encoding.FinRemoval.removeOneEquivOfIndex retired).symm ⟨i,inside⟩).val.val)
  else .leaf none []

end SymPlGH.Record
