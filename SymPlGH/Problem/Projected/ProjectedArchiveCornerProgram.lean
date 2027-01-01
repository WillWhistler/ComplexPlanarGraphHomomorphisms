module

public import SymPlGH.Problem.Projected.ProjectedHostArchiveRead
public import SymPlGH.Problem.Projected.ProjectedHostCornerProgram

/-!
# Open an original corner of a saved projected host

The input carries local archived instructions, the original
owner number and the requested live flag. The lookup resolves
that owner's syntax and retains its full paid tree context.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_projectedArchiveCornerProgram := natBitEncoding
abbrev ProjectedArchiveCornerProgram.Mark := liveHostProjectorMarkBits
open ProjectedArchiveCornerProgram
abbrev ProjectedArchiveCornerProgram.Tape := listBitEncoding projectedHostTokenBits
abbrev Rows_projectedArchiveCornerProgram := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev Query_projectedArchiveCornerProgram := prodBitEncoding N_projectedArchiveCornerProgram Mark
abbrev Path_projectedArchiveCornerProgram := prodBitEncoding N_projectedArchiveCornerProgram (listBitEncoding projectedHostCornerStepBits)

/-- Use the saved address before looking up the original flag
in that particular projected host. -/
def projectedHostArchiveCornerProgram :
    Program (List (List ProjectedHostLocalInstruction) × (ℕ × LiveHostProjectorMark))
      (Option (ℕ × List ProjectedHostCornerStep)) (prodBitEncoding Rows_projectedArchiveCornerProgram Query_projectedArchiveCornerProgram) (optionBitEncoding Path_projectedArchiveCornerProgram) :=
  let request := projectSecond Rows_projectedArchiveCornerProgram Query_projectedArchiveCornerProgram
  let owner := (projectFirst N_projectedArchiveCornerProgram Mark).comp request
  let mark := (projectSecond N_projectedArchiveCornerProgram Mark).comp request
  let tapes := projectedHostPostordersProgram.comp (projectFirst Rows_projectedArchiveCornerProgram Query_projectedArchiveCornerProgram)
  let code := (selectFramedListGetD Tape []).comp (owner.fanout tapes)
  projectedHostCornerLookupProgram.comp (mark.fanout code)

end SymPlGH.Record
