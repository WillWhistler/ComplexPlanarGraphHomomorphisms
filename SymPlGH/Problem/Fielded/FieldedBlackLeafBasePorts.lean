module

public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafSelection

/-!
# Read the two retiring flags of the black petal's live base

The physical flag at the base is the old black corner. The
other base flag is its white mate-side corner. Both are read
from the same local retirement row, in original numbering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_fieldedBlackLeafBasePorts := natBitEncoding
abbrev L_fieldedBlackLeafBasePorts := listBitEncoding N_fieldedBlackLeafBasePorts
abbrev Pair_fieldedBlackLeafBasePorts := prodBitEncoding N_fieldedBlackLeafBasePorts N_fieldedBlackLeafBasePorts
abbrev FieldedBlackLeafBasePorts.Move := numericCheckerboardPhysicalMoveBits
open FieldedBlackLeafBasePorts
abbrev FieldedBlackLeafBasePorts.Selected := optionBitEncoding Move
abbrev State_fieldedBlackLeafBasePorts := numericCheckerboardScheduleStateBits
abbrev Corner_fieldedBlackLeafBasePorts := physicalCornerTurnRowsBits
abbrev Cut_fieldedBlackLeafBasePorts := numericDegreeTwoUpdateBits
abbrev FieldedBlackLeafBasePorts.Columns := prodBitEncoding numericCheckerboardMapBits N_fieldedBlackLeafBasePorts
abbrev History_fieldedBlackLeafBasePorts := listBitEncoding numericCheckerboardEditBits
abbrev FieldedBlackLeafBasePorts.Step := fieldedCheckerboardStepBits

/-- Return the original tip flag and the white and black
flags, respectively, on the retained base of the petal. -/
def blackLeafStepBasePortsProgram : Program FieldedCheckerboardStep (ℕ × (ℕ × ℕ)) Step (prodBitEncoding N_fieldedBlackLeafBasePorts Pair_fieldedBlackLeafBasePorts) := by
  let before := projectFirst (prodBitEncoding State_fieldedBlackLeafBasePorts Corner_fieldedBlackLeafBasePorts) (prodBitEncoding Selected State_fieldedBlackLeafBasePorts)
  let selected := (optionGetD Move (0,0,0)).comp
    ((projectFirst Selected State_fieldedBlackLeafBasePorts).comp (projectSecond (prodBitEncoding State_fieldedBlackLeafBasePorts Corner_fieldedBlackLeafBasePorts) (prodBitEncoding Selected State_fieldedBlackLeafBasePorts)))
  let card := (projectFirst Cut_fieldedBlackLeafBasePorts History_fieldedBlackLeafBasePorts).comp ((projectFirst State_fieldedBlackLeafBasePorts Corner_fieldedBlackLeafBasePorts).comp before)
  let origin := (projectFirst L_fieldedBlackLeafBasePorts Columns).comp card
  let map := (projectFirst numericCheckerboardMapBits N_fieldedBlackLeafBasePorts).comp ((projectSecond L_fieldedBlackLeafBasePorts Columns).comp card)
  let rotate := (projectFirst L_fieldedBlackLeafBasePorts L_fieldedBlackLeafBasePorts).comp map
  let pair := (projectSecond L_fieldedBlackLeafBasePorts L_fieldedBlackLeafBasePorts).comp map
  let darts := (projectSecond (finBitEncoding 5) Pair_fieldedBlackLeafBasePorts).comp selected
  let d := (projectFirst N_fieldedBlackLeafBasePorts N_fieldedBlackLeafBasePorts).comp darts
  let tip := (projectSecond N_fieldedBlackLeafBasePorts N_fieldedBlackLeafBasePorts).comp darts
  let lookup := selectFramedListGetD N_fieldedBlackLeafBasePorts 0
  let white := lookup.comp (d.fanout pair)
  let black := lookup.comp ((lookup.comp (d.fanout rotate)).fanout pair)
  exact tip.fanout ((lookup.comp (white.fanout origin)).fanout (lookup.comp (black.fanout origin)))

end SymPlGH.Record
