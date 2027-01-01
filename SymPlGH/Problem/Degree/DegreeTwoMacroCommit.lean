module

public import SymPlGH.Problem.Degree.DegreeTwoMacroPlacement
public import SymPlGH.Problem.Checkerboard.CheckerboardMacroReplayWrite

/-!
# Commit the actual degree-two word update and retained macro graph
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols : ℕ}
  (kindBits : BitEncoding Kind)

local notation "Word" => CheckerboardPaidWordState G k Kind a w cols
local notation "WordBits" => checkerboardPaidWordStateBits G k a w cols kindBits
local notation "WordCut" => CheckerboardPaidWordCutProgram G k a w cols kindBits
private abbrev Placement := checkerboardMacroPlacementBits
private abbrev Edit := checkerboardMacroReplayEditBits
private abbrev Orders := listBitEncoding checkerboardMacroTrackOrderBits
private abbrev Step := fieldedCheckerboardStepBits
local notation "Pair" => Word × CheckerboardMacroPlacement
local notation "PairBits" => prodBitEncoding (WordBits) Placement
local notation "Reply" => optionBitEncoding (PairBits)
local notation "Prep" => Program (Pair × FieldedCheckerboardStep) (Option (Word × CheckerboardMacroReplayEdit))
  (prodBitEncoding (PairBits) Step) (optionBitEncoding (prodBitEncoding (WordBits) Edit))

end SymPlGH.Record
