module

public import SymPlGH.Problem.Live.LiveCornerLayoutRefresh
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoFanClock
public import SymPlGH.Problem.PhysicalCopiedRootLayout

/-!
# Read the removed M2 centre from the entering COPY roster

The numbered cut selects the original centre socket. Its layout
uses the decoder handles and both strip paths at that socket.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_degreeTwoCentreLayout := natBitEncoding
abbrev DegreeTwoCentreLayout.Step := fieldedCheckerboardStepBits
open DegreeTwoCentreLayout
abbrev DegreeTwoCentreLayout.Clock := prodBitEncoding Step N_degreeTwoCentreLayout
abbrev DegreeTwoCentreLayout.Layout := liveCornerLayoutInputBits
abbrev DegreeTwoCentreLayout.Request := prodBitEncoding Clock Layout

/-- Read a selected original flag and compile its measured slot. -/
def numberedCornerLayoutProgram (dart : Program FieldedCheckerboardStep ℕ Step N_degreeTwoCentreLayout) :
    Program ((FieldedCheckerboardStep × ℕ) × LiveCornerLayoutInput)
      ArchivedHostLocalSlot Request archivedHostLocalSlotBits :=
  let clock := projectFirst Clock Layout
  let step := (projectFirst Step N_degreeTwoCentreLayout).comp clock
  let negative := (projectSecond Step N_degreeTwoCentreLayout).comp clock
  let site := checkerboardBlackSocketPairProgram.comp (negative.fanout (dart.comp step))
  liveCornerLayoutAtProgram.comp ((projectSecond Clock Layout).fanout site)

attribute [local irreducible] liveCornerLayoutAtProgram degreeTwoStepRootCutsProgram

/-- Read the original centre and compile its measured slot. -/
def degreeTwoCentreLayoutProgram :
    Program ((FieldedCheckerboardStep × ℕ) × LiveCornerLayoutInput)
      ArchivedHostLocalSlot Request archivedHostLocalSlotBits :=
  numberedCornerLayoutProgram ((projectFirst N_degreeTwoCentreLayout N_degreeTwoCentreLayout).comp degreeTwoStepRootCutsProgram)

end SymPlGH.Record
