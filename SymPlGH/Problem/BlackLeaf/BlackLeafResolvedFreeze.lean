module

public import SymPlGH.Problem.BlackLeaf.BlackLeafProjectedFreeze
public import SymPlGH.Problem.Live.LiveCornerLiteralRoot
public import SymPlGH.Problem.Projected.ProjectedHostRootSubstitution

/-!
# Freeze a black leaf from its resolved placed host

The physical slot census records which older archive references survive.
The retiring expression itself is read from the projected bank, where
literal slices and the original enclosing strips are present.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured

abbrev N_blackLeafResolvedFreeze := natBitEncoding
abbrev Row_blackLeafResolvedFreeze := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_blackLeafResolvedFreeze := listBitEncoding Row_blackLeafResolvedFreeze
abbrev BlackLeafResolvedFreeze.RawRow := listBitEncoding archivedHostLocalInstructionBits
open BlackLeafResolvedFreeze
abbrev BlackLeafResolvedFreeze.Raw := listBitEncoding RawRow
abbrev State_blackLeafResolvedFreeze := boundHostStateBits
abbrev BlackLeafResolvedFreeze.Step := fieldedCheckerboardStepBits
abbrev BlackLeafResolvedFreeze.Banks := prodBitEncoding Rows_blackLeafResolvedFreeze Rows_blackLeafResolvedFreeze
abbrev BlackLeafResolvedFreeze.Command := prodBitEncoding Step (prodBitEncoding State_blackLeafResolvedFreeze Banks)
abbrev BlackLeafResolvedFreeze.Token := projectedHostTokenBits
abbrev BlackLeafResolvedFreeze.Tape := listBitEncoding Token
abbrev RawToken := archivedHostTokenBits
abbrev BlackLeafResolvedFreeze.RawTape := listBitEncoding RawToken
abbrev BlackLeafResolvedFreeze.Mark := liveHostProjectorMarkBits
abbrev BlackLeafResolvedFreeze.Retired := prodBitEncoding N_blackLeafResolvedFreeze (prodBitEncoding State_blackLeafResolvedFreeze Rows_blackLeafResolvedFreeze)
abbrev Output_blackLeafResolvedFreeze := prodBitEncoding Retired (prodBitEncoding Raw Rows_blackLeafResolvedFreeze)

/-- The input of the resolved freeze. -/
abbrev BlackLeafResolvedFreezeInput (Context : Type) :=
  (FieldedCheckerboardStep × (BoundHostState ×
    (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))) ×
    (List (List ArchivedHostLocalInstruction) × Context)

/-- The output of the resolved freeze. -/
abbrev BlackLeafResolvedFreezeOutput :=
  (ℕ × (BoundHostState × List (List ProjectedHostLocalInstruction))) ×
    (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))

/-- The bit encoding of `BlackLeafResolvedFreezeInput Context`. -/
abbrev blackLeafResolvedFreezeInputBits {Context : Type} (ctx : BitEncoding Context) :
    BitEncoding (BlackLeafResolvedFreezeInput Context) :=
  prodBitEncoding Command (prodBitEncoding Raw ctx)

/-- The bit encoding of `BlackLeafResolvedFreezeOutput`. -/
abbrev blackLeafResolvedFreezeOutputBits : BitEncoding BlackLeafResolvedFreezeOutput := Output_blackLeafResolvedFreeze

variable {Context : Type} (ctx : BitEncoding Context)
  (root : Program (Context × LiveHostProjectorMark) (List ArchivedHostToken) (prodBitEncoding ctx Mark) RawTape)

/-- Append the literal resolved projected row and its physical
replacement of the original COPY controls, at the same owner. -/
def blackLeafResolvedFreezeProgram : Program (BlackLeafResolvedFreezeInput Context)
    BlackLeafResolvedFreezeOutput (blackLeafResolvedFreezeInputBits ctx) blackLeafResolvedFreezeOutputBits := by
  let request := projectFirst Command (prodBitEncoding Raw ctx)
  let archive := projectSecond Command (prodBitEncoding Raw ctx)
  let retired := projectedLiveHostRetirementProgram.comp request
  let index := (projectFirst N_blackLeafResolvedFreeze (prodBitEncoding State_blackLeafResolvedFreeze Rows_blackLeafResolvedFreeze)).comp retired
  let banks := ((projectSecond State_blackLeafResolvedFreeze Banks).comp (projectSecond Step (prodBitEncoding State_blackLeafResolvedFreeze Banks))).comp request
  let saved := (projectFirst Rows_blackLeafResolvedFreeze Rows_blackLeafResolvedFreeze).comp banks
  let tape := (selectFramedListGetD Tape []).comp (index.fanout (projectedLiveHostTapesProgram.comp banks))
  let raw := projectedHostSubstituteRootsProgram ctx root |>.comp (((projectSecond Raw ctx).comp archive).fanout tape)
  let original := (projectFirst Raw ctx).comp archive
  let framedRaw := (mapFramedList (sumInl RawToken N_blackLeafResolvedFreeze)).comp raw
  let framedProjected := (mapFramedList (sumInl Token N_blackLeafResolvedFreeze)).comp tape
  let appendRaw := (appendFramedList RawRow).comp (original.fanout ((singletonFramedList RawRow).comp framedRaw))
  let appendProjected := (appendFramedList Row_blackLeafResolvedFreeze).comp (saved.fanout ((singletonFramedList Row_blackLeafResolvedFreeze).comp framedProjected))
  exact retired.fanout (appendRaw.fanout appendProjected)

attribute [local irreducible] projectedLiveHostRetirementProgram projectedLiveHostTapesProgram
  projectedHostSubstituteRootsProgram

attribute [local irreducible] blackLeafResolvedFreezeProgram

end SymPlGH.Record
