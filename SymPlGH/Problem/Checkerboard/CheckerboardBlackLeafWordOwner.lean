module

public import SymPlGH.Problem.Checkerboard.CheckerboardBlackLeafNumberedCut
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoWordOwner

/-!
# Append COPY and the new signed words in the same black-leaf cut
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Kind Binding : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) (bindingBits : BitEncoding Binding)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

local notation "Core" => CheckerboardReplayState G k
local notation "CoreBits" => checkerboardReplayStateBits G k
local notation "Owners" => NumberedWordReplayOwners Binding Kind a w cols
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols) bindingBits kindBits
local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Raw" => blackLeafReplayRawTapeBits (a := a) (w := w) (cols := cols) kindBits
local notation "Paired" => prodBitEncoding (CoreBits) OwnerBits
local notation "Move" => ((Core × Owners) × FieldedCheckerboardStep)
local notation "MoveBits" => prodBitEncoding (Paired) fieldedCheckerboardStepBits
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route
local notation "CutOwners" => BlackLeafReplayOwnerTape Kind a w cols
local notation "CutOwnerBits" => blackLeafReplayOwnerTapeBits (a := a) (w := w) (cols := cols) kindBits
local notation "CutResult" => prodBitEncoding (CoreBits) CutOwnerBits
local notation "CutInput" => prodBitEncoding (CutResult) fieldedCheckerboardStepBits
abbrev CheckerboardBlackLeafWordOwner.Names := listBitEncoding natBitEncoding
open CheckerboardBlackLeafWordOwner
abbrev CheckerboardBlackLeafWordOwner.Numbered := numberedFoldedReplayOwnersBits

def blackLeafWordOwnerInput :
    Program Move ((Core × CutOwners) × FieldedCheckerboardStep) (MoveBits) (CutInput) := by
  let before := projectFirst (Paired) fieldedCheckerboardStepBits
  let own := (projectSecond (CoreBits) OwnerBits).comp before
  let number := (projectFirst Numbered (prodBitEncoding bindingBits Registry)).comp own
  let trace := (projectSecond bindingBits Registry).comp
    ((projectSecond Numbered (prodBitEncoding bindingBits Registry)).comp own)
  let raw := (projectSecond Names Raw).comp trace
  let core := (projectFirst (CoreBits) OwnerBits).comp before
  exact (core.fanout (number.fanout raw)).fanout (projectSecond (Paired) fieldedCheckerboardStepBits)

def blackLeafAdvanceWords (column : Fin cols) :
    Program ((Core × CutOwners) × (Binding × List ℕ)) (Option (Core × Owners))
      (prodBitEncoding (CutResult) (prodBitEncoding bindingBits Names)) (optionBitEncoding (Paired)) := by
  let reply := projectFirst (CutResult) (prodBitEncoding bindingBits Names)
  let entered := projectSecond (CutResult) (prodBitEncoding bindingBits Names)
  let core := (projectFirst (CoreBits) CutOwnerBits).comp reply
  let placed := (projectSecond (CoreBits) CutOwnerBits).comp reply
  let newOwners := (projectFirst Numbered Raw).comp placed
  let raw := (projectSecond Numbered Raw).comp placed
  let binding := (projectFirst bindingBits Names).comp entered
  let original := (projectSecond bindingBits Names).comp entered
  let words := checkerboardReplayWordTapeProgram.comp core
  let registry := (Append column).comp ((original.fanout raw).fanout (binding.fanout words))
  exact (optionSome (Paired)).comp (core.fanout (newOwners.fanout (binding.fanout registry)))

variable (paidLeaf : Program ((CheckerboardReplayState G k × BlackLeafReplayOwnerTape Kind a w cols) ×
    FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k × BlackLeafReplayOwnerTape Kind a w cols))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k)
      (blackLeafReplayOwnerTapeBits kindBits)) fieldedCheckerboardStepBits)
    (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) (blackLeafReplayOwnerTapeBits kindBits))))

/-- Save the actual paid COPY suffix before issuing fresh word addresses.
The previously selected norm root stays in its installed raw row. -/
def checkerboardBlackLeafWordOwnerCutProgram (column : Fin cols) :
    Program Move (Option (Core × Owners)) (MoveBits) (optionBitEncoding (Paired)) := by
  let cut := paidLeaf.comp (blackLeafWordOwnerInput (G := G) (k := k) kindBits bindingBits)
  let before := (projectFirst (Paired) fieldedCheckerboardStepBits)
  let own := (projectSecond (CoreBits) OwnerBits).comp before
  let data := (projectSecond Numbered (prodBitEncoding bindingBits Registry)).comp own
  let context := ((projectFirst bindingBits Registry).comp data).fanout
    (((projectFirst Names Raw).comp (projectSecond bindingBits Registry)).comp data)
  exact (bindOptionWithRetained (blackLeafAdvanceWords kindBits bindingBits kinds ports letter route column)
    (default : Core × CutOwners)).comp (cut.fanout context)

local notation "Strip" => addressedWordStripRosterProgram kindBits bindingBits kinds ports letter route
local notation "Bundle" => Fin cols → OwnerCornerInstruction Kind a w cols

end SymPlGH.Record
