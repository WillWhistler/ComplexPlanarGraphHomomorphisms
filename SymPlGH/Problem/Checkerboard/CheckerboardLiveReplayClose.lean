module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCutTerminal
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidReplayFinalCap

/-!
# Close the common paid replay from clock zero
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k a w cols count l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev Ibits := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev source (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph

local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "Bits" => optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "Full" => CheckerboardClosedFullRecord Kind a w cols
local notation "Letter" => originalDecoderOwnerLetterProgram kindBits kinds stencil
local notation "Route" => originalDecoderRouteProgram route
local notation
    "Last" => checkerboardClosedFoldWordOwnerCutProgram (G := G) (k := k) kindBits originalDecoderOccurrencesBits
  kinds ports (Letter) (Route) column

local notation "Live" => CheckerboardLiveReplayRead (G := G) (k := k) D kindBits kinds ports stencil route column
local notation "Step" => fieldedCheckerboardStepBits

variable {Layout : Type} (layoutBits : BitEncoding Layout) (layoutDefault : Layout)

local notation "Runtime" => State × Layout
local notation "RuntimeBits" => prodBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits) layoutBits
local notation "PaidView" => mapOptionProgram
  (projectFirst (checkerboardPaidWordStateBits G k a w cols kindBits) layoutBits) (default,layoutDefault)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardReplayProgram checkerboardClosedFullRecordProgram CheckerboardLiveReplayRead
  checkerboardClosedFoldWordOwnerCutProgram checkerboardClosedOwnerVMProgram terminalFoldedCoefficientRecordProgram
  checkerboardReplayClosedFoldReadProgram CheckerboardReplayState.afterClosedFold

end SymPlGH.Record
