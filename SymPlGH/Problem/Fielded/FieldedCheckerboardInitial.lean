module

public import SymPlGH.Problem.Fielded.FieldedNonzeroRouting
public import SymPlGH.Problem.Fielded.FieldedCheckerboardPrefixProgram

/-!
# Number the original checkerboard state

The first state uses the seed and empty prefix of the same
compiler used for subsequent edits. Its root and host turns are
the original cyclic successors at each black corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_fieldedCheckerboardInitial := FieldedNonzeroConnectedInput R
abbrev I_fieldedCheckerboardInitial := fieldedNonzeroConnectedInputBits R
abbrev FieldedCheckerboardInitial.Clock := listBitEncoding unitBitEncoding
open FieldedCheckerboardInitial

/-- The initial rows: a schedule state and a list of rows. -/
abbrev FieldedCheckerboardInitialRows := NumericCheckerboardScheduleState × List PhysicalCornerTurnRow

/-- The bit encoding of `FieldedCheckerboardInitialRows`, as pairs of
    `numericCheckerboardScheduleStateBits` and `physicalCornerTurnRowsBits`. -/
abbrev fieldedCheckerboardInitialRowsBits : BitEncoding FieldedCheckerboardInitialRows :=
  prodBitEncoding numericCheckerboardScheduleStateBits physicalCornerTurnRowsBits

def FieldedCheckerboardInitial.connected : Program (Input_fieldedCheckerboardInitial R) (FieldedEvenConnectedInput R) (I_fieldedCheckerboardInitial R)
    (fieldedEvenConnectedInputBits R) :=
  Program.eraseSubtype (fieldedEvenConnectedInputBits R) _

/-- Use the original selected seed and preserve the input mark rows. -/
def fieldedNonzeroConnectedSeedProgram : Program (Input_fieldedCheckerboardInitial R) (EvenCheckerboardInput R) (I_fieldedCheckerboardInitial R)
    (evenCheckerboardInputBits R) :=
  (fieldedConnectedSeedProgram R).comp (connected R)

/-- The seed program keeps the source map. -/
@[simp] theorem fieldedNonzeroConnectedSeedProgram_source (input : Input_fieldedCheckerboardInitial R) :
    ((fieldedNonzeroConnectedSeedProgram R).run input).val.source = input.val.val.val.val :=
  rfl

/-- Clock zero in the actual numbered root and host writer. -/
def fieldedCheckerboardInitialRowsProgram : Program (Input_fieldedCheckerboardInitial R) FieldedCheckerboardInitialRows (I_fieldedCheckerboardInitial R)
    fieldedCheckerboardInitialRowsBits := by
  let edgeful := (Program.eraseSubtype (fieldedEvenEdgefulInputBits R) _).comp (connected R)
  exact (fieldedEvenCheckerboardPrefixCornerProgram R).comp
    (edgeful.fanout (constant (I_fieldedCheckerboardInitial R) Clock []))

abbrev FieldedCheckerboardInitial.source (input : Input_fieldedCheckerboardInitial R) := input.val.val.val.val
private abbrev map (input : Input_fieldedCheckerboardInitial R) := publicBlockFaceMap (source R input).graph
/-- Each initial root can be attached to an actual incidence of the
original graph. Isolated components have their own scalar branch. -/
theorem fieldedNonzeroConnectedInput_incident (input : Input_fieldedCheckerboardInitial R) :
    HasOriginalIncidences (source R input).graph :=
  input.val.property.2

private abbrev seed (input : Input_fieldedCheckerboardInitial R) := ((fieldedNonzeroConnectedSeedProgram R).run input).val

private abbrev start (input : Input_fieldedCheckerboardInitial R) :=
  numericCheckerboardScheduleInitial (map R input).checkerboardMoveRows (seed R input).seed.val.val

private def originalColour (input : Input_fieldedCheckerboardInitial R) :
    ((map R input).componentPermutationSystem input.val.property.1.1).CheckerboardColouring :=
  publicBlockCheckerboardColouring (source R input).graph input.val.property.1.1 (seed R input).success

end SymPlGH.Record
