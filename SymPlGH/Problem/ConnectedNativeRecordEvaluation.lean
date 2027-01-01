module

public import SymPlGH.Problem.Native.NativeFieldedRecordEvaluation
public import SymPlGH.Problem.FramedCheckerboardReplayEntrance
public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse

/-!
# Return the marked connected value from the native record

The compiled entry and its printed support frame share their arity.
The original marked graph pays for the corrected scalar ledger and
the output is written in the public field codec.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted
open scoped NumberField BigOperators

variable {l r d k : ℕ} {X : Presentation l r} (R : ResiduePalette X)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]

private abbrev Input := FieldedNonzeroConnectedInput R
private abbrev I := fieldedNonzeroConnectedInputBits R
private abbrev Q := X.field.toMatrixValuePresentation d
private abbrev K := SymPlGH.Statement.Presentation.K (X.field.toMatrixValuePresentation d)
private abbrev E := ScalarLedger G k
private abbrev V := valueBitEncoding X.field.toValueCodecPresentation

end SymPlGH.Record
