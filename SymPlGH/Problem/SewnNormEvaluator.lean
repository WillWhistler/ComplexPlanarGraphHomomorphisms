module

public import SymPlGH.Problem.NormSewnLedgerSum
public import SymPlGH.Problem.Native.NativeLedgerRecordProgram
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
/-!
# Polynomial-time closed norm values from emitted record tapes

Each source supplies the two original instructions and their support
frames. The solver constructs the common entry and witness on the
written seam, and keeps the exact value in the shared field ledger.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.UnitEquation
open SymPlGH.Problem.CaiChen SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open PlanarCounting.Statement
open scoped BigOperators NumberField

abbrev OperandTapes (Kind : Type) (a w : ℕ) :=
  List (LedgerBinding Kind a w) × List (LedgerBinding Kind a w)

/-- An emitted seam, both original instruction tables, their root
addresses and their independently computed support frames. -/
abbrev SewnNormRecordSource (Kind : Type) (a w d : ℕ) :=
  (NormWordScope × OperandTapes Kind a w) × ((ℕ × ℕ) × (RecordFrameCode d × RecordFrameCode d))

abbrev scopedTapeBits {Kind : Type} (kindBits : BitEncoding Kind) (a w : ℕ) :=
  let tape := listBitEncoding (ledgerBindingBits w a kindBits)
  prodBitEncoding normWordScopeBits (prodBitEncoding tape tape)

abbrev addressesBits := prodBitEncoding natBitEncoding natBitEncoding
abbrev SewnNormEvaluator.framesBits (d : ℕ) := prodBitEncoding (recordFrameCodeBits d) (recordFrameCodeBits d)
open SewnNormEvaluator

/-- The bit encoding of `SewnNormRecordSource Kind a w d`. -/
abbrev sewnNormRecordSourceBits {Kind : Type} (kindBits : BitEncoding Kind) (a w d : ℕ) :
    BitEncoding (SewnNormRecordSource Kind a w d) :=
  prodBitEncoding (scopedTapeBits kindBits a w) (prodBitEncoding addressesBits (framesBits d))

variable {Kind Context : Type} {a w d b k : ℕ} {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
variable (kindBits : BitEncoding Kind) (bits : BitEncoding Context)

local notation "Source" => SewnNormRecordSource Kind a w d
local notation "SourceBits" => sewnNormRecordSourceBits kindBits a w d
local notation "AssignmentBits" => listBitEncoding (finBitEncoding d)
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "L" => scalarLedgerBits G k

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w =>
      prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

variable (F : ExactFieldPresentation)
local notation "P" => F.toMatrixValuePresentation d
local notation "K" => SymPlGH.Statement.Presentation.K (F.toMatrixValuePresentation d)

end SymPlGH.Record
