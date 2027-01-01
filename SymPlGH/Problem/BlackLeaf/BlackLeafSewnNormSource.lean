module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNormOperand
public import SymPlGH.Problem.NormConjugateLedgerTape
public import SymPlGH.Problem.Native.NativeSewnMarkedNorm

/-!
# Issue both norm tapes from one addressed black-leaf operand

The two instruction tables share the original addresses, but
their private assignments are independent. Conjugating the
ledger preserves the supported assignments, so the same compact
support frame is used in both scopes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.TwoSorted
open PlanarCounting.Statement
open scoped Matrix BigOperators

variable {Kind : Type} {a w d cols : ℕ} (kindBits : BitEncoding Kind)

abbrev BlackLeafSewnNormSource.Names := listBitEncoding natBitEncoding
open BlackLeafSewnNormSource
abbrev BlackLeafSewnNormSource.Scope := prodBitEncoding Names Names

local notation "Marked" => Bool × Kind
local notation "MarkedBits" => prodBitEncoding boolBitEncoding kindBits
local notation "Tape" => List (LedgerBinding Kind a w)
local notation "TapeBits" => listBitEncoding (ledgerBindingBits w a kindBits)
local notation "RootsBits" => prodBitEncoding TapeBits natBitEncoding
local notation "Operand" => NativeNormOperand Kind a w
local notation "OperandBits" => nativeNormOperandBits (a := a) (w := w) kindBits
local notation "Source" => SewnNormRecordSource Marked a w d
local notation "SourceBits" => sewnNormRecordSourceBits MarkedBits a w d

/-- Pair one instruction tape and its conjugate without a second
compiler. Only the occurrence names in the declared seam are sewn. -/
def pairNativeNormOperandProgram
    (frame : Program (NativeNormOperand Kind a w) (RecordFrameCode d) (nativeNormOperandBits kindBits)
      (recordFrameCodeBits d)) : Program Operand Source OperandBits SourceBits := by
  let source := projectFirst RootsBits Scope
  let tape := (projectFirst TapeBits natBitEncoding).comp source
  let root := (projectSecond TapeBits natBitEncoding).comp source
  let scope := projectSecond RootsBits Scope
  let names := (projectSecond Names Names).comp scope
  let declared := ((projectFirst Names Names).comp scope).fanout (names.fanout names)
  let both := ((markNormTapeProgram kindBits false).comp tape).fanout
    ((markNormTapeProgram kindBits true).comp tape)
  exact (declared.fanout both).fanout ((root.fanout root).fanout (frame.fanout frame))

/-- Issue the two tapes using the same selected original owner. The
only changed instructions are the local counit and optional probe. -/
def blackLeafSewnNormSourceProgram
    (positive : 0 < cols) (column : Fin cols)
    (close : Fin cols → DetachedNormRow Kind a w cols)
    (trial : Option (Fin cols → DetachedNormRow Kind a w cols))
    (fallback : NativeNormOperand Kind a w)
    (frame : Program Operand (RecordFrameCode d) OperandBits (recordFrameCodeBits d)) :
    Program (BlackLeafAddressedRecordState Kind a w cols × BlackLeafNumberedTip) Source
      (prodBitEncoding (blackLeafAddressedRecordStateBits kindBits) blackLeafNumberedTipBits) SourceBits :=
  (pairNativeNormOperandProgram kindBits frame).comp
    (blackLeafNormOperandProgram kindBits positive column close trial fallback)

section Read

variable {l r : ℕ} {P : SymPlGH.TwoSorted.Presentation l r} {R : ResiduePalette P}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {b k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "MarkedTag" => Marked × (Fin a → Fin d)
local notation "K" => SymPlGH.Statement.Presentation.K (P.field.toMatrixValuePresentation d)
local notation "Value" => P.field.toMatrixValuePresentation d
local notation "Colour" => Fin l ⊕ Fin r

variable (read : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w =>
      prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))
  (mirror : ScalarLedger G k ≃* ScalarLedger G k)

variable
  (evaluate : ScalarLedger G k →* (SymPlGH.Statement.Presentation.K (P.field.toMatrixValuePresentation d))ˣ)
  (conjugate : SymPlGH.Statement.Presentation.K (P.field.toMatrixValuePresentation d) →+*
    SymPlGH.Statement.Presentation.K (P.field.toMatrixValuePresentation d))
  (compatible : ∀ z,
    ((evaluate (mirror z)).val : SymPlGH.Statement.Presentation.K (P.field.toMatrixValuePresentation d)) =
      conjugate (evaluate z).val)
  (C D : ℕ)
  (growth : ∀ (tag : Kind × (Fin a → Fin d)) (children : Fin w → Fin (b+1) × ScalarLedger G k) (bound : ℕ),
    (∀ i, ledgerMagnitude (children i).2 ≤ bound) → ledgerMagnitude (read.run (tag,children)).2 ≤ C*(1+bound))
  (liftGrowth : ∀ (tag : (Bool × Kind) × (Fin a → Fin d))
    (children : Fin w → Fin (b+1) × ScalarLedger G k) (bound : ℕ),
    (∀ i, ledgerMagnitude (children i).2 ≤ bound) →
    ledgerMagnitude ((reflectedNormLocalProgram kindBits read mirror).run (tag,children)).2 ≤ D*(1+bound))
  (fallback : Fin d)

local notation "Reflected" => reflectedNormLocalProgram kindBits read mirror

end Read
end SymPlGH.Record
