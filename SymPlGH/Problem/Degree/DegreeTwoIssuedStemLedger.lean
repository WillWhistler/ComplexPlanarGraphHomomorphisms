module

public import SymPlGH.Problem.Degree.DegreeTwoPaidEndpointStems
public import SymPlGH.Problem.Native.NativePassageLedgerFieldRead
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayDegreeTwo
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoOpenedHost
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplay
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# The exact stem normalization read from the issued word address
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted NativeFringeEntry FieldReaderCycle FramedProductData RightEntranceCarriers SymPlGH.Record.SavedHostTree

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Factors" => nativePassageFactorsBits G k
abbrev DegreeTwoIssuedStemLedger.Location := prodBitEncoding addressedWordBits natBitEncoding
open DegreeTwoIssuedStemLedger
abbrev Input_degreeTwoIssuedStemLedger := prodBitEncoding boolBitEncoding Location

/-- Read the projector and reverse passage at the same stored word.
The two fixed shore factors are part of the chosen presentation. -/
def degreeTwoStemScaleProgram (fixed : Bool → E) (turn : E →* E) (left right : E)
    (menu : List (NativePassageFactors E)) : Program (Bool × (AddressedWord × ℕ)) E Input_degreeTwoIssuedStemLedger Ledger := by
  let side := projectFirst boolBitEncoding Location
  let name := projectSecond boolBitEncoding Location
  let word := (projectFirst addressedWordBits natBitEncoding).comp name
  let address := (projectSecond addressedWordBits natBitEncoding).comp name
  let rows := (nativePassageLedgerProgram left right menu).comp word
  let read := (selectFramedListGetD Factors (1,(left,right))).comp (address.fanout rows)
  let projector := (projectFirst Ledger (prodBitEncoding Ledger Ledger)).comp read
  let ends := (projectSecond Ledger (prodBitEncoding Ledger Ledger)).comp read
  let reverse := (ledgerHomProgram turn).comp ((selectByBool Ledger).comp (side.fanout
    (((projectSecond Ledger Ledger).comp ends).fanout ((projectFirst Ledger Ledger).comp ends))))
  let denominator := (multiplyLedgerProgram).comp (projector.fanout reverse)
  let numerator := (ofFiniteDomain boolBitEncoding Ledger fixed).comp side
  exact multiplyLedgerProgram.comp (numerator.fanout ((ledgerHomProgram invMonoidHom).comp denominator))

private abbrev Step := fieldedCheckerboardStepBits
private abbrev N := natBitEncoding
private abbrev Paths := decoderStripPathsBits
private abbrev Names := listBitEncoding N
private abbrev OldWords := prodBitEncoding addressedWordBits Names
private abbrev State (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  checkerboardReplayStateBits G k

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "PaidWord" => CheckerboardPaidWordState G k Kind a w cols
local notation "PaidBits" => checkerboardPaidWordStateBits G k a w cols kindBits

attribute [local irreducible] checkerboardDegreeTwoReplayProgram degreeTwoPaidRootReplayProgram
  checkerboardDegreeTwoInputProgram degreeTwoStemScaleProgram

variable {q period phasePeriod n m : ℕ} [Nonempty (Fin q)]
  {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {V : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers V period phasePeriod}
  {L : CheckerboardEncoderControl D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  (chart : C.OriginalHostPacketChart L)
  {tape : WordDag ℕ n} {ports : ℕ → PortRow D.residuePalette}
  (directory : ℕ → NativeArchivedHostStrip tape ports (C.source L) (nativeSourceOne C.large))
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt
    (sources := C.source L) (one := nativeSourceOne C.large) (nativeFringeControl L V f.2.1))
  (tree : SavedHostTree) (side : Bool)

local notation "K" => D.presentation.field.K
local notation "Whole" => tree.nativePassageWord L V directory (fun f => (fringe f).entry.sourceOneSegment)

end SymPlGH.Record
