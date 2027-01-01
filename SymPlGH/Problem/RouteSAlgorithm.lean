module

public import SymPlGH.Problem.RouteSReplayInvariant
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveReplayValue
public import SymPlGH.Problem.RouteSNativeRecords
public import SymPlGH.Problem.RouteSAssembly

/-!
# The conditional algorithm of the even cyclic theorem

The replay, typed coring and native family meet on the same
written terminal record. The public evaluator follows by the paid
entrance and the exact record summation algorithm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 3200

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.Bridge SymPlGH.Problem.CaiChen SymPlGH.Reduction.Exact SymPlGH.TwoSorted
open scoped BigOperators NumberField

/-- The fixed field read of the multiplicative ledger. -/
structure RouteSLedger {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
    (k : ℕ) (K : Type) [Field K] [NumberField K] where
  primes : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  finitePrimes : primes.Finite
  embedding : ScalarLedger G k →* primes.unit K
  faithful : Function.Injective embedding

namespace RouteSLedger

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {K : Type} [Field K] [NumberField K] (L : RouteSLedger (G := G) k K)

/-- The unit value of a scalar ledger in the field. -/
abbrev unitValue : ScalarLedger G k →* Kˣ :=
  (L.primes.unit K).subtype.comp L.embedding

/-- The field value of a scalar ledger. -/
abbrev scalar : ScalarLedger G k →* K :=
  (Units.coeHom K).comp L.unitValue

end RouteSLedger

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k a w cols count q d : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (column : Fin cols)

abbrev Input_routeSAlgorithm := FieldedNonzeroConnectedInput D.residuePalette
abbrev Bits_routeSAlgorithm := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev Base_routeSAlgorithm := D.presentation.field.toMatrixValuePresentation d
abbrev RouteSAlgorithm.K := D.presentation.field.K
open RouteSAlgorithm
local notation
    "CalibrationBits" => prodBitEncoding checkerboardMacroPlacementBits (checkerboardCornerCalibrationBits G k)
local notation "LayoutBits" => prodBitEncoding (CalibrationBits) (scalarLedgerBits G k)
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "Full" => CheckerboardClosedFullRecord Kind a w cols

/-- The costed terminal read is produced from the printed record
and any input data needed for its witness. -/
structure RouteSTerminalData where
  extra : Type
  extraBits : BitEncoding extra
  fromInput : Program (Input_routeSAlgorithm D) extra (Bits_routeSAlgorithm D) extraBits
  empty : Full × extra
  catalogue : Program (Input_routeSAlgorithm D) PaidCoefficientCatalogue (Bits_routeSAlgorithm D) paidCoefficientCatalogueBits
  positive : 0 < cols
  leftColumn : Fin cols
  rightColumn : Fin cols
  fallback : Owners
  vmDefault : VM

variable (terminal : RouteSTerminalData (Kind := Kind) (a := a) (w := w) (cols := cols) D)

variable [NumberField (Base_routeSAlgorithm (d := d) D).K]
  (ledger : RouteSLedger (G := G) k (Base_routeSAlgorithm (d := d) D).K)
  (family : RouteSRecordFamily (Base_routeSAlgorithm (d := d) D))
  (entrance : Program (Input_routeSAlgorithm D) (InitialPaidEntranceReport D) (Bits_routeSAlgorithm D) (initialPaidEntranceReportBits D))
  (chartScale : K D)
  (replayInvariant : RouteSLiveInvariant D kindBits kinds ports stencil route column ledger.scalar entrance chartScale)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram CheckerboardLiveReplayRead
  checkerboardClosedFoldWordOwnerCutProgram checkerboardClosedFullRecordProgram checkerboardClosedOwnerVMProgram

open PlanarCounting.Statement (ExactFieldPresentation)

private abbrev V (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

end SymPlGH.Record
