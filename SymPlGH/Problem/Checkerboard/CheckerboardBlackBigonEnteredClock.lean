module

public import SymPlGH.Problem.BlackBigon.BlackBigonComputedClock
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayBlackMoves

/-!
# Read the exact paid black-bigon clock from the entered core
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source.MapCode
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "Core" => CheckerboardReplayState G k
local notation "E" => ScalarLedger G k

/-- The retained host and path tables on the same numbered cut. -/
structure CheckerboardBlackBigonEntryRead (old : Core)
    {source : SymPlGH.Source.MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    (C : FieldedCheckerboardCutRead source well step) (n : ℕ) where
  used : List BoundHostSlot
  archive : ℕ → ProjectedHostTree
  live : ℕ → ProjectedHostTree
  base : Fin old.liveProjected.length → Fin C.current.dartCount
  census : BoundHostArchiveCensus old.rawArchive old.boundHosts used
  savedRefs : old.projectedArchive.map AddressedPostorder.rowReferences =
    old.rawArchive.map archivedHostRowReferences
  liveRefs : old.liveProjected.map AddressedPostorder.rowReferences =
    old.boundHosts.2.map (List.filterMap (savedHostOwnerNumber old.boundHosts.1))
  savedRead : ProjectedHostArchiveRead old.projectedArchive archive
  liveRead : ProjectedLiveRowsRead old.liveProjected archive live
  faces : ProjectedLiveFaceRoster C old.liveProjected.length live base
  layouts : old.layouts.Fits old.boundHosts.1
  rootHandles : ∀ h ∈ old.boundHosts.1.1.1, h < n
  decoderAligned : old.paths.1.1.length = old.paths.1.2.length
  outerAligned : old.outer.1.length = old.outer.2.length
  decoderPaths : old.paths.1.StripsBelow old.registry.length
  outerPaths : old.outer.StripsBelow old.registry.length
  cornerWords : ∀ h ∈ old.corners, h < n
  cornerCensus : ∀ flag ∈ step.1.2.map Prod.fst, flag < old.corners.length
  liveStrips : ∀ i : Fin old.liveProjected.length, (live i.val).StripsBelow old.registry.length
  fringe_names : ∀ i : Fin old.liveProjected.length, ∀ f ∈ (live i.val).originalFringes, f.1 <
      old.boundHosts.1.1.1.length

variable {l r n births cuts : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {Q : Presentation l r} {native : ResiduePalette Q}
  {embed : Q.field.K →+* ℂ} {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource native false true lc rc embed} {one : S}
  {ports : ℕ → PortRow native}

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev original (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonPaidClockProgram blackBigonMeasuredClockProgram

end SymPlGH.Record
