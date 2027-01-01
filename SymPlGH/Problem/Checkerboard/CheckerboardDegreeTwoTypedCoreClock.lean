module

public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoPaidCore
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoEnteredCentre
public import SymPlGH.Problem.Degree.DegreeTwoTypedClock
public import SymPlGH.Problem.Native.NativeReversedSignedCurrentBank
public import SymPlGH.Problem.Native.NativePassageLedgerFieldRead
/-!
# The priced degree-two core on a live numbered cut
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source.MapCode
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "Core" => CheckerboardReplayState G k
local notation "E" => ScalarLedger G k

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev original (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

/-- The host and root interpretations of the literal entering
state. The reference and path bounds are on its current banks. -/
structure CheckerboardDegreeTwoEntryRead (old : Core)
    {source : SymPlGH.Source.MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    (C : FieldedCheckerboardCutRead source well step) (n : ℕ) where
  used : List BoundHostSlot
  rawTrees : ℕ → SavedHostTree
  archive : ℕ → ProjectedHostTree
  live : ℕ → ProjectedHostTree
  base : Fin old.liveProjected.length → Fin C.current.dartCount
  census : BoundHostArchiveCensus old.rawArchive old.boundHosts used
  physical : ArchivedHostPhysicalRead old.rawArchive rawTrees
  savedRefs : old.projectedArchive.map AddressedPostorder.rowReferences =
    old.rawArchive.map archivedHostRowReferences
  liveRefs : old.liveProjected.map AddressedPostorder.rowReferences =
    old.boundHosts.2.map (List.filterMap (savedHostOwnerNumber old.boundHosts.1))
  savedRead : ProjectedHostArchiveRead old.projectedArchive archive
  liveRead : ∀ i row, old.liveProjected[i]? = some row →
    row.flatMap (readProjectedHostInstruction (fun j => (archive j).postorder)) = (live i).postorder
  faces : ProjectedLiveFaceRoster C old.liveProjected.length live base
  roots : LiveRootContoursRead (C.current.rotationPermutation C.plane.1) (Fin.val ∘ C.origin) old.roots
  rootLinear : old.roots.flatten.Nodup
  layouts : old.layouts.Fits old.boundHosts.1
  fringeWords : ∀ id v, old.boundHosts.1.1.read id = some v → v.2 < n
  decoderAligned : old.paths.1.1.length = old.paths.1.2.length
  outerAligned : old.outer.1.length = old.outer.2.length
  decoderPaths : old.paths.1.StripsBelow old.registry.length
  outerPaths : old.outer.StripsBelow old.registry.length
  cornerWords : ∀ h ∈ old.corners, h < n
  cornerCensus : ∀ flag ∈ step.1.2.map Prod.fst, flag < old.corners.length
  liveStrips : ∀ i : Fin old.liveProjected.length, (live i.val).StripsBelow old.registry.length
  liveFringes : ∀ i : Fin old.liveProjected.length, ∀ f ∈ (live i.val).originalFringes, f.2.2 < n
  centrePaid :
    let z := (degreeTwoStepRootCutsProgram.run step).1
    let site := checkerboardBlackSocketPair old.negativeOffset z
    let root := (rootWordContainingPortProgram physicalRootPortBits).run ((false,site.1),old.roots)
    ∀ id ∈ copiedRootDecoderNames root site,
      ∃ word, old.boundHosts.1.1.read id = some (openedLeafShore z,word)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  checkerboardDegreeTwoInputProgram checkerboardDegreeTwoReplayProgram
  degreeTwoPaidRootReplayProgram degreeTwoPaidWrappedReplayProgram
  degreeTwoSavedWordReplayProgram degreeTwoSavedCornerReplayProgram
  degreeTwoOpenedFanFoldProgram NativeSourceOneSegment.tape

variable {n births cuts : ℕ} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

-- The numbered successor keeps the same domain of original corner
-- names and uses only allocated words and strip rows.
/-- The next core has as many corners as the old one, and the other bounds of the replay. -/
def CheckerboardReplayWordBounds (old next : Core) : Prop :=
  next.corners.length = old.corners.length ∧
  (∀ h ∈ next.corners, h < next.words.1.length) ∧
  next.paths.1.1.length = next.paths.1.2.length ∧ next.paths.1.StripsBelow next.registry.length ∧
  next.outer.1.length = next.outer.2.length ∧ next.outer.StripsBelow next.registry.length

end SymPlGH.Record
