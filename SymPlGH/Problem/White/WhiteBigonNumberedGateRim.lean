module

public import SymPlGH.Problem.White.WhiteBigonSweptLiveRegion
public import SymPlGH.Problem.Live.LivePrintedGateTracks
public import SymPlGH.Source.Numeric.NumericSweptCurrentRetraction
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveCorrect

/-!
# The numbered gate tracks of the selected white bigon

The old white spoke selects the face. The seams at its two
midpoints supply the original directed half-tracks on opposite
shores. Each reads the first entry of its printed chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Set unitInterval PlanarHom.MultiGraph Kasteleyn PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Bridge.RotationWheel

/-- A directed track address preserves the original flag number.
Its second coordinate records the track side and the direction. -/
def checkerboardDirectedTrackAddress (source : MapCode) : source.CheckerboardTrackDart ↪ SweptWireAddress where
  toFun
    | (.inl a,b) => (a.val,b.toNat)
    | (.inr a,b) => (a.val,2+b.toNat)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ same
    cases a <;> cases c
    · have flag := congrArg Prod.fst same
      apply Prod.ext (congrArg Sum.inl (Fin.ext flag))
      have direction := congrArg Prod.snd same
      cases b <;> cases d <;> simp_all [Bool.toNat]
    · have direction := congrArg Prod.snd same
      cases b <;> cases d <;> simp_all [Bool.toNat]
    · have direction := congrArg Prod.snd same
      cases b <;> cases d <;> simp_all [Bool.toNat]
    · have flag := congrArg Prod.fst same
      apply Prod.ext (congrArg Sum.inr (Fin.ext flag))
      have direction := congrArg Prod.snd same
      cases b <;> cases d <;> simp_all [Bool.toNat]

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

/-- Read the gate on the requested shore from the displayed
face flag on that shore, using the actual two-dart face walk. -/
def checkerboardWhiteBigonGateFlag (d : Fin current.dartCount) (side : Bool) : Fin current.dartCount :=
  if colour.shore d = side then d else current.faceRotation d

/-- The original directed half-track starts at its old vertex
and ends at the displayed midpoint. -/
def checkerboardWhiteBigonGateDart (origin : Fin current.dartCount → Fin source.dartCount)
    (d : Fin current.dartCount) (side : Bool) : source.CheckerboardTrackDart :=
  checkerboardTrackVertexDart (origin (checkerboardWhiteBigonGateFlag colour d side))

/-- The literal curve of the old gate on the given shore. -/
def checkerboardWhiteBigonGateSupport
    (origin : Fin current.dartCount → Fin source.dartCount)
    (D : PlaneDrawing (source.checkerboardTrackGraph well)) (d : Fin current.dartCount) (side : Bool) : Set Plane :=
  range (D.curve (checkerboardWhiteBigonGateDart colour origin d side).1)

/-- The geometry and complete directed gate addresses of the
selected bounded face, on the same original rim cycle. -/
structure NumberedWhiteBigonGateRim
    (well : source.WellFormed) (state : NumericCheckerboardScheduleState)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (D : PlaneDrawing (source.checkerboardTrackGraph well)) (d : Fin current.dartCount) where
  chart : Plane ≃ₜ Plane
  disk : homeomorphicClosedDisk chart =
    closure (checkerboardWhiteBigonOpenSide (state := state) (origin := origin) colour D d)
  room : interior (homeomorphicClosedDisk chart) =
    checkerboardWhiteBigonOpenSide (state := state) (origin := origin) colour D d
  cycle : DirectedSimpleCycle (source.checkerboardTrackGraph well)
  rim : frontier (homeomorphicClosedDisk chart) = cycle.rim D
  gateRange : ∀ side, range (D.curve (checkerboardWhiteBigonGateDart colour origin d side).1) ⊆
    frontier (homeomorphicClosedDisk chart)
  gateTracksDistinct : (checkerboardWhiteBigonGateDart colour origin d false).1 ≠
    (checkerboardWhiteBigonGateDart colour origin d true).1
  gateRow : ∀ side,
    let flag := checkerboardWhiteBigonGateFlag colour d side
    (numberedCheckerboardChartTracks state (colour.faceColour flag) flag.val)[0]? =
      some (.inl (source.checkerboardDirectedTrackAddress (checkerboardWhiteBigonGateDart colour origin d side)).1)
  directed : ∀ side,
    (source.checkerboardDirectedTrackAddress (checkerboardWhiteBigonGateDart colour origin d side)).2 = 1

end SymPlGH.Source.MapCode
