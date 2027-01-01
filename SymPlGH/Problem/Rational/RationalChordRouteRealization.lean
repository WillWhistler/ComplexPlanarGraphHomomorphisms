module

public import SymPlGH.Problem.Rational.RationalChordRouteCells
public import SymPlGH.Bridge.Numeric.NumericMapNamedCellRoute
public import SymPlGH.Source.Map.MapRootedAttachmentIncidence
/-!
# Realize a computed route at its original chord contacts

The cell roster and both kinds of access arm come from the same
exact chart. The simple route uses each original chord at most once
and reaches both measured endpoint gates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open SymPlGH.Bridge SymPlGH.Complexity.Structured

abbrev RationalChordRouteRealization.Point := prodBitEncoding ratBitEncoding ratBitEncoding
open RationalChordRouteRealization
abbrev RationalChordRouteRealization.Endpoints := prodBitEncoding Point Point
abbrev RationalChordRouteRealization.Chords := listBitEncoding rationalSweptSegmentEncoding
abbrev RationalChordRouteRealization.Flags := listBitEncoding boolBitEncoding
abbrev RationalChordRouteRealization.Boundaries := prodBitEncoding Chords Flags
abbrev N_rationalChordRouteRealization := natBitEncoding
abbrev Row_rationalChordRouteRealization := prodBitEncoding N_rationalChordRouteRealization (prodBitEncoding N_rationalChordRouteRealization N_rationalChordRouteRealization)

/-- The two original rim marks and the chord census are the only
inputs to the endpoint-cell reads. -/
def rationalChordGateRouteProgram :
    Program ((List RationalSweptSegment × List Bool) × (RationalPlanePoint × RationalPlanePoint))
      NamedCellRouteState (prodBitEncoding Boundaries Endpoints) (prodBitEncoding N_rationalChordRouteRealization (listBitEncoding Row_rationalChordRouteRealization)) := by
  let boundaries := projectFirst Boundaries Endpoints
  let gates := projectSecond Boundaries Endpoints
  let chords := (projectFirst Chords Flags).comp boundaries
  let cell (gate : Program _ RationalPlanePoint Endpoints Point) :=
    rationalChordCellNumberProgram.comp ((gate.comp gates).fanout chords)
  exact rationalChordWindowRouteProgram.comp
    (boundaries.fanout ((cell (projectFirst Point Point)).fanout (cell (projectSecond Point Point))))

/-- The gate route program routes between the cell numbers of the two points. -/
@[simp] theorem rationalChordGateRouteProgram_run (chords : List RationalSweptSegment) (allow : List Bool)
    (a b : RationalPlanePoint) :
    rationalChordGateRouteProgram.run ((chords,allow),a,b) =
      rationalChordWindowRouteProgram.run ((chords,allow),
        rationalChordCellNumberProgram.run (a,chords),rationalChordCellNumberProgram.run (b,chords)) := by
  simp [rationalChordGateRouteProgram]

end SymPlGH.Source

namespace PlanarHom.MultiGraph

open SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured Set unitInterval PlaneDrawing

variable {n : ℕ} (H : Plane ≃ₜ Plane) (chords : Fin n → RationalSweptSegment)

abbrev RationalChordRouteRealization.first := rationalRoundChordStart H chords
open RationalChordRouteRealization
abbrev RationalChordRouteRealization.last := rationalRoundChordEnd H chords

variable (pOn : ∀ i : Fin n, first H chords i ∈ frontier (homeomorphicClosedDisk H))
  (qOn : ∀ i : Fin n, last H chords i ∈ frontier (homeomorphicClosedDisk H))
  (different : ∀ i : Fin n, first H chords i ≠ last H chords i)
  (apart : Pairwise fun i j : Fin n => Disjoint
    (range (roundDiskChord H (first H chords i) (last H chords i)))
    (range (roundDiskChord H (first H chords j) (last H chords j))))

end PlanarHom.MultiGraph
