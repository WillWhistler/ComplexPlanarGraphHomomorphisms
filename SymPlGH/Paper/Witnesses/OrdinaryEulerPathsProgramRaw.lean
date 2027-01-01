module

public import SymPlGH.Paper.Witnesses.FaceSurgeryPathDegrees
public import SymPlGH.Paper.Witnesses.PinnedRecode

/-!
# The paths through the pin corners, on plain lists

The input with paths through the pin corners (`PinnedFaceInput.pathInput`,
Section 48) is computed from plain lists: the multigraph code, the
rotation rows with darts as pairs of an edge index and a side, the face dart and
the pins. The walk around the face is the list of the first `2m` darts of the
face orbit; the pins in the order of the walk are the pinned tails at their
first visits; the chords, their edge numbers, the new rows (the new darts in
the corner of each pin, followed by the old row cut open at the corner dart),
the new edges and the new face dart are list functions of these. The marks are
the vertices of odd degree.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarHom PlanarHom.Complexity

/-- The plain data of a pinned plane input: its multigraph code, its rows, its
face dart and its pins. -/
abbrev PathsData := ((MixedCode × List (List (ℕ × Bool))) × (ℕ × Bool)) × List (ℕ × ℕ)

namespace PathsData

variable (x : PathsData)

/-- The first `2m` darts of the walk around the face. -/
def walkList : List (ℕ × Bool) := PlanarityRowFaceCode.orbit x.1.1.1 x.1.1.2 x.1.2

/-- The tails of the darts of the walk. -/
def tails : List ℕ := (walkList x).map (PlanarityRotationCode.host x.1.1.1)

/-- The pinned vertices. -/
def pinnedList : List ℕ := x.2.map Prod.fst

/-- The pins in the order of the walk, each with the position of its first
visit. -/
def visits : List (ℕ × ℕ) :=
  (tails x).zipIdx.filter fun p =>
    (pinnedList x).contains p.1 && !((tails x).take p.2).contains p.1

/-- The vertices of odd degree. -/
def oddAt (v : ℕ) : Bool := decide (GraphDegreeMachines.degree x.1.1.1 v % 2 = 1)

/-- The chosen chords: `j` with `j + 1` a pin and an odd number of marked pins
among the first `j + 1`. -/
def chords : List ℕ :=
  (List.range (visits x).length).filter fun j =>
    decide (j + 1 < (visits x).length) &&
      decide ((((visits x).take (j + 1)).filter fun p => oddAt x p.1).length % 2 = 1)

/-- The edge number of the chord `j` among the new edges. -/
def chordEdge (j : ℕ) : ℕ := x.1.1.1.edges.length +
    ((chords x).filter fun i => decide (i < j)).length

/-- The new darts in the corner of the `j`-th pin. -/
def preRow (j : ℕ) : List (ℕ × Bool) :=
  (if 0 < j ∧ j - 1 ∈ chords x then [(chordEdge x (j - 1), false)] else []) ++
    (if j ∈ chords x then [(chordEdge x j, true)] else [])

/-- The new row of a vertex. -/
def newRow (v : ℕ) : List (ℕ × Bool) :=
  if v ∈ (visits x).map Prod.fst then
    preRow x (((visits x).map Prod.fst).idxOf v) ++
      ((x.1.1.2.getD v []).drop ((x.1.1.2.getD v []).idxOf
          ((walkList x).getD ((visits x).getD (((visits x).map Prod.fst).idxOf v) (0, 0)).2
              (0, false))) ++
        (x.1.1.2.getD v []).take ((x.1.1.2.getD v []).idxOf
          ((walkList x).getD ((visits x).getD (((visits x).map Prod.fst).idxOf v) (0, 0)).2
              (0, false))))
  else x.1.1.2.getD v []

/-- The new rows. -/
def newRows : List (List (ℕ × Bool)) := (List.range x.1.1.1.vertices).map (newRow x)

/-- The new edges: the old edges, then one edge per chord. -/
def newEdges : List (ℕ × ℕ) :=
  x.1.1.1.edges.map (fun e => (e.1, e.2.1)) ++
    (chords x).map fun j => (((visits x).getD j (0, 0)).1, ((visits x).getD (j + 1) (0, 0)).1)

/-- The new face dart: the corner dart of the last pin. -/
def newFace : ℕ × Bool :=
  (walkList x).getD ((visits x).getD ((visits x).length - 1) (0, 0)).2 (0, false)

/-- **The record of the input with paths through the pin corners.** -/
def pathRecord : PinRecord :=
  (⟨x.1.1.1.vertices, newEdges x⟩, (newRows x, (newFace x, x.2)))

end PathsData

/-- The plain data of a pinned plane input. -/
def PinnedFaceInput.pathsData {q : ℕ} (input : PinnedFaceInput q) : PathsData :=
  (((input.graph.toPlanarHomMixedCode, input.record.2.1), input.record.2.2.1), input.pinPairs)

open PlanarHom.MultiGraph in
/-- The marks of the paths: the vertices of odd degree (a loop counts twice). -/
noncomputable def oddMarks {q : ℕ} (input : PinnedFaceInput q) : Fin input.graph.vertices → Bool :=
  fun v => decide (Odd ((codeGraph input.graph input.valid).degree v))

end SymPlGH.Paper.Witnesses
