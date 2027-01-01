module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerSorted
public import SymPlGH.Paper.Witnesses.OrdinaryEulerRowsTables
public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgramCorrect
public import SymPlGH.Paper.Witnesses.OrdinaryEulerOutputProgramFP

/-!
# The pinned query of the sorted sheet, on plain lists

The leafed query of an even pinned plane input (for the one-face theorem of Section 48) is computed from the
record of the input: the tables of the map of its rotation rows, the rows of the black faces of the checkerboard
centred at the face dart, the face emitter, the occurrences of the emitted edges (one copy, or `period - 1` copies
of a flagged arm), the leaf counts from the left degrees, the old degrees and the pins, and the
leaves. The ports are the pins
in the order of their first visits along the walk around the face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.ProjectingSpider

namespace QueryRaw

variable (period T₂ : ℕ) (r : PathsData)

/-- The graph code of the plain data. -/
def graphOf : GraphCode := ⟨r.1.1.1.vertices, r.1.1.1.edges.map fun t => (t.1, t.2.1)⟩

/-- The rows of the black faces of the checkerboard centred at the face dart. -/
def emitterInput : ReverseFaceEmitterInput :=
  centralRowsProgram.run ((graphOf r).vertices, (((graphOf r).edges, []), rawRowsTables r.1.1.2),
    rawDartNumber r.1.2)

/-- The output of the face emitter. -/
def emitted : ReverseFaceEmitterOutput := reverseFaceEmit (emitterInput r)

/-- The sorted query: the emitted edges, a flagged arm as `period - 1` parallel copies. -/
def sorted : SymPlGH.TwoSorted.GraphCode :=
  ⟨(emitted r).1.1, (emitted r).1.2,
    ((emitted r).2.1.map fun ef => List.replicate (if ef.2 then period - 1 else 1) ef.1).flatten⟩

/-- The left degree of a vertex of a two-sorted code, zero off the left shore. -/
def leftDegreeN (Q : SymPlGH.TwoSorted.GraphCode) (v : ℕ) : ℕ :=
  if v < Q.leftVertices then (Q.edges.filter fun e => decide (e.1 = v)).length else 0

/-- The degree of a vertex of a graph code: its edge ends, a loop counting twice. -/
def degreeN (g : GraphCode) (v : ℕ) : ℕ :=
  (g.edges.filter fun e => decide (e.1 = v)).length +
      (g.edges.filter fun e => decide (e.2 = v)).length

/-- The leaf counts. -/
def leafCountN (v : ℕ) : ℕ :=
  if v < (graphOf r).vertices then
    if (r.2.map Prod.fst).contains v then 0
    else (degreeN (graphOf r) v / 2 + (T₂ - 1) * leftDegreeN (sorted period r) v) % T₂
  else ((T₂ - 1) * leftDegreeN (sorted period r) v) % T₂

/-- The sorted query with its leaves. -/
def leafQuery : SymPlGH.TwoSorted.GraphCode := Leaves.addLeaves (sorted period r)
    (leafCountN period T₂ r)

/-- The ports: the pins in the order of their first visits along the walk around the face. -/
def ports : List ℕ := r.visits.map Prod.fst

end QueryRaw

/-- **The leafed query with its ports and pins, from the plain data of a pinned input.** -/
def rawQueryRecord (period T₂ : ℕ) (r : PathsData) : GraphCode × (List ℕ × List (ℕ × ℕ)) :=
  (Double.code (QueryRaw.leafQuery period T₂ r), (QueryRaw.ports r, r.2))

end SymPlGH.Paper.Witnesses
