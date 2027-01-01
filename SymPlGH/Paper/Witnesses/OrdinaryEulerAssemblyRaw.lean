module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerQueryProgramFP

/-!
# The scalars of the Eulerian replacement as list functions

Ordinary sheets with all odd moments zero, for Theorem 48.2. The value formula of the
Eulerian replacement (`pinnedValue_formula`) relates the pinned ordinary value to the pinned
sorted value by scalars that are read from the plain data of the pinned input with its paths:

* `EulerRaw.factorProd`: the product of the vertex factors `κ_v` over the left vertices of the
  sorted query, from the vertex count, the pins, the old edges and the edges of the query;
* `EulerRaw.pathProd`: the product of the entries of the new edges of the paths at the prescribed
  colours of their ends.

The powers of the phases and of `√n` are given as functions (`phasePow`, `sqPow`), so that they
can be read from finite tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

namespace EulerRaw

variable {K : Type} [Field K]

/-- The colour prescribed at the vertex numbered `v` by the first pin at it, or zero. -/
def colourN (pins : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((pins.find? fun p => decide (p.1 = v)).map Prod.snd).getD 0

/-- The factor at the left vertex numbered `v` of the sorted query: a power of the phase of the
prescribed colour at a pinned old vertex, a power of `√n` at a free old vertex, and the class
size times a power of `√n` at every other left vertex. -/
def factorAt (phasePow : ℕ → ℕ → K) (sqPow : ℕ → K) (rs : K) (Lp period T₂ : ℕ) (r : PathsData)
    (v : ℕ) : K :=
  if v < (QueryRaw.graphOf r).vertices then
    if (r.2.map Prod.fst).contains v then
      phasePow (colourN r.2 v) (2 * QueryRaw.leftDegreeN (QueryRaw.sorted period r) v +
        (Lp - 1) * QueryRaw.degreeN (QueryRaw.graphOf r) v)
    else sqPow (QueryRaw.leafCountN period T₂ r v)
  else rs * sqPow (QueryRaw.leafCountN period T₂ r v)

/-- The product of the vertex factors over the left vertices of the sorted query. -/
def factorProd (phasePow : ℕ → ℕ → K) (sqPow : ℕ → K) (rs : K) (Lp period T₂ : ℕ) (r : PathsData) :
    K :=
  ((List.range (QueryRaw.sorted period r).leftVertices).map
    (factorAt phasePow sqPow rs Lp period T₂ r)).prod

/-- The product of the entries of the edges after the first `m` at the prescribed colours. -/
def pathProd (table : ℕ → ℕ → K) (m : ℕ) (r : PathsData) : K :=
  (((QueryRaw.graphOf r).edges.drop m).map fun e => table (colourN r.2 e.1) (colourN r.2 e.2)).prod

end EulerRaw

end SymPlGH.Paper.Witnesses
