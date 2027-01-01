module

public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.Map.MapEulerBound

/-!
# Euler arithmetic for canonical shape maps

This is the one-file adapter a shape-level source theorem should import
when it needs Euler nonnegativity, parity, or genus existence.  It applies
the neutral `MapCode` theorems to the canonical closed map of a well-formed
`ShapeCode`.

No gluing, substitution, boundary reversal, or colouring theorem is
imported.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

namespace ShapeCode

/-- The canonical closed map of every well-formed shape has nonnegative
component-Euler measure. -/
theorem canonicalMap_componentEulerMeasure_nonnegative
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    0 ≤
      (canonicalMap
        code hwellFormed).componentEulerMeasure :=
  MapCode.componentEulerMeasure_nonnegative
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

/-- Canonical componentwise planarity is exactly zero component-Euler
measure. -/
theorem canonicalMap_isPlanar_iff_componentEulerMeasure_eq_zero
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap code hwellFormed).IsPlanar ↔
      (canonicalMap
        code hwellFormed).componentEulerMeasure =
        0 :=
  MapCode.isPlanar_iff_componentEulerMeasure_eq_zero
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

end ShapeCode

end SymPlGH.Source
