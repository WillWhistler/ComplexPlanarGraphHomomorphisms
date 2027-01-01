module

public import SymPlGH.Complexity.Structured.RationalSelectedColumnScatterProgram
public import SymPlGH.Core.Rational.RationalEchelonFeasibility
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-!
# Exact finite selected-column scatter

The source-paid scatter program agrees with multiplication by the
selected-column matrix, including repeated column indices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

private theorem zip_ofFn {α β : Type} {r : ℕ}
    (first : Fin r → α) (second : Fin r → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn fun i : Fin r => (first i, second i) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_zip]

end SymPlGH.Bridge
