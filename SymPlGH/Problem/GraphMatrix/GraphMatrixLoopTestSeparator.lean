module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinningPublic
public import SymPlGH.Bridge.StructuredChallengeFiniteQuery
public import SymPlGH.Bridge.EncodedStructuredComposition
public import SymPlGH.Bridge.EncodedReduction
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Constructed rooted separators from distinct diagonal entries

On a one-vertex rooted test graph, repeated loops evaluate to powers
of the root colour's diagonal matrix entry. Pairwise distinct diagonal
entries therefore give a concrete invertible Vandermonde family of
rooted tests. This applies to any fixed matrix with distinct diagonal
entries; support-block compatibility and the hard source are separate
hypotheses.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Matrix BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Reduction.Exact

universe u v

/-- The `i`th rooted test repeats a self-loop at the root exactly `i`
times. Every test has the same one-vertex carrier, so there are no
unwanted isolated-vertex factors. -/
def loopPowerTests (d : ℕ) (i : Fin d) :
    List (Fin 1 × Fin 1) :=
  List.replicate i.val (0, 0)

/-- There are `i` loop power tests. -/
@[simp] theorem loopPowerTests_length (d : ℕ) (i : Fin d) :
    (loopPowerTests d i).length = i.val := by
  simp [loopPowerTests]

end SymPlGH.Problem.GraphMatrix
