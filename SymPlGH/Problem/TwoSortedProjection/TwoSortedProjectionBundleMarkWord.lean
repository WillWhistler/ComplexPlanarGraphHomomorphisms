module

public import SymPlGH.Problem.TwoSorted.TwoSortedVirtualLeftFieldFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkWordFiniteQuery
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleScalarRecovery
public import SymPlGH.Problem.TwoSorted.TwoSortedGramPublicInput
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness
/-!
# The projection bundle with an actual mark word

The projection-bundle compiler needs one unary label on each
private centre. We add the product of a fixed word of actual left
fields as a virtual label, run that compiler, then substitute the word
in its official queries. This composition uses only the original
palette and retains the graph, plane promise and exact answer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The final label of the extended palette denotes the product of
the fixed actual word. -/
def virtualLeftFieldLabel {r q : ℕ}
    (P : Presentation r q) (marks : List (Fin P.leftFields.length)) :
    Fin (appendVirtualLeftField P marks).leftFields.length :=
  ⟨P.leftFields.length, by simp [appendVirtualLeftField]⟩

/-- The virtual left field label carries the virtual left field. -/
@[simp] theorem virtualLeftFieldLabel_weight {r q : ℕ}
    (P : Presentation r q) (marks : List (Fin P.leftFields.length))
    (x : Fin r) :
    (appendVirtualLeftField P marks).leftFields.get
      (virtualLeftFieldLabel P marks) x = virtualLeftField P marks x := by
  change (P.leftFields ++ [virtualLeftField P marks])[P.leftFields.length] x =
    virtualLeftField P marks x
  rw [List.getElem_append_right (by omega)]
  simp

end SymPlGH.TwoSorted
