module

public import SymPlGH.Problem.Spectator.SpectatorBilinearForm
public import SymPlGH.Problem.Cyclic.CyclicTaggedInstances
public import SymPlGH.Problem.TwoSorted.TwoSortedTensorValue

/-!
# The spectator factor at full-period placements

The spectator reads the individual tags at a vertex. A single odd tag
restricts the spin space to the diagonal line. The tensor value uses
the same ordered plane multigraph, the same original marks, and the
two physical spectator twin choices at each vertex.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open scoped Classical BigOperators

noncomputable section

/-- Each individual odd tag contributes the diagonal mask. -/
def placementRestricted {A : Type} {period : ℕ} (word : List (A × Fin period)) : Bool :=
  word.any (fun entry => decide (Odd entry.2.val))

end
end SymPlGH.TwoSorted.Spectator

namespace SymPlGH.TwoSorted.CyclicTaggedInput

open SymPlGH.TwoSorted.Spectator
open scoped Classical BigOperators

noncomputable section

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (input : CyclicTaggedInput R period)

end
end SymPlGH.TwoSorted.CyclicTaggedInput
