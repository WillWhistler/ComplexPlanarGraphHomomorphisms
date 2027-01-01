module

public import SymPlGH.Problem.Numbered.NumberedOccurrencePath
public import SymPlGH.Source.NamedEdgeForest

/-!
# Compare numbered paths in a forest of original occurrences

An interval of a numbered path gives a walk using just those
edges. A different path between the same endpoints would
supply an alternate route after deletion of any missed edge.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.NumberedOccurrencePath

open Set Relation Kasteleyn SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} {n m : ℕ}

/-- Keep the original initial steps and all their original sites. -/
def initial (P : NumberedOccurrencePath G n) (k : ℕ) (within : k ≤ n) : NumberedOccurrencePath G k where
  vertex i := P.vertex ⟨i.val,by have := i.isLt; omega⟩
  step i := P.step ⟨i.val,i.isLt.trans_le within⟩
  simple := fun i j equal => Fin.ext (congrArg (fun i : Fin (n+1) => i.val) (P.simple equal))
  endpoints i := P.endpoints ⟨i.val,i.isLt.trans_le within⟩

end PlanarHom.MultiGraph.NumberedOccurrencePath
