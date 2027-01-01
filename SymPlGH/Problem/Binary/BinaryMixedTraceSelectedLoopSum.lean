module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopPlane
public import SymPlGH.Problem.Binary.BinaryRegularLoopTrace

/-!
# Local sum for selected private-loop colours

The added edge colours are indexed by the selected physical vertex
subtype. Summing them produces one trace factor per selected vertex,
with no factor from an unselected or isolated site.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH.Statement
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

/-- Exact product expansion over only the selected loop bits. The
number of choices is `2^|selected|`, not `2^|vertices|`; unselected
sites create no spurious scalar. -/
theorem binarySelectedLoop_factorProduct
    {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    (selected : Finset V) (f : Statement.Signature K 2) (count : V → ℕ) :
    (∑ loop : selected → Fin 2,
      ∏ v : selected,
        binarySignatureCoordinate f
          (count v.1 + if loop v = 1 then 2 else 0)) =
    ∏ v : selected,
      (binarySignatureCoordinate f (count v.1) +
        binarySignatureCoordinate f (count v.1 + 2)) := by
  let term (v : selected) (bit : Fin 2) :=
    binarySignatureCoordinate f
      (count v.1 + if bit = 1 then 2 else 0)
  change (∑ loop : selected → Fin 2, ∏ v : selected, term v (loop v)) = _
  rw [← Fintype.prod_sum term]
  apply Finset.prod_congr rfl
  intro v _
  simp [term, Fin.sum_univ_two]

end SymPlGH.GHStatement
