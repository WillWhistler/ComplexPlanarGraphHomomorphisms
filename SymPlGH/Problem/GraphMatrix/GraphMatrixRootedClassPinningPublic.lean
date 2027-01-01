module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedClassPinningReduction
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinningPublic

/-!
# Public connected-block recovery from averaged rooted tests

The literal six-symbol graph-code reduction uses the checked root-join
query machine and exact fixed-field coefficient recovery. It assumes a
weight that pairs correctly with connected rooted inputs and a finite
rooted-test combination for that weight. The public query and answer
transcript bounds are inherited from the generic connected-graph
wrapper; no literal block-indicator separator is required.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- Exact public finite-query recovery of one connected support-block
value from the full fixed-matrix graph oracle. The averaging and test
representation hypotheses are explicit, and the construction is
independent of the source graph size. -/
noncomputable def connectedAverageBlockEncodedFiniteQuery
    {d m t : ℕ} {κ : Type*} [DecidableEq κ]
    (P : Presentation d) (M : Fin d → Fin d → P.K)
    (block : Fin d → κ)
    (hblock : ∀ i j, M i j ≠ 0 → block i = block j)
    (k : κ)
    (weight : Fin d → P.K)
    (hweight : ConnectedRootedBlockWeight M block k weight)
    (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
    (coeff : Fin t → P.K)
    (htests : RootedWeightTests M weight test coeff) :
    EncodedFiniteQuery encodeConnectedGraph (encodeValue P)
      encodeGraph (encodeValue P)
      (connectedBlockValue M block k) (value M) :=
  connectedGraphStructuredEncodedFiniteQuery P M
    (connectedAverageBlockStructuredFiniteQuery P M block
      hblock k weight hweight test coeff htests)

end SymPlGH.Problem.GraphMatrix
