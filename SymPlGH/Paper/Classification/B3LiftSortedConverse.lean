module

public import SymPlGH.Paper.Classification.B3Converse
public import SymPlGH.Paper.FiniteQueryReductions
/-!
# The sorted lift in the three ways

Lemmas 20.4 and 20.5 in sorted mode give costed public queries between the
block and its lift in both directions: one query of the paired lift at a power
meeting the test computes the block (`SortedLift.Input.toLiftQuery`), and the
lift is computed from the block through its raised copy and the raised block
(`SortedLift.Input.liftQuery`). Hence the transfers in the three ways hold
between them, and `SortedLiftConverse` holds without any hypothesis on
hardness.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Assembly

/-- **Lemmas 20.4 and 20.5, sorted mode, in the three ways.** -/
theorem sortedLift_transfersBoth {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) :
    TransfersBoth (.sorted I.F I.B) (I.lift k) := by
  obtain ⟨reverse⟩ := I.liftQuery k
  exact TransfersBoth.of_queries (I.toLiftQuery k (I.powerOK_of_liftPower k hk)) reverse

/-- **Lemma 20.5, sorted mode, read backwards.** The problem of the lift is in
FP if that of the block is. -/
theorem sortedLiftConverse : SortedLiftConverse := by
  intro l r I k _ _ fp
  obtain ⟨reverse⟩ := I.liftQuery k
  exact hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ reverse fp

end SymPlGH.Paper
