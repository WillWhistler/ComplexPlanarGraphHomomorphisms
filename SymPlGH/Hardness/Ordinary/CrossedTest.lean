module

public import SymPlGH.Bridge.GraphMatrixActualCSPGeneral
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGUnconditionalHardSource
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Statement.SignatureEncoding
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportBGWitness

/-!
# The crossed nonnegative test

Lemma 31.2 (second sentence) and
Lemmas 31.2 and 31.3 and Section 32 (the crossed tests): on a palette with a
literal crossing, the general-graph problem of a nonnegative symmetric
binary reduces to the plane problem, so by the theorem of Bulatov and
Grohe every connected support component of the binary that is not
bipartite has rank at most one.

The crossing enters through the routing resources of a plane
Holant palette (`FixedActualCSPRoutingResources`): an actual seed of the
binary, an actual weighted swap, its projective inverse and the inverse
curl. These give a costed reduction from general graphs to the plane
Holant problem (`graphMatrixStructuredFiniteQuery`); with access of that
Holant problem to a nonhard public host, the adaptive
Bulatov–Grohe source (`bgRealizedAdaptiveHardSource`) is excluded.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Problem SymPlGH.Problem.GraphMatrix
open SymPlGH.Reduction.Exact SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {h d : ℕ}

/-- **The crossed nonnegative test** (Lemma 32.5). Let the
plane Holant problem of `P` have access to a nonhard public host, and
let the palette carry routing resources for the binary `N`, which is
symmetric and real nonnegative under an injective real realization.
Then every connected support component of `N` that is not bipartite
has rank at most one. -/
theorem crossedTest (host : SymPlGH.GHStatement.Presentation h)
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (P : Presentation d) (access : Hardness.Sorted.AtomPaletteAccess host P)
    (N : Fin d → Fin d → P.K)
    (R : FixedActualCSPRoutingResources P.palette (matrixLanguage N))
    (realize : P.K →+* ℝ) (inj : Function.Injective realize)
    (symm : ∀ i j, N i j = N j i) (nonneg : ∀ i j, 0 ≤ realize (N i j))
    (root : Fin d) :
    IsBipartiteSymmetricSupportComponent N root ∨
      (symmetricPrincipalSupportMatrix N root).rank ≤ 1 := by
  by_contra bad
  push Not at bad
  apply nonhard
  have source := bgRealizedAdaptiveHardSource_core (P.graphDomain d) N realize inj symm nonneg root
    ⟨bad.1, bad.2⟩
  obtain ⟨query⟩ := access
  let routing := FixedActualCSPRoutingResources.graphMatrixStructuredFiniteQuery P N R
    (fun n => P.signatureTableBitEncoding n)
  let inner := (query.comp routing).postprocessSource
    (presentation_value_encoding_adapters P).toCoordinatesProgram
  apply (SymPlGH.GHStatement.isTuringHard_iff_structuredGHAdaptive host).mpr
  intro problem
  let ordinary : SymPlGH.Statement.CountingProblem :=
    ⟨problem.witnessLength, problem.accepts, problem.verifier⟩
  obtain ⟨outer⟩ := source ordinary
  exact ⟨outer.compOfOracleOutputSize inner ([] : List Bool)
    (SymPlGH.GHStatement.ghFieldValue_polynomialOutputSize host)⟩

/-- **The crossed nonnegative test, entrywise.** Under the hypotheses of
`crossedTest`, if every nonzero entry has nonzero diagonal entries at its
ends (as for a positive semidefinite matrix), every nonzero entry
satisfies the rank-one equation `N i j * N j i = N i i * N j j`. -/
theorem crossedTest_rankOne (host : SymPlGH.GHStatement.Presentation h)
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (P : Presentation d) (access : Hardness.Sorted.AtomPaletteAccess host P)
    (N : Fin d → Fin d → P.K)
    (R : FixedActualCSPRoutingResources P.palette (matrixLanguage N))
    (realize : P.K →+* ℝ) (inj : Function.Injective realize)
    (symm : ∀ i j, N i j = N j i) (nonneg : ∀ i j, 0 ≤ realize (N i j))
    (diag : ∀ i j, N i j ≠ 0 → N i i ≠ 0) :
    ∀ i j, N i j ≠ 0 → N i j * N j i = N i i * N j j := by
  intro i j live
  by_contra different
  have hj : j ∈ symmetricSupportComponent N i :=
    Relation.ReflTransGen.single live
  have hi := symmetricSupportComponent_root N i
  have bad := symmetricSupport_nonbipartite_rankTwo_of_diagonal_minor N i i j i j
    (diag i j live) hi hj hi hj (sub_ne_zero.mpr (Ne.symm different))
  rcases crossedTest host nonhard P access N R realize inj symm nonneg i with h | h
  · exact bad.1 h
  · omega

end SymPlGH.Hardness.Ordinary
