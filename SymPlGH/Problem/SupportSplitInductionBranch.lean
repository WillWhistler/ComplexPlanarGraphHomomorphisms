module

public import SymPlGH.Problem.SupportBlockFieldReduction
public import SymPlGH.Problem.Induction

/-!
# Split numerical support as a GH induction branch

The connected components of the matrix's numerical support provide
the children. Each block is a proper colour subset when another
component exists. The source-paid component evaluator combines all
FP children; the rooted orbit reduction transfers hardness from any
one child.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The proved support split is an induction step at the public GH
predicates. The explicit split hypothesis is all that the strict
measure argument needs. -/
theorem supportSplit_branchCertificate {q : ℕ}
    (P : Presentation q)
    (hsplit : ∀ c : (PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric).ConnectedComponent,
      ∃ d, c ≠ d) :
    GHBranchCertificate ⟨q, P⟩ := by
  classical
  let Component := (PlanarHom.RootedRestriction.colorSupport
    P.interaction.table P.interaction.symmetric).ConnectedComponent
  let child (c : Component) : GHMember :=
    ⟨_, P.restrictToFinset (supportBlockFinset P c)⟩
  let children : List GHMember :=
    (Finset.univ : Finset Component).toList.map child
  have hmem (c : Component) : child c ∈ children := by
    exact List.mem_map.mpr
      ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩
  refine GHBranchCertificate.descent children ?_ ?_ ?_
  · intro member hmember
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmember
    obtain ⟨d, hne⟩ := hsplit c
    exact supportBlock_twinMeasure_lt_of_other P c d hne
  · intro allFP
    apply supportBlocks_hasPolynomialTimeAlgorithm_of_public P
    intro c
    exact allFP (child c) (hmem c)
  · intro member hmember hard
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmember
    exact supportBlock_isTuringHard P c hard

end SymPlGH.GHStatement
