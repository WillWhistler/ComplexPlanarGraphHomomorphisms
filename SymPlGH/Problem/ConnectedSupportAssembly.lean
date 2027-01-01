module

public import SymPlGH.Problem.Bipartite.BipartiteSupportBlock
public import SymPlGH.Problem.MatrixRelabelMeasure
public import SymPlGH.Problem.ParallelInterpolationHardness
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Problem.SupportEntrance
public import SymPlGH.Statement.GHPresentationCoverage

/-!
# Induction from the connected support cases

The support theorem settles small domains, detects a hard support
mask, and splits disconnected support by strict descent. A connected
component is zero-free or is a symmetric double of a zero-free block.
The colour numbering of the double preserves the induction's measure.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement (ExactFieldPresentation)

/-- Reindexing the colours in the same field transfers the branch
certificate, including any strict descendant certificates. -/
theorem branchCertificate_of_matrix_relabel {q r : ℕ}
    (P : Presentation q) (M : SymmetricInteraction P.field.K r)
    (e : Fin q ≃ Fin r)
    (entry : ∀ i j, P.interaction.table i j = M.table (e i) (e j))
    (branch : GHBranchCertificate ⟨r, ⟨P.field, M⟩⟩) :
    GHBranchCertificate ⟨q, P⟩ := by
  let Q : Presentation r := ⟨P.field, M⟩
  have sameValue : value P = value Q := funext (value_eq_of_matrix_relabel P M e entry)
  have sameMeasure :
      GHMember.measure ⟨q, P⟩ = GHMember.measure ⟨r, Q⟩ :=
    twinMeasure_eq_of_relabel P.interaction M e entry
  have fp_of (fp : HasPolynomialTimeAlgorithm Q) : HasPolynomialTimeAlgorithm P := by
    unfold HasPolynomialTimeAlgorithm at fp ⊢
    rw [sameValue]
    exact fp
  have hard_of (hard : IsTuringHard Q) : IsTuringHard P := by
    unfold IsTuringHard at hard ⊢
    rw [sameValue]
    exact hard
  exact branch.transfer sameMeasure.ge fp_of hard_of

/-- For the complete bipartite support alternative, a branch proof at
the numbered block transfers its strict descents to the original matrix. -/
theorem bipartiteBlock_branchCertificate_of_block
    {q : ℕ} (P : Presentation q) (side : Fin q → Bool)
    (support : ∀ i j, P.interaction.table i j = 0 ↔ side i = side j)
    (branch : GHBranchCertificate
      ⟨_, (bipartiteBlockPresentation P side).symmetricBlockPresentation⟩) :
    GHBranchCertificate ⟨q, P⟩ :=
  branchCertificate_of_matrix_relabel P
    (bipartiteBlockPresentation P side).symmetricBlockPresentation.interaction
    (bipartiteBlockColourEquiv side) (bipartiteBlock_matrix_relabel P side support)
    branch

/-- The two connected support cases suffice for the public dichotomy.
The input to each branch theorem is measured at its actual presentation. -/
theorem ghDichotomy_of_connectedSupportBranches
    (symmetricBranch : ∀ {q : ℕ} (P : Presentation q),
      Nonempty (Fin q) → (∀ i j, P.interaction.table i j ≠ 0) →
        GHBranchCertificate ⟨q, P⟩)
    (bipartiteBranch : ∀ {l r : ℕ} (F : ExactFieldPresentation)
      (B : Fin l → Fin r → F.K),
      0 < l → 0 < r → (∀ i j, B i j ≠ 0) →
        GHBranchCertificate
          ⟨l + r, (TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation⟩) :
    DichotomyStatement := by
  apply ghDichotomy_of_branchCertificates presentationCoverage
  rintro ⟨q, P⟩
  rcases supportEntrance_branchCertificate_or_shape P with branch | ⟨inhabited, shape⟩
  · exact branch
  rcases shape with zeroFree | ⟨side, onto, cross⟩
  · exact symmetricBranch P inhabited zeroFree
  · obtain ⟨leftPositive, rightPositive, zeroFree⟩ :=
      bipartiteBlock_nonempty_zeroFree P side onto cross
    exact bipartiteBlock_branchCertificate_of_block P side cross
      (bipartiteBranch P.field (bipartiteBlockPresentation P side).block
        leftPositive rightPositive zeroFree)

end SymPlGH.GHStatement
