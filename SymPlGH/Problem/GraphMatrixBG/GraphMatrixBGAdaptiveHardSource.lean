module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricPrincipalAdaptiveHardnessTransfer
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricPrincipalBlockStructure

/-!
# Exact adaptive form of nonnegative graph-matrix hardness

This proposition is the precise fixed-presentation interface for the
general-graph nonnegative matrix hardness theorem used by the
group-copy branch. It retains the published adaptive reduction
strength. A proof must provide the source-paid TM2 reduction for every
counting problem; the numerical block test alone does not provide it.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement

/-- Every symmetric nonnegative exact matrix with a nonbipartite
support component of rank at least two is hard under adaptive exact
graph-matrix queries. The realization records the real values while
the presentation records the public input and answer encodings. -/
def BGRealizedAdaptiveHardSource : Prop :=
  ∀ {d n : ℕ} (P : Presentation d)
    (M : Fin n → Fin n → P.K)
    (realize : P.K →+* ℝ),
    Function.Injective realize →
    (∀ i j, M i j = M j i) →
    (∀ i j, 0 ≤ realize (M i j)) →
    (root : Fin n) →
    (¬ IsBipartiteSymmetricSupportComponent M root ∧
      2 ≤ (symmetricPrincipalSupportMatrix M root).rank) →
    GraphMatrixStructuredTuringHard (P.graphDomain n) M

/-- The connected principal-block source needed before applying the
proved rooted pinning transfer. The matrix is still presented over an
exact fixed field, and the source oracle is restricted to connected
positive graph codes. -/
def BGConnectedPrincipalAdaptiveHardSource : Prop :=
  ∀ {n : ℕ} (P : Presentation n)
    (M : Fin n → Fin n → P.K)
    (realize : P.K →+* ℝ),
    Function.Injective realize →
    (∀ i j, M i j = M j i) →
    (∀ i j, 0 ≤ realize (M i j)) →
    (root : Fin n) →
    (¬ IsBipartiteSymmetricSupportComponent M root ∧
      2 ≤ (symmetricPrincipalSupportMatrix M root).rank) →
    ConnectedGraphMatrixStructuredTuringHard
      (P.graphDomain (Nat.card (symmetricSupportComponent M root)))
      (symmetricPrincipalBlockMatrix M root)

/-- The connected-matrix statement of the nonnegative hardness
theorem, at exact fixed-presentation and adaptive TM2 strength. -/
def BGConnectedMatrixAdaptiveHardSource : Prop :=
  ∀ {n : ℕ} (P : Presentation n)
    (M : Fin n → Fin n → P.K)
    (realize : P.K →+* ℝ),
    Function.Injective realize →
    (∀ i j, M i j = M j i) →
    (∀ i j, 0 ≤ realize (M i j)) →
    (root : Fin n) →
    symmetricSupportComponent M root = Set.univ →
    ¬ IsBipartiteSymmetricSupportComponent M root →
    2 ≤ Matrix.rank M →
    GraphMatrixStructuredTuringHard P M

/-- Numbering preserves the rank and nonbipartiteness of a bad
principal component and makes its support connected, so a connected
matrix hard source supplies the connected-principal source. -/
theorem BGConnectedPrincipalAdaptiveHardSource.of_connectedMatrix
    (hsource : BGConnectedMatrixAdaptiveHardSource) :
    BGConnectedPrincipalAdaptiveHardSource := by
  intro n P M realize hinjective hsymm hnonneg root hbad
  let e := symmetricPrincipalBlockNumbering M root
  let B := symmetricPrincipalBlockMatrix M root
  let Q := P.graphDomain (Nat.card (symmetricSupportComponent M root))
  let rootB := e.symm
    (⟨root, symmetricSupportComponent_root M root⟩ :
      symmetricSupportComponent M root)
  have hsymmB : ∀ i j, B i j = B j i := by
    intro i j
    exact hsymm _ _
  have hnonnegB : ∀ i j, 0 ≤ realize (B i j) := by
    intro i j
    exact hnonneg _ _
  have hconnected : symmetricSupportComponent B rootB = Set.univ :=
    symmetricPrincipalBlockMatrix_supportComponent_univ M root
  have hnotB : ¬ IsBipartiteSymmetricSupportComponent B rootB :=
    symmetricPrincipalBlockMatrix_not_bipartite M root hbad.1
  have hrankB : 2 ≤ Matrix.rank B := by
    rw [symmetricPrincipalBlockMatrix_rank M root]
    exact hbad.2
  have hfull : GraphMatrixStructuredTuringHard Q B :=
    hsource Q B realize hinjective hsymmB hnonnegB
      rootB hconnected hnotB hrankB
  exact connectedGraphMatrixStructuredTuringHard_of_full Q B hfull

/-- The checked observational-class pinning and adaptive replay turn
the connected principal-block source into full-matrix hardness. -/
theorem BGRealizedAdaptiveHardSource.of_connectedPrincipal
    (hsource : BGConnectedPrincipalAdaptiveHardSource) :
    BGRealizedAdaptiveHardSource := by
  intro d n P M realize hinjective hsymm hnonneg root hblock
  exact graphMatrixStructuredTuringHard_of_connectedPrincipal
    (P.graphDomain n) M hsymm root
    (hsource (P.graphDomain n) M realize hinjective
      hsymm hnonneg root hblock)

end SymPlGH.Problem.GraphMatrix
