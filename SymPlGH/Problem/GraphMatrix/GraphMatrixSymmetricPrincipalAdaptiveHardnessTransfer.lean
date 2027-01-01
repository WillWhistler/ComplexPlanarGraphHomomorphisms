module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricPrincipalBlockAlphabet
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedObservationalAverage
public import SymPlGH.Bridge.GraphMatrixAdaptiveComponentHardnessTransfer

/-!
# Adaptive hardness transport from a principal support block

The fixed rooted observational-class construction supplies a finite
averaged separator for any selected support component. The checked
root-join query program recovers its connected value from the full
matrix oracle. Together with the numbered principal-block equality,
this transports adaptive hardness of one connected principal block
to the full fixed matrix with standard TM2 programs and output bounds.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact

/-- A fixed principal support block's connected graph value reduces
to the full matrix graph oracle. The test family is chosen with the
fixed matrix and is compiled by the rooted-join program. -/
theorem exists_symmetricPrincipalBlockStructuredFiniteQuery
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K)
    (hsymm : ∀ i j, M i j = M j i)
    (root : Fin d) :
    Nonempty (StructuredFiniteQuery connectedPositiveBitEncoding bitEncoding
      P.bitEncoding P.bitEncoding
      (fun input : ConnectedPositiveCode =>
        value (symmetricPrincipalBlockMatrix M root) input.val.val)
      (value M)) := by
  classical
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  letI : Fintype (RootedObservationalClass M) := Fintype.ofFinite _
  let block := symmetricPrincipalBlockIndicator M root
  let weight := rootedClassAverageWeight M block true
  have hd : 0 < d := by
    have := root.isLt
    omega
  have hblock : ∀ i j, M i j ≠ 0 → block i = block j := by
    intro i j hij
    exact symmetricPrincipalBlockIndicator_edge M hsymm root i j hij
  have haverage : RootedClassAverage M block true
      (rootedClassOf M) weight :=
    rooted_observational_class_average M block true
  obtain ⟨m, t, test, coefficient, htests⟩ :=
    exists_rootedClassAverageWeightTests hd M block true
  let pinning := connectedAverageBlockStructuredFiniteQuery
    P M block hblock true weight haverage.connected_weight
      test coefficient htests
  have hsource :
      (fun input : ConnectedPositiveCode =>
        value (symmetricPrincipalBlockMatrix M root) input.val.val) =
      connectedBlockValue M block true := by
    funext input
    exact (connectedSymmetricPrincipalBlockValue_eq_numberedValue
      P M root input).symm
  exact ⟨hsource.symm ▸ pinning⟩

/-- Adaptive hardness of one numbered principal support block
transfers to the full fixed matrix. The principal source is queried
only on connected positive graph codes; the fixed-matrix output-size
bound pays for replay through the rooted pinning reduction. -/
theorem graphMatrixStructuredTuringHard_of_connectedPrincipal
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K)
    (hsymm : ∀ i j, M i j = M j i)
    (root : Fin d)
    (hsource : ConnectedGraphMatrixStructuredTuringHard
      (P.graphDomain (Nat.card (symmetricSupportComponent M root)))
      (symmetricPrincipalBlockMatrix M root)) :
    GraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  change StructuredAdaptiveFiniteQuery bitstringEncoding
    connectedPositiveBitEncoding natBitEncoding P.bitEncoding
    problem.count
    (fun input : ConnectedPositiveCode =>
      value (symmetricPrincipalBlockMatrix M root) input.val.val) at outer
  let inner := Classical.choice
    (exists_symmetricPrincipalBlockStructuredFiniteQuery P M hsymm root)
  let bounds := guardedAdaptiveCompositionBoundsOfOracleOutputSize
    outer inner [] (graphMatrixValue_polynomialOutputSize P M)
  exact ⟨bounds.compile outer inner⟩

end SymPlGH.Problem.GraphMatrix
