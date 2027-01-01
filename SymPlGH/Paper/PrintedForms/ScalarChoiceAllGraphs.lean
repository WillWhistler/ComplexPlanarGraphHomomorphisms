module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentedFieldEmbeddingHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixScalarAnswerProgram
public import SymPlGH.Statement.FiniteQbarPresentationExtension
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Section 2.3 on all graphs: the problem of `c M` does not depend on the choice of `c` and `M`

The problem of a matrix `M` on all graphs takes a multigraph, loops and parallel edges allowed,
and asks for the value `Z_M(G)`, the sum over all maps of the vertices to the indices of `M` of
the product of one entry of `M` for each edge. For an algebraic matrix given by an exact
presentation, the problem is in FP if this value, in the exact coordinates of the presentation,
is computed in polynomial time on every multigraph, and it is `#P`-hard if every counting
problem reduces to it under polynomial-time adaptive exact reductions.

Let `M` and `M'` be algebraic matrices, each given by an exact presentation, and let `c`, `c'`
be nonzero complex numbers, not necessarily algebraic, with `c M = c' M'` under a fixed
embedding of the algebraic numbers in `ℂ`. Then the problem of `M` on all graphs is in FP if
and only if that of `M'` is, and is `#P`-hard if and only if that of `M'` is. The zero matrix is
included: if `c M = 0` then `M = M' = 0`. Otherwise `M = μ M'` with `μ = c'/c` a nonzero
algebraic number. Both matrices are presented over one exact field containing their entries
and `μ`, and the values of `M` and `M'` differ by the factor `μ^{|E|}`, computed in polynomial
time from the number of edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PrintedForms

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix (scaleGraphMatrixAnswerProgram
  scaleGraphMatrixAnswerProgram_correct scaledGraphMatrixStructuredFiniteQuery
  graphMatrixValue_polynomialOutputSize GraphMatrixStructuredTuringHard
  graphMatrixStructuredTuringHard_of_embeddedSource
  graphMatrixStructuredTuringHard_of_embeddedTarget)
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

/-- The problem of a presented matrix on all graphs is **in FP**: its value on every multigraph,
loops and parallel edges allowed, is computed in polynomial time in the exact coordinates of
the presentation. -/
def HasAllGraphsPolynomialTimeAlgorithm {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) : Prop :=
  PolytimeComputable GraphMatrix.bitEncoding P.bitEncoding (GraphMatrix.value M)

/-- The evaluator of a problem in FP, with its output-size bound. -/
def allGraphsValueProgram {d : ℕ} (P : Presentation d) (M : Fin d → Fin d → P.K)
    (h : HasAllGraphsPolynomialTimeAlgorithm P M) :
    Program GraphMatrix.Code P.K GraphMatrix.bitEncoding P.bitEncoding where
  run := GraphMatrix.value M
  outputSize := graphMatrixValue_polynomialOutputSize P M
  polytime := h

/-- Membership in FP passes to every multiple of the matrix: the value is multiplied by
`κ^{|E|}`. -/
theorem HasAllGraphsPolynomialTimeAlgorithm.mul_left {d : ℕ} {P : Presentation d}
    {M : Fin d → Fin d → P.K} (κ : P.K) (h : HasAllGraphsPolynomialTimeAlgorithm P M) :
    HasAllGraphsPolynomialTimeAlgorithm P (fun i j => κ * M i j) := by
  let S := (scaleGraphMatrixAnswerProgram P κ).comp
    ((Program.identity GraphMatrix.bitEncoding).fanout (allGraphsValueProgram P M h))
  have hS : ∀ code, S.run code = GraphMatrix.value (fun i j => κ * M i j) code :=
    fun code => scaleGraphMatrixAnswerProgram_correct P M κ code
  exact (S.transport _ hS).polytime

/-- Hardness passes to every nonzero multiple of the matrix. -/
theorem allGraphsHard_mul_left {d : ℕ} {P : Presentation d} {M : Fin d → Fin d → P.K}
    {κ : P.K} (hκ : κ ≠ 0) (h : GraphMatrixStructuredTuringHard P M) :
    GraphMatrixStructuredTuringHard P (fun i j => κ * M i j) := by
  have h' : GraphMatrixStructuredTuringHard P (fun i j => κ⁻¹ * (κ * M i j)) := by
    have : (fun i j => κ⁻¹ * (κ * M i j)) = M := by
      funext i j
      rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [this]
    exact h
  intro problem
  obtain ⟨outer⟩ := h' problem
  exact ⟨outer.compOfOracleOutputSize
    (scaledGraphMatrixStructuredFiniteQuery P (fun i j => κ * M i j) κ⁻¹) []
    (graphMatrixValue_polynomialOutputSize P _)⟩

/-- A nonzero multiple of the matrix leaves both complexity branches on all graphs
unchanged. -/
theorem allGraphs_mul_left_branches_iff {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) {κ : P.K} (hκ : κ ≠ 0) :
    (GraphMatrixStructuredTuringHard P (fun i j => κ * M i j) ↔
        GraphMatrixStructuredTuringHard P M) ∧
      (HasAllGraphsPolynomialTimeAlgorithm P (fun i j => κ * M i j) ↔
        HasAllGraphsPolynomialTimeAlgorithm P M) := by
  have hinv : (fun i j => κ⁻¹ * (κ * M i j)) = M := by
    funext i j
    rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  refine ⟨⟨fun h => ?_, allGraphsHard_mul_left hκ⟩,
    ⟨fun h => ?_, HasAllGraphsPolynomialTimeAlgorithm.mul_left κ⟩⟩
  · have := allGraphsHard_mul_left (inv_ne_zero hκ) h
    rwa [hinv] at this
  · have := h.mul_left κ⁻¹
    rwa [hinv] at this

/-- Embedding the coefficients in a larger presented field leaves both complexity branches on
all graphs unchanged. -/
theorem allGraphs_embedding_branches_iff {d : ℕ} (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K) (M : Fin d → Fin d → P.K) :
    (GraphMatrixStructuredTuringHard Q (fun i j => embedding (M i j)) ↔
        GraphMatrixStructuredTuringHard P M) ∧
      (HasAllGraphsPolynomialTimeAlgorithm Q (fun i j => embedding (M i j)) ↔
        HasAllGraphsPolynomialTimeAlgorithm P M) := by
  refine ⟨⟨graphMatrixStructuredTuringHard_of_embeddedTarget P Q embedding M,
    graphMatrixStructuredTuringHard_of_embeddedSource P Q embedding M⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · let S := (rationalLinearProgram Q P (fieldEmbeddingRetraction P Q embedding)).comp
      (allGraphsValueProgram Q _ h)
    have hS : ∀ code, S.run code = GraphMatrix.value M code := fun code => by
      change fieldEmbeddingRetraction P Q embedding
        (GraphMatrix.value (fun i j => embedding (M i j)) code) = _
      rw [show GraphMatrix.value (fun i j => embedding (M i j)) code =
          embedding (GraphMatrix.value M code) from
        GraphMatrix.value_map embedding.toRingHom M code]
      exact fieldEmbeddingRetraction_apply P Q embedding _
    exact (S.transport _ hS).polytime
  · let S := (rationalLinearProgram P Q embedding.toLinearMap).comp
      (allGraphsValueProgram P M h)
    have hS : ∀ code, S.run code = GraphMatrix.value (fun i j => embedding (M i j)) code :=
      fun code => (GraphMatrix.value_map embedding.toRingHom M code).symm
    exact (S.transport _ hS).polytime

/-- A presented field embeds in every finite generated field containing the images of its
rational basis. -/
def intoFiniteQbarField {d : ℕ} (P : Presentation d) (constants : Finset Qbar)
    (hconstants : P.basisImages ⊆ constants) :
    P.K →ₐ[ℚ] finiteQbarField constants :=
  (IntermediateField.inclusion
    (IntermediateField.adjoin.mono ℚ _ _
      (Finset.coe_subset.mpr (by simpa using hconstants)))).comp
    (P.intoExtendedQbarField ∅)

@[simp] theorem intoFiniteQbarField_val {d : ℕ} (P : Presentation d)
    (constants : Finset Qbar) (hconstants : P.basisImages ⊆ constants) (x : P.K) :
    (intoFiniteQbarField P constants hconstants x : Qbar) = P.intoQbar x :=
  rfl

/-- **Section 2.3 on all graphs: the choice of `c` and `M`.** Fix an embedding `ι` of the
algebraic numbers in `ℂ`. Let `P` and `P'` be exact presentations and `M`, `M'` matrices over
their fields, and let `c`, `c'` be nonzero complex numbers with `c M = c' M'`. Then the problem
of `M` on all graphs is `#P`-hard if and only if that of `M'` is, and is in FP if and only if
that of `M'` is. -/
theorem scalarChoice_allGraphs_branches_iff (ι : Qbar →+* ℂ) {d : ℕ} (P P' : Presentation d)
    (M : Fin d → Fin d → P.K) (M' : Fin d → Fin d → P'.K) {c c' : ℂ}
    (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : ∀ i j, c * ι (P.intoQbar (M i j)) = c' * ι (P'.intoQbar (M' i j))) :
    (GraphMatrixStructuredTuringHard P M ↔ GraphMatrixStructuredTuringHard P' M') ∧
      (HasAllGraphsPolynomialTimeAlgorithm P M ↔ HasAllGraphsPolynomialTimeAlgorithm P' M') := by
  obtain ⟨μ, hμ0, hM⟩ : ∃ μ : Qbar, μ ≠ 0 ∧
      ∀ i j, P.intoQbar (M i j) = μ * P'.intoQbar (M' i j) := by
    by_cases hz : ∀ i j, P.intoQbar (M i j) = 0
    · refine ⟨1, one_ne_zero, fun i j => ?_⟩
      have e := h i j
      rw [hz i j, map_zero, mul_zero, eq_comm, mul_eq_zero] at e
      have e' : P'.intoQbar (M' i j) = 0 :=
        ι.injective (by rw [map_zero]; exact e.resolve_left hc')
      rw [hz i j, e', mul_zero]
    push Not at hz
    obtain ⟨i₀, j₀, h₀⟩ := hz
    have h₀' : P'.intoQbar (M' i₀ j₀) ≠ 0 := fun h' => by
      have e := h i₀ j₀
      rw [h', map_zero, mul_zero, mul_eq_zero] at e
      exact h₀ (ι.injective (by rw [map_zero]; exact e.resolve_left hc))
    refine ⟨P.intoQbar (M i₀ j₀) / P'.intoQbar (M' i₀ j₀), div_ne_zero h₀ h₀', ?_⟩
    have hι' : ι (P'.intoQbar (M' i₀ j₀)) ≠ 0 := (map_ne_zero ι).mpr h₀'
    have hιμ : ι (P.intoQbar (M i₀ j₀) / P'.intoQbar (M' i₀ j₀)) = c' / c := by
      have e := h i₀ j₀
      rw [map_div₀]
      field_simp
      linear_combination e
    intro i j
    apply ι.injective
    rw [map_mul, hιμ]
    have e := h i j
    field_simp
    linear_combination e
  let S : Finset Qbar := P.basisImages ∪ P'.basisImages ∪ {μ}
  let H : Presentation d := finiteQbarPresentation S { left := [], right := [] }
  let e : P.K →ₐ[ℚ] H.K := intoFiniteQbarField P S (fun x hx => by
    simp only [S, Finset.mem_union]; exact Or.inl (Or.inl hx))
  let e' : P'.K →ₐ[ℚ] H.K := intoFiniteQbarField P' S (fun x hx => by
    simp only [S, Finset.mem_union]; exact Or.inl (Or.inr hx))
  let m : H.K := ⟨μ, mem_finiteQbarField S μ (by simp [S])⟩
  have hm0 : m ≠ 0 := fun h0 => hμ0 (congrArg Subtype.val h0)
  have hMH : (fun i j => e (M i j)) = (fun i j => m * e' (M' i j)) := by
    funext i j
    exact Subtype.ext (hM i j)
  obtain ⟨h1, h2⟩ := allGraphs_embedding_branches_iff P H e M
  obtain ⟨h3, h4⟩ := allGraphs_embedding_branches_iff P' H e' M'
  obtain ⟨h5, h6⟩ := allGraphs_mul_left_branches_iff H (fun i j => e' (M' i j)) hm0
  rw [hMH] at h1 h2
  exact ⟨h1.symm.trans (h5.trans h3), h2.symm.trans (h6.trans h4)⟩

end SymPlGH.Paper.PrintedForms
