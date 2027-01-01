module

public import SymPlGH.Problem.PresentationIndependence
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Problem.EdgeScaledFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.CoefficientFieldBranches
public import SymPlGH.Paper.Witnesses.FormulaField
public import SymPlGH.Statement.FiniteQbarPresentation

/-!
# Section 2.3: the problem of `c M` does not depend on the choice of `c` and `M`

Let `M` and `M'` be algebraic matrices, each given by an exact presentation, and let
`c`, `c'` be nonzero complex numbers, not necessarily algebraic, with `c M = c' M'`
under a fixed embedding of the algebraic numbers in `ℂ`. Then the problem of `M` on
planar graphs is in FP if and only if that of `M'` is, and is `#P`-hard if and only if
that of `M'` is. The zero matrix is included: if `c M = 0` then `M = M' = 0`.
Otherwise `M = μ M'` with `μ = c'/c` a nonzero algebraic number, and the values of
`M` and `M'` differ by the factor `μ^{|E|}`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- A nonzero uniform edge scale leaves both complexity branches unchanged. -/
theorem edgeScale_branches_iff {q : ℕ} (P : Presentation q) (scalar : P.field.K)
    (hscalar : scalar ≠ 0) :
    (IsTuringHard (P.edgeScale scalar) ↔ IsTuringHard P) ∧
      (HasPolynomialTimeAlgorithm (P.edgeScale scalar) ↔ HasPolynomialTimeAlgorithm P) :=
  ⟨⟨isTuringHard_of_publicFiniteQuery (P.edgeScale scalar) P
      (edgeScaledToOriginalStructuredFiniteQuery P scalar (value (P.edgeScale scalar)) (value P)
        (value_edgeScale P scalar)),
    isTuringHard_of_publicFiniteQuery P (P.edgeScale scalar)
      (originalToEdgeScaledStructuredFiniteQuery P scalar hscalar (value (P.edgeScale scalar))
        (value P) (value_edgeScale P scalar))⟩,
    edgeScale_hasPolynomialTimeAlgorithm_iff P scalar hscalar⟩

/-- An exact field containing a given algebraic number. -/
theorem exists_exactField_mem (μ : Qbar) :
    ∃ (F : ExactFieldPresentation) (m : F.K), F.intoQbar m = μ := by
  have mem : μ ∈ SymPlGH.Statement.finiteQbarField {μ} :=
    SymPlGH.Statement.mem_finiteQbarField {μ} μ (Finset.mem_singleton_self μ)
  exact ⟨SymPlGH.Paper.Witnesses.intermediateExactField (SymPlGH.Statement.finiteQbarField {μ}),
    ⟨μ, mem⟩, rfl⟩

/-- **Section 2.3: the choice of `c` and `M`.** Fix an embedding `ι` of the algebraic
numbers in `ℂ`. Let `P` and `P'` present algebraic matrices `M` and `M'` with the same
colours, and let `c`, `c'` be nonzero complex numbers with `c M = c' M'`. Then the
problem of `M` on planar graphs is `#P`-hard if and only if that of `M'` is, and is in
FP if and only if that of `M'` is. -/
theorem scalarChoice_branches_iff (ι : Qbar →+* ℂ) {q : ℕ} (P P' : Presentation q) {c c' : ℂ}
    (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : ∀ i j, c * ι (P.denotation.table i j) = c' * ι (P'.denotation.table i j)) :
    (IsTuringHard P ↔ IsTuringHard P') ∧
      (HasPolynomialTimeAlgorithm P ↔ HasPolynomialTimeAlgorithm P') := by
  by_cases hz : ∀ i j, P.denotation.table i j = 0
  · have hz' : ∀ i j, P'.denotation.table i j = 0 := fun i j => by
      have := h i j
      rw [hz i j, map_zero, mul_zero, eq_comm, mul_eq_zero] at this
      exact ι.injective (by rw [map_zero]; exact this.resolve_left hc')
    exact sameDenotation_branches_iff P P'
      (SymmetricInteraction.ext_table fun i j => by rw [hz, hz'])
  push Not at hz
  obtain ⟨i₀, j₀, h₀⟩ := hz
  have h₀' : P'.denotation.table i₀ j₀ ≠ 0 := fun h' => by
    have := h i₀ j₀
    rw [h', map_zero, mul_zero, mul_eq_zero] at this
    exact h₀ (ι.injective (by rw [map_zero]; exact this.resolve_left hc))
  set μ : Qbar := P.denotation.table i₀ j₀ / P'.denotation.table i₀ j₀ with hμdef
  have hμ0 : μ ≠ 0 := div_ne_zero h₀ h₀'
  have hιμ : ι μ = c' / c := by
    have e := h i₀ j₀
    have hι' : ι (P'.denotation.table i₀ j₀) ≠ 0 := (map_ne_zero ι).mpr h₀'
    rw [hμdef, map_div₀]
    field_simp
    linear_combination e
  have hM : ∀ i j, P.denotation.table i j = μ * P'.denotation.table i j := fun i j => by
    apply ι.injective
    rw [map_mul, hιμ]
    have e := h i j
    field_simp
    linear_combination e
  obtain ⟨Fμ, m, hm⟩ := exists_exactField_mem μ
  let H := P'.field.commonField Fμ
  let ψ := P'.field.intoCommonLeft Fμ
  let mH : H.K := P'.field.intoCommonRight Fμ m
  have hmH : H.intoQbar mH = μ := by
    simp only [mH, H, ExactFieldPresentation.intoCommonRight_intoQbar, hm]
  have hmH0 : mH ≠ 0 := fun h0 => hμ0 (by rw [← hmH, h0, map_zero])
  let S := (P'.mapField H ψ).edgeScale mH
  have hden : P.denotation = S.denotation := by
    apply SymmetricInteraction.ext_table
    intro i j
    rw [hM]
    change μ * P'.field.intoQbar (P'.interaction.table i j) =
      H.intoQbar (mH * ψ (P'.interaction.table i j))
    rw [map_mul, hmH]
    simp only [ψ, H, ExactFieldPresentation.intoCommonLeft_intoQbar]
  obtain ⟨h1, h2⟩ := sameDenotation_branches_iff P S hden
  obtain ⟨h3, h4⟩ := edgeScale_branches_iff (P'.mapField H ψ) mH hmH0
  obtain ⟨h5, h6⟩ := P'.mapField_branches_iff H ψ
  exact ⟨h1.trans (h3.trans h5), h2.trans (h4.trans h6)⟩

end SymPlGH.GHStatement
