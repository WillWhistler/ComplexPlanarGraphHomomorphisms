module

public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# Exact contraction of proportional-colour GH matrices

For a supplied colour map, row factors and a factorized edge matrix,
the partition sum contracts to the smaller edge matrix with degree
moments on its vertices. This is the algebraic value identity. It holds on every finite multigraph, including loops and
isolates; it does not assert that the supplied classes are the maximal
twin classes or that an arbitrary matrix has such a presentation.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

private theorem assignment_sum_by_projection
    {V I C K : Type} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq C]
    [CommSemiring K]
    (classOf : I → C) (F : (V → C) → K) (f : V → I → K) :
    (∑ σ : V → I,
      F (classOf ∘ σ) * ∏ v, f v (σ v)) =
    ∑ τ : V → C,
      F τ * ∏ v, ∑ i : I,
        if classOf i = τ v then f v i else 0 := by
  classical
  calc
    (∑ σ : V → I,
      F (classOf ∘ σ) * ∏ v, f v (σ v)) =
      ∑ τ : V → C,
        ∑ σ : V → I,
          if classOf ∘ σ = τ then
            F τ * ∏ v, f v (σ v) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro σ _
        simp
    _ = ∑ τ : V → C,
      F τ * ∑ σ : V → I,
        ∏ v, if classOf (σ v) = τ v then f v (σ v) else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        by_cases h : classOf ∘ σ = τ
        · have hv : ∀ v, classOf (σ v) = τ v :=
            fun v => congrFun h v
          simp [h, hv]
        · have hv : ¬ ∀ v, classOf (σ v) = τ v := by
            intro hall
            apply h
            funext v
            exact hall v
          simp [h, Fintype.prod_ite_zero, hv]
    _ = ∑ τ : V → C,
      F τ * ∏ v, ∑ i : I,
        if classOf i = τ v then f v i else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        congr 1
        exact (Fintype.prod_sum
          (fun (v : V) (i : I) =>
            if classOf i = τ v then f v i else 0)).symm

/-- Exact moment contraction for a supplied factorization of the edge
matrix. A loop contributes two row factors through `G.degree`. No
surjectivity of `classOf` or nonzero assumption on the amplitudes is
needed for the value equation. -/
theorem proportionalMatrix_contraction
    {V E I C K : Type}
    [Fintype V] [Fintype E] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq C] [CommSemiring K]
    (G : MultiGraph V E) (M : Matrix I I K) (N : Matrix C C K)
    (classOf : I → C) (amplitude : I → K)
    (weight : I → ℕ → K)
    (hM : ∀ i j,
      M i j = amplitude i * amplitude j *
        N (classOf i) (classOf j)) :
    (∑ σ : V → I,
      (∏ e, M (σ (G.src e)) (σ (G.dst e))) *
      (∏ v, weight (σ v) (G.degree v))) =
    ∑ τ : V → C,
      (∏ e, N (τ (G.src e)) (τ (G.dst e))) *
      (∏ v, ∑ i : I,
        if classOf i = τ v then
          amplitude i ^ G.degree v * weight i (G.degree v)
        else 0) := by
  classical
  have hedge (σ : V → I) :
      (∏ e, M (σ (G.src e)) (σ (G.dst e))) =
      (∏ e, N (classOf (σ (G.src e)))
        (classOf (σ (G.dst e)))) *
        (∏ v, amplitude (σ v) ^ G.degree v) := by
    calc
      (∏ e, M (σ (G.src e)) (σ (G.dst e))) =
        ∏ e, (amplitude (σ (G.src e)) *
          amplitude (σ (G.dst e))) *
          N (classOf (σ (G.src e)))
            (classOf (σ (G.dst e))) := by
          apply Finset.prod_congr rfl
          intro e _
          exact hM _ _
      _ = (∏ e, amplitude (σ (G.src e)) *
          amplitude (σ (G.dst e))) *
          (∏ e, N (classOf (σ (G.src e)))
            (classOf (σ (G.dst e)))) :=
        Finset.prod_mul_distrib
      _ = (∏ e, N (classOf (σ (G.src e)))
          (classOf (σ (G.dst e)))) *
          (∏ v, amplitude (σ v) ^ G.degree v) := by
        rw [← G.prod_pow_degree (fun v => amplitude (σ v))]
        exact mul_comm _ _
  calc
    (∑ σ : V → I,
      (∏ e, M (σ (G.src e)) (σ (G.dst e))) *
      (∏ v, weight (σ v) (G.degree v))) =
      ∑ σ : V → I,
        (∏ e, N (classOf (σ (G.src e)))
          (classOf (σ (G.dst e)))) *
        (∏ v, amplitude (σ v) ^ G.degree v *
          weight (σ v) (G.degree v)) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [hedge, Finset.prod_mul_distrib]
        ring
    _ = ∑ τ : V → C,
      (∏ e, N (τ (G.src e)) (τ (G.dst e))) *
      (∏ v, ∑ i : I,
        if classOf i = τ v then
          amplitude i ^ G.degree v * weight i (G.degree v)
        else 0) := by
        simpa only [Function.comp_apply] using
          assignment_sum_by_projection classOf
            (fun τ : V → C =>
              ∏ e, N (τ (G.src e)) (τ (G.dst e)))
            (fun v i => amplitude i ^ G.degree v *
              weight i (G.degree v))

/-- Degree moments after contracting a supplied colour map. -/
noncomputable def contractedWeight
    {q m : ℕ} (P : Presentation q)
    (classOf : Fin q → Fin m)
    (amplitude : Fin q → P.field.K)
    (weight : Fin q → ℕ → P.field.K) :
    Fin m → ℕ → P.field.K :=
  fun c degree =>
    ∑ i : Fin q,
      if classOf i = c then
        amplitude i ^ degree * weight i degree
      else 0

/-- A canonical checked graph code contracts to the smaller symmetric
interaction with explicit degree moments. -/
theorem degreeWeightedGraphValue_contraction
    {q m : ℕ} (P : Presentation q)
    (N : SymmetricInteraction P.field.K m)
    (classOf : Fin q → Fin m)
    (amplitude : Fin q → P.field.K)
    (weight : Fin q → ℕ → P.field.K)
    (hM : ∀ i j,
      P.interaction.table i j =
        amplitude i * amplitude j *
          N.table (classOf i) (classOf j))
    (g : GraphCode) (h : g.Valid) :
    degreeWeightedGraphValue P g h weight =
      degreeWeightedGraphValue
        (⟨P.field, N⟩ : Presentation m) g h
        (contractedWeight P classOf amplitude weight) := by
  classical
  simpa [degreeWeightedGraphValue, contractedWeight] using
    proportionalMatrix_contraction (g.toGraph h)
      P.interaction.table N.table classOf amplitude weight hM

/-- The same exact contraction on the official plane-input subtype.
The input word and plane promise are unchanged. -/
theorem degreeWeightedValue_contraction
    {q m : ℕ} (P : Presentation q)
    (N : SymmetricInteraction P.field.K m)
    (classOf : Fin q → Fin m)
    (amplitude : Fin q → P.field.K)
    (weight : Fin q → ℕ → P.field.K)
    (hM : ∀ i j,
      P.interaction.table i j =
        amplitude i * amplitude j *
          N.table (classOf i) (classOf j))
    (input : PlaneGraphInput) :
    degreeWeightedValue P weight input =
      degreeWeightedValue
        (⟨P.field, N⟩ : Presentation m)
        (contractedWeight P classOf amplitude weight) input := by
  exact degreeWeightedGraphValue_contraction P N classOf
    amplitude weight hM input.val (Classical.choose input.property)

/-- In particular, an ordinary planar GH value is a degree-weighted
GH value on the contracted interaction. -/
theorem value_eq_contractedDegreeWeighted
    {q m : ℕ} (P : Presentation q)
    (N : SymmetricInteraction P.field.K m)
    (classOf : Fin q → Fin m)
    (amplitude : Fin q → P.field.K)
    (hM : ∀ i j,
      P.interaction.table i j =
        amplitude i * amplitude j *
          N.table (classOf i) (classOf j))
    (input : PlaneGraphInput) :
    value P input =
      degreeWeightedValue
        (⟨P.field, N⟩ : Presentation m)
        (contractedWeight P classOf amplitude (fun _ _ => 1))
        input := by
  rw [← degreeWeightedValue_one_eq_value P input]
  exact degreeWeightedValue_contraction P N classOf amplitude
    (fun _ _ => 1) hM input

end SymPlGH.GHStatement
