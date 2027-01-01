module

public import SymPlGH.Problem.Source.SourceTypedSupportWeightClass
public import PlanarHom.AlgebraicLanguagePresentation

/-!
# Weighted classification from exact real values in a complex embedding

Real entries represented in an existing fixed field generate a
canonical real language. Its field embeds back into the supplied
field through the real part of the chosen complex embedding.
The exact field retraction then pays for the weighted classification.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.Structures
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K]
variable {count dimension hostColours : ℕ}

private abbrev realComplexEmbedding : ℝ →ₐ[ℚ] ℂ :=
  IsScalarTower.toAlgHom ℚ ℝ ℂ

private theorem realAlgebraic_of_field_lift
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (k : K) (a : ℝ) (aligned : embed k = (a : ℂ)) : IsAlgebraic ℚ a := by
  let : Module.Finite ℚ K := Module.Finite.of_basis basis
  apply (isAlgebraic_algHom_iff realComplexEmbedding realComplexEmbedding.injective).mp
  change IsAlgebraic ℚ (a : ℂ)
  rw [← aligned]
  exact (Algebra.IsAlgebraic.isAlgebraic k).algHom embed

private theorem exists_realLanguage_coefficients_fieldMap
    (L : RealLanguage count 1 0) (embed : K →ₐ[ℚ] ℂ)
    (M : Matrix (Fin count) (Fin count) K) (w : Fin count → K)
    (entries : ∀ i j, embed (M i j) = (L.matrices 0 i j : ℂ))
    (weights : ∀ i, embed (w i) = (L.weights i : ℂ)) :
    ∃ φ : L.field →ₐ[ℚ] K,
      (∀ i j, φ (L.matricesK 0 i j) = M i j) ∧
      (∀ i, φ (L.weightsK i) = w i) := by
  let R := embed.fieldRange.comap realComplexEmbedding
  let matrixR (label : Fin 1) (i j : Fin count) : R :=
    ⟨L.matrices label i j, ⟨M i j, by
      change embed (M i j) = (L.matrices label i j : ℂ)
      rw [Fin.eq_zero label]
      exact entries i j⟩⟩
  let weightR (i : Fin count) : R := ⟨L.weights i, ⟨w i, weights i⟩⟩
  have inclusion : L.field ≤ R :=
    L.field_le_of_realization R matrixR (fun l => l.elim0) weightR
      (fun _ _ _ => rfl) (fun l => l.elim0) (fun _ => rfl)
  let lift : L.field →ₐ[ℚ] embed.fieldRange :=
    (realComplexEmbedding.comp L.field.val).codRestrict embed.fieldRange.toSubalgebra
      (fun x => inclusion x.property)
  let φ := embed.equivFieldRange.symm.toAlgHom.comp lift
  have embeds (x : L.field) : embed (φ x) = (x.val : ℂ) := by
    have h := congrArg (fun a : embed.fieldRange => a.val)
      (embed.equivFieldRange.apply_symm_apply (lift x))
    change embed (φ x) = (lift x).val at h
    exact h
  refine ⟨φ, ?_, ?_⟩
  · intro i j
    apply embed.injective
    change embed (φ (L.matricesK 0 i j)) = embed (M i j)
    rw [embeds, entries, L.matricesK_coe]
  · intro i
    apply embed.injective
    change embed (φ (L.weightsK i)) = embed (w i)
    rw [embeds, weights, L.weightsK_coe]

/-- Weighted Liu–Meng classification on literal real coefficients
that are represented in the already paid fixed field. -/
theorem positiveVertexWeightClass_of_realizedPublicFiniteQuery
    (P : Presentation hostColours)
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (M : Matrix (Fin count) (Fin count) K) (wK : Fin count → K)
    (H : Matrix (Fin count) (Fin count) ℝ) (w : Fin count → ℝ)
    (entries : ∀ i j, embed (M i j) = (H i j : ℂ))
    (weights : ∀ i, embed (wK i) = (w i : ℂ))
    (symmetric : ∀ i j, H i j = H j i)
    (nonnegative : ∀ i j, 0 ≤ H i j) (positive : ∀ i, 0 < w i)
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M) Fin.elim0 wK g.val) (value P))
    (notHard : ¬ IsTuringHard P) :
    PositiveVertexWeightClass H w symmetric := by
  let L : RealLanguage count 1 0 := {
    matrices := fun _ => H
    unaries := Fin.elim0
    weights := w
    matrices_algebraic := fun _ i j =>
      realAlgebraic_of_field_lift basis embed (M i j) (H i j) (entries i j)
    unaries_algebraic := fun l => l.elim0
    weights_algebraic := fun i =>
      realAlgebraic_of_field_lift basis embed (wK i) (w i) (weights i)
  }
  obtain ⟨φ, matrixMap, weightMap⟩ :=
    exists_realLanguage_coefficients_fieldMap L embed M wK entries weights
  exact positiveVertexWeightClass_of_mappedPublicFiniteQuery P L basis φ M wK
    matrixMap weightMap symmetric nonnegative positive access notHard

end SymPlGH.GHStatement
