/-
The finite compositum and normalization arguments follow the copied
`PlanarHom/BooleanTensorSourceAssembly.lean`, adapted from
`planar-homomorphisms-lean` commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import SymPlGH.Problem.Source.SourceBiasedFactorBatch
public import SymPlGH.Problem.Source.SourceFieldBatch
public import PlanarHom.BooleanTensorSourceAssembly

/-!
# Costed algebraic overfield for Boolean tensor factors

The finite algebraic extension contains the normalizing scalar and all
factor parameters. Every parameter class is represented explicitly;
field transport then returns the extracted factor to the original
finite planar matrix language.
-/

@[expose] public section

noncomputable section
open Classical

namespace PlanarHom.BooleanTensorSourceAssembly

open Complexity Complexity.MixedCode AlgebraicProductInterpolation
open FiniteLanguageAliases BooleanPDNormalization BooleanParameterClasses
open SymPlGH.Reduction.Exact

/-- A costed biased two-state factor that reaches a generated real
language through its original finite palette. -/
structure BiasedBooleanStructuredReduction {q bt ut : ℕ}
    (L : RealLanguage q bt ut) where
  field : IntermediateField ℚ ℝ
  finite : FiniteDimensional ℚ field
  dimension : ℕ
  basis : Module.Basis (Fin dimension) ℚ field
  matrix : Matrix Bool Bool field
  symmetric : ∀ i j, matrix i j = matrix j i
  positive : ∀ i j, 0 < (matrix i j : ℝ)
  biased : matrix false false ≠ matrix true true
  determinant : matrix false false * matrix true true ≠ matrix false true ^ 2
  reduction : StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid bt ut))
    (numberFieldEncoding basis).toFinEncoding
    (numberFieldEncoding L.basis).toFinEncoding
    (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
      totalEvaluation (fun _ : Fin 1 => matrix)
        (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
    (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
      totalEvaluation L.matricesK L.unariesK L.weightsK g.val)

/-- Algebraic normal-form parameters of a biased tensor yield a
source-paid reduction over one finite compositum of number fields. -/
theorem normalized_source_structured
    {q bt ut d : ℕ} (L : RealLanguage q bt ut)
    (hunit : ∀ i, L.weights i = 1) (old : Fin bt)
    (e : Fin q ≃ PlanarHom.Boolean.Cube d)
    (γ : ℝ) (hγ : 0 < γ) (hγalg : IsAlgebraic ℚ γ)
    (θ w : Fin d → ℝ) (hθ : ∀ r, 1 ≤ θ r)
    (hw : ∀ r, 0 < w r) (hw1 : ∀ r, w r < 1)
    (hθalg : ∀ r, IsAlgebraic ℚ (θ r))
    (hwalg : ∀ r, IsAlgebraic ℚ (w r))
    (hsource : Matrix.reindex e e (L.matrices old) =
      γ • PlanarHom.CubeTensorExponential.tensor
        (fun r => normalForm (θ r) (w r)))
    (hbias : ∃ r, 1 < θ r) :
    Nonempty (BiasedBooleanStructuredReduction L) := by
  let constants := parameterConstants γ θ w
  have halg := parameterConstants_algebraic γ θ w hγalg hθalg hwalg
  let K := extensionField L.field constants
  letI : FiniteDimensional ℚ K := extension_finiteDimensional L.field constants halg
  let basis := extensionBasis L.field constants halg
  let φ := sourceInclusion L.field constants
  let M := fun l i j => φ (L.matricesK l i j)
  let U := fun l i => φ (L.unariesK l i)
  let γK : K := targetValue L.field constants (.inl ())
  let θK : Fin d → K := fun r => targetValue L.field constants (.inr (r, false))
  let wK : Fin d → K := fun r => targetValue L.field constants (.inr (r, true))
  let cls := classOf θK wK
  let th := fun i => (representative θK wK i).1
  let ww := fun i => (representative θK wK i).2
  have hrepc : ∀ r, (th (cls r), ww (cls r)) = (θK r, wK r) :=
    representative_classOf θK wK
  have hth : ∀ i, 1 ≤ (th i : ℝ) := by
    intro i
    obtain ⟨r, hr⟩ := representative_has_coordinate θK wK i
    change 1 ≤ ((representative θK wK i).1 : ℝ)
    rw [hr]
    exact hθ r
  have hww : ∀ i, 0 < (ww i : ℝ) := by
    intro i
    obtain ⟨r, hr⟩ := representative_has_coordinate θK wK i
    change 0 < ((representative θK wK i).2 : ℝ)
    rw [hr]
    exact hw r
  have hww1 : ∀ i, (ww i : ℝ) < 1 := by
    intro i
    obtain ⟨r, hr⟩ := representative_has_coordinate θK wK i
    change ((representative θK wK i).2 : ℝ) < 1
    rw [hr]
    exact hw1 r
  have hrep : Function.Injective (fun i => ((th i : ℝ), (ww i : ℝ))) := by
    intro i j h
    apply representative_injective θK wK
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact Subtype.ext (congrArg Prod.snd h)
  have hs : Matrix.reindex e e
      (SpectralFieldPresentation.realMatrix (M old)) =
      (γK : ℝ) • PlanarHom.CubeTensorExponential.tensor
        (fun r => normalForm (th (cls r) : ℝ) (ww (cls r) : ℝ)) := by
    have ht : ∀ r, th (cls r) = θK r :=
      fun r => congrArg Prod.fst (hrepc r)
    have hw' : ∀ r, ww (cls r) = wK r :=
      fun r => congrArg Prod.snd (hrepc r)
    simp_rw [ht, hw']
    exact hsource
  obtain ⟨r0, hr0⟩ := hbias
  have h0 : 1 < (th (cls r0) : ℝ) := by
    rw [show th (cls r0) = θK r0 from congrArg Prod.fst (hrepc r0)]
    exact hr0
  obtain ⟨B, hsym, hpos, hneq, hdet, ⟨red⟩⟩ :=
    BooleanBiasedFactorReduction.exists_biased_factor_structured
      basis M U old e γK hγ cls th ww hth hww hww1 hrep hs
      (cls r0) h0 ⟨r0, rfl⟩
  have source : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid bt ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid bt ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK g.val) := by
    have r := fieldMapStructuredFiniteQuery L.basis basis φ
      L.matricesK L.unariesK (fun _ => 1)
    simpa only [M, U, L.weightsK_eq_one hunit, map_one] using r
  exact ⟨⟨K, inferInstance, _, basis, B, hsym, hpos, hneq, hdet,
    source.comp red⟩⟩

/-- Positive-definite algebraic Boolean factors are normalized inside
one finite extension before the costed biased-factor reduction. -/
theorem scaled_tensor_source_structured
    {q bt ut d : ℕ} (L : RealLanguage q bt ut)
    (hunit : ∀ i, L.weights i = 1) (old : Fin bt)
    (e : Fin q ≃ PlanarHom.Boolean.Cube d)
    (F : Fin d → Matrix Bool Bool ℝ)
    (hF : ∀ r, (F r).PosDef)
    (hpos : ∀ r i j, 0 < F r i j)
    (halg : ∀ r i j, IsAlgebraic ℚ (F r i j))
    (γ : ℝ) (hγ : 0 < γ) (hγalg : IsAlgebraic ℚ γ)
    (hsource : Matrix.reindex e e (L.matrices old) =
      γ • PlanarHom.CubeTensorExponential.tensor F)
    (hbias : ∃ r, F r false false ≠ F r true true) :
    Nonempty (BiasedBooleanStructuredReduction L) := by
  let en := e.trans (tensorColorOrder F)
  let θ := fun r => theta (orderedFactor (F r))
  let w := fun r => weight (orderedFactor (F r))
  obtain ⟨htensor, hscale, hparams, hfields⟩ :=
    normalized_tensor_spec F hF hpos
  have hnorm : Matrix.reindex en en (L.matrices old) =
      (γ * tensorScale F) • PlanarHom.CubeTensorExponential.tensor
        (fun r => normalForm (θ r) (w r)) := by
    change Matrix.reindex (tensorColorOrder F) (tensorColorOrder F)
      (Matrix.reindex e e (L.matrices old)) = _
    rw [hsource]
    change γ • Matrix.reindex (tensorColorOrder F) (tensorColorOrder F)
      (PlanarHom.CubeTensorExponential.tensor F) = _
    rw [htensor, smul_smul]
  apply normalized_source_structured L hunit old en
    (γ * tensorScale F) (mul_pos hγ hscale)
    (hγalg.mul (hfields halg).1) θ w
    (fun r => (hparams r).1)
    (fun r => (hparams r).2.1)
    (fun r => (hparams r).2.2.1)
    (fun r => ((hfields halg).2 r).1)
    (fun r => ((hfields halg).2 r).2) hnorm
  obtain ⟨r, hr⟩ := hbias
  exact ⟨r, (hparams r).2.2.2.mpr hr⟩

end PlanarHom.BooleanTensorSourceAssembly
