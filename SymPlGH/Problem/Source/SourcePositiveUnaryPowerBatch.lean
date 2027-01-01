module

public import SymPlGH.Problem.Source.SourceUnaryProductBatch
public import SymPlGH.Problem.Source.SourceFieldBatch
public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.PositiveUnaryPowerJointAvailability

/-!
# Costed positive-unary rational powers

For a positive existing unary, the source constructs a fixed finite
overfield containing its rational powers. Product interpolation, exact
field conversion and a unary-label alias turn the appended powered
unary into a certified planar finite-query reduction.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PositiveUnaryRationalPowers

open PlanarHom.ProductCompatibility
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {K₀ K : IntermediateField ℚ ℝ}
variable {q d e bt ut : ℕ}

/-- Replace one unary slot by its fixed rational power in the supplied
overfield. Positivity proves the interpolation zero and product laws;
the original-field query answers are converted to the overfield basis. -/
def replacementStructuredFiniteQuery
    (b₀ : Module.Basis (Fin d) ℚ K₀)
    (bK : Module.Basis (Fin e) ℚ K) (h₀ : K₀ ≤ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K₀)
    (U : Fin ut → Fin q → K₀) (w : Fin q → K₀)
    (selected : Fin ut) (hpos : ∀ i, 0 < (U selected i : ℝ))
    (r : ℚ) (v : Fin q → K)
    (hv : ∀ i, (v i : ℝ) = (U selected i : ℝ) ^ (r : ℝ)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
        (MixedCode.PlanarValid bt ut))
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
        (MixedCode.PlanarValid bt ut))
      (numberFieldEncoding bK).toFinEncoding
      (numberFieldEncoding b₀).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation
          (fun label i j => IntermediateField.inclusion h₀ (M label i j))
          (powerReplacement h₀ U selected v)
          (fun i => IntermediateField.inclusion h₀ (w i)) g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U w g.val) := by
  classical
  let φ := IntermediateField.inclusion h₀
  let liftedU : Fin ut → Fin q → K :=
    fun label i => φ (U label i)
  have hzero : ∀ i, liftedU selected i = 0 →
      powerReplacement h₀ U selected v selected i = 0 := by
    simpa only [powerReplacement_selected] using
      lifted_power_zero h₀ (U selected) v hpos
  have hproducts : HasProductMaps (liftedU selected)
      (powerReplacement h₀ U selected v selected) := by
    simpa only [powerReplacement_selected] using
      lifted_power_hasProductMaps h₀ (U selected) v hpos r hv
  let first := unaryProductStructuredFiniteQuery bK
    (fun label i j => φ (M label i j)) liftedU
    (powerReplacement h₀ U selected v)
    (fun i => φ (w i)) selected
    (powerReplacement_unchanged h₀ U selected v)
    hzero hproducts
  let second := fieldMapStructuredFiniteQuery b₀ bK φ M U w
  exact second.comp first

end PlanarHom.PositiveUnaryRationalPowers
