module

public import SymPlGH.Problem.Source.SourceFieldBatch
public import PlanarHom.AlgebraicLanguagePresentation

/-!
# Costed real-language presentation transport

A finite algebraic real language generates its own exact number field. When
the same matrix, unaries and weights are supplied over a larger real number
field, the source's inclusion map is fixed. The field-coordinate programs
give typed reductions in both directions on unchanged planar graph words.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.FixedAlgebraicField
open SymPlGH.Reduction.Exact

variable {q bt ut dimension : ℕ} (L : RealLanguage q bt ut)

/-- Read answers over a supplied real number field to evaluate the same
language in its generated field and original output coordinates. -/
def presentationDescentStructuredFiniteQuery
    (K : IntermediateField ℚ ℝ)
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (w : Fin q → K)
    (hM : ∀ l i j, (M l i j : ℝ) = L.matrices l i j)
    (hU : ∀ l i, (U l i : ℝ) = L.unaries l i)
    (hw : ∀ i, (w i : ℝ) = L.weights i) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding L.basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U w g.val) := by
  let φ := IntermediateField.inclusion
    (L.field_le_of_realization K M U w hM hU hw)
  have hm : (fun l i j => φ (L.matricesK l i j)) = M := by
    funext l i j
    exact Subtype.ext (hM l i j).symm
  have hu : (fun l i => φ (L.unariesK l i)) = U := by
    funext l i
    exact Subtype.ext (hU l i).symm
  have hwp : (fun i => φ (L.weightsK i)) = w := by
    funext i
    exact Subtype.ext (hw i).symm
  have r := fieldDescentStructuredFiniteQuery L.basis basis φ
    L.matricesK L.unariesK L.weightsK
  convert r using 1
  funext g
  rw [← hm, ← hu, ← hwp]

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
