module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedEvaluator
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedValue
public import PlanarHom.PartitionOutputBounds
public import SymPlGH.Complexity.PolynomialBound

/-!
# Exact output length for fielded two-sorted GH

The compiled fielded graph is one fixed planar mixed language. The
mixed partition answer has polynomial rational-coordinate length in
the compiled word, and the physical compiler has polynomial output
length in the official fielded word. This supplies the oracle-answer
bound needed for guarded adaptive reduction composition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A promised fielded mixed input has a polynomial-size exact answer
under the fixed number-field basis. -/
theorem fieldedMixedInputValue_polynomialOutputSize
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    PolynomialOutputSize (fieldedMixedBits P)
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fieldedMixedInputValue P) := by
  obtain ⟨bound, hbound⟩ :=
    PlanarHom.PartitionOutputBounds.exists_polynomial_mixed_evaluation_length_bound
      P.field.planarHomBasis
      (fun _ : Fin 1 =>
        P.symmetricBlockPresentation.interaction.table)
      (PlanarHom.PrescribedDomains.extendedUnaries P.fieldUnary
        (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
          (colourSide (leftColours := leftColours)
            (rightColours := rightColours))))
      (fun _ => 1)
  apply PolynomialOutputSize.of_polynomial_bound bound
  intro input
  exact hbound input.val input.property.1

/-- Official fielded inputs have polynomial-size exact answers in the
same fixed-field encoding, even when unary marks are repeated. -/
theorem fieldedValue_polynomialOutputSize
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    PolynomialOutputSize (fieldedInputBits P)
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fieldedValue P) := by
  have hcomp :=
    (fieldedMixedInputValue_polynomialOutputSize P).comp
      (fieldedMixedInputProgram P).outputSize
  have hvalue :
      (fieldedMixedInputValue P ∘
        (fieldedMixedInputProgram P).run) =
      fieldedValue P := by
    funext input
    change fieldedMixedValue P input = fieldedValue P input
    exact fieldedMixedValue_eq_fieldedValue P input
  rw [← hvalue]
  exact hcomp

end SymPlGH.TwoSorted
