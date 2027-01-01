module

public import SymPlGH.Problem.CommonMomentFactorProgram
public import SymPlGH.Problem.InputScaledFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.MatrixRelabelMeasure
public import SymPlGH.Problem.Twin.TwinContraction
public import SymPlGH.Problem.Degree.DegreeWeightedMomentProgram
public import SymPlGH.Problem.Twin.TwinQuotient
public import SymPlGH.Problem.Induction

/-!
# Common twin moments over an arbitrary exact coefficient field

This resource records a factorization through the canonical
proportional-row quotient and a class-independent degree moment. The
moment has a physical exact-field program. Its nonvanishing is a
separate hypothesis for division and reverse oracle transport. No
ordering of the public coefficient field is used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- A computable common degree-moment presentation of a fixed matrix.
The supplied amplitudes may come from a real source field and then be
mapped into a complex exact coefficient field. -/
structure TwinCommonMomentData {q : ℕ} (P : Presentation q) where
  amplitude : Fin q → P.field.K
  factorization : ∀ i j,
    P.interaction.table i j = amplitude i * amplitude j *
      (twinQuotientPresentation P).interaction.table
        (twinClassIndex P.interaction i)
        (twinClassIndex P.interaction j)
  scalar : ℕ → P.field.K
  moment_eq : ∀ (classIndex : Fin
      (Fintype.card (TwinClass P.interaction))) (degree : ℕ),
    contractedWeight P
      (twinClassIndex P.interaction) amplitude
      (fun _ _ => 1) classIndex degree = scalar degree

variable {q : ℕ} (P : Presentation q)
  (D : TwinCommonMomentData P)
/-- All graph values factor through one vertex scalar product and the
unweighted canonical quotient, including loops and isolated vertices. -/
theorem TwinCommonMomentData.value_factor
    (input : PlaneGraphInput) :
    value P input = degreeScalarProduct P D.scalar input *
      value (twinQuotientPresentation P) input := by
  let Q := twinQuotientPresentation P
  have hweight : contractedWeight P
      (twinClassIndex P.interaction) D.amplitude
      (fun _ _ => 1) =
      fun _ degree => (1 : P.field.K) * D.scalar degree := by
    funext c degree
    simpa only [one_mul] using D.moment_eq c degree
  calc
    value P input = degreeWeightedValue Q
        (contractedWeight P
          (twinClassIndex P.interaction) D.amplitude
          (fun _ _ => 1)) input := by
      rw [← degreeWeightedValue_one_eq_value P input]
      exact degreeWeightedValue_contraction P Q.interaction
        (twinClassIndex P.interaction) D.amplitude
        (fun _ _ => 1) D.factorization input
    _ = degreeWeightedValue Q
        (fun _ degree => (1 : P.field.K) * D.scalar degree) input := by
          rw [hweight]
    _ = degreeScalarProduct Q D.scalar input *
        degreeWeightedValue Q (fun _ _ => 1) input :=
          degreeWeightedValue_commonFactor Q
            (fun _ _ => 1) D.scalar input
    _ = degreeScalarProduct P D.scalar input * value Q input := by
          rw [degreeWeightedValue_one_eq_value]
          rfl


/-- The common vertex product has a source-paid physical bit program. -/
private def TwinCommonMomentData.scaleProgram
    (hscalar : FP BitEncoding.unaryNat
      (numberFieldEncoding P.field.planarHomBasis) D.scalar) :
    Program PlaneGraphInput P.field.K
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding :=
  Program.ofPolytime _ _ (degreeScalarProduct P D.scalar)
    (degreeScalarProduct_publicFP_of_local P D.scalar hscalar)

/-- Nonzero local scalar moments make the complete vertex product
nonzero on every official plane multigraph. -/
theorem TwinCommonMomentData.scale_ne_zero
    (hnonzero : ∀ degree, D.scalar degree ≠ 0)
    (input : PlaneGraphInput) :
    degreeScalarProduct P D.scalar input ≠ 0 := by
  unfold degreeScalarProduct
  exact Finset.prod_ne_zero_iff.mpr
    (fun vertex _ => hnonzero _)

end SymPlGH.GHStatement
