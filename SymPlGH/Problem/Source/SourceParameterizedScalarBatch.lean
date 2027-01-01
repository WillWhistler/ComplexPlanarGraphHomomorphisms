module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.ParameterizedScalarReduction

/-!
# Costed fixed-scalar removal for a parameterized matrix

The source graph is queried once. The recovery machine counts marked
binary edges and multiplies the answer by the corresponding fixed-field
power of the scalar.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.ParameterizedScalarReduction

open Complexity Complexity.MixedCode FiniteLanguageAliases PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {X K : Type} [Field K] [Algebra ℚ K]
variable {dimension q b u : ℕ}

/-- Remove a fixed scalar from the runtime binary matrix by a certified
one-query reduction. -/
def scalarStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (ex : BitEncoding X)
    (M : Fin b → Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (F : X → Matrix (Fin q) (Fin q) K) (allowed : X → Prop) (c : K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (ex.prod encoding).toFinEncoding
        (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (b+1) u))
      (SymPlGH.BitEncoding.restrict (ex.prod encoding).toFinEncoding
        (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (b+1) u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : X × MixedCode // allowed p.1 ∧ p.2.PlanarValid (b+1) u} =>
        ParameterizedMatrixEvaluation.answer M U w (fun x => c • F x) p.val)
      (fun p : {p : X × MixedCode // allowed p.1 ∧ p.2.PlanarValid (b+1) u} =>
        ParameterizedMatrixEvaluation.answer M U w F p.val) := by
  let ep := ex.prod encoding
  let ef := numberFieldEncoding basis
  let prepare : X × MixedCode → ℕ × List (X × MixedCode) :=
    fun p => (p.2.markedCount b, [p])
  let recover : ℕ × List K → K := fun p => c ^ p.1 * p.2.sum
  have hp : FP ep (BitEncoding.unaryNat.prod ep.list) prepare := by
    have count := (fp_snd ex encoding).comp (fp_unaryMarkedCount b)
    have singleton := ((fp_id ep).pair (fp_const ep ep.list [])).comp
      (ListMutationMachines.fp_cons ep)
    exact count.pair singleton
  have hr : FP (BitEncoding.unaryNat.prod ef.list) ef recover :=
    (((fp_fst BitEncoding.unaryNat ef.list).comp
      (FixedPowerMachines.fp_power basis c)).pair
      ((fp_snd BitEncoding.unaryNat ef.list).comp
        (MaterializedFieldListMachines.fp_sum basis))).comp
          (FixedFieldArithmetic.fp_multiplication basis)
  apply sourceCertifiedPipelineFiniteQuery ep ep BitEncoding.unaryNat ef ef
    (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (b+1) u)
    (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (b+1) u)
    (ParameterizedMatrixEvaluation.answer M U w (fun x => c • F x))
    (ParameterizedMatrixEvaluation.answer M U w F)
    prepare recover hp hr
  · intro p hgood query hquery
    obtain rfl := List.mem_singleton.mp hquery
    exact hgood
  · intro p hgood
    simp only [prepare, recover, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    simp only [ParameterizedMatrixEvaluation.answer,
      totalEvaluation_valid _ _ _ _ hgood.2.1]
    exact (SelectedScalarSemantics.evaluate_append_smul p.2 hgood.2.1
      M (F p.1) U w c).symm

end PlanarHom.ParameterizedScalarReduction
