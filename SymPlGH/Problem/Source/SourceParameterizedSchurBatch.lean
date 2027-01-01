module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.ParameterizedAppendSchurReduction

/-!
# Costed parameterized Schur product

A binary word expands each requested Schur-product edge into a fixed
auxiliary edge and a parameterized edge. The source graph writer proves
that the expansion preserves planarity and evaluates the product.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.ParameterizedAppendSchurReduction

open Complexity Complexity.MixedCode FiniteLanguageAliases PairProjectionMachines
open FiniteLabelWordLookupMachines
open SymPlGH.Reduction.Exact

variable {X K : Type} [Field K] [Algebra ℚ K]
variable {dimension q b u : ℕ}

/-- Compile the fixed-factor Schur product to one planar query using the
source's binary-word expansion machine. -/
def schurStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (ex : BitEncoding X)
    (M : Fin b → Matrix (Fin q) (Fin q) K)
    (A : Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (F : X → Matrix (Fin q) (Fin q) K) (allowed : X → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (ex.prod encoding).toFinEncoding
        (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (b+1) u))
      (SymPlGH.BitEncoding.restrict (ex.prod encoding).toFinEncoding
        (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid ((b+1)+1) u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : X × MixedCode // allowed p.1 ∧ p.2.PlanarValid (b+1) u} =>
        ParameterizedMatrixEvaluation.answer M U w
          (fun x i j => A i j * F x i j) p.val)
      (fun p : {p : X × MixedCode // allowed p.1 ∧ p.2.PlanarValid ((b+1)+1) u} =>
        ParameterizedMatrixEvaluation.answer (appendOne M A) U w F p.val) := by
  let ep := ex.prod encoding
  let prepare : X × MixedCode → Bits × List (X × MixedCode) :=
    fun p => ([], [(p.1, p.2.expandBinaryWords (finTable (words b)))])
  let recover : Bits × List K → K := fun p => p.2.sum
  have hp : FP ep (BitEncoding.bits.prod ep.list) prepare := by
    have query := (fp_fst ex encoding).pair
      ((fp_snd ex encoding).comp (fp_expandBinaryWords (finTable (words b))))
    have singleton := (query.pair (fp_const ep ep.list [])).comp
      (ListMutationMachines.fp_cons ep)
    exact (fp_const ep BitEncoding.bits []).pair singleton
  have hr : FP (BitEncoding.bits.prod (numberFieldEncoding basis).list)
      (numberFieldEncoding basis) recover :=
    (fp_snd BitEncoding.bits (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedPipelineFiniteQuery ep ep BitEncoding.bits
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (b+1) u)
    (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid ((b+1)+1) u)
    (ParameterizedMatrixEvaluation.answer M U w
      (fun x i j => A i j * F x i j))
    (ParameterizedMatrixEvaluation.answer (appendOne M A) U w F)
    prepare recover hp hr
  · intro p ha query hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨ha.1, expandBinaryWords_planar _ ha.2
      (lookup_finTable_lt (words b))⟩
  · intro p ha
    have hv := expandBinaryWords_valid (finTable (words b)) ha.2.1
      (lookup_finTable_lt (words b))
    simp only [prepare, recover, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero,
      ParameterizedMatrixEvaluation.answer,
      totalEvaluation_valid _ _ _ _ ha.2.1,
      totalEvaluation_valid _ _ _ _ hv]
    rw [evaluate_expandBinaryWords, wordMatrices_eq]

end PlanarHom.ParameterizedAppendSchurReduction
