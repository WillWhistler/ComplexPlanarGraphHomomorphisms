module

public import SymPlGH.Problem.Source.SourceInterpolationBatch
public import PlanarHom.WeightedSpectralAppendReduction

/-!
# Interpolation from certified physical spectral samples

The selected occurrence has a finite scalar-mode expansion at
each positive depth. The query program may change its entire
local drawing. The original companion matrices and every unary
weight stay in the recovery coefficient.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MatrixFamilyInterpolationMachines

open Complexity Complexity.MixedCode PreparedSpectralRecovery SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] [DecidableEq K]
variable {bt ut t dimension : ℕ}

/-- Use the exact computed tuple products to recover a matrix
defined by the target mode weights. Every query uses the supplied
physical writer at a positive exponent. -/
def certifiedSpectralSampleFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (w : C → K)
    (selected : Fin bt) (tables : Fin t → Matrix C C K) (a b : Fin t → K)
    (hzero : ∀ i, a i = 0 → b i = 0) (hcompat : ProductCompatibility.Compatible a b)
    (transform : ℕ → MixedCode → MixedCode)
    (writer : FP GraphInterpolationQueries.inputEncoding encoding (fun p => transform p.1 p.2))
    (sourceGood targetGood : MixedCode → Prop) (evaluateQuery : MixedCode → K)
    (valid : ∀ g, sourceGood g → g.Valid bt ut)
    (placed : ∀ g, sourceGood g → ∀ n, 1 ≤ n → targetGood (transform n g))
    (read : ∀ g (hg : sourceGood g) n, 1 ≤ n → evaluateQuery (transform n g) =
      g.evaluate (valid g hg) (spectralLabels M selected tables (fun i => a i^n)) U w) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding targetGood)
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // sourceGood g} => totalEvaluation (spectralLabels M selected tables b) U w g.val)
      (fun g : {g // targetGood g} => evaluateQuery g.val) := by
  apply certifiedInterpolationFiniteQuery basis a b selected.val transform writer sourceGood targetGood
    (totalEvaluation (spectralLabels M selected tables b) U w) evaluateQuery placed
  intro g good
  rw [totalEvaluation_valid _ _ _ _ (valid g good)]
  exact preparation_recovery_of_spectral_queries g (valid g good) selected M U w tables
    a b hzero hcompat transform evaluateQuery (read g good)

end PlanarHom.MatrixFamilyInterpolationMachines
