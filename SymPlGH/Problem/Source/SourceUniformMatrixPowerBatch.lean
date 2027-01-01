/-
Adapted from `planar-homomorphisms-lean/PlanarHom/UniformMatrixPowerSimulation.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceUniformFamilyBatch
public import PlanarHom.UniformMatrixPowerSimulation

/-! A costed path-substitution query for a runtime matrix power. -/

@[expose] public section

noncomputable section
namespace PlanarHom.UniformMatrixPowerSimulation
open Complexity Complexity.MixedCode FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K]
variable {dimension q bt ut : ℕ}

/-- Replace a runtime positive power of one existing matrix label by private
paths while retaining all companion labels and unaries. -/
def uniformPowerStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (old : Fin bt) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict DynamicMatrixFamilySource.queryEncoding.toFinEncoding
        (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℕ × MixedCode // 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        DynamicMatrixFamilySource.answer M U (fun _ => 1)
          (fun n => M old ^ n) p.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  let transform : ℕ × MixedCode → MixedCode :=
    fun p => p.2.stretchLabelLength bt old.val p.1
  apply DynamicMatrixFamilySource.familySingleQueryStructuredFiniteQuery
    basis M U (fun _ => 1) (fun n => M old ^ n)
    (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut)
    (PlanarValid bt ut) transform
    (fp_stretchLabelLength bt old.val)
  · intro p hp
    exact stretchLabelLength_planar p.2 hp.2 bt p.1 old
      (p.2.appended_companion_bound hp.2.1)
  · intro p hp
    have hv := stretchLabelLength_valid p.2 hp.2.1 bt p.1 old
      (p.2.appended_companion_bound hp.2.1)
    rw [DynamicMatrixFamilySource.answer,
      totalEvaluation_valid (appendOne M (M old ^ p.1)) U (fun _ => 1)
        p.2 hp.2.1,
      totalEvaluation_valid M U (fun _ => 1) (transform p) hv]
    exact (p.2.evaluate_stretchLabelLength_appendOne hp.2.1 old p.1 hp.1 M U).symm

end PlanarHom.UniformMatrixPowerSimulation
