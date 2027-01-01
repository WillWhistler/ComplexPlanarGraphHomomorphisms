/-
Adapted from `planar-homomorphisms-lean/PlanarHom/MainStructuralDichotomyTransportConditional.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.MainStructuralSupportTransport
public import PlanarHom.MainSourceQuotientFacts
public import PlanarHom.PositiveWeightedComponentNecessityConditional
public import PlanarHom.NonnegativeSupportShapesBasic
public import PlanarHom.MainTractabilityConditional
public import PlanarHom.WeightedBlockTractabilityQuotientConditional
public import PlanarHom.PositiveDichotomyAssemblyConditional
public import PlanarHom.PositivePottsInterface
public import PlanarHom.RectangularUnweightedSourceFormsConditional
public import PlanarHom.PositiveRealCoreClassObstruction
public import PlanarHom.BooleanTensorEasyAssembly

/-! Transport of positive and rectangular source forms into allowed blocks,
with the Potts premise explicit. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open Complexity Complexity.MixedCode RootedRestriction Structures
variable {q r : ℕ}

/-- Positive source8.1 gives the exact allowed block with the independent
Potts hardness premise explicit. -/
theorem main_positive_block_of_not_hard_of_potts (hPotts : PositivePottsFoundation) [Nonempty (Fin q)]
    (L : RealLanguage q 1 0) (hunit : ∀ i,L.weights i=1)
    (hs : ∀ i j,L.matrices 0 i j=L.matrices 0 j i)
    (hp : ∀ i j,0<L.matrices 0 i j) (hn : ¬PromisedSharpPHard L.problem) :
    AllowedBlock (L.matrices 0) := by
  obtain ⟨k,d,e,a,ρ,hk,ha,hρ,hM⟩ :=
    L.positiveTensorForm_of_not_hard hPotts 0 hunit hs hp hn
  refine .positive k d hk a ρ ha hρ e ?_
  intro i j
  have h := congrFun (congrFun hM (e i)) (e j)
  simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] using h

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
namespace PlanarHom.RectangularUnweightedSourceForms
open Structures Boolean RectangularSourceNormSimulation

/-- The rectangular display is the literal allowed bipartite block. -/
theorem allowedBlock_of_form {p s : ℕ} (V : Matrix (Fin p) (Fin s) ℝ)
    (hf : RectangularTensorForm V) : AllowedBlock (block V) := by
  obtain ⟨k,l,d,eX,eY,a,b,ρ,hk,hl,ha,hb,hρ,hV⟩ := hf
  refine .bipartite k l d hk hl a b ρ ha hb hρ (colorChart eX eY) ?_
  intro i j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j <;>
    simp [block,colorChart,sumProductEquiv,bipartiteAmplitude,hV,tensor_symm]

end PlanarHom.RectangularUnweightedSourceForms
namespace PlanarHom.NonnegativeSupportShapes
open RectangularSourceNormSimulation

/-- The support-derived arbitrary finite bipartition is the literal finite-sum
block used by the rectangular source compiler, including unequal side sizes. -/
theorem double_finSum {p s : ℕ} (V : Matrix (Fin p) (Fin s) ℝ) (i j : Fin (p+s)) :
    double V (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)=block V i j := by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j <;> simp [double,block]

end PlanarHom.NonnegativeSupportShapes
