/-
Adapted from `planar-homomorphisms-lean/PlanarHom/ContextualColoredMatrix.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoredSignatureFieldMap
public import PlanarHom.UnitBackgroundLanguage

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Literal colored gadget matrices in the canonical source field.
These are algebraicity and exact finite-sum facts only. -/
noncomputable section
open scoped BigOperators
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
variable {q bt ut : ℕ} {J E : Type} [Fintype J] [Fintype E]

def coloredGadgetMatrix (L : RealLanguage q bt ut) (G : TwoTerminal J E) (label : E→Fin bt) :
    Matrix (Fin q) (Fin q) ℝ :=
  TwoTerminal.coloredSignature G (fun e=>L.matrices (label e)) (fun _=>1)

def coloredGadgetMatrixK (L : RealLanguage q bt ut) (G : TwoTerminal J E) (label : E→Fin bt) :
    Matrix (Fin q) (Fin q) L.field :=
  TwoTerminal.coloredSignature G (fun e=>L.matricesK (label e)) (fun _=>1)

theorem coloredGadgetMatrixK_coe (L : RealLanguage q bt ut) (G : TwoTerminal J E)
    (label : E→Fin bt) (i j : Fin q) :
    (coloredGadgetMatrixK L G label i j:ℝ)=coloredGadgetMatrix L G label i j := by
  change L.field.val.toRingHom (coloredGadgetMatrixK L G label i j) = _
  have hc (x : L.field) : L.field.val.toRingHom x = (x : ℝ) := rfl
  simpa [coloredGadgetMatrixK,coloredGadgetMatrix,hc,matricesK_coe] using
    TwoTerminal.map_coloredSignature L.field.val.toRingHom G
      (fun e=>L.matricesK (label e)) (fun _=>1) i j

theorem coloredGadgetMatrix_algebraic (L : RealLanguage q bt ut) (G : TwoTerminal J E)
    (label : E→Fin bt) (i j : Fin q) : IsAlgebraic ℚ (coloredGadgetMatrix L G label i j) := by
  rw [←coloredGadgetMatrixK_coe L G label i j]
  exact (IsAlgebraic.of_finite ℚ (coloredGadgetMatrixK L G label i j)).algHom L.field.val

/-- The exact two-occurrence product used by the recovered parallel closure. -/
theorem colored_parallel_pair (H K : Matrix (Fin q) (Fin q) ℝ) :
    TwoTerminal.coloredSignature (TwoTerminal.parallelEdges 2)
      (Fin.cases H (fun _=>K)) (fun _=>1) = fun i j=>H i j*K i j := by
  funext i j
  simp [TwoTerminal.coloredSignature,TwoTerminal.parallelEdges,TwoTerminal.extend,Fin.prod_univ_succ]

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
