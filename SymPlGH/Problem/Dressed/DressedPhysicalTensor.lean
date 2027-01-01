module

public import SymPlGH.Problem.Dressed.DressedComponentHadamard
public import SymPlGH.Problem.Dressed.DressedComponentRootPhases

/-!
# Physical factors of the exact dressed grid

The normalized component matrix and Ising kernel reproduce the
original physical table. The row phase is the left Gram gauge.
The column phase is the inverse of the right Gram gauge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase)
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable (G : D.DressedCoreGridFrame)
local notation "Dom" => crossDomains l r

/-- The physical factors use the same gauges in the interaction table
and in its two component Gram charts. -/
structure PhysicalGridTensor where
  scale : Qbarˣ
  left : Dom 0 → Qbarˣ
  right : Dom 1 → Qbarˣ
  hadamard : Fin G.count → Fin G.count → Qbarˣ
  leftOrder : ∀ x, IsOfFinOrder (left x)
  rightOrder : ∀ y, IsOfFinOrder (right y)
  hadamardOrder : ∀ a b, IsOfFinOrder (hadamard a b)
  isHadamard : Matrix.IsHadamard (fun a b => qbarComplexEmbedding (hadamard a b : Qbar))
  leftGram : ∀ x y, qbarComplexPhase (D.dressedGramOn G.seed false x y) =
    if (G.leftCoordinate x).1 = (G.leftCoordinate y).1 then ((left x / left y : Qbarˣ) : Qbar) else 0
  rightGram : ∀ x y, qbarComplexPhase (D.dressedGramOn G.seed true x y) =
    if (G.rightCoordinate x).1 = (G.rightCoordinate y).1 then ((right y / right x : Qbarˣ) : Qbar) else 0
  read : ∀ x y, D.dressedCrossTable 1 x y =
    (scale : Qbar) * (left x : Qbar) * (right y : Qbar) *
      (hadamard (G.leftCoordinate x).1 (G.rightCoordinate y).1 : Qbar) *
      cubeCoordinateProduct (fun h => (G.parameter h : Qbar)) (G.leftCoordinate x).2 (G.rightCoordinate y).2

set_option backward.isDefEq.respectTransparency false in
/-- A physical grid tensor exists. -/
theorem nonempty_physicalGridTensor
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (sourceOrder : ∀ x y, IsOfFinOrder (qbarComplexPhase (D.dressedCrossTable 1 x y))) :
    Nonempty G.PhysicalGridTensor := by
  obtain ⟨left,right,C,leftOrder,rightOrder,factor,leftGram,rightGram⟩ :=
    G.exists_topComponentFactors_with_gram D reduced zeroFree notHard
  let a := G.leftChart.component (Classical.choice (inferInstance : Nonempty (Dom 0)))
  let b := G.rightChart.component (Classical.choice (inferInstance : Nonempty (Dom 1)))
  let ref := C a b
  refine ⟨{
    scale := ref * G.scale
    left := left
    right := right
    hadamard := fun i j => C i j / ref
    leftOrder := leftOrder
    rightOrder := rightOrder
    hadamardOrder := fun i j => G.componentNormalized_finiteOrder reduced zeroFree sourceOrder
      left right leftOrder rightOrder C factor i a j b
    isHadamard := G.componentNormalized_isHadamard reduced zeroFree notHard left right
      leftOrder rightOrder C factor a b
    leftGram := fun x y => by simpa only [leftCoordinate,G.leftComponent] using leftGram x y
    rightGram := fun x y => by simpa only [rightCoordinate,G.rightComponent] using rightGram x y
    read := fun x y => ?_
  }⟩
  rw [G.original_read left right C factor x y]
  unfold baseKernel
  simp only [Units.val_mul, Units.val_div_eq_div_val]
  rw [show (cubeCoordinateProduct G.parameter (G.leftCoordinate x).2 (G.rightCoordinate y).2 : Qbarˣ).val =
    cubeCoordinateProduct (fun h => (G.parameter h : Qbar)) (G.leftCoordinate x).2 (G.rightCoordinate y).2 from
    map_cubeCoordinateProduct (Units.coeHom Qbar) G.parameter (G.leftCoordinate x).2 (G.rightCoordinate y).2]
  have live : (ref : Qbar) ≠ 0 := ref.ne_zero
  field_simp

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
