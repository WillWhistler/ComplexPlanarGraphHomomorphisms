module

public import SymPlGH.Problem.Dressed.DressedTopComponentFactors
public import SymPlGH.Problem.Dressed.DressedBaseModulus
public import SymPlGH.Problem.StrictGramLaurentChart

/-!
# Tensor read of the original block on its component grid

The projected block provides the component factor and the
quotient provides the Ising factor. The saturated modulus gives
one modulus for the component factor across both shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement
open PlanarHom.Boolean (Cube)
open SymPlGH.Statement (qbarComplexNorm)
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable (G : D.DressedCoreGridFrame)
local notation "Dom" => crossDomains l r

/-- The component and cube coordinates of a left colour. -/
def leftCoordinate (x : Dom 0) : Fin G.count × Cube G.dimension :=
  G.leftClass (D.quotientClass x.val)

/-- The component and cube coordinates of a right colour. -/
def rightCoordinate (y : Dom 1) : Fin G.count × Cube G.dimension :=
  G.rightClass (D.quotientClass y.val)

/-- The left coordinate map of a reduced core is surjective. -/
theorem leftCoordinate_surjective (reduced : D.HasReducedCore) : Function.Surjective G.leftCoordinate :=
  G.leftClass.surjective.comp (D.quotientClass_surjective reduced 0)

/-- The right coordinate map of a reduced core is surjective. -/
theorem rightCoordinate_surjective (reduced : D.HasReducedCore) : Function.Surjective G.rightCoordinate :=
  G.rightClass.surjective.comp (D.quotientClass_surjective reduced 1)

/-- The exact unit table of the quotient in the grid coordinates. -/
def baseKernel (s t : Cube G.dimension) : Qbarˣ :=
  G.scale * cubeCoordinateProduct G.parameter s t

/-- The quotient table reads the base kernel at the grid coordinates. -/
theorem quotient_eq_baseKernel (x : Dom 0) (y : Dom 1) :
    G.quotient (x,y) = G.baseKernel (G.leftCoordinate x).2 (G.rightCoordinate y).2 := by
  apply Units.ext
  change (G.quotient (x,y) : Qbar) = (G.scale : Qbar) *
    (Units.coeHom Qbar) (cubeCoordinateProduct G.parameter (G.leftCoordinate x).2 (G.rightCoordinate y).2)
  rw [map_cubeCoordinateProduct]
  exact G.quotientGrid x y

/-- The original block reads as a tensor of the left and right units and the component phases. -/
theorem original_read
    (left : Dom 0 → Qbarˣ) (right : Dom 1 → Qbarˣ)
    (component : Fin G.count → Fin G.count → Qbarˣ)
    (factor : ∀ x y, G.top (x,y) = left x * component (G.leftChart.component x) (G.rightChart.component y) * right y)
    (x : Dom 0) (y : Dom 1) :
    D.dressedCrossTable 1 x y = (left x : Qbar) *
      (component (G.leftCoordinate x).1 (G.rightCoordinate y).1 : Qbar) *
      (G.baseKernel (G.leftCoordinate x).2 (G.rightCoordinate y).2 : Qbar) * (right y : Qbar) := by
  have product : D.dressedCrossTable 1 x y = (G.quotient (x,y) : Qbar) * (G.top (x,y) : Qbar) :=
    ((eq_div_iff (G.top (x,y)).ne_zero).mp (G.quotientRead x y)).symm
  rw [product,G.quotient_eq_baseKernel,factor x y,← G.leftComponent,← G.rightComponent]
  change (G.baseKernel (G.leftCoordinate x).2 (G.rightCoordinate y).2 : Qbar) *
    ((left x : Qbar) * (component (G.leftCoordinate x).1 (G.rightCoordinate y).1 : Qbar) * (right y : Qbar)) = _
  ring

/-- An algebraic number of finite multiplicative order has complex norm one. -/
theorem norm_eq_one_of_finiteOrder (a : Qbarˣ) (order : IsOfFinOrder a) :
    qbarComplexNorm (a : Qbar) = 1 :=
  congrArg (fun u : Qbarˣ => (u : Qbar)) (exactNormUnit_eq_one_of_finiteOrder order)

set_option backward.isDefEq.respectTransparency false in
/-- The component entries have constant norm. -/
theorem component_constantNorm (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (left : Dom 0 → Qbarˣ) (right : Dom 1 → Qbarˣ)
    (leftOrder : ∀ x, IsOfFinOrder (left x)) (rightOrder : ∀ y, IsOfFinOrder (right y))
    (component : Fin G.count → Fin G.count → Qbarˣ)
    (factor : ∀ x y, G.top (x,y) = left x * component (G.leftChart.component x) (G.rightChart.component y) * right y)
    (a a' b b' : Fin G.count) :
    qbarComplexNorm (component a b : Qbar) = qbarComplexNorm (component a' b' : Qbar) := by
  obtain ⟨modulus,relations,modulusRead⟩ := D.exists_dressedBaseModulus_saturated zeroFree
  obtain ⟨scale,parameter,shape⟩ := G.dressedGrid modulus relations
  let s : Cube G.dimension := fun _ => false
  obtain ⟨x,hx⟩ := G.leftCoordinate_surjective reduced (a,s)
  obtain ⟨u,hu⟩ := G.leftCoordinate_surjective reduced (a',s)
  obtain ⟨y,hy⟩ := G.rightCoordinate_surjective reduced (b,s)
  obtain ⟨v,hv⟩ := G.rightCoordinate_surjective reduced (b',s)
  have same : qbarComplexNorm (D.dressedCrossTable 1 x y) = qbarComplexNorm (D.dressedCrossTable 1 u v) := by
    rw [← modulusRead x y,← modulusRead u v,shape x y,shape u v]
    change (scale : Qbar) * cubeCoordinateProduct _ (G.leftCoordinate x).2 (G.rightCoordinate y).2 =
      (scale : Qbar) * cubeCoordinateProduct _ (G.leftCoordinate u).2 (G.rightCoordinate v).2
    rw [hx,hy,hu,hv]
  have entry (i : Dom 0) (j : Dom 1) : qbarComplexNorm (D.dressedCrossTable 1 i j) =
      qbarComplexNorm (component (G.leftCoordinate i).1 (G.rightCoordinate j).1 : Qbar) *
      qbarComplexNorm (G.baseKernel (G.leftCoordinate i).2 (G.rightCoordinate j).2 : Qbar) := by
    rw [G.original_read left right component factor,map_mul,map_mul,map_mul,
      norm_eq_one_of_finiteOrder _ (leftOrder i),norm_eq_one_of_finiteOrder _ (rightOrder j),one_mul,mul_one]
  rw [entry x y,entry u v,hx,hy,hu,hv] at same
  exact mul_right_cancel₀ (Units.map qbarComplexNorm.toMonoidHom (G.baseKernel s s)).ne_zero same

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
