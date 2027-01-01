module

public import SymPlGH.Problem.Dressed.DressedComponentTensor

/-!
# Finite-order entries in a normalized component factor

At a fixed grid site the tensor factor cancels in ratios. The
common component modulus identifies those ratios with their
phases. The source phases and the two finite-order gauges then
give finite order for every normalized component entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open PlanarHom.Boolean (Cube)
open SymPlGH.Statement (qbarComplexNorm qbarComplexPhase)
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
local notation "Dom" => crossDomains l r

namespace DressedCoreGridFrame

variable (G : D.DressedCoreGridFrame)

private theorem phase_eq_unit_of_finiteOrder (u : Qbarˣ) (order : IsOfFinOrder u) :
    qbarComplexPhase (u : Qbar) = (u : Qbar) := by
  change (u : Qbar) / qbarComplexNorm (u : Qbar) = _
  rw [norm_eq_one_of_finiteOrder _ order,div_one]

private theorem finiteOrder_div {u v : Qbarˣ} (first : IsOfFinOrder u) (second : IsOfFinOrder v) :
    IsOfFinOrder (u / v) := by
  rw [div_eq_mul_inv]
  exact first.mul (isOfFinOrder_inv_iff.mpr second)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized component entries have finite order. -/
theorem componentNormalized_finiteOrder
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (sourceOrder : ∀ x y, IsOfFinOrder (qbarComplexPhase (D.dressedCrossTable 1 x y)))
    (left : Dom 0 → Qbarˣ) (right : Dom 1 → Qbarˣ)
    (leftOrder : ∀ x, IsOfFinOrder (left x)) (rightOrder : ∀ y, IsOfFinOrder (right y))
    (component : Fin G.count → Fin G.count → Qbarˣ)
    (factor : ∀ x y, G.top (x,y) = left x * component (G.leftChart.component x) (G.rightChart.component y) * right y)
    (a a₀ b b₀ : Fin G.count) :
    IsOfFinOrder (component a b / component a₀ b₀) := by
  let s : Cube G.dimension := fun _ => false
  obtain ⟨x,hx⟩ := G.leftCoordinate_surjective reduced (a,s)
  obtain ⟨x₀,hx₀⟩ := G.leftCoordinate_surjective reduced (a₀,s)
  obtain ⟨y,hy⟩ := G.rightCoordinate_surjective reduced (b,s)
  obtain ⟨y₀,hy₀⟩ := G.rightCoordinate_surjective reduced (b₀,s)
  let c := G.baseKernel s s
  let ζ := qbarComplexPhase (c : Qbar)
  have kernelLive : ζ ≠ 0 := by
    change (c : Qbar) / qbarComplexNorm (c : Qbar) ≠ 0
    exact div_ne_zero c.ne_zero (Units.map qbarComplexNorm.toMonoidHom c).ne_zero
  let B := D.dressedCrossTable 1
  let initial := sourceOrder x y
  let reference := sourceOrder x₀ y₀
  let p : Qbarˣ := Units.mk0 (qbarComplexPhase (B x y)) initial.isUnit.ne_zero
  let p₀ : Qbarˣ := Units.mk0 (qbarComplexPhase (B x₀ y₀)) reference.isUnit.ne_zero
  have phase x y :
      qbarComplexPhase (B x y) = (left x : Qbar) *
        qbarComplexPhase (component (G.leftCoordinate x).1 (G.rightCoordinate y).1 : Qbar) *
        qbarComplexPhase (G.baseKernel (G.leftCoordinate x).2 (G.rightCoordinate y).2 : Qbar) *
        (right y : Qbar) := by
    change qbarComplexPhase (D.dressedCrossTable 1 x y) = _
    rw [G.original_read left right component factor,map_mul,map_mul,map_mul,
      phase_eq_unit_of_finiteOrder _ (leftOrder x),phase_eq_unit_of_finiteOrder _ (rightOrder y)]
  have pRead : (p : Qbar) =
      (left x : Qbar) * qbarComplexPhase (component a b : Qbar) * ζ * (right y : Qbar) := by
    change qbarComplexPhase (B x y) = _
    rw [phase x y,hx,hy]
  have p₀Read : (p₀ : Qbar) =
      (left x₀ : Qbar) * qbarComplexPhase (component a₀ b₀ : Qbar) * ζ * (right y₀ : Qbar) := by
    change qbarComplexPhase (B x₀ y₀) = _
    rw [phase x₀ y₀,hx₀,hy₀]
  have norm := G.component_constantNorm reduced zeroFree left right leftOrder rightOrder component factor a a₀ b b₀
  have ratio :
      ((component a b / component a₀ b₀ : Qbarˣ) : Qbar) =
        qbarComplexPhase (component a b : Qbar) / qbarComplexPhase (component a₀ b₀ : Qbar) := by
    change ((component a b / component a₀ b₀ : Qbarˣ) : Qbar) =
      ((component a b : Qbar) / qbarComplexNorm (component a b : Qbar)) /
      ((component a₀ b₀ : Qbar) / qbarComplexNorm (component a₀ b₀ : Qbar))
    rw [Units.val_div_eq_div_val,norm]
    have live : qbarComplexNorm (component a₀ b₀ : Qbar) ≠ 0 :=
      (Units.map qbarComplexNorm.toMonoidHom (component a₀ b₀)).ne_zero
    field_simp
  have same : component a b / component a₀ b₀ = p / p₀ * (left x₀ / left x) * (right y₀ / right y) := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,Units.val_div_eq_div_val p p₀,
      Units.val_div_eq_div_val (left x₀) (left x),Units.val_div_eq_div_val (right y₀) (right y),
      ratio,pRead,p₀Read]
    have pPhase : qbarComplexPhase (component a₀ b₀ : Qbar) ≠ 0 := by
      change (component a₀ b₀ : Qbar) / qbarComplexNorm (component a₀ b₀ : Qbar) ≠ 0
      exact div_ne_zero (component a₀ b₀).ne_zero
        (Units.map qbarComplexNorm.toMonoidHom (component a₀ b₀)).ne_zero
    field_simp [kernelLive,pPhase,(left x).ne_zero,(left x₀).ne_zero,(right y).ne_zero,(right y₀).ne_zero]
  rw [same]
  exact ((finiteOrder_div (Units.isOfFinOrder_val.mp initial) (Units.isOfFinOrder_val.mp reference)).mul
    (finiteOrder_div (leftOrder x₀) (leftOrder x))).mul (finiteOrder_div (rightOrder y₀) (rightOrder y))

end DressedCoreGridFrame
end SymPlGH.TwoSorted.TwinPhaseCompletionData
