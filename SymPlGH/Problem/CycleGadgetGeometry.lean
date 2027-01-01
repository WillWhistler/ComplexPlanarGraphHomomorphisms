/-
The strip drawing proof is adapted from
`planar-homomorphisms-lean/PlanarHom/WheatstonePlanarGadget.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoredSeriesGadget
public import PlanarHom.ColoredGadgetReindex
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# An outer-face four-cycle with adjacent GH terminals

The square has the two terminals on its bottom edge and two private
vertices above them. Alternating a symmetric phase matrix with its
entrywise conjugate gives exactly the four-cycle phase kernel.
-/

@[expose] public section

noncomputable section
open unitInterval
namespace SymPlGH.GHStatement
open PlanarHom PlanarHom.MultiGraph

/-- A four-cycle whose terminal vertices share one edge. -/
def cycleSquare : TwoTerminal Bool (Fin 4) where
  src := fun e => if e.val = 0 then .inl false else if e.val = 1 then .inl true else
    if e.val = 2 then .inr false else .inr true
  dst := fun e => if e.val = 0 then .inl true else if e.val = 1 then .inr false else
    if e.val = 2 then .inr true else .inl false

private def half : I := ⟨1/2, by norm_num⟩
private def quarter : I := ⟨1/4, by norm_num⟩
private def threeQuarters : I := ⟨3/4, by norm_num⟩
private def point : Bool ⊕ Bool → I × I
  | .inl false => (0, 0)
  | .inl true => (1, 0)
  | .inr false => (threeQuarters, half)
  | .inr true => (quarter, half)

private def blend (a b t : I) : I :=
  ⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ), by
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1)
      (mul_nonneg t.property.1 b.property.1), ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr t.property.2)
    have h₂ := mul_le_mul_of_nonneg_left b.property.2 t.property.1
    nlinarith⟩

private def curve (e : Fin 4) : C(I, I × I) where
  toFun t := (blend (point (cycleSquare.src e)).1 (point (cycleSquare.dst e)).1 t,
    blend (point (cycleSquare.src e)).2 (point (cycleSquare.dst e)).2 t)
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;>
      change Continuous (fun t : I => (1-(t:ℝ))*_+(t:ℝ)*_) <;> fun_prop

end SymPlGH.GHStatement
