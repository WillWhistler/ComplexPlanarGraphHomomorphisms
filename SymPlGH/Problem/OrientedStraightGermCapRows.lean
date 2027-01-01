module

public import SymPlGH.Problem.VertexRayAlignedChart
public import SymPlGH.Problem.OrientedRibbonCharts
public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing

/-!
# Compare the positive placed cap row to the actual old straight germs

The given original curves enter their exact disk with their
original directions. One sufficiently small positive radius fits
all these directions simultaneously. The comparison takes place
in that same physical drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn RibbonDrawing PlanarityLRRealization
open PlaneOrientation CirclePoleChart
open SymPlGH.Bridge.RotationWheel

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {v : V} {U : Set Plane}

namespace ExactDrawingVertexDisk

variable (C : ExactDrawingVertexDisk D v U)

/-- Every sufficiently small point on a named original straight
germ is sent to the corresponding positive radial arm. -/
theorem exists_uniformStraightGermRadius [Finite E]
    (ray : {a : Dart E // (G.dartPair a).1 = v} → Plane)
    (germs : ∀ a, StraightGerm (D.dartPath a.val) (D.point v) (ray a)) :
    ∃ r > (0 : ℝ), ∀ a s, 0 < s → s ≤ r →
      ∃ t > (0 : ℝ), C.coordinates (D.point v + s • ray a) = t • C.direction a := by
  choose ε speed εPos speedPos read using germs
  let bound (a : {a : Dart E // (G.dartPair a).1 = v}) := speed a * min (ε a) (C.cut a : ℝ)
  have boundPos (a : {a : Dart E // (G.dartPair a).1 = v}) : 0 < bound a :=
    mul_pos (speedPos a) (lt_min (εPos a) (C.cut_pos a))
  obtain ⟨r,rPos,small⟩ := finite_positive_lower_bound bound boundPos
  refine ⟨r,rPos,fun a s sPos sLe => ?_⟩
  have cutRealPos : 0 < (C.cut a : ℝ) := C.cut_pos a
  have denPos : 0 < speed a * (C.cut a : ℝ) := mul_pos (speedPos a) cutRealPos
  have short : s ≤ speed a * (C.cut a : ℝ) :=
    (sLe.trans (small a)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (speedPos a).le)
  let τ : I := ⟨s / (speed a * (C.cut a : ℝ)),(div_pos sPos denPos).le,(div_le_one denPos).mpr short⟩
  let portion := middleParameter 0 (C.cut a) (C.cut_pos a).le τ
  have time : (portion : ℝ) = s / speed a := by
    change 0 + ((C.cut a : ℝ) - 0) * (s / (speed a * (C.cut a : ℝ))) = s / speed a
    field_simp [(speedPos a).ne',cutRealPos.ne']
    ring
  have within : (portion : ℝ) ≤ ε a := by
    rw [time]
    exact (div_le_iff₀ (speedPos a)).mpr (by
      rw [mul_comm]
      exact (sLe.trans (small a)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (speedPos a).le))
  have atPort := read a portion within
  have coeff : speed a * (portion : ℝ) = s := by
    rw [time,mul_comm,div_mul_cancel₀ _ (speedPos a).ne']
  rw [coeff] at atPort
  exact ⟨C.radius * (τ : ℝ),mul_pos C.radius_pos (div_pos sPos denPos),
    (congrArg C.coordinates atPort).symm.trans (C.arm_exact a τ)⟩

private theorem translation_sign (p : Plane) : planeSign (Homeomorph.addLeft p) = 1 := by
  unfold planeSign
  apply windingAt_eq_one_of_complexAffine _ (a := 1) (b := complexPlane.symm p) one_ne_zero
  intro z
  change Complex.equivRealProdCLM.symm (p + Complex.equivRealProdCLM z) = _
  rw [map_add,Complex.equivRealProdCLM.symm_apply_apply,one_mul,add_comm]
  rfl

/-- The positive radial coordinates preserve the directed cyclic
triples of the original curves. Angular times refer to the literal
unit rays, respectively before and after reading the collar. -/
theorem cyclicHeightOrder_of_straightGermCoordinates [Finite E]
    (ray : {a : Dart E // (G.dartPair a).1 = v} → Plane)
    (germs : ∀ a, StraightGerm (D.dartPath a.val) (D.point v) (ray a))
    (positive : planeSign C.coordinates = 1)
    (beforeBase afterBase : Circle)
    (before after : {a : Dart E // (G.dartPair a).1 = v} → I)
    (beforeInside : ∀ a, Inside (before a)) (afterInside : ∀ a, Inside (after a))
    (beforeDistinct : Function.Injective before)
    (beforeRead : ∀ a, Complex.equivRealProdCLM.symm (ray a) =
      (beforeBase * Circle.exp (2*Real.pi*(before a : ℝ)) : Circle))
    (afterRead : ∀ a, Complex.equivRealProdCLM.symm (C.direction a) =
      (afterBase * Circle.exp (2*Real.pi*(after a : ℝ)) : Circle)) :
    ∀ a b c, CyclicHeightOrder (before a) (before b) (before c) ↔
      CyclicHeightOrder (after a) (after b) (after c) := by
  let F := (Homeomorph.addLeft (D.point v)).trans C.coordinates
  have sign : planeSign F = 1 := by
    change planeSign ((Homeomorph.addLeft (D.point v)).trans C.coordinates) = 1
    rw [planeSign_trans,translation_sign,positive,mul_one]
  have distinct : Function.Injective after := by
    intro a b eq
    apply C.direction_injective
    apply Complex.equivRealProdCLM.symm.injective
    rw [afterRead,afterRead,eq]
  obtain ⟨r,rPos,radial⟩ := C.exists_uniformStraightGermRadius ray germs
  have winding : windingAt (complexRead F) 0 r rPos = 1 := by
    rw [windingAt_eq _ 0 0 rPos zero_lt_one]
    exact sign
  apply cyclicHeightOrder_of_localRadialArms_windingOne (complexRead F) 0 rPos winding
    beforeBase afterBase before after beforeInside afterInside beforeDistinct distinct
  intro a s sPos sLe
  obtain ⟨t,tPos,read⟩ := radial a s sPos sLe
  refine ⟨t,tPos,?_⟩
  have first : Complex.equivRealProdCLM
      ((s : ℂ) * (beforeBase * Circle.exp (2*Real.pi*(before a : ℝ)) : Circle)) = s • ray a := by
    rw [← beforeRead]
    change Complex.equivRealProdCLM (s • Complex.equivRealProdCLM.symm (ray a)) = _
    rw [map_smul,Complex.equivRealProdCLM.apply_symm_apply]
  have zero : complexRead F 0 = 0 := by
    change Complex.equivRealProdCLM.symm (C.coordinates (D.point v + Complex.equivRealProdCLM 0)) = 0
    rw [map_zero,add_zero,C.root_exact,map_zero]
  rw [zero_add,zero,sub_zero]
  change Complex.equivRealProdCLM.symm (C.coordinates (D.point v + Complex.equivRealProdCLM
    ((s : ℂ) * (beforeBase * Circle.exp (2*Real.pi*(before a : ℝ)) : Circle)))) = _
  rw [first,read,map_smul,afterRead]
  rfl

end ExactDrawingVertexDisk

end PlanarHom.MultiGraph.PlaneDrawing
