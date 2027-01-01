module

public import SymPlGH.Problem.BoundaryPathWinding

/-!
# Reversing a literal round rim reverses its orientation sign

Reflecting the disc coordinate normal changes the traversal
direction while leaving the original region fixed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval PlaneOrientation

private theorem reflectHeight_norm (x : Plane) : ‖reflectHeight x‖ = ‖x‖ := by
  rw [reflectHeight_apply,Prod.norm_def,Prod.norm_def,norm_neg]

private theorem reflectHeight_squareMap (x : Plane) :
    DiskSquareMap.squareMap (reflectHeight x) = reflectHeight (DiskSquareMap.squareMap x) := by
  unfold DiskSquareMap.squareMap
  rw [rayLength_reflectHeight,reflectHeight_norm,reflectHeight_smul]

private theorem reflectHeight_complex (z : ℂ) :
    reflectHeight (complexPlane z) = complexPlane (starRingEnd ℂ z) := by
  apply Prod.ext
  · rfl
  · rfl

private theorem turn_reverse (t : I) :
    Circle.exp (2 * Real.pi * (unitInterval.symm t : ℝ)) = (Circle.exp (2 * Real.pi * (t : ℝ)))⁻¹ := by
  rw [← Circle.exp_neg]
  have read : 2 * Real.pi * (unitInterval.symm t : ℝ) = -(2 * Real.pi * (t : ℝ)) + 2 * Real.pi := by
    change 2 * Real.pi * (1-(t : ℝ)) = _
    ring
  rw [read,Circle.exp_add_two_pi]

/-- Reflect the normal coordinate without changing the physical disk. -/
theorem homeomorphicClosedDisk_reflectHeight (H : Plane ≃ₜ Plane) :
    homeomorphicClosedDisk (reflectHeight.trans H) = homeomorphicClosedDisk H := by
  have preserved : reflectHeight '' closedBall (0 : Plane) 1 = closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨p,live,rfl⟩
      rwa [mem_closedBall_zero_iff,reflectHeight_norm,← mem_closedBall_zero_iff]
    · intro live
      obtain ⟨p,rfl⟩ := reflectHeight.surjective x
      exact ⟨p,by rwa [mem_closedBall_zero_iff,reflectHeight_norm,← mem_closedBall_zero_iff] at live,rfl⟩
  change (H ∘ reflectHeight) '' closedBall (0 : Plane) 1 = H '' closedBall 0 1
  rw [Set.image_comp,preserved]

/-- The reverse traversal is the same round rim read through the
reflected chart and inverse base angle. -/
theorem roundRimTraversal_reverse (H : Plane ≃ₜ Plane) (base : Circle) (t : I) :
    roundRimTraversal H base (unitInterval.symm t) =
      roundRimTraversal (reflectHeight.trans H) base⁻¹ t := by
  let z := Circle.exp (2 * Real.pi * (t : ℝ))
  have axes : reflectHeight (complexPlane ((base⁻¹ * z : Circle) : ℂ)) = complexPlane ((base * z⁻¹ : Circle) : ℂ) := by
    rw [reflectHeight_complex,← Circle.coe_inv_eq_conj]
    simp only [mul_inv_rev,inv_inv,mul_comm]
  change H (DiskSquareMap.squareMap (complexPlane ((base * Circle.exp
    (2 * Real.pi * (unitInterval.symm t : ℝ)) : Circle) : ℂ))) =
    H (reflectHeight (DiskSquareMap.squareMap (complexPlane ((base⁻¹ * z : Circle) : ℂ))))
  rw [turn_reverse,← reflectHeight_squareMap,axes]

end PlanarHom.MultiGraph
