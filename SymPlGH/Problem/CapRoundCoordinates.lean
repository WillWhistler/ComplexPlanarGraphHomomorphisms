module

public import SymPlGH.Problem.Measured.MeasuredCapAngularClock

/-!
# Round coordinates based at the actual cap centre

The cap centre rotates to the rightmost point of the unit circle.
The second coordinate of a measured cap point is then the sine
of its angle relative to that centre.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.NumberedRimCapMeasure

open Set unitInterval PlaneDrawing PlaneOrientation RadialPottsAssemblyGeometry

variable {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}

def CapRoundCoordinates.rotate (u : Circle) : Plane ≃ₜ Plane :=
  (complexPlane.symm.trans (Homeomorph.mulLeft₀ (u : ℂ) u.coe_ne_zero)).trans complexPlane
open CapRoundCoordinates

private theorem rotate_apply (u : Circle) (p : Plane) :
    rotate u p = complexPlane ((u : ℂ) * complexPlane.symm p) := rfl

private theorem rotate_sign (u : Circle) : planeSign (rotate u) = 1 := by
  unfold planeSign
  apply windingAt_eq_one_of_complexAffine (complexRead (rotate u)) (a := (u : ℂ)) (b := 0) u.coe_ne_zero
  intro z
  change complexPlane.symm (rotate u (complexPlane z)) = _
  rw [rotate_apply,complexPlane.symm_apply_apply,complexPlane.symm_apply_apply,add_zero]

private theorem rayLength_complexPlane (z : ℂ) : rayLength (complexPlane z) = ‖z‖ := by
  change rayLength (Complex.equivRealProdCLM z) = ‖z‖
  rw [rayLength,Complex.norm_def,Complex.normSq_apply]
  simp only [Complex.equivRealProdCLM_apply,pow_two]

private theorem rotate_rayLength (u : Circle) (p : Plane) :
    rayLength (rotate u p) = rayLength p := by
  rw [rotate_apply,rayLength_complexPlane,norm_mul,Circle.norm_coe,one_mul]
  have scaled := rayLength_complexPlane (complexPlane.symm p)
  rw [complexPlane.apply_symm_apply] at scaled
  exact scaled.symm

/-- The centre direction of the named cap in the measured traversal. -/
def centreDirection (row : NumberedRimCapMeasure H cap) (j : J) : Circle :=
  row.base * Circle.exp (2 * Real.pi * (row.labelCentre j : ℝ))

/-- The same disk in round coordinates with this cap centre
at the rightmost point of its boundary. -/
def capRoundCoordinates (row : NumberedRimCapMeasure H cap) (j : J) : Plane ≃ₜ Plane :=
  (roundDiskChart H).symm.trans (rotate (row.centreDirection j)⁻¹)

/-- The cap round coordinates have the orientation sign of the round disk chart. -/
theorem capRoundCoordinates_sign (row : NumberedRimCapMeasure H cap) (j : J) :
    planeSign (row.capRoundCoordinates j) = planeSign (roundDiskChart H) := by
  rw [capRoundCoordinates,planeSign_trans,planeSign_symm,rotate_sign,mul_one]

/-- Cap round coordinates preserve the ray length of the round disk chart. -/
theorem capRoundCoordinates_rayLength (row : NumberedRimCapMeasure H cap) (j : J) (p : Plane) :
    rayLength (row.capRoundCoordinates j p) = rayLength ((roundDiskChart H).symm p) :=
  rotate_rayLength _ _

/-- A point lies in the closed cap disk exactly when its cap round coordinates have ray length at
    most `1`. -/
theorem capRoundCoordinates_closed (row : NumberedRimCapMeasure H cap) (j : J) (p : Plane) :
    p ∈ homeomorphicClosedDisk H ↔ rayLength (row.capRoundCoordinates j p) ≤ 1 := by
  rw [row.capRoundCoordinates_rayLength]
  exact roundDiskChart_mem_closedDisk H

/-- A point lies in the interior of the cap disk exactly when its cap round coordinates have ray
    length below `1`. -/
theorem capRoundCoordinates_interior (row : NumberedRimCapMeasure H cap) (j : J) (p : Plane) :
    p ∈ interior (homeomorphicClosedDisk H) ↔ rayLength (row.capRoundCoordinates j p) < 1 := by
  rw [row.capRoundCoordinates_rayLength]
  exact roundDiskChart_mem_interior H

/-- The exact round point at the time relative to the cap centre. -/
theorem capRoundCoordinates_read (row : NumberedRimCapMeasure H cap) (j : J) (t : I) :
    row.capRoundCoordinates j (roundRimTraversal H row.base t) =
      complexPlane (Circle.exp (2 * Real.pi * ((t : ℝ)-(row.labelCentre j : ℝ)))) := by
  change rotate (row.centreDirection j)⁻¹
    ((roundDiskChart H).symm (roundDiskChart H
      (complexPlane (row.base * Circle.exp (2 * Real.pi * (t : ℝ)))))) = _
  rw [Homeomorph.symm_apply_apply,rotate_apply,complexPlane.symm_apply_apply]
  apply congrArg complexPlane
  have read : (row.centreDirection j)⁻¹ * (row.base * Circle.exp (2 * Real.pi * (t : ℝ))) =
      Circle.exp (2 * Real.pi * ((t : ℝ)-(row.labelCentre j : ℝ))) := by
    rw [centreDirection,show 2*Real.pi*((t : ℝ)-(row.labelCentre j : ℝ)) =
      2*Real.pi*(t : ℝ) + -(2*Real.pi*(row.labelCentre j : ℝ)) by ring,
      Circle.exp_add,Circle.exp_neg]
    simp [mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]
  exact congrArg (fun u : Circle => (u : ℂ)) read

/-- The midpoint of the literal cap has fixed normalized coordinates. -/
theorem capRoundCoordinates_centre (row : NumberedRimCapMeasure H cap) (j : J) :
    row.capRoundCoordinates j (cap j PlaneDrawing.half) = (1,0) := by
  rw [row.labelCentre_read,row.capRoundCoordinates_read,sub_self,mul_zero,Circle.exp_zero]
  rfl

/-- The second round coordinate has the sign of the measured
raw direction at nearby samples of the literal cap. -/
theorem exists_capRoundCoordinates_height_sign (row : NumberedRimCapMeasure H cap) (j : J)
    (simple : Function.Injective (cap j))
    (onRim : ∀ t, cap j t ∈ frontier (homeomorphicClosedDisk H)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : I, |(t : ℝ)-1/2| < δ → t ≠ PlaneDrawing.half →
      0 < (row.capRoundCoordinates j (cap j t)).2 *
        signedCoordinate (row.reverseCap j) ((t : ℝ)-1/2) := by
  obtain ⟨time,δ,positive,mid,read,heights⟩ := row.exists_rawAngularClock_with_local_height j simple onRim
  refine ⟨δ,positive,fun t near different => ?_⟩
  have height :
      (row.capRoundCoordinates j (cap j t)).2 = Real.sin (2*Real.pi*((time t : ℝ)-(time PlaneDrawing.half : ℝ))) := by
    rw [read,row.capRoundCoordinates_read,mid]
    have imaginary (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
      rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
      simp
      exact Complex.ofReal_injective ((Complex.ofReal_sin_ofReal_re θ).trans (Complex.ofReal_sin θ).symm)
    exact imaginary _
  rw [height]
  exact heights t near different

end PlanarHom.MultiGraph.NumberedRimCapMeasure
