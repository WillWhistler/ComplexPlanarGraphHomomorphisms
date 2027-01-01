module

public import SymPlGH.Problem.PlaneWinding
public import SymPlGH.Problem.Original.OriginalEdgeStrips

/-!
# Orientation of plane charts and fixed-exterior maps

The sign uses the standard order of the real coordinates.
Changing the sign of a strip chart reverses the transverse
parameter at both ends and leaves its entire physical strip fixed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlaneOrientation

open Set MultiGraph

/-- The standard identification uses real part, then imaginary part. -/
def complexPlane : ℂ ≃ₜ Plane := Complex.equivRealProdCLM.toHomeomorph

/-- The complex-coordinate read of a plane homeomorphism. -/
def complexRead (F : Plane ≃ₜ Plane) : ℂ ≃ₜ ℂ :=
  (complexPlane.trans F).trans complexPlane.symm

/-- The integer orientation sign of a plane homeomorphism. -/
def planeSign (F : Plane ≃ₜ Plane) : ℤ :=
  windingAt (complexRead F) 0 1 zero_lt_one

/-- The complex read of a composite is the composite of the complex reads. -/
theorem complexRead_trans (F G : Plane ≃ₜ Plane) :
    complexRead (F.trans G) = (complexRead F).trans (complexRead G) := by
  ext z
  simp [complexRead]

/-- The orientation sign of a composite is the product of the signs. -/
theorem planeSign_trans (F G : Plane ≃ₜ Plane) :
    planeSign (F.trans G) = planeSign F * planeSign G := by
  unfold planeSign
  rw [complexRead_trans,windingAt_trans (complexRead F) (complexRead G) 0 zero_lt_one zero_lt_one,
    windingAt_eq (complexRead G) (complexRead F 0) 0 zero_lt_one zero_lt_one]

/-- The orientation sign of a plane homeomorphism is `1` or `-1`. -/
theorem planeSign_cases (F : Plane ≃ₜ Plane) : planeSign F = 1 ∨ planeSign F = -1 :=
  windingAt_eq_one_or_neg_one _ _ zero_lt_one

/-- A homeomorphism fixed off a compact set is positively oriented. -/
theorem planeSign_eq_one_of_fixed_off_compact (F : Plane ≃ₜ Plane) {K : Set Plane}
    (compact : IsCompact K) (fixed : EqOn F id Kᶜ) : planeSign F = 1 := by
  unfold planeSign
  refine windingAt_eq_one_of_fixed_off_bounded (complexRead F) (K := complexPlane.symm '' K)
    (compact.image complexPlane.symm.continuous).isBounded ?_ 0 zero_lt_one
  intro z off
  have outside : complexPlane z ∉ K := fun inside =>
    off ⟨complexPlane z,inside,complexPlane.symm_apply_apply z⟩
  change complexPlane.symm (F (complexPlane z)) = z
  rw [fixed outside,id_eq,complexPlane.symm_apply_apply]

/-- The identity has orientation sign 1. -/
theorem planeSign_refl : planeSign (Homeomorph.refl Plane) = 1 :=
  planeSign_eq_one_of_fixed_off_compact _ isCompact_empty (fun _ _ => rfl)

/-- The inverse has the same orientation sign. -/
theorem planeSign_symm (F : Plane ≃ₜ Plane) : planeSign F.symm = planeSign F := by
  have product := planeSign_trans F F.symm
  rw [Homeomorph.self_trans_symm,planeSign_refl] at product
  rcases planeSign_cases F with pos | neg
  · rw [pos,one_mul] at product
    exact product.symm.trans pos.symm
  · rw [neg,neg_one_mul] at product
    omega

/-- Reflect the second coordinate while retaining the original
first coordinate and both ends of the strip. -/
def reflectHeight : Plane ≃ₜ Plane := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)

/-- The height reflection sends `(x, y)` to `(x, -y)`. -/
theorem reflectHeight_apply (x : Plane) : reflectHeight x = (x.1,-x.2) := by
  rfl

/-- The height reflection reverses orientation. -/
theorem planeSign_reflectHeight : planeSign reflectHeight = -1 := by
  have read : complexRead reflectHeight = Complex.conjCLE.toHomeomorph := by
    apply Homeomorph.ext
    intro z
    apply Complex.ext <;> rfl
  unfold planeSign
  rw [read]
  exact windingAt_conj 0 zero_lt_one

end PlanarHom.PlaneOrientation
