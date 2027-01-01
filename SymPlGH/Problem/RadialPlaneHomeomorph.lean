module

public import PlanarHom.RadialPottsAssemblyCircleCoordinates
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Radial extension of a unit-circle homeomorphism

The extension preserves radius, acts by the supplied map in every
nonzero direction, and is continuous also at the centre.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.RadialPottsAssemblyGeometry

open MultiGraph Set Filter
open scoped Topology

/-- The Euclidean unit directions in the native Cartesian plane. -/
abbrev UnitRay := {x : Plane // rayLength x = 1}

/-- Normalize a nonzero native direction. -/
def unitDirection (x : Plane) (nonzero : x ≠ 0) : UnitRay :=
  ⟨(rayLength x)⁻¹ • x,by
    have positive := rayLength_pos_of_ne_zero nonzero
    rw [rayLength_smul,abs_of_pos (inv_pos.mpr positive),inv_mul_cancel₀ positive.ne']⟩

def radialMap (u : UnitRay → UnitRay) (x : Plane) : Plane :=
  if nonzero : x ≠ 0 then rayLength x • (u (unitDirection x nonzero)).val else 0

private theorem radialMap_zero (u : UnitRay → UnitRay) : radialMap u 0 = 0 := by
  simp [radialMap]

private theorem rayLength_radialMap (u : UnitRay → UnitRay) (x : Plane) :
    rayLength (radialMap u x) = rayLength x := by
  by_cases nonzero : x ≠ 0
  · rw [radialMap,dite_eq_left nonzero,rayLength_smul,abs_of_nonneg (rayLength_nonneg x)]
    rw [(u (unitDirection x nonzero)).prop,mul_one]
  · obtain rfl := not_ne_iff.mp nonzero
    rw [radialMap_zero]

private theorem radialMap_live (u : UnitRay → UnitRay) {x : Plane} (nonzero : x ≠ 0) :
    radialMap u x ≠ 0 := by
  intro zero
  have positive := rayLength_pos_of_ne_zero nonzero
  have known := rayLength_radialMap u x
  rw [zero] at known
  exact positive.ne' (by simpa [rayLength] using known.symm)

private theorem unitDirection_radialMap (u : UnitRay → UnitRay) {x : Plane} (nonzero : x ≠ 0) :
    unitDirection (radialMap u x) (radialMap_live u nonzero) = u (unitDirection x nonzero) := by
  apply Subtype.ext
  change (rayLength (radialMap u x))⁻¹ • radialMap u x = _
  rw [rayLength_radialMap]
  rw [radialMap,dite_eq_left nonzero,inv_smul_smul₀ (rayLength_pos_of_ne_zero nonzero).ne']

theorem radialMap_inverse (u : UnitRay ≃ UnitRay) :
    Function.LeftInverse (radialMap u.symm) (radialMap u) := by
  intro x
  by_cases nonzero : x ≠ 0
  · rw [radialMap,dite_eq_left (radialMap_live u nonzero),rayLength_radialMap,
      unitDirection_radialMap u nonzero,u.symm_apply_apply]
    change rayLength x • ((rayLength x)⁻¹ • x) = x
    exact smul_inv_smul₀ (rayLength_pos_of_ne_zero nonzero).ne' x
  · obtain rfl := not_ne_iff.mp nonzero
    rw [radialMap_zero,radialMap_zero]

theorem continuous_radialMap (u : UnitRay → UnitRay) (cont : Continuous u) :
    Continuous (radialMap u) := by
  let nonzero := {x : Plane | x ≠ 0}
  have openNonzero : IsOpen nonzero := isClosed_singleton.isOpen_compl
  have dirContinuous : Continuous (fun x : nonzero => unitDirection x.val x.prop) := by
    apply Continuous.subtype_mk
    have radius := continuous_rayLength.comp (continuous_subtypeVal : Continuous (Subtype.val : nonzero → Plane))
    have scalar := radius.inv₀ (fun x => (rayLength_pos_of_ne_zero x.prop).ne')
    exact scalar.smul continuous_subtypeVal
  have away : ContinuousOn (radialMap u) nonzero := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have radius := continuous_rayLength.comp (continuous_subtypeVal : Continuous (Subtype.val : nonzero → Plane))
    have direction := (continuous_subtypeVal : Continuous (Subtype.val : UnitRay → Plane)).comp
      (cont.comp dirContinuous)
    have joined : Continuous (fun x : nonzero => rayLength x.val • (u (unitDirection x.val x.prop)).val) :=
      radius.smul direction
    convert joined using 1
    funext x
    change radialMap u x.val = _
    have live : (x : Plane) ≠ 0 := x.prop
    rw [radialMap,dite_eq_left live]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases live : x ≠ 0
  · exact away.continuousAt (openNonzero.mem_nhds live)
  · obtain rfl := not_ne_iff.mp live
    rw [ContinuousAt,radialMap_zero,tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun z => (norm_le_rayLength _).trans_eq (rayLength_radialMap u z))
    have radialZero : rayLength (0 : Plane) = 0 := by norm_num [rayLength]
    exact radialZero ▸ continuous_rayLength.continuousAt

/-- Extend a comparison of unit rays to a homeomorphism of the plane. -/
def radialHomeomorph (u : UnitRay ≃ₜ UnitRay) : Plane ≃ₜ Plane where
  toFun := radialMap u
  invFun := radialMap u.symm
  left_inv := radialMap_inverse u.toEquiv
  right_inv := radialMap_inverse u.symm.toEquiv
  continuous_toFun := continuous_radialMap u u.continuous
  continuous_invFun := continuous_radialMap u.symm u.symm.continuous

/-- The radial homeomorphism fixes the origin. -/
@[simp] theorem radialHomeomorph_apply_zero (u : UnitRay ≃ₜ UnitRay) :
    radialHomeomorph u 0 = 0 :=
  radialMap_zero u

/-- The radial homeomorphism preserves ray length. -/
@[simp] theorem radialHomeomorph_rayLength (u : UnitRay ≃ₜ UnitRay) (x : Plane) :
    rayLength (radialHomeomorph u x) = rayLength x :=
  rayLength_radialMap u x

end PlanarHom.RadialPottsAssemblyGeometry
