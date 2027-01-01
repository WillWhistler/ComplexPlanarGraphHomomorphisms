module

public import SymPlGH.Core.KoszulPolar
public import SymPlGH.Algorithm.Pfaffian.RowPlanarComponentCycleCutDuality

/-!
# Face-cut reduction of the planar Koszul obligation

On a plane rotation system, finite cycle-cut duality represents every
even-incidence edge vector as a cut of face orbits. Bilinearity then
reduces vanishing of the Koszul polar form to the pairs of elementary
single-face cuts. The latter is a local geometric sign identity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

/-- The cut vector obtained by marking one face. -/
def unitFaceCut {e : ℕ}
    (source target : Fin e → Face) (face : Face) :
    Fin e → ZMod 2 :=
  endpointCutMap source target (Pi.single face 1)

/-- An edge belongs to the one-face boundary exactly when its two
incident face labels differ in whether they equal the marked face. -/
theorem unitFaceCut_apply {e : ℕ}
    (source target : Fin e → Face)
    (face : Face) (edge : Fin e) :
    unitFaceCut source target face edge =
      (if source edge = face then (1 : ZMod 2) else 0) +
        (if target edge = face then (1 : ZMod 2) else 0) := by
  rw [unitFaceCut, endpointCutMap_apply]
  simp only [Pi.single_apply]

private theorem faceBits_eq_sum_single (bits : Face → ZMod 2) :
    bits = ∑ face : Face, bits face • Pi.single face 1 := by
  have hterm (face : Face) :
      bits face • Pi.single face (1 : ZMod 2) =
        Pi.single face (bits face) := by
    rw [← Pi.single_smul]
    simp
  simpa only [hterm] using
    (LinearMap.sum_single_apply
      (fun _ : Face => ZMod 2) bits).symm

/-- Any binary face cut is a sum of elementary one-face cuts, with
coefficients equal to the face marking. -/
theorem endpointCutMap_eq_sum_unitFaceCut {e : ℕ}
    (source target : Fin e → Face)
    (bits : Face → ZMod 2) :
    endpointCutMap source target bits =
      ∑ face : Face, bits face • unitFaceCut source target face := by
  conv_lhs => rw [faceBits_eq_sum_single bits]
  simp only [map_sum, map_smul, unitFaceCut]

/-- Pairwise orthogonality of elementary face cuts implies
orthogonality of arbitrary face cuts. This step uses only the algebra
of the explicit Koszul polar form, not planarity. -/
theorem faceCutPolar_zero_of_unitFaceCuts
    (code : RawCode)
    (source target : Fin code.edgeCount → Face)
    (hunit : ∀ first second : Face,
      koszulPolar code
        (unitFaceCut source target first)
        (unitFaceCut source target second) = 0)
    (first second : Face → ZMod 2) :
    koszulPolar code
      (endpointCutMap source target first)
      (endpointCutMap source target second) = 0 := by
  rw [endpointCutMap_eq_sum_unitFaceCut,
    endpointCutMap_eq_sum_unitFaceCut,
    koszulPolar_sum_left]
  apply Finset.sum_eq_zero
  intro face _
  rw [koszulPolar_smul_left, koszulPolar_sum_right]
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro other _
  rw [koszulPolar_smul_right, hunit face other]
  simp

end
end SymPlGH.Bridge
