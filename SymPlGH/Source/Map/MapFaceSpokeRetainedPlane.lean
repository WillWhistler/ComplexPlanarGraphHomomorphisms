module

public import SymPlGH.Source.Map.MapFaceSpokeRetainedLayout
public import SymPlGH.Source.Map.MapBlackFaceSpokePlanarity

/-!
# Plane Euler certificate after excluding the positive edges

A retained spoke covers every original site. The expanded
rotation and all of its face centres therefore compress to
their first-return rotations without losing any site component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open Permutation

variable {A : Type} [Fintype A] [DecidableEq A]
variable (bit negative : A → Bool)
variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d)
variable (pair : Equiv.Perm A) (negativeStable : ∀ d, negative (pair d) = negative d)

variable (rotate : Equiv.Perm A)
variable (involutive : Function.Involutive pair)
variable (oldFace : face = pair.trans rotate)
variable (opposite : ∀ d, bit (pair d) = !bit d)
variable (noFixed : ∀ d, pair d ≠ d)

private abbrev rot := faceSpokeRotation bit face constant pair
private abbrev mate := faceSpokePair bit pair
abbrev MapFaceSpokeRetainedPlane.keep := faceSpokeRetained bit negative
open MapFaceSpokeRetainedPlane
abbrev trimmedRot := faceSpokeRetainedRotation bit negative face constant pair
abbrev trimmedPair := faceSpokeRetainedPair bit negative pair negativeStable

include involutive oldFace opposite noFixed in
/-- Deleting every original edge outside the selected sign keeps
the exact plane Euler characteristic on the selected numbered carrier. -/
theorem faceSpokeRetained_euler
    (plane : (orbitCount rotate : ℤ) + orbitCount face - (Fintype.card A / 2 : ℕ) =
      2 * ((eulerComponentSystem rotate pair).componentCount : ℤ)) :
    (orbitCount (trimmedRot bit negative face constant pair) : ℤ) +
      orbitCount ((trimmedRot bit negative face constant pair) * (trimmedPair bit negative pair negativeStable)) -
        ((keep bit negative).card / 2 : ℕ) =
      2 * ((eulerComponentSystem
        (trimmedRot bit negative face constant pair) (trimmedPair bit negative pair negativeStable)).componentCount : ℤ) := by
  let R := rot bit face constant pair
  let Q := mate bit pair
  let selected := keep bit negative
  have fullInvolution : Q * Q = 1 := Equiv.ext (fun d => faceSpokePair_involutive bit pair involutive d)
  have free : ∀ d, Q d ≠ d := faceSpokePair_fixedPointFree bit pair noFixed
  have fullSupport : Q.supportFinset = Finset.univ := by
    ext d
    simp [Equiv.Perm.mem_supportFinset_iff,free d]
  have allFace : R * Q = faceSpokeTurn bit face constant :=
    Equiv.ext (fun d => faceSpokeRotation_faceTurn bit face constant pair involutive d)
  have comps : (eulerComponentSystem R Q).componentCount =
      (eulerComponentSystem rotate pair).componentCount :=
    Nat.card_congr (faceSpokeComponentEquiv bit face constant pair rotate involutive oldFace)
  have fullPlane :
      (orbitCount R : ℤ) + orbitCount (R * Q) - (Q.supportFinset.card / 2 : ℕ) =
        2 * ((eulerComponentSystem R Q).componentCount : ℤ) := by
    rw [allFace,fullSupport,Finset.card_univ,comps]
    exact (faceSpokeEuler_eq bit face constant pair rotate involutive oldFace).trans plane
  have stable : ∀ d, Q d ∈ selected ↔ d ∈ selected :=
    faceSpokeRetained_stable bit negative pair negativeStable
  have covers : ∀ d, ∃ e : {d // d ∈ selected}, R.SameCycle d e.val :=
    faceSpokeRotation_coveredBySpokes bit face constant pair rotate involutive oldFace opposite _
      (mem_faceSpokeRetained_spoke bit negative)
  exact eulerOrbitEquality_selectedPairs R Q fullInvolution free selected stable covers fullPlane

end SymPlGH.Source
