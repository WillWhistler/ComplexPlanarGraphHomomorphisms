module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2PaidFinisher

/-!
# The equality-degree provenance of the cubic finishers

The three literal F₁M₂^j words add only EQ₃ on the left
and the original generator on the right.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K]
variable (a b : K) {allowed : Bool × ℕ → Prop}

private theorem eq_three_used (copy : allowed (false, 3)) :
    (guoWilliamsF2EqThree a b).UsesLabels allowed := by
  unfold guoWilliamsF2EqThree
  exact PaletteFormalBoundary.usesLabels_corolla _ _ _ _ copy

private theorem m2_used (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (m2ThreeGrouped a b).UsesLabels allowed := by
  have eq := eq_three_used a b copy
  have G := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  have reflected : (m2ThreeReflectedBranch a b).UsesLabels allowed := by
    unfold m2ThreeReflectedBranch
    apply PaletteFormalBoundary.usesLabels_relabelColour
    exact PaletteFormalBoundary.usesLabels_rotate
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst eq G (by decide))
  have path : (guoWilliamsM2DegreeThreePath a b).UsesLabels allowed :=
    PaletteFormalBoundary.usesLabels_attachTwoPortAtLast
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast eq G (by decide)) G (by decide)
  unfold m2ThreeGrouped m2ThreeGroupedRaw m2ThreeGroupedPair
  apply PaletteFormalBoundary.usesLabels_relabelColour
  apply PaletteFormalBoundary.usesLabels_rotate
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  exact PaletteFormalBoundary.usesLabels_juxtapose path reflected

private theorem f1_used (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (guoWilliamsF2ThreeForPair a b).UsesLabels allowed := by
  have eq := eq_three_used a b copy
  have G := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  unfold guoWilliamsF2ThreeForPair guoWilliamsF2ActualBoundary guoWilliamsF2Closed guoWilliamsF2Pair
  apply PaletteFormalBoundary.usesLabels_relabelColour
  apply PaletteFormalBoundary.usesLabels_relabelColour
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  exact PaletteFormalBoundary.usesLabels_juxtapose
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast eq G (by decide)) eq

/-- The finished ternary boundary uses only allowed labels. -/
theorem guoWilliamsF1M2ThreeFinishedBoundary_usesLabels
    (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (copy : allowed (false, 3)) (gen : allowed (true, 0)) (uses : source.UsesLabels allowed) :
    (guoWilliamsF1M2ThreeFinishedBoundary a b label source).UsesLabels allowed := by
  have powering (n : ℕ) :
      (guoWilliamsM1BoundaryPower (guoWilliamsM2ThreeBoundaryAction a b) source n).UsesLabels allowed := by
    induction n with
    | zero => exact uses
    | succ n ih => exact PaletteFormalBoundary.usesLabels_applyLastPair (m2_used a b copy gen) ih
  unfold guoWilliamsF1M2ThreeFinishedBoundary guoWilliamsF2ThreeBoundaryAction
  exact PaletteFormalBoundary.usesLabels_applyLastPair (f1_used a b copy gen) (powering label.val)

end SymPlGH.Bridge
