module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2FinishedBoundary

/-!
# Circle-free degree-three F₁/M₂ finishers

Every fixed M₂ block and F₁ cap ends each boundary port at a vertex.
The physical pair actions therefore create no free circles.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K]

abbrev BooleanCSPCaiFuGWF1M2CircleFree.Safe {palette : Palette K 2} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) : Prop :=
  diagram.gadget.shape.BoundaryVertexEnded ∧ diagram.gadget.shape.circles = 0
open BooleanCSPCaiFuGWF1M2CircleFree

private theorem safe_relabel
    {palette : Palette K 2} {n : ℕ} {old new : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette old) (colour : old = new)
    (safe : Safe diagram) : Safe (diagram.relabelColour colour) :=
  ⟨diagram.relabelColour_boundaryVertexEnded colour safe.1,
    (diagram.relabelColour_circles colour).trans safe.2⟩

private theorem safe_juxtapose
    {palette : Palette K 2} {m n : ℕ} {left : Fin m → Bool} {right : Fin n → Bool}
    (first : PaletteFormalBoundary palette left)
    (second : PaletteFormalBoundary palette right)
    (firstSafe : Safe first) (secondSafe : Safe second) :
    Safe (first.juxtapose second) :=
  ⟨first.juxtapose_boundaryVertexEnded second firstSafe.1 secondSafe.1, by
    rw [PaletteFormalBoundary.juxtapose_circles, firstSafe.2, secondSafe.2]⟩

private theorem safe_close
    {palette : Palette K 2} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) (first second third : Fin n)
    (different : first ≠ second) (thirdFirst : third ≠ first)
    (thirdSecond : third ≠ second)
    (beforeFirst : (finRotate n).symm first = third)
    (beforeSecond : (finRotate n).symm second = first)
    (colour : word first ≠ word second) (safe : Safe diagram) :
    Safe (diagram.closeAdjacentCanonical first second third different
      thirdFirst thirdSecond beforeFirst beforeSecond colour) :=
  ⟨diagram.closeAdjacentCanonical_boundaryVertexEnded first second third
      different thirdFirst thirdSecond beforeFirst beforeSecond colour safe.1,
    (diagram.closeAdjacentCanonical_circles_of_boundaryVertexEnded first second
      third different thirdFirst thirdSecond beforeFirst beforeSecond colour
      safe.1).trans safe.2⟩

private theorem safe_rotate
    {palette : Palette K 2} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) (safe : Safe diagram) :
    Safe diagram.rotate :=
  ⟨diagram.rotate_boundaryVertexEnded safe.1, diagram.rotate_circles.trans safe.2⟩

private theorem safe_attach_last
    {palette : Palette K 2} {n : ℕ}
    {left : Fin (n + 1) → Bool} {right : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette left)
    (box : PaletteFormalBoundary palette right)
    (colour : left (Fin.last n) ≠ right 0)
    (hostSafe : Safe host) (boxSafe : Safe box) :
    Safe (host.attachTwoPortAtLast box colour) := by
  have safe : Safe (host.attachTwoPortAtLastRaw box colour) := by
    unfold PaletteFormalBoundary.attachTwoPortAtLastRaw
    apply safe_rotate
    apply safe_close
    exact safe_juxtapose host box hostSafe boxSafe
  unfold PaletteFormalBoundary.attachTwoPortAtLast
  constructor
  · exact (host.attachTwoPortAtLastRaw box colour).gadget.castPortCount_boundaryVertexEnded
      (by omega) safe.1
  · rw [PaletteFormalBoundary.castPortCount_circles]
    exact safe.2

private theorem safe_attach_first
    {palette : Palette K 2} {n : ℕ}
    {left : Fin (n + 1) → Bool} {right : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette left)
    (box : PaletteFormalBoundary palette right)
    (colour : left 0 ≠ right 0)
    (hostSafe : Safe host) (boxSafe : Safe box) :
    Safe (host.attachTwoPortAtFirst box colour) := by
  have turned : Safe host.rotateBack :=
    ⟨host.gadget.relabel_boundaryVertexEnded (finRotate (n + 1)).symm
      hostSafe.1, hostSafe.2⟩
  unfold PaletteFormalBoundary.attachTwoPortAtFirst
  apply safe_relabel
  exact safe_attach_last host.rotateBack box _ turned boxSafe

private theorem eq_three_safe (a b : K) :
    Safe (guoWilliamsF2EqThree a b) :=
  ⟨(guoWilliamsF2EqThree a b).uniform_boundaryVertexEnded,
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _⟩

private theorem generator_safe (a b : K) :
    Safe (guoWilliamsF2GeneratorBoundary a b) :=
  ⟨(guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded,
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _⟩

/-- The grouped degree-three `M2` gadget is safe. -/
theorem m2ThreeGrouped_safe (a b : K) : Safe (m2ThreeGrouped a b) := by
  have branch : Safe (guoWilliamsM2DegreeThreeBranch a b) :=
    safe_attach_last _ _ _ (eq_three_safe a b) (generator_safe a b)
  have path : Safe (guoWilliamsM2DegreeThreePath a b) :=
    safe_attach_last _ _ _ branch (generator_safe a b)
  have reflected : Safe (m2ThreeReflectedBranch a b) := by
    unfold m2ThreeReflectedBranch
    apply safe_relabel
    apply safe_rotate
    exact safe_attach_first _ _ _ (eq_three_safe a b) (generator_safe a b)
  unfold m2ThreeGrouped m2ThreeGroupedRaw m2ThreeGroupedPair
  apply safe_relabel
  apply safe_rotate
  apply safe_close
  exact safe_juxtapose _ _ path reflected

/-- The degree-three `F₁`/`M₂` finished boundary of a circle-free source has no free circles. -/
theorem guoWilliamsF1M2ThreeFinishedBoundary_circles
    (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (circle_free : source.gadget.shape.circles = 0) :
    (guoWilliamsF1M2ThreeFinishedBoundary a b label source).gadget.shape.circles = 0 := by
  have M := m2ThreeGrouped_safe a b
  have powered (power : ℕ) :
      (guoWilliamsM1BoundaryPower (guoWilliamsM2ThreeBoundaryAction a b)
        source power).gadget.shape.circles = 0 := by
    induction power with
    | zero => exact circle_free
    | succ i ih =>
        change ((m2ThreeGrouped a b).applyLastPair
          (guoWilliamsM1BoundaryPower
            (guoWilliamsM2ThreeBoundaryAction a b) source i)).gadget.shape.circles = 0
        rw [PaletteFormalBoundary.applyLastPair_circles _ _ M.1, ih, M.2]
  unfold guoWilliamsF1M2ThreeFinishedBoundary guoWilliamsF2ThreeBoundaryAction
  have F : Safe (guoWilliamsF2ThreeForPair a b) :=
    safe_relabel _ _ (by
      change Safe (guoWilliamsF2ActualBoundary a b)
      exact ⟨(guoWilliamsF2ActualBoundary a b).uniform_boundaryVertexEnded,
        guoWilliamsF2ActualBoundary_circles_zero a b⟩)
  rw [PaletteFormalBoundary.applyLastPair_circles _ _ F.1, powered, F.2]

end SymPlGH.Bridge
