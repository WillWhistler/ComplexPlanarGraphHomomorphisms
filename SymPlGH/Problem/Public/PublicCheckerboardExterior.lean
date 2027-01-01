module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteUnboundedRegion
public import SymPlGH.Problem.Numbered.NumberedSelectedCheckerboardProgram
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# The exterior of the public black curves

On an edgeful connected even-degree input, the typed wheel reads the
literal rotation and the checkerboard printed by the public programs.
A nominated original white port specifies the common exterior of the
displaced black curves.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open Classical Set PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open PlanarHom.ParallelSource (blackFaceCopyDart outerDart)

variable {V E : Type} [Fintype E] [DecidableEq (Dart E)] {G : MultiGraph V E}
variable (R : RotationRows G) (black : Dart E → Bool)
variable (contrasts : ∀ a : Dart E, black (a.1,!a.2) = !black a)
variable (faces : ∀ a : Dart E, black ((R.rotation * reversePerm E) a) = black a)

end SymPlGH.Bridge.RotationWheel

namespace PlanarCounting.Statement.GraphCode

open Set
open SymPlGH.Source SymPlGH.Bridge.RotationContour SymPlGH.Bridge.RotationWheel
open SymPlGH.Medial SymPlGH.Record
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRConstraints PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly
open PlanarHom.ParallelSource (blackFaceCopyDart outerDart)
open PlanarHom.PlanarityLRRealization (reversePerm)
open scoped Classical

variable (g : GraphCode) (valid : g.Valid)

abbrev mixed_publicCheckerboardExterior := g.toPlanarHomMixedCode
abbrev PublicCheckerboardExterior.good := g.toPlanarHomMixedCode_valid valid
open PublicCheckerboardExterior

/-- The original typed LR rows used by the public computed map. -/
abbrev computedCheckerboardRows :
    RotationRows ((mixed_publicCheckerboardExterior g).toMultiGraph (good g valid)) :=
  directRotationRows (mixed_publicCheckerboardExterior g) (good g valid) (decideAligned (mixed_publicCheckerboardExterior g)).2

/-- Original row darts have exactly the addresses of the public map. -/
abbrev checkerboardDartNumber : Dart (Fin (mixed_publicCheckerboardExterior g).edges.length) ≃
    Fin (g.computedMap valid).dartCount :=
  dartIndexEquiv (mixed_publicCheckerboardExterior g).edges.length

/-- Read the computed black bit on its original typed row dart. -/
def computedTypedBlack (a : Dart (Fin (mixed_publicCheckerboardExterior g).edges.length)) : Bool :=
  computedCheckerboardBit (g.computedMap valid) (g.checkerboardDartNumber valid a)

set_option maxHeartbeats 700000 in
/-- Checkerboard dart numbering intertwines the two rotations. -/
theorem checkerboardDartNumber_rotation (a : Dart (Fin (mixed_publicCheckerboardExterior g).edges.length)) :
    (g.computedMap valid).rotation (g.checkerboardDartNumber valid a) =
      g.checkerboardDartNumber valid ((g.computedCheckerboardRows valid).rotation a) :=
  computedRotationMap_rotation_apply (mixed_publicCheckerboardExterior g) (good g valid) a

/-- Checkerboard dart numbering intertwines pairing with reversal. -/
theorem checkerboardDartNumber_pairing (a : Dart (Fin (mixed_publicCheckerboardExterior g).edges.length)) :
    (g.computedMap valid).pairing (g.checkerboardDartNumber valid a) =
      g.checkerboardDartNumber valid (reversePerm _ a) :=
  computedRotationMap_pairing_apply (mixed_publicCheckerboardExterior g) (good g valid) a

/-- The white and black successor addresses are those of the printed map. -/
theorem checkerboardDartNumber_face (a : Dart (Fin (mixed_publicCheckerboardExterior g).edges.length)) :
    (g.computedMap valid).faceRotation (g.checkerboardDartNumber valid a) =
      g.checkerboardDartNumber valid
        ((g.computedCheckerboardRows valid).rotation (reversePerm (Fin (mixed_publicCheckerboardExterior g).edges.length) a)) := by
  change (g.computedMap valid).rotation
    ((g.computedMap valid).pairing (g.checkerboardDartNumber valid a)) = _
  rw [g.checkerboardDartNumber_pairing valid, g.checkerboardDartNumber_rotation valid]

set_option maxHeartbeats 700000 in
/-- For a plane graph, the computed checkerboard rows have planar Euler measure zero. -/
theorem computedCheckerboardRows_planarEulerMeasure
    (plane : (g.toGraph valid).IsPlane) :
    (rotationSystem (g.computedCheckerboardRows valid)).planarEulerMeasure = 0 := by
  let map := g.computedMap valid
  let well : map.WellFormed := computedRotationMap_wellFormed (mixed_publicCheckerboardExterior g) (good g valid)
  let compare : (rotationSystem (g.computedCheckerboardRows valid)).Isomorphism
      (map.componentPermutationSystem well) :=
    { pointEquiv := g.checkerboardDartNumber valid
      left_commutes := fun a => (g.checkerboardDartNumber_rotation valid a).symm
      right_commutes := fun a => (g.checkerboardDartNumber_pairing valid a).symm }
  exact compare.planarEulerMeasure_eq.trans
    (map.componentPermutationSystem_planarEulerMeasure_zero well (g.computedMap_isPlanar valid plane))

end PlanarCounting.Statement.GraphCode

namespace PlanarCounting.Statement

open Set
open SymPlGH.Bridge.RotationWheel
open SymPlGH.Record
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.ParallelSource (blackFaceCopyDart outerDart)
open PlanarHom.PlanarityLRRealization (reversePerm)
open scoped Classical

variable (input : PlaneGraphInput) (valid : input.val.Valid)

abbrev PublicCheckerboardExterior.G := input.val
open PublicCheckerboardExterior
abbrev R_publicCheckerboardExterior := (G input).computedCheckerboardRows valid
abbrev B_publicCheckerboardExterior := (G input).computedTypedBlack valid

set_option maxHeartbeats 600000 in
/-- The supplied validity witness and the public parity program interpret
the same map. -/
theorem publicComputedCheckerboardBit_sound
    (even : SymPlGH.GHStatement.GraphCode.EvenDegree (G input) valid) :
    (∀ (a : Dart (Fin ((G input).toPlanarHomMixedCode).edges.length)),
      B_publicCheckerboardExterior input valid ((R_publicCheckerboardExterior input valid).rotation (reversePerm _ a)) = B_publicCheckerboardExterior input valid a) ∧
      ∀ (a : Dart (Fin ((G input).toPlanarHomMixedCode).edges.length)), B_publicCheckerboardExterior input valid (a.1, !a.2) =
          !(B_publicCheckerboardExterior input valid a) := by
  have success := publicFaceCheckerboardProgram_succeeds_of_even input
    (show SymPlGH.GHStatement.GraphCode.EvenDegree (G input) (Classical.choose input.property) from even)
  rw [publicFaceCheckerboardProgram_exact] at success
  have sound := computedCheckerboardBit_sound ((G input).computedMap valid) success
  constructor
  · intro a
    exact ((congrArg (computedCheckerboardBit ((G input).computedMap valid))
      ((G input).checkerboardDartNumber_face valid a)).symm).trans
        (sound.1 _)
  · intro a
    have distinct := sound.2 ((G input).checkerboardDartNumber valid a)
    rw [(G input).checkerboardDartNumber_pairing valid] at distinct
    change B_publicCheckerboardExterior input valid (a.1,!a.2) ≠ B_publicCheckerboardExterior input valid a at distinct
    cases h : B_publicCheckerboardExterior input valid (a.1,!a.2) <;> cases k : B_publicCheckerboardExterior input valid a <;> simp_all

end PlanarCounting.Statement
