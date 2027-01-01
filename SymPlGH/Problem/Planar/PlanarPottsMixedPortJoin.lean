module

public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerJoin
public import SymPlGH.Source.Map.MapVertexCornerJoinSameFacePlanar
public import SymPlGH.Source.Map.MapVertexCornerJoinDifferentComponents
/-!
# Port joins in a disconnected planar map

The connected `PlanarPottsInput` cannot describe an intermediate with
several host components.  This fixed-carrier input retains componentwise
planarity.  One join is certified either between components or on one face;
the colouring law is the same factor-one vertex-identification law in both
cases.  Connectivity is required only when converting the final stage back
to an official plane Potts input.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- A possibly disconnected componentwise planar map on a fixed dart set. -/
structure FixedPlanarPottsForestInput (darts : ℕ) where
  rotation : Fin darts → Fin darts
  pairing : Fin darts → Fin darts
  planar : ({ dartCount := darts, rotation, pairing } : MapCode).IsPlanar

namespace FixedPlanarPottsForestInput

/-- The map code of a forest input. -/
def toCode {darts : ℕ} (input : FixedPlanarPottsForestInput darts) : MapCode :=
  { dartCount := darts, rotation := input.rotation, pairing := input.pairing }

/-- The code of a fixed Potts forest input is well formed. -/
theorem wellFormed {darts : ℕ} (input : FixedPlanarPottsForestInput darts) :
    input.toCode.WellFormed := input.planar.1

/-- A connected nonempty final forest stage is an official plane input. -/
def toPlaneInput {darts : ℕ} (input : FixedPlanarPottsForestInput darts)
    (hconnected : input.toCode.Connected) (hpositive : 0 < darts) :
    PlanarPottsInput :=
  ⟨input.toCode,
    (input.toCode.isPlanar_iff_isPlane_of_connected hconnected hpositive).mp
      input.planar⟩

/-- The two local topological resources for a port join.  The first
alternative joins different components; the second splits one face while
joining distinct vertex cycles. -/
def JoinResource {darts : ℕ} (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts) : Prop :=
  (¬ (input.toCode.componentPermutationSystem input.wellFormed).Connected
      (input.rotation first) (input.rotation second)) ∨
    (¬ (input.toCode.rotationPermutation input.wellFormed).SameCycle
        first second ∧
      (input.toCode.facePermutation input.wellFormed).SameCycle
        (input.rotation first) (input.rotation second))

/-- One certified planar join on the unchanged dart carrier. -/
def join {darts : ℕ} (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts)
    (resource : input.JoinResource first second) :
    FixedPlanarPottsForestInput darts := by
  let code := input.toCode.joinVertexCorners first second
  have hplanar : code.IsPlanar := by
    rcases resource with hcomponents | ⟨hvertices, hface⟩
    · exact input.toCode.joinVertexCorners_isPlanar_of_not_connected
        input.planar first second hcomponents
    · exact input.toCode.joinVertexCorners_isPlanar_of_sameFace
        input.planar first second hvertices hface
  exact ⟨code.rotation, code.pairing, hplanar⟩

/-- Joining ports joins vertex corners of the code. -/
@[simp] theorem join_toCode {darts : ℕ}
    (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts)
    (resource : input.JoinResource first second) :
    (input.join first second resource).toCode =
      input.toCode.joinVertexCorners first second := rfl

end FixedPlanarPottsForestInput
end SymPlGH.Problem
