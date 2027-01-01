module

public import SymPlGH.Problem.BooleanCSPIncidenceHolant
public import SymPlGH.Source.Map.MapMarkerLeafAttachment
public import SymPlGH.Bridge.Challenge.ChallengeVertex

/-!
# Public Boolean CSP incidence certificates

The semantic incidence construction is a genuine bipartite Holant.  This
module states the precise extra data needed to read it through a fixed
public palette and a plane `RawCode`: a wire numbering, exact left and
right row-product matches, and a marker-leaf reconstruction from a
supplied planar incidence embedding.  A physical code printer and a
fixed-palette realization of unbounded copy arities are not part of this file.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Source

variable {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (raw : RawCode)

/-- A fixed-palette public code represents the abstract Boolean
incidence Holant exactly when its numbered wires and both side products
match every edge assignment.  This resource does not assert that the
copy tensors belong to the palette or are effectively adjoinable. -/
structure BooleanCSPRawIncidenceMatch where
  wireEquiv : Fin raw.edgeCount ≃ BooleanIncidenceWire problem
  leftProduct : ∀ assignment : Fin raw.edgeCount → Fin 2,
    (raw.left.map (rowValue palette.left assignment)).prod =
      (booleanIncidenceHolant problem order).leftAssignmentWeight
        (fun wire => assignment (wireEquiv.symm wire))
  rightProduct : ∀ assignment : Fin raw.edgeCount → Fin 2,
    (raw.right.map (rowValue palette.right assignment)).prod =
      (booleanIncidenceHolant problem order).rightAssignmentWeight
        (fun wire => assignment (wireEquiv.symm wire))

/-- Exact public Holant equality under the two explicit per-shore row
matches.  Repeated occurrence ports and isolated variables are handled
by the semantic bipartite instance. -/
theorem BooleanCSPRawIncidenceMatch.holant_eq_partitionFunction
    (matchData : BooleanCSPRawIncidenceMatch
      problem order palette raw) :
    holant palette raw = problem.partitionFunction := by
  classical
  calc
    holant palette raw =
        ∑ assignment : Fin raw.edgeCount → Fin 2,
          (booleanIncidenceHolant problem order).assignmentWeight
            (fun wire => assignment (matchData.wireEquiv.symm wire)) := by
      unfold holant SymPlGH.Problem.Holant.BipartiteWeightedInstance.assignmentWeight
      apply Finset.sum_congr rfl
      intro assignment _
      rw [matchData.leftProduct, matchData.rightProduct]
    _ = (booleanIncidenceHolant problem order).partitionFunction := by
      unfold SymPlGH.Problem.Holant.BipartiteWeightedInstance.partitionFunction
      apply Fintype.sum_equiv
        (Equiv.arrowCongr matchData.wireEquiv (Equiv.refl (Fin 2)))
      intro assignment
      rfl
    _ = problem.partitionFunction :=
      booleanIncidenceHolant_partitionFunction problem order

/-- A public target code is reconstructed by one geometric marker step
per CSP variable from a supplied planar occurrence-incidence code.
The canonical map equality is witnessed by the indexed step trace; row
and palette matches remain separate. -/
structure BooleanCSPPlanarIncidenceMatch
    (base : RawCode) extends
    BooleanCSPRawIncidenceMatch problem order palette raw where
  baseRotation : Equiv.Perm (Dart base)
  baseRotationMatches : RotationMatches base baseRotation
  baseLeftIncidence :
    ∀ edge : Fin base.edgeCount, (sidePorts base.left).count edge = 1
  baseRightIncidence :
    ∀ edge : Fin base.edgeCount, (sidePorts base.right).count edge = 1
  baseMapPlane : (toMapCode base baseRotation).IsPlanar
  targetWellFormed : raw.WellFormed palette
  markerTrace :
    MapCode.MarkerLeafSteps (Fintype.card problem.Variable)
      (toMapCode base baseRotation)
      (toMapCode raw
        (canonicalRotation raw
          targetWellFormed.2.2.1 targetWellFormed.2.2.2))

/-- The reconstructed public code is planar and adds exactly one edge
for each variable marker. -/
theorem BooleanCSPPlanarIncidenceMatch.targetPlane_and_edgeCount
    (base : RawCode)
    (matchData : BooleanCSPPlanarIncidenceMatch
      problem order palette raw base) :
    raw.IsPlane ∧
      raw.edgeCount = base.edgeCount + Fintype.card problem.Variable := by
  let targetRotation := canonicalRotation raw
    matchData.targetWellFormed.2.2.1
    matchData.targetWellFormed.2.2.2
  have htarget : (toMapCode raw targetRotation).IsPlanar :=
    matchData.markerTrace.isPlanar matchData.baseMapPlane
  have hcount := matchData.markerTrace.dartCount
  change raw.edgeCount * 2 =
    base.edgeCount * 2 + 2 * Fintype.card problem.Variable at hcount
  constructor
  · exact (isPlane_iff_canonicalMapIsPlanar_of_wellFormed
      palette raw matchData.targetWellFormed).mpr htarget
  · omega

/-- The complete match certificate gives a plane public query and
its exact Boolean CSP value. -/
noncomputable def BooleanCSPPlanarIncidenceMatch.toPlaneInput
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (order : BooleanCopyPortOrder problem)
    (base raw : RawCode)
    (matchData : BooleanCSPPlanarIncidenceMatch
      problem order P.palette raw base) :
    PlaneInput P :=
  ⟨raw, matchData.targetWellFormed,
    (matchData.targetPlane_and_edgeCount
      problem order P.palette raw base).1⟩

/-- The planar Holant value of the plane input of a matched incidence certificate equals the
    partition function of the CSP. -/
theorem BooleanCSPPlanarIncidenceMatch.toPlaneInput_value
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (order : BooleanCopyPortOrder problem)
    (base raw : RawCode)
    (matchData : BooleanCSPPlanarIncidenceMatch
      problem order P.palette raw base) :
    holant P.palette
        (matchData.toPlaneInput P problem order base raw).val =
      problem.partitionFunction := by
  exact matchData.toBooleanCSPRawIncidenceMatch.holant_eq_partitionFunction
    problem order P.palette raw

end SymPlGH.Bridge
