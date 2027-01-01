module

public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import SymPlGH.Source.Map.MapFaceDualCode
public import SymPlGH.Source.Map.MapFaceCycleIterate
public import SymPlGH.Source.FiniteRelationRootedParentRank
public import SymPlGH.Core.Finite.FiniteGroupRootedGauge

/-!
# A rooted crossing tree on numeric map faces

In a connected finite map, crossing paired darts connects its face
orbits. A rank-decreasing parent certificate therefore selects one
oriented paired dart from a parent face to each nonroot face. The
construction uses the executable numeric face identifiers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical

/-- The face lying before an oriented dart. -/
def numericFaceBefore (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : NumericFace code :=
  numericFaceOfDart code hwell dart

/-- The face lying after an oriented dart. -/
def numericFaceAfter (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : NumericFace code :=
  numericFaceOfDart code hwell (code.pairing dart)

/-- The face after the paired dart is the face before the dart. -/
@[simp] theorem numericFaceAfter_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    numericFaceAfter code hwell (code.pairing dart) =
      numericFaceBefore code hwell dart := by
  simp only [numericFaceAfter, numericFaceBefore,
    hwell.2.1 dart]

/-- One paired edge, oriented from its first numeric face to its
second numeric face. -/
def NumericFaceCrossing (code : MapCode) (hwell : code.WellFormed)
    (first second : NumericFace code) : Prop :=
  ∃ dart : Fin code.dartCount,
    numericFaceBefore code hwell dart = first ∧
      numericFaceAfter code hwell dart = second

/-- Face crossing is symmetric. -/
theorem numericFaceCrossing_symmetric
    (code : MapCode) (hwell : code.WellFormed)
    {first second : NumericFace code}
    (hcross : NumericFaceCrossing code hwell first second) :
    NumericFaceCrossing code hwell second first := by
  obtain ⟨dart, hfirst, hsecond⟩ := hcross
  refine ⟨code.pairing dart, ?_, ?_⟩
  · exact hsecond
  · simpa only [numericFaceAfter, numericFaceBefore,
      hwell.2.1 dart] using hfirst

/-- The face before a dart is unchanged by the face rotation. -/
theorem numericFaceBefore_faceRotation
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    numericFaceBefore code hwell (code.faceRotation dart) =
      numericFaceBefore code hwell dart := by
  apply Subtype.ext
  apply (mapFaceId_eq_iff_faceOrbit_eq code hwell _ _).mpr
  exact Quotient.sound
    (code.sameFace_of_faceRotation_iterate hwell 1
      dart (code.faceRotation dart)
      (by simp)).symm

/-- Every face-and-edge walk on darts projects to a crossing walk
on numeric faces; following a face successor leaves the face fixed. -/
theorem numericFaceCrossing_of_faceDualWalk
    (code : MapCode) (hwell : code.WellFormed)
    {first second : Fin code.dartCount}
    (hwalk : Relation.EqvGen code.FaceDualStep first second) :
    Relation.EqvGen (NumericFaceCrossing code hwell)
      (numericFaceBefore code hwell first)
      (numericFaceBefore code hwell second) := by
  induction hwalk with
  | rel source target hstep =>
      rcases hstep with hface | hpair
      · subst target
        rw [numericFaceBefore_faceRotation]
        exact Relation.EqvGen.refl _
      · subst target
        exact Relation.EqvGen.rel _ _
          ⟨source, rfl, rfl⟩
  | refl point => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- The face before the identifier dart of a face is that face. -/
theorem numericFaceBefore_identifier
    (code : MapCode) (hwell : code.WellFormed)
    (face : NumericFace code) :
    numericFaceBefore code hwell face.val = face := by
  apply Subtype.ext
  exact face.property

/-- Crossing paired darts connects all faces of a connected map.
Planarity is not needed for this connectivity statement. -/
theorem numericFaceCrossing_connected
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (first second : NumericFace code) :
    Relation.EqvGen (NumericFaceCrossing code hwell)
      first second := by
  have hdual : code.faceDualCode.Connected :=
    (code.faceDualCode_connected_iff hwell).mpr hconnected
  have hwalk : Relation.EqvGen code.FaceDualStep
      first.val second.val :=
    (code.faceDualCode_reachableFrom_iff hwell
      first.val second.val).mp
        (hdual first.val second.val)
  have hlift := numericFaceCrossing_of_faceDualWalk
    code hwell hwalk
  simpa only [numericFaceBefore_identifier] using hlift

end SymPlGH.Bridge
