module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackFaceCorners
public import SymPlGH.Source.Permutation.PermutationSelectedReturn
public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves
public import SymPlGH.Source.Map.MapFaceSpokeExpansion

/-!
# Face successor on the contracted chart carrier

At a chart midpoint the white spoke is omitted. A black corner
still has its four original track flags. A white face advances
along both halves of one original edge before crossing the
next original vertex corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.PlanarityLRRealization

variable {code : MapCode} {well : code.WellFormed}
variable (C : (code.componentPermutationSystem well).CheckerboardColouring)

abbrev CheckerboardChartFaceTurn.face := code.rotationPermutation well * code.pairingPermutation well
open CheckerboardChartFaceTurn

/-- Keep both primal half-edges and the black dual spoke of each chart. -/
def CheckerboardChartDartKept : code.CheckerboardTrackDart → Prop
  | (.inl _,_) => True
  | (.inr d,_) => C.faceColour d = true

/-- The darts of the original track graph kept in the contracted chart carrier. -/
abbrev CheckerboardChartDart := {a : code.CheckerboardTrackDart // CheckerboardChartDartKept C a}

/-- The chart dart of the vertex track dart of a map dart. -/
abbrev checkerboardChartVertexDart (d : Fin code.dartCount) : CheckerboardChartDart C :=
  ⟨checkerboardTrackVertexDart d,True.intro⟩

/-- The chart dart of the primal track dart of a map dart. -/
abbrev checkerboardChartPrimalDart (d : Fin code.dartCount) : CheckerboardChartDart C :=
  ⟨checkerboardTrackPrimalDart d,True.intro⟩

/-- The chart dart of the dual track dart of a dart on a black face. -/
abbrev checkerboardChartDualDart (d : FaceDartOfColour C.faceColour true) : CheckerboardChartDart C :=
  ⟨checkerboardTrackDualDart d.val,d.property⟩

/-- The chart dart of the face track dart of a dart on a black face. -/
abbrev checkerboardChartFaceDart (d : FaceDartOfColour C.faceColour true) : CheckerboardChartDart C :=
  ⟨checkerboardTrackFaceDart d.val,d.property⟩

abbrev oldRotate := (checkerboardTrackRows well).rotation

/-- First-return vertex rotation after removing the white spokes. -/
def checkerboardChartRotation : Perm (CheckerboardChartDart C) :=
  selectedReturn (oldRotate (well := well)) (CheckerboardChartDartKept C)

/-- Retained paired flags are literal opposites on the same track. -/
def checkerboardChartPair : Perm (CheckerboardChartDart C) :=
  (reversePerm code.CheckerboardTrack).subtypePerm (fun a => by
    rcases a with ⟨d,b⟩
    rcases d with d | d <;> exact Iff.rfl)

/-- The face successor on chart darts: the chart rotation after the chart pairing. -/
abbrev checkerboardChartFaceTurn :=
  checkerboardChartRotation C * checkerboardChartPair C

private theorem selectedReturn_after_one {A : Type} [Fintype A] [DecidableEq A]
    (rotate : Perm A) (keep : A → Prop) (a : {d // keep d})
    (erased : ¬keep (rotate a.val)) (retained : keep (rotate (rotate a.val))) :
    (selectedReturn rotate keep a).val = rotate (rotate a.val) := by
  obtain ⟨n,positive,read,earliest⟩ := selectedReturn_firstReturn rotate keep a
  have notOne : n ≠ 1 := by
    intro one
    rw [one,pow_one] at read
    exact erased (read.symm ▸ (selectedReturn rotate keep a).property)
  have atMost : n ≤ 2 := by
    by_contra! longer
    exact earliest 2 (by decide) longer ⟨rotate (rotate a.val),retained⟩ (by simp [pow_two])
  have two : n = 2 := by omega
  simpa only [two,pow_two,Equiv.Perm.mul_apply] using read.symm

private theorem faceTurn_next (a : CheckerboardChartDart C)
    (kept : CheckerboardChartDartKept C (checkerboardTrackFaceTurn well a.val)) :
    (checkerboardChartFaceTurn C a).val = checkerboardTrackFaceTurn well a.val :=
  selectedReturn_at_nextKept (oldRotate (well := well)) (CheckerboardChartDartKept C) (checkerboardChartPair C a) kept

/-- A black vertex-side flag enters its actual host spoke. -/
theorem checkerboardChartFaceTurn_vertex_black (d : FaceDartOfColour C.faceColour true) :
    checkerboardChartFaceTurn C (checkerboardChartVertexDart C d.val) =
      checkerboardChartDualDart C d := by
  apply Subtype.ext
  have full : checkerboardTrackFaceTurn well (checkerboardTrackVertexDart d.val) =
      checkerboardTrackDualDart d.val := checkerboardTrackRotation_primal well d.val
  have kept : CheckerboardChartDartKept C (checkerboardTrackFaceTurn well (checkerboardTrackVertexDart d.val)) := by
    rw [full]
    exact d.property
  exact (faceTurn_next C _ kept).trans full

/-- A white vertex-side flag skips the omitted white spoke. -/
theorem checkerboardChartFaceTurn_vertex_white (d : FaceDartOfColour C.faceColour false) :
    checkerboardChartFaceTurn C (checkerboardChartVertexDart C d.val) =
      checkerboardChartPrimalDart C (code.pairing d.val) := by
  apply Subtype.ext
  have first := checkerboardTrackRotation_primal well d.val
  have second := checkerboardTrackRotation_dual well d.val
  have erased : ¬CheckerboardChartDartKept C ((oldRotate (well := well)) (checkerboardTrackPrimalDart d.val)) := by
    rw [first]
    simp only [CheckerboardChartDartKept,d.property,Bool.false_eq_true,not_false_eq_true]
  have kept : CheckerboardChartDartKept C ((oldRotate (well := well)) ((oldRotate (well := well)) (checkerboardTrackPrimalDart d.val))) := by
    rw [first,second]
    exact True.intro
  change (selectedReturn (oldRotate (well := well)) (CheckerboardChartDartKept C)
    (checkerboardChartPrimalDart C d.val)).val = _
  refine (selectedReturn_after_one _ _ _ erased kept).trans ?_
  rw [first,second]

theorem previousFace_black (d : FaceDartOfColour C.faceColour true) :
    C.faceColour ((face (well := well)).symm d.val) = true := by
  have before := C.colourAtFace ((face (well := well)).symm d.val)
  change C.faceColour (face (well := well) ((face (well := well)).symm d.val)) =
    C.faceColour ((face (well := well)).symm d.val) at before
  rw [Equiv.apply_symm_apply] at before
  exact before.symm.trans d.property

/-- The face centre reads the preceding original edge-side. -/
theorem checkerboardChartFaceTurn_dual (d : FaceDartOfColour C.faceColour true) :
    checkerboardChartFaceTurn C (checkerboardChartDualDart C d) =
      checkerboardChartFaceDart C ⟨(face (well := well)).symm d.val,previousFace_black C d⟩ := by
  apply Subtype.ext
  have full : checkerboardTrackFaceTurn well (checkerboardTrackDualDart d.val) =
      checkerboardTrackFaceDart ((face (well := well)).symm d.val) := checkerboardTrackRotation_face well _
  have kept : CheckerboardChartDartKept C (checkerboardTrackFaceTurn well (checkerboardTrackDualDart d.val)) := by
    rw [full]
    exact previousFace_black C d
  exact (faceTurn_next C _ kept).trans full

/-- The chart face turn sends a face dart to the primal dart of its mate. -/
theorem checkerboardChartFaceTurn_centre (d : FaceDartOfColour C.faceColour true) :
    checkerboardChartFaceTurn C (checkerboardChartFaceDart C d) =
      checkerboardChartPrimalDart C (code.pairing d.val) := by
  apply Subtype.ext
  have full : checkerboardTrackFaceTurn well (checkerboardTrackFaceDart d.val) =
      checkerboardTrackPrimalDart (code.pairing d.val) := checkerboardTrackRotation_dual well _
  have kept : CheckerboardChartDartKept C (checkerboardTrackFaceTurn well (checkerboardTrackFaceDart d.val)) := by
    rw [full]
    exact True.intro
  exact (faceTurn_next C _ kept).trans full

/-- The chart face turn sends a primal dart to the vertex dart of its rotation. -/
theorem checkerboardChartFaceTurn_primal (d : Fin code.dartCount) :
    checkerboardChartFaceTurn C (checkerboardChartPrimalDart C d) =
      checkerboardChartVertexDart C (code.rotation d) := by
  apply Subtype.ext
  have full : checkerboardTrackFaceTurn well (checkerboardTrackPrimalDart d) =
      checkerboardTrackVertexDart (code.rotation d) := checkerboardTrackRotation_vertex well _
  have kept : CheckerboardChartDartKept C (checkerboardTrackFaceTurn well (checkerboardTrackPrimalDart d)) := by
    rw [full]
    exact True.intro
  exact (faceTurn_next C _ kept).trans full

end SymPlGH.Source.MapCode
