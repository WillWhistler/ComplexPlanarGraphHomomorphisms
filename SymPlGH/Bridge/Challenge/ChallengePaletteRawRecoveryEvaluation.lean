module

public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryIsomorphism
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryPlanarity
public import SymPlGH.Bridge.Challenge.ChallengePaletteCorolla
public import SymPlGH.Diagram.CodeCoefficientChange
public import SymPlGH.Statement.CoefficientChange

/-!
# Evaluation of a recovered closed RawCode

The recovered statement instance has the same Holant value as a closed
numeric code, up to one domain-size factor for each free circle. The
recovered code is also a certified planar input when the original code
has a palette and planarity certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- Evaluating a closed bipartite numeric code gives the Holant value of its
recovered raw code, multiplied by the free-circle factor. -/
theorem recoveredRawCode_evaluate
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    (code.denote hwell (closedPaletteSignature palette)).evaluate
        (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) =
      (d : K) ^ code.shape.circles *
        holant palette (recoverClosedRawCode code hwell hclosed hbipartite) := by
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
  let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
  let original := code.denote hwell (closedPaletteSignature palette)
  let recovered := (closedLabelledCode raw hleft hright).denote
    (closedShape_wellFormed raw hleft hright)
    (closedPaletteSignature palette)
  let boundaryAssignment : Fin code.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0 (Fin.cast hclosed boundary)
  have hfactor :=
    HalfEdge.evaluate_eq_circleFactor original boundaryAssignment
  have hiso :=
    (recoveredRawCodeIsomorphism palette code hwell hclosed
      hbipartite).evaluate_eq boundaryAssignment
  change original.withoutCircles.evaluate boundaryAssignment =
    recovered.evaluate
      (boundaryAssignment ∘
        (recoveredRawCodeIsomorphism palette code hwell hclosed
          hbipartite).boundaryEquiv) at hiso
  have harg :
      (boundaryAssignment ∘
          (recoveredRawCodeIsomorphism palette code hwell hclosed
            hbipartite).boundaryEquiv) =
        (fun boundary => Fin.elim0 boundary) := by
    funext boundary
    exact Fin.elim0 boundary
  have hiso' : original.withoutCircles.evaluate boundaryAssignment =
      recovered.evaluate Fin.elim0 := by
    calc
      original.withoutCircles.evaluate boundaryAssignment =
          recovered.evaluate
            (boundaryAssignment ∘
              (recoveredRawCodeIsomorphism palette code hwell hclosed
                hbipartite).boundaryEquiv) := hiso
      _ = recovered.evaluate Fin.elim0 := congrArg recovered.evaluate harg
  have hraw := closedLabelled_evaluate_eq_holant palette raw
    hleft hright
  change recovered.evaluate Fin.elim0 = holant palette raw at hraw
  calc
    original.evaluate boundaryAssignment =
        (d : K) ^ code.shape.circles *
          original.withoutCircles.evaluate boundaryAssignment := hfactor
    _ = (d : K) ^ code.shape.circles * holant palette raw := by
      rw [hiso', hraw]

/-- A closed, certified palette code produces a genuine statement input. -/
def PalettePlaneCode.recoveredPlaneInput
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode P.palette code)
    (hclosed : code.shape.boundaryCount = 0) : PlaneInput P :=
  ⟨recoverClosedRawCode code hcode.wellFormed hclosed
      hcode.colorConsistent.2,
    PalettePlaneCode.recoveredRawCode_wellFormed
      P.palette code hcode hclosed,
    PalettePlaneCode.recoveredRawCode_isPlane
      P.palette code hcode hclosed⟩

/-- The certified recovered input carries the same value equation. -/
theorem PalettePlaneCode.recoveredPlaneInput_evaluate
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode P.palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    (code.denote hcode.wellFormed
        (closedPaletteSignature P.palette)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) =
      (d : P.K) ^ code.shape.circles *
        holant P.palette
          (hcode.recoveredPlaneInput P code hclosed).val := by
  exact recoveredRawCode_evaluate P.palette code hcode.wellFormed
    hclosed hcode.colorConsistent.2

end SymPlGH.Bridge
