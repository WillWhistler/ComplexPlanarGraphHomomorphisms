module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandEvenRotation
public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane

/-!
# Planarity of the printed signed-NAND CSP incidence code

The source-paid RawCode has exactly the rotation and crossing tables
of a planar binary LR subdivision followed by the physical unary-leaf
schedule. The equality is literal in its public right-major scope IDs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open PlanarHom.Complexity

/-- Both complete numeric rotation tables agree, with old and new
even and odd darts covered in the same public numbering. -/
theorem caiFuSignedNandCandidateMap_rotation_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1 =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1 := by
  let g := input.val
  let base := binaryLRComputedIncidenceMap g input.property.1
  let schedule := caiFuSignedNandUnaryLeafSchedule g input.property.1
  have hcount :=
    caiFuSignedNandCandidateMap_dartCount_eq_binarySchedule input
  have hbuilt :
      (schedule.build g.unaries.length base).dartCount =
        2 * (2 * g.edges.length + g.unaries.length) := by
    rw [schedule.build_dartCount]
    rw [binaryLRComputedIncidenceMap_dartCount]
    omega
  have htarget :
      (caiFuSignedNandCandidateMap input).dartCount =
        2 * (2 * g.edges.length + g.unaries.length) := by
    exact hcount.trans hbuilt
  apply List.ext_getElem
  · simpa only [markerMapNumericTables, List.length_ofFn]
      using hcount
  · intro dart htargetDart hscheduleDart
    have hbound : dart <
        2 * (2 * g.edges.length + g.unaries.length) := by
      simpa only [markerMapNumericTables,
        List.length_ofFn, htarget] using htargetDart
    let edge : Fin (2 * g.edges.length +
      g.unaries.length) := ⟨dart / 2, by omega⟩
    have hopt :
        (markerMapNumericTables
          (caiFuSignedNandCandidateMap input)).1[dart]? =
        (markerMapNumericTables
          (schedule.build g.unaries.length base)).1[dart]? := by
      by_cases heven : dart % 2 = 0
      · have hdart : dart = 2 * edge.val := by
          dsimp [edge]
          omega
        rw [hdart]
        exact caiFuSignedNandCandidateMap_evenRotation_eq_schedule
          palette input edge
      · have hdart : dart = 2 * edge.val + 1 := by
          dsimp [edge]
          omega
        rw [hdart]
        exact caiFuSignedNandCandidateMap_oddRotation_eq_binarySchedule
          palette input edge
    rw [List.getElem?_eq_getElem htargetDart,
      List.getElem?_eq_getElem hscheduleDart] at hopt
    exact Option.some.inj hopt

/-- The complete printed incidence map is literally the certified
binary LR subdivision with all source unary leaves inserted. -/
theorem caiFuSignedNandCandidateMap_eq_planarSchedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    caiFuSignedNandCandidateMap input =
      (caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1) := by
  apply mapCode_eq_of_markerMapNumericTables
  · exact caiFuSignedNandCandidateMap_dartCount_eq_binarySchedule
      input
  · apply Prod.ext
    · exact caiFuSignedNandCandidateMap_rotation_eq_schedule
        palette input
    · exact caiFuSignedNandCandidateMap_pairing_eq_binarySchedule
        input

/-- The accepted map of the exact public right-major RawCode is
planar, by literal equality with the certified physical schedule. -/
theorem caiFuSignedNandCandidateMap_isPlanar
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateMap input).IsPlanar := by
  rw [caiFuSignedNandCandidateMap_eq_planarSchedule
    palette input]
  exact caiFuSignedNandUnaryLeafSchedule_isPlanar
    input.val input.property.1
    (binaryLRComputedIncidenceMap
      input.val input.property.1)
    (binaryLRComputedIncidenceMap_isPlanar
      input.val input.property)

/-- The physical public incidence `RawCode` printed by the standard
TM2 has its own plane Euler certificate. -/
theorem caiFuSignedNandCandidateRawCode_isPlane
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCode palette input).IsPlane := by
  let raw := caiFuSignedNandCandidateRawCode palette input
  let hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_leftIncidence palette input
  let hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_rightIncidence palette input
  apply (isPlane_iff_canonicalMapIsPlanar_of_incidence
    raw hleft hright).mpr
  rw [← caiFuSignedNandCandidateMap_eq_canonical
    palette input hleft hright]
  exact caiFuSignedNandCandidateMap_isPlanar palette input

end SymPlGH.Bridge
