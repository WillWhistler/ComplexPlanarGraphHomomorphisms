module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationComparison
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerTargetPairing
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRotationCheckProgram

/-!
# Exact marker-surgery map of the direct Boolean CSP target

Under the copy-port order induced by a supplied planar incidence
embedding, the target's complete canonical map is the counted marker
leaf schedule. Both physical dart sides and the pairing table agree,
including isolated variables and repeated scope occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- The physical target's canonical rotation table is exactly the
scheduled marker-leaf rotation table in the induced copy-port order. -/
theorem BooleanCSPPlanarIncidenceInput.physicalTargetRotation_eq_markerSchedule
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (embedding.numbering.copyPortOrder problem) palette) :
    let numbering := embedding.numbering
    let target := numbering.physicalTargetMap problem
      (numbering.copyPortOrder problem) palette resource
    let base := toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))
    let built := (numbering.markerSchedule problem).build
      (Fintype.card problem.Variable) base
    (markerMapNumericTables target).1 =
      (markerMapNumericTables built).1 := by
  let numbering := embedding.numbering
  let target := numbering.physicalTargetMap problem
    (numbering.copyPortOrder problem) palette resource
  let base := toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))
  let built := (numbering.markerSchedule problem).build
    (Fintype.card problem.Variable) base
  let count := Fintype.card (BooleanOccurrencePort problem) +
    Fintype.card problem.Variable
  have htargetCount : target.dartCount = count * 2 := rfl
  have hbuiltCount : built.dartCount = count * 2 := by
    rw [MapCode.MarkerLeafSchedule.build_dartCount]
    change Fintype.card (BooleanOccurrencePort problem) * 2 +
      2 * Fintype.card problem.Variable = count * 2
    dsimp only [count]
    omega
  have htargetLength : (markerMapNumericTables target).1.length =
      count * 2 := by simpa [markerMapNumericTables] using htargetCount
  have hbuiltLength : (markerMapNumericTables built).1.length =
      count * 2 := by simpa [markerMapNumericTables] using hbuiltCount
  change (markerMapNumericTables target).1 =
    (markerMapNumericTables built).1
  apply List.ext_getElem
  · omega
  · intro index htargetIndex hbuiltIndex
    let edge : Fin count := ⟨index / 2, by omega⟩
    by_cases heven : index % 2 = 0
    · have hnumeric : index = 2 * edge.val := by
        dsimp only [edge]
        omega
      have hvalue := embedding.markerLeftRotation_all_eq problem
        palette resource edge
      change ((markerMapNumericTables target).1)[2 * edge.val]? =
        ((markerMapNumericTables built).1)[2 * edge.val]? at hvalue
      rw [← hnumeric] at hvalue
      rw [List.getElem?_eq_getElem htargetIndex,
        List.getElem?_eq_getElem hbuiltIndex] at hvalue
      exact Option.some.inj hvalue
    · have hnumeric : index = 2 * edge.val + 1 := by
        dsimp only [edge]
        omega
      have hvalue := embedding.markerRightRotation_all_eq problem
        (numbering.copyPortOrder problem) palette resource edge
      change ((markerMapNumericTables target).1)[2 * edge.val + 1]? =
        ((markerMapNumericTables built).1)[2 * edge.val + 1]? at hvalue
      rw [← hnumeric] at hvalue
      rw [List.getElem?_eq_getElem htargetIndex,
        List.getElem?_eq_getElem hbuiltIndex] at hvalue
      exact Option.some.inj hvalue

/-- The direct numbered target map is literally the marker-leaf
surgery map; no target-map equality is supplied as a resource. -/
theorem BooleanCSPPlanarIncidenceInput.physicalTargetMap_eq_markerSchedule_induced
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (embedding.numbering.copyPortOrder problem) palette) :
    embedding.numbering.physicalTargetMap problem
        (embedding.numbering.copyPortOrder problem) palette resource =
      (embedding.numbering.markerSchedule problem).build
        (Fintype.card problem.Variable)
        (toMapCode (embedding.numbering.rawCode problem)
          (canonicalRotation (embedding.numbering.rawCode problem)
            (embedding.numbering.leftIncidence problem)
            (embedding.numbering.rightIncidence problem))) := by
  exact (embedding.numbering.physicalTargetMap_eq_markerSchedule_iff_rotation
    problem (embedding.numbering.copyPortOrder problem) palette resource).2
      (embedding.physicalTargetRotation_eq_markerSchedule
        problem palette resource)

end SymPlGH.Bridge
