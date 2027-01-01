module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafLeftRotation

/-!
# Planarity from the selected-leaf left rotation

The right rotation and edge pairing are already fixed by the explicit
incidence code. Once the even-dart rotation is identified with the
physical leaf schedule, complete map equality and planarity follow.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP

/-- Equality of even-dart successors is the remaining geometric
obligation for the selected-leaf code. -/
def CaiFuMixedSelectedLeafLeftRotationMatches
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).right).count
        edge = 1) : Prop :=
  ∀ edge : Fin (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
    (markerMapNumericTables
      (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight)).1[2 * edge.val]? =
    (markerMapNumericTables
      (((caiFuSelectedLeafSchedule base (caiFuMixedSelectedLeafSites code base exceptionalLabel))).build
        (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val]?

/-- The conditional even-dart proof and the established right-dart
proof yield equality of the whole numeric rotation table. -/
theorem caiFuMixedSelectedLeaf_rotationMatches_of_left
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).right).count
        edge = 1)
    (hleftRotation : CaiFuMixedSelectedLeafLeftRotationMatches code base exceptionalLabel
      hleft hright htargetLeft htargetRight) :
    (markerMapNumericTables
      (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight)).1 =
    (markerMapNumericTables
      (((caiFuSelectedLeafSchedule base (caiFuMixedSelectedLeafSites code base exceptionalLabel))).build
        (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
        (caiFuCor76BaseMap base hleft hright))).1 := by
  apply List.ext_getElem
  · simpa only [markerMapNumericTables, List.length_ofFn] using
      caiFuMixedSelectedLeafTargetMap_dartCount
        code base exceptionalLabel hleft hright htargetLeft htargetRight
  · intro index htargetIndex hbuiltIndex
    have hbound : index <
        (base.edgeCount +
          (caiFuMixedSelectedLeafSites code base exceptionalLabel).length) * 2 := by
      simpa [markerMapNumericTables,
        caiFuMixedSelectedLeafTargetMap,
        caiFuMixedSelectedLeafCode] using htargetIndex
    let edge : Fin (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount :=
      ⟨index / 2, by
        change index / 2 < base.edgeCount +
          (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
        omega⟩
    have hopt :
        (markerMapNumericTables
          (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
            htargetLeft htargetRight)).1[index]? =
        (markerMapNumericTables
          (((caiFuSelectedLeafSchedule base (caiFuMixedSelectedLeafSites code base exceptionalLabel))).build
            (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
            (caiFuCor76BaseMap base hleft hright))).1[index]? := by
      by_cases heven : index % 2 = 0
      · have hindex : index = 2 * edge.val := by
          dsimp [edge]
          omega
        rw [hindex]
        exact hleftRotation edge
      · have hindex : index = 2 * edge.val + 1 := by
          dsimp [edge]
          omega
        rw [hindex]
        exact caiFuMixedSelectedLeafRightRotation_all
          code base exceptionalLabel hleft hright hplane
          htargetLeft htargetRight edge
    rw [List.getElem?_eq_getElem htargetIndex,
      List.getElem?_eq_getElem hbuiltIndex] at hopt
    exact Option.some.inj hopt

/-- Matching the left table gives literal equality with the
certified physical leaf-surgery map. -/
theorem caiFuMixedSelectedLeaf_canonicalMap_eq_schedule_of_left
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).right).count
        edge = 1)
    (hleftRotation : CaiFuMixedSelectedLeafLeftRotationMatches code base exceptionalLabel
      hleft hright htargetLeft htargetRight) :
    caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight =
      ((caiFuSelectedLeafSchedule base (caiFuMixedSelectedLeafSites code base exceptionalLabel))).build
        (caiFuMixedSelectedLeafSites code base exceptionalLabel).length
        (caiFuCor76BaseMap base hleft hright) := by
  apply mapCode_eq_of_markerMapNumericTables
  · exact caiFuMixedSelectedLeafTargetMap_dartCount
      code base exceptionalLabel hleft hright htargetLeft htargetRight
  · apply Prod.ext
    · exact caiFuMixedSelectedLeaf_rotationMatches_of_left
        code base exceptionalLabel hleft hright hplane
        htargetLeft htargetRight hleftRotation
    · exact caiFuMixedSelectedLeafTargetMap_pairingMatches
        code base exceptionalLabel hleft hright htargetLeft htargetRight

/-- The explicit incidence code is planar as soon as its left rotation
is identified with the already planar physical surgery. -/
theorem caiFuMixedSelectedLeafCode_isPlane_of_left
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base exceptionalLabel).right).count
        edge = 1)
    (hleftRotation : CaiFuMixedSelectedLeafLeftRotationMatches code base exceptionalLabel
      hleft hright htargetLeft htargetRight) :
    (caiFuMixedSelectedLeafCode code base exceptionalLabel).IsPlane := by
  apply (isPlane_iff_canonicalMapIsPlanar_of_incidence
    (caiFuMixedSelectedLeafCode code base exceptionalLabel)
    htargetLeft htargetRight).mpr
  rw [show toMapCode (caiFuMixedSelectedLeafCode code base exceptionalLabel)
      (canonicalRotation (caiFuMixedSelectedLeafCode code base exceptionalLabel)
        htargetLeft htargetRight) =
        caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
          htargetLeft htargetRight from rfl]
  rw [caiFuMixedSelectedLeaf_canonicalMap_eq_schedule_of_left
    code base exceptionalLabel hleft hright hplane
    htargetLeft htargetRight hleftRotation]
  exact caiFuSelectedLeafSchedule_builtIsPlanar
    base (caiFuMixedSelectedLeafSites code base exceptionalLabel)
    (caiFuCor76BaseMap base hleft hright)
    ((isPlane_iff_canonicalMapIsPlanar_of_incidence
      base hleft hright).mp hplane)


end SymPlGH.Bridge
