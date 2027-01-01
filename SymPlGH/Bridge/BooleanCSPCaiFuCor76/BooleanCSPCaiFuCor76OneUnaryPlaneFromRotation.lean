module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryRightRotation

/-!
# Planarity from the repeated-leaf left rotation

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
obligation for the repeated-leaf code. -/
def CaiFuCor76OneUnaryLeftRotationMatches
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1) : Prop :=
  ∀ edge : Fin (caiFuCor76OneUnaryLeafCode code base).edgeCount,
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[2 * edge.val]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val]?

/-- The conditional even-dart proof and the established right-dart
proof yield equality of the whole numeric rotation table. -/
theorem caiFuCor76OneUnary_rotationMatches_of_left
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (hleftRotation : CaiFuCor76OneUnaryLeftRotationMatches code base
      hleft hright htargetLeft htargetRight) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1 =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1 := by
  apply List.ext_getElem
  · simpa only [markerMapNumericTables, List.length_ofFn] using
      caiFuCor76OneUnaryTargetMap_dartCount
        code base hleft hright htargetLeft htargetRight
  · intro index htargetIndex hbuiltIndex
    have hbound : index <
        (base.edgeCount +
          (caiFuCor76OneUnaryLeafSites code base).length) * 2 := by
      simpa [markerMapNumericTables,
        caiFuCor76OneUnaryTargetMap,
        caiFuCor76OneUnaryLeafCode] using htargetIndex
    let edge : Fin (caiFuCor76OneUnaryLeafCode code base).edgeCount :=
      ⟨index / 2, by
        change index / 2 < base.edgeCount +
          (caiFuCor76OneUnaryLeafSites code base).length
        omega⟩
    have hopt :
        (markerMapNumericTables
          (caiFuCor76OneUnaryTargetMap code base
            htargetLeft htargetRight)).1[index]? =
        (markerMapNumericTables
          ((caiFuCor76OneUnaryLeafSchedule code base).build
            (caiFuCor76OneUnaryLeafSites code base).length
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
        exact caiFuCor76OneUnaryRightRotation_all
          code base hleft hright hplane
          htargetLeft htargetRight edge
    rw [List.getElem?_eq_getElem htargetIndex,
      List.getElem?_eq_getElem hbuiltIndex] at hopt
    exact Option.some.inj hopt

/-- Matching the left table gives literal equality with the
certified physical leaf-surgery map. -/
theorem caiFuCor76OneUnary_canonicalMap_eq_schedule_of_left
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (hleftRotation : CaiFuCor76OneUnaryLeftRotationMatches code base
      hleft hright htargetLeft htargetRight) :
    caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight =
      (caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright) := by
  apply mapCode_eq_of_markerMapNumericTables
  · exact caiFuCor76OneUnaryTargetMap_dartCount
      code base hleft hright htargetLeft htargetRight
  · apply Prod.ext
    · exact caiFuCor76OneUnary_rotationMatches_of_left
        code base hleft hright hplane
        htargetLeft htargetRight hleftRotation
    · exact caiFuCor76OneUnaryTargetMap_pairingMatches
        code base hleft hright htargetLeft htargetRight

/-- The explicit incidence code is planar as soon as its left rotation
is identified with the already planar physical surgery. -/
theorem caiFuCor76OneUnaryLeafCode_isPlane_of_left
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (hleftRotation : CaiFuCor76OneUnaryLeftRotationMatches code base
      hleft hright htargetLeft htargetRight) :
    (caiFuCor76OneUnaryLeafCode code base).IsPlane := by
  apply (isPlane_iff_canonicalMapIsPlanar_of_incidence
    (caiFuCor76OneUnaryLeafCode code base)
    htargetLeft htargetRight).mpr
  rw [show toMapCode (caiFuCor76OneUnaryLeafCode code base)
      (canonicalRotation (caiFuCor76OneUnaryLeafCode code base)
        htargetLeft htargetRight) =
        caiFuCor76OneUnaryTargetMap code base
          htargetLeft htargetRight from rfl]
  rw [caiFuCor76OneUnary_canonicalMap_eq_schedule_of_left
    code base hleft hright hplane
    htargetLeft htargetRight hleftRotation]
  exact caiFuCor76OneUnaryLeafSchedule_builtIsPlanar
    code base hleft hright hplane

end SymPlGH.Bridge
