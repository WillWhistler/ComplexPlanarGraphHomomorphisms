module

public import SymPlGH.Bridge.Challenge.ChallengeContourRowsRotation
public import SymPlGH.Source.Map.MapContourConsecutiveSplitPlanarity

/-!
# Raw planarity from one exact contour-row split

This bridge exposes the physical-row equations needed to apply the
source-independent map split theorem. The target raw code keeps the
same edge count and left rows, and changes only its right roster.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation

/-- A raw right-row update is planar when its complete ordered
contour roster is exactly one consecutive split of the old roster. -/
theorem rawRightConsecutiveSplit_isPlane_of_contourRows
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane)
    (rightRows : List (Row code.edgeCount))
    (hrightNew : ∀ edge : Fin code.edgeCount,
      (sidePorts rightRows).count edge = 1)
    (before after : List (List (Fin (code.edgeCount * 2))))
    (a b : Fin (code.edgeCount * 2))
    (first second : List (Fin (code.edgeCount * 2)))
    (hOld : mapContourRows code =
      before ++ (a :: first ++ b :: second) :: after)
    (hNew : mapContourRows ({code with right := rightRows} : RawCode) =
      before ++ (a :: first) :: (b :: second) :: after) :
    ({code with right := rightRows} : RawCode).IsPlane := by
  let targetCode : RawCode := {code with right := rightRows}
  let oldRot := canonicalRotation code hleft hright
  let newRot := canonicalRotation targetCode hleft hrightNew
  let oldMap := toMapCode code oldRot
  let newMap := toMapCode targetCode newRot
  have hOldPlanar : oldMap.IsPlanar :=
    (isPlane_iff_canonicalMapIsPlanar_of_incidence code hleft hright).mp hplane
  have hOldNodup :
      (before ++ (a :: first ++ b :: second) :: after).flatten.Nodup := by
    rw [← hOld]
    exact mapContourRows_nodup code hleft hright
  have hOldFull : ∀ dart : Fin (code.edgeCount * 2),
      dart ∈ (before ++ (a :: first ++ b :: second) :: after).flatten := by
    intro dart
    rw [← hOld]
    exact mapContourRows_full code hleft hright dart
  have hOldRot : oldMap.rotationPermutation hOldPlanar.1 =
      contourRowsRotation
        (before ++ (a :: first ++ b :: second) :: after) := by
    rw [← hOld]
    exact toMapCode_canonicalRotation_eq_mapContourRows code hleft hright
  have hSplit := oldMap.contourConsecutiveSplit_isPlanar
    hOldPlanar before after a b first second
    hOldNodup hOldFull hOldRot
  have hNewRot : newMap.rotationPermutation
      (toMapCode_wellFormed targetCode newRot) =
      contourRowsRotation
        (before ++ (a :: first) :: (b :: second) :: after) := by
    rw [← hNew]
    exact toMapCode_canonicalRotation_eq_mapContourRows
      targetCode hleft hrightNew
  have hMapEq : newMap =
      ({ oldMap with rotation := (contourRowsRotation
        (before ++ (a :: first) :: (b :: second) :: after)) } : MapCode) := by
    cases code with
    | mk edgeCount left right =>
        dsimp [newMap, oldMap, targetCode, toMapCode]
        congr 1
        funext dart
        have h := congrArg (fun perm : Equiv.Perm (Fin (edgeCount * 2)) =>
          perm dart) hNewRot
        dsimp [newMap, targetCode, toMapCode,
          MapCode.rotationPermutation] at h
        exact h
  have hTargetPlanar : newMap.IsPlanar := hMapEq ▸ hSplit
  exact (isPlane_iff_canonicalMapIsPlanar_of_incidence
    targetCode hleft hrightNew).mpr hTargetPlanar

end SymPlGH.Bridge
