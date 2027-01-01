module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfPrintedMatches
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityEulerBridge

/-!
# Plane certificate for a printed self equality erasure

The physical loop-erasure terminal and the literal survivor RawCode
have the same two permutations after the exact edge renumbering.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation


set_option maxHeartbeats 300000 in
/-- The self-erase code is plane when the terminal index is zero. -/
theorem rightEqualityPhysicalSelfEraseCode_isPlane_of_terminalZero
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (vertex : Fin base.left.length)
    (hleftCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hrightCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (hselected : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports)
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation)
    (hzero :
      (((rawPermutationSystem base rotation).contractNonloopEdge
        (rightEqualityFirstEdge base.edgeCount blockStart hbinary, false)
        (rightEqualityFirstEdge base.edgeCount blockStart hbinary, true)
        (by simp)).erasePairedEdge
        (rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary)
        (rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary)
        (by
          intro h
          have hv := congrArg (fun point : PairSurvivor
            (rightEqualityFirstEdge base.edgeCount blockStart hbinary, false)
            (rightEqualityFirstEdge base.edgeCount blockStart hbinary, true) =>
              point.val.2) h
          cases hv)).planarEulerMeasure = 0) :
    (rightEqualityPhysicalSelfEraseCode base blockStart hbinary
      selected).IsPlane := by
  let target := rightEqualityPhysicalSelfEraseCode
    base blockStart hbinary selected
  let system := rawPermutationSystem base rotation
  let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let far := rightEqualitySecondFalseSurvivor
    base.edgeCount blockStart hbinary
  let middle := rightEqualitySecondTrueSurvivor
    base.edgeCount blockStart hbinary
  let hd₀ : (first, false) ≠ (first, true) := by simp
  let hd₁ : far ≠ middle := by
    intro h
    have hv := congrArg (fun point : PairSurvivor
      (first, false) (first, true) => point.val.2) h
    cases hv
  let terminal := (system.contractNonloopEdge
    (first, false) (first, true) hd₀).erasePairedEdge
      far middle hd₁
  let E := rightEqualityTerminalDartEquiv
    base.edgeCount blockStart hbinary
  let printed := rightEqualitySelfErasurePrintedRotation
    base blockStart hbinary system
  have hmatches : RotationMatches target printed :=
    rightEqualitySelfErasurePrintedRotation_matches
      base blockStart hbinary selected vertex hleftCount
      hrightCount hword hselected hfirst hsecond rotation hrotation
  have hiso : (rawPermutationSystem target printed).Isomorphism
      terminal := by
    refine ⟨E, ?_, ?_⟩
    · intro dart
      change E (printed dart) = terminal.left (E dart)
      exact rightEqualityTransportPerm_apply E terminal.left dart
    · intro dart
      change E (dart.1, !dart.2) = terminal.right (E dart)
      exact rightEqualityTerminalDartEquiv_flip
        base blockStart hbinary dart
  have hprintedZero :
      (rawPermutationSystem target printed).planarEulerMeasure = 0 := by
    rw [hiso.planarEulerMeasure_eq]
    exact hzero
  have hmap : (toMapCode target printed).IsPlanar := by
    apply (rawEqualityContractionState_eulerMeasure_zero_iff_mapPlanar
      target printed).1
    exact (rawEqualityContractionState_eulerMeasure_eq_planarEulerMeasure
      target printed).trans hprintedZero
  have hleft : ∀ edge : Fin target.edgeCount,
      (sidePorts target.left).count edge = 1 :=
    rightEqualityPhysicalSelfEraseCode_leftIncidence base
      blockStart hbinary selected hleftCount
  have hright : ∀ edge : Fin target.edgeCount,
      (sidePorts target.right).count edge = 1 :=
    rightEqualityPhysicalSelfEraseCode_rightIncidence base
      blockStart hbinary selected hrightCount
      (rightEquality_selectedRightRow_filterMap_empty
        base blockStart hbinary selected hselected)
  exact (isPlane_iff_exists_mapIsPlanar_of_incidence target
    hleft hright).2 ⟨printed, hmatches, hmap⟩

end SymPlGH.Bridge
