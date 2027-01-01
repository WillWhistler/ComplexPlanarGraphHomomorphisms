module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctJoinedStepCore

/-!
# Unchanged variable rows after distinct right equality fusion

Every variable row other than the two endpoints avoids both selected
edges. Its printed cyclic successor is the two-contraction terminal
successor under the canonical edge renumbering.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation

set_option maxHeartbeats 3000000 in
/-- On a left row other than the two rows holding the merged edges, the printed rotation sends each
    port of the surviving row to the next port of that row. -/
theorem rightEqualityTwoNonloopPrintedRotation_otherLeft
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (first second other : Fin base.left.length)
    (hotherFirst : other ≠ first) (hotherSecond : other ≠ second)
    (hcount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get first).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get second).ports)
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation) :
    let old := base.left.get other
    let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary old
    ∀ port : Fin new.ports.length,
      rightEqualityTwoNonloopPrintedRotation base blockStart hbinary
          (rawPermutationSystem base rotation)
          (new.ports.get port, false) =
        (new.nextPort port, false) := by
  dsimp only
  let old := base.left.get other
  let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary old
  have hports : ∀ edge ∈ old.ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1 := by
    intro edge hedge
    exact rightEqualityOtherLeftRow_noSelected base blockStart hbinary
      first second other hotherFirst hotherSecond hcount hfirst hsecond
      edge hedge
  have hlen : new.ports.length = old.ports.length := by
    have hword := rightEqualitySurvivingPorts_val_of_noSelected
      base.edgeCount blockStart hbinary old.ports hports
    have h := congrArg List.length hword
    simpa [new, rightEqualitySurvivingRow] using h
  intro port
  let oldPort : Fin old.ports.length := Fin.cast hlen port
  have hstep : (rawPermutationSystem base rotation).left
      (old.ports.get oldPort, false) = (old.nextPort oldPort, false) := by
    exact hrotation.1 old (List.get_mem base.left other) oldPort
  have hphysical := rightEquality_twoNonloop_unchangedRow_step
    base blockStart hbinary (rawPermutationSystem base rotation)
    old hports oldPort false hstep hlen
  let E := rightEqualityTerminalDartEquivTrueFirst
    base.edgeCount blockStart hbinary
  apply E.injective
  change E (rightEqualityTwoNonloopPrintedRotation base blockStart hbinary
      (rawPermutationSystem base rotation) (new.ports.get port, false)) =
    E (new.nextPort port, false)
  unfold rightEqualityTwoNonloopPrintedRotation
  rw [rightEqualityTransportPerm_apply]
  dsimp only [oldPort, Fin.cast] at hphysical
  exact hphysical

end SymPlGH.Bridge
