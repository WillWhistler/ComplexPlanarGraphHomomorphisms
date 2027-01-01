module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfContourSource
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityUnchangedPortTransport

/-!
# Unaffected variable rows after self equality erasure

The selected self-equality has both left endpoints in one variable row.
Every other row avoids both physical edges, and its exact ordered cyclic
successor is preserved by the nested contraction/loop-erasure system.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation


set_option maxHeartbeats 300000 in
/-- Every unaffected variable row of the printed self-erasure follows
the transported physical terminal rotation at each retained port. -/
theorem rightEqualitySelfErasurePrintedRotation_otherLeft
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (vertex other : Fin base.left.length)
    (hother : other ≠ vertex)
    (hcount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports)
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation) :
    let old := base.left.get other
    let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary old
    ∀ port : Fin new.ports.length,
      rightEqualitySelfErasurePrintedRotation base blockStart hbinary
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
      vertex vertex other hother hother hcount hfirst hsecond edge hedge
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
  have hphysical := rightEquality_nonloopThenErase_unchangedRow_step
    base blockStart hbinary (rawPermutationSystem base rotation)
    old hports oldPort false hstep hlen
  let E := rightEqualityTerminalDartEquiv
    base.edgeCount blockStart hbinary
  apply E.injective
  change E (rightEqualitySelfErasurePrintedRotation base blockStart hbinary
      (rawPermutationSystem base rotation) (new.ports.get port, false)) =
    E (new.nextPort port, false)
  unfold rightEqualitySelfErasurePrintedRotation
  rw [rightEqualityTransportPerm_apply]
  dsimp only [oldPort, Fin.cast] at hphysical
  exact hphysical

end SymPlGH.Bridge
