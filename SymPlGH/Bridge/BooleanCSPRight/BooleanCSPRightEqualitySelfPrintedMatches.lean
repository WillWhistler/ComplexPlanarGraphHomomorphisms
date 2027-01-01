module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfPrintedRow

/-!
# Complete printed rotation after self equality erasure

Every old variable row retains its position.  The selected row loses
both equality ports, while the other rows retain their original cyclic
orders.  Together with the unchanged right rows this identifies the
literal printed rotation with the physical loop-erasure terminal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source


set_option maxHeartbeats 900000 in
/-- The printed rotation for self-erasure matches the code. -/
theorem rightEqualitySelfErasurePrintedRotation_matches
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
    (hrotation : RotationMatches base rotation) :
    RotationMatches
      (rightEqualityPhysicalSelfEraseCode base blockStart hbinary selected)
      (rightEqualitySelfErasurePrintedRotation base blockStart hbinary
        (rawPermutationSystem base rotation)) := by
  constructor
  · intro row hrow port
    change row ∈ base.left.map
      (rightEqualitySurvivingRow base.edgeCount blockStart hbinary) at hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨index, hget⟩ := List.mem_iff_get.mp hold
    subst old
    by_cases hindex : index = vertex
    · subst index
      exact rightEqualitySelfErasurePrintedRotation_selectedLeft
        base blockStart hbinary selected vertex hleftCount
        hrightCount hselected hfirst hsecond rotation hrotation port
    · exact rightEqualitySelfErasurePrintedRotation_otherLeft
        base blockStart hbinary vertex index hindex hleftCount
        hfirst hsecond rotation hrotation port
  · intro row hrow port
    change row ∈ rightEqualitySpliceRightRows base blockStart hbinary
      selected at hrow
    exact rightEqualitySelfErasureTransportedRotation_rightMatches
      base blockStart hbinary selected hword hselected rotation
        hrotation row hrow port

end SymPlGH.Bridge
