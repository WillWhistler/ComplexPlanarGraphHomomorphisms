module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityUnchangedRowTerminal

/-!
# Surviving right rows in the EQ₂ terminal rotation

Every right constraint except the selected equality row retains its
exact ordered local ports. The physical terminal rotation, carried to
the printed edge IDs, matches each such row's cyclic successor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation

/-- The physical two-nonloop terminal rotation on printed edge IDs. -/
noncomputable def rightEqualityTwoNonloopPrintedRotation
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (system : PermutationSystem (Dart base)) :
    Equiv.Perm (Fin (base.edgeCount - 2) × Bool) := by
  let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let middle := rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
  let far := rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
  let hd₀ : (first, false) ≠ (first, true) := by simp
  let hd₁ : middle ≠ far := by
    intro h
    have hv := congrArg (fun point : PairSurvivor
      (first, false) (first, true) => point.val.2) h
    cases hv
  let E := rightEqualityTerminalDartEquivTrueFirst
    base.edgeCount blockStart hbinary
  exact transportPerm E.symm
    ((system.contractNonloopEdge (first, false) (first, true) hd₀).contractNonloopEdge
      middle far hd₁).left

/-- The analogous physical terminal rotation for the self-equality
branch, where the second edge is erased as a loop. -/
noncomputable def rightEqualitySelfErasurePrintedRotation
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (system : PermutationSystem (Dart base)) :
    Equiv.Perm (Fin (base.edgeCount - 2) × Bool) := by
  let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let far := rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
  let middle := rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
  let hd₀ : (first, false) ≠ (first, true) := by simp
  let hd₁ : far ≠ middle := by
    intro h
    have hv := congrArg (fun point : PairSurvivor
      (first, false) (first, true) => point.val.2) h
    cases hv
  let E := rightEqualityTerminalDartEquiv
    base.edgeCount blockStart hbinary
  exact transportPerm E.symm
    ((system.contractNonloopEdge (first, false) (first, true) hd₀).erasePairedEdge
      far middle hd₁).left

/-- A transported rotation read through its carrier equivalence is
exactly the source permutation, without unfolding either carrier. -/
theorem rightEqualityTransportPerm_apply
    {α β : Type} (E : α ≃ β) (rotation : Equiv.Perm β)
    (dart : α) :
    E (transportPerm E.symm rotation dart) = rotation (E dart) := by
  simp [transportPerm]

/-- All right rows of the printed two-nonloop splice follow the
physical terminal cyclic rotation. The selected equality row is
absent, so this covers the complete target right shore. -/
theorem rightEqualityTwoNonloopTransportedRotation_rightMatches
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (hselected : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation) :
    ∀ row ∈ rightEqualitySpliceRightRows base blockStart hbinary selected,
      ∀ port : Fin row.ports.length,
      rightEqualityTwoNonloopPrintedRotation base blockStart hbinary
        (rawPermutationSystem base rotation) (row.ports.get port, true) =
      (row.nextPort port, true) := by
  dsimp only [rightEqualityTwoNonloopPrintedRotation]
  intro row hrow port
  obtain ⟨oldRow, hold, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨index, hindex, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hold
  let other : Fin base.right.length := ⟨index, hindex⟩
  have hother : other ≠ selected := by
    intro heq
    exact hne (congrArg Fin.val heq)
  have hports : ∀ edge ∈ (base.right.get other).ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1 := by
    intro edge hedge
    exact rightEqualityOtherRightRow_noSelected base blockStart hbinary
      selected other hother hword hselected edge hedge
  let old := base.right.get other
  let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary old
  have hlen : new.ports.length = old.ports.length :=
    rightEqualityOtherRightRow_arity base blockStart hbinary
      selected other hother hword hselected
  let oldPort : Fin old.ports.length := Fin.cast hlen port
  have hstep : (rawPermutationSystem base rotation).left
      (old.ports.get oldPort, true) = (old.nextPort oldPort, true) := by
    exact hrotation.2 old (List.get_mem base.right other) oldPort
  have hphysical := rightEquality_twoNonloop_unchangedRow_step
    base blockStart hbinary (rawPermutationSystem base rotation)
    old hports oldPort true hstep hlen
  let E := rightEqualityTerminalDartEquivTrueFirst
    base.edgeCount blockStart hbinary
  apply E.injective
  rw [rightEqualityTransportPerm_apply]
  dsimp only [Fin.cast] at hphysical
  exact hphysical

/-- The repeated-variable equality branch has the same complete
right-shore cyclic order after its loop erasure. -/
theorem rightEqualitySelfErasureTransportedRotation_rightMatches
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (hselected : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation) :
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
    let E := rightEqualityTerminalDartEquiv
      base.edgeCount blockStart hbinary
    let printed := transportPerm E.symm
      (((rawPermutationSystem base rotation).contractNonloopEdge
        (first, false) (first, true) hd₀).erasePairedEdge
        far middle hd₁).left
    ∀ row ∈ rightEqualitySpliceRightRows base blockStart hbinary selected,
      ∀ port : Fin row.ports.length,
      printed (row.ports.get port, true) = (row.nextPort port, true) := by
  dsimp only
  intro row hrow port
  obtain ⟨oldRow, hold, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨index, hindex, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hold
  let other : Fin base.right.length := ⟨index, hindex⟩
  have hother : other ≠ selected := by
    intro heq
    exact hne (congrArg Fin.val heq)
  have hports : ∀ edge ∈ (base.right.get other).ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1 := by
    intro edge hedge
    exact rightEqualityOtherRightRow_noSelected base blockStart hbinary
      selected other hother hword hselected edge hedge
  let old := base.right.get other
  let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary old
  have hlen : new.ports.length = old.ports.length :=
    rightEqualityOtherRightRow_arity base blockStart hbinary
      selected other hother hword hselected
  let oldPort : Fin old.ports.length := Fin.cast hlen port
  have hstep : (rawPermutationSystem base rotation).left
      (old.ports.get oldPort, true) = (old.nextPort oldPort, true) := by
    exact hrotation.2 old (List.get_mem base.right other) oldPort
  have hphysical := rightEquality_nonloopThenErase_unchangedRow_step
    base blockStart hbinary (rawPermutationSystem base rotation)
    old hports oldPort true hstep hlen
  let E := rightEqualityTerminalDartEquiv
    base.edgeCount blockStart hbinary
  apply E.injective
  rw [rightEqualityTransportPerm_apply]
  dsimp only [Fin.cast] at hphysical
  exact hphysical

end SymPlGH.Bridge
