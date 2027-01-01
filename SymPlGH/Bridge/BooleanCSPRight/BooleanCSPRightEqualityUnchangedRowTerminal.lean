module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityUnchangedPortTransport

/-!
# Terminal rotation on an unchanged physical row

The original row avoids both selected EQ₂ edges. Its port order is
literally retained under right-major renumbering, and both physical
deletion traces retain each of its cyclic successor steps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation

/-- A cyclic step in an unaffected row is exactly the corresponding
step in the two-nonloop terminal system, including singleton rows. -/
theorem rightEquality_twoNonloop_unchangedRow_step
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (system : PermutationSystem (Dart base))
    (row : Row base.edgeCount)
    (hports : ∀ edge ∈ row.ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1)
    (port : Fin row.ports.length) (side : Bool)
    (hstep : system.left (row.ports.get port, side) =
      (row.nextPort port, side))
    (hlen : (rightEqualitySurvivingRow base.edgeCount blockStart hbinary row).ports.length =
      row.ports.length) :
    let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary row
    let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
    let secondTrue :=
      rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
    let secondFalse :=
      rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
    let hd₀ : (first, false) ≠ (first, true) := by simp
    let hd₁ : secondTrue ≠ secondFalse := by
      intro h
      have hv := congrArg (fun point : PairSurvivor
        (first, false) (first, true) => point.val.2) h
      cases hv
    ((system.contractNonloopEdge (first, false) (first, true) hd₀).contractNonloopEdge
      secondTrue secondFalse hd₁).left
        (rightEqualityTerminalDartEquivTrueFirst base.edgeCount blockStart
          hbinary (new.ports.get (Fin.cast hlen.symm port), side)) =
      rightEqualityTerminalDartEquivTrueFirst base.edgeCount blockStart
        hbinary (new.nextPort (Fin.cast hlen.symm port), side) := by
  dsimp
  let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary row
  let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let secondTrue :=
    rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
  let secondFalse :=
    rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
  have hd₀ : (first, false) ≠ (first, true) := by simp
  have hd₁ : secondTrue ≠ secondFalse := by
    intro h
    have hv := congrArg (fun point : PairSurvivor
      (first, false) (first, true) => point.val.2) h
    cases hv
  let source := rightEqualityTerminalDartEquivTrueFirst
    base.edgeCount blockStart hbinary
      (new.ports.get (Fin.cast hlen.symm port), side)
  let target := rightEqualityTerminalDartEquivTrueFirst
    base.edgeCount blockStart hbinary
      (new.nextPort (Fin.cast hlen.symm port), side)
  have hport := rightEqualitySurvivingRow_oldPort_of_noSelected
    base.edgeCount blockStart hbinary row hports port hlen
  have hnext := rightEqualitySurvivingRow_oldNextPort_of_noSelected
    base.edgeCount blockStart hbinary row hports port hlen
  have hsurviving : system.left source.val.val = target.val.val := by
    change system.left
        (rightEqualityOldEdge base.edgeCount blockStart hbinary
          (new.ports.get (Fin.cast hlen.symm port)), side) =
      (rightEqualityOldEdge base.edgeCount blockStart hbinary
          (new.nextPort (Fin.cast hlen.symm port)), side)
    rw [hport, hnext]
    exact hstep
  exact rightEquality_twoNonloopLeft_of_untouched
    system (first, false) (first, true) hd₀
    secondTrue secondFalse hd₁ source target hsurviving

/-- The same unchanged-row transport after first contraction and
second-edge loop erasure in the repeated-variable branch. -/
theorem rightEquality_nonloopThenErase_unchangedRow_step
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (system : PermutationSystem (Dart base))
    (row : Row base.edgeCount)
    (hports : ∀ edge ∈ row.ports,
      edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1)
    (port : Fin row.ports.length) (side : Bool)
    (hstep : system.left (row.ports.get port, side) =
      (row.nextPort port, side))
    (hlen : (rightEqualitySurvivingRow base.edgeCount blockStart hbinary row).ports.length =
      row.ports.length) :
    let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary row
    let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
    let secondFalse :=
      rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
    let secondTrue :=
      rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
    let hd₀ : (first, false) ≠ (first, true) := by simp
    let hd₁ : secondFalse ≠ secondTrue := by
      intro h
      have hv := congrArg (fun point : PairSurvivor
        (first, false) (first, true) => point.val.2) h
      cases hv
    ((system.contractNonloopEdge (first, false) (first, true) hd₀).erasePairedEdge
      secondFalse secondTrue hd₁).left
        (rightEqualityTerminalDartEquiv base.edgeCount blockStart
          hbinary (new.ports.get (Fin.cast hlen.symm port), side)) =
      rightEqualityTerminalDartEquiv base.edgeCount blockStart
        hbinary (new.nextPort (Fin.cast hlen.symm port), side) := by
  dsimp
  let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary row
  let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let secondFalse :=
    rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
  let secondTrue :=
    rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
  have hd₀ : (first, false) ≠ (first, true) := by simp
  have hd₁ : secondFalse ≠ secondTrue := by
    intro h
    have hv := congrArg (fun point : PairSurvivor
      (first, false) (first, true) => point.val.2) h
    cases hv
  let source := rightEqualityTerminalDartEquiv
    base.edgeCount blockStart hbinary
      (new.ports.get (Fin.cast hlen.symm port), side)
  let target := rightEqualityTerminalDartEquiv
    base.edgeCount blockStart hbinary
      (new.nextPort (Fin.cast hlen.symm port), side)
  have hport := rightEqualitySurvivingRow_oldPort_of_noSelected
    base.edgeCount blockStart hbinary row hports port hlen
  have hnext := rightEqualitySurvivingRow_oldNextPort_of_noSelected
    base.edgeCount blockStart hbinary row hports port hlen
  have hsurviving : system.left source.val.val = target.val.val := by
    change system.left
        (rightEqualityOldEdge base.edgeCount blockStart hbinary
          (new.ports.get (Fin.cast hlen.symm port)), side) =
      (rightEqualityOldEdge base.edgeCount blockStart hbinary
          (new.nextPort (Fin.cast hlen.symm port)), side)
    rw [hport, hnext]
    exact hstep
  exact rightEquality_nonloopThenEraseLeft_of_untouched
    system (first, false) (first, true) hd₀
    secondFalse secondTrue hd₁ source target hsurviving

end SymPlGH.Bridge
