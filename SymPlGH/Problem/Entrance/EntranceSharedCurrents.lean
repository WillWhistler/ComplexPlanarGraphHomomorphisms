module

public import SymPlGH.Problem.CompletedEntranceVacuumAttachment
public import SymPlGH.Problem.Native.NativeRectangularSeams

/-!
# Cancel the actual currents at the completed entrance's shared sites

The bank cancellation reads the exact marked vertices identified by
its attached source. The old-ribbon cancellation reads two actual
output vertices whose signed cut currents oppose each other.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

private theorem bank_shore (side : Bool) (i : Fin 2) : neutralChannelWord side i = side := by
  fin_cases i <;> rfl

private theorem source_output_position (i : Fin 2) : Fin.natAdd 0 i = i :=
  Fin.ext (Nat.zero_add _)

/-- The right source and owner cancel at their actual matched
marked vertices. Both use the same numbered right bank cut. -/
theorem rightVacuumPort_currentNeutral (i : Fin 2) :
    let vacuum := (DR.paidPacketVacuum J.rightLabel).placed.gadget
    R.CurrentNeutral true (R.vertexCurrent vacuum.input (DR.paidVacuumPorts J.rightLabel i) +
      R.vertexCurrent J.owner.placed.gadget.input (J.completedRightPort i)) := by
  intro vacuum
  have output := (DR.paidPacketVacuum J.rightLabel).placed.exit i
  have input := J.owner.placed.entry (Fin.castAdd 2 i)
  change R.CurrentNeutral (neutralChannelWord true i)
    (vacuum.portCurrent (Fin.natAdd 0 i) - 0) at output
  change R.CurrentNeutral (Fin.append (neutralChannelWord true) (neutralChannelWord false) (Fin.castAdd 2 i))
    (R.vertexCurrent J.owner.placed.gadget.input (J.completedRightPort i) +
      Fin.append (fun _ : Fin 2 => (0 : R.PortCurrent)) (fun _ : Fin 2 => (0 : R.PortCurrent))
        (Fin.castAdd 2 i)) at input
  rw [bank_shore,source_output_position,sub_zero] at output
  simp only [Fin.append_left,bank_shore,add_zero] at input
  exact R.currentNeutral_add true output input

/-- The left source and owner cancel at the other two actual
marked vertices of the same completed graph. -/
theorem leftVacuumPort_currentNeutral (i : Fin 2) :
    let vacuum := (DL.paidPacketVacuum J.leftLabel).placed.gadget
    R.CurrentNeutral false (R.vertexCurrent vacuum.input (DL.paidVacuumPorts J.leftLabel i) +
      R.vertexCurrent J.owner.placed.gadget.input (J.completedLeftPort i)) := by
  intro vacuum
  have output := (DL.paidPacketVacuum J.leftLabel).placed.exit i
  have input := J.owner.placed.entry (Fin.natAdd 2 i)
  change R.CurrentNeutral (neutralChannelWord false i)
    (vacuum.portCurrent (Fin.natAdd 0 i) - 0) at output
  change R.CurrentNeutral (Fin.append (neutralChannelWord true) (neutralChannelWord false) (Fin.natAdd 2 i))
    (R.vertexCurrent J.owner.placed.gadget.input (J.completedLeftPort i) +
      Fin.append (fun _ : Fin 2 => (0 : R.PortCurrent)) (fun _ : Fin 2 => (0 : R.PortCurrent))
        (Fin.natAdd 2 i)) at input
  rw [bank_shore,source_output_position,sub_zero] at output
  simp only [Fin.append_right,bank_shore,add_zero] at input
  exact R.currentNeutral_add false output input

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
