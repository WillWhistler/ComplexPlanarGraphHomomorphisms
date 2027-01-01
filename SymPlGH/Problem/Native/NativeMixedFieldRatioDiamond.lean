module

public import SymPlGH.Problem.Mixed.MixedPowerDiamondChord
public import SymPlGH.Problem.Native.NativeLeftChargedCycle

/-!
# The mixed-ratio diamond with its original marked field chord

On the false centre the two arms add the current of the
field. On the true centre they add its negative. The original
input and output marks cancel these currents respectively.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (G : MarkedRectangularOperator R rightControl rightControl p p)
  (a b : Fin period)

local notation "chord" => G.gadget

/-- The powers at the two left sites in the original order. -/
def mixedFieldRatioCopies (a b : Fin period) : Fin 4 → ℕ :=
  ![period - a.val, a.val, b.val, period - b.val]

private theorem chord_strip_current (w : Bool) :
    ((chord).stripGraph.degree (.inl w) : ZMod R.rightOrder) -
      (((chord).stripRightRows (.inl w)).map R.right_grade).sum =
      ((chord).portCurrent (finTwoEquiv.symm w)).2 := by
  rw [(chord).strip_degree]
  change (TwinPhaseCompletionData.boundaryVertexDegree (chord).input.graph.val ((chord).stripVertex (.inl w)) :
      ZMod R.rightOrder) - (((chord).stripRightRows (.inl w)).map R.right_grade).sum = _
  have old := (chord).stripVertex_port (finTwoEquiv.symm w)
  change (chord).stripVertex (.inl (finTwoEquiv (finTwoEquiv.symm w))) = _ at old
  rw [Equiv.apply_symm_apply] at old
  simp only [ResidueBoundaryGadget.stripRightRows, old, ResidueBoundaryGadget.portCurrent,
    ResiduePalette.vertexCurrent,ResiduePalette.currentAt]

theorem mixed_field_arm_balance (rightDivides : R.rightOrder ∣ period)
    (source : (p 0).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (w : Bool) :
    (((chord).stripRightRows (.inl w)).map R.right_grade).sum % R.rightOrder =
      ((if w then mixedFieldRatioCopies a b 1 + mixedFieldRatioCopies a b 3
        else mixedFieldRatioCopies a b 0 + mixedFieldRatioCopies a b 2) +
        (chord).stripGraph.degree (.inl w)) % R.rightOrder := by
  have zero : (period : ZMod R.rightOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have old := chord_strip_current G w
  have current : ((chord).portCurrent (finTwoEquiv.symm w)).2 = if w then (p 0).2 else -(p 0).2 := by
    cases w
    · have enter := G.entry 0
      change ((chord).portCurrent (0 : Fin 2)).2 + (p 0).2 = 0 at enter
      exact eq_neg_of_add_eq_zero_left enter
    · have exit := G.exit 0
      change ((chord).portCurrent (1 : Fin 2)).2 - (p 0).2 = 0 at exit
      exact sub_eq_zero.mp exit
  rw [current,source] at old
  cases w
  · change _ = (((period-a.val+b.val+(chord).stripGraph.degree (.inl false)) : ℕ) : ZMod R.rightOrder)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub a.isLt.le,zero,zero_sub]
    simp only [Bool.false_eq_true,ite_false] at old
    linear_combination -old
  · change _ = (((a.val+(period-b.val)+(chord).stripGraph.degree (.inl true)) : ℕ) : ZMod R.rightOrder)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub b.isLt.le,zero,zero_sub]
    simp only [ite_true] at old
    linear_combination -old

/-- The mixed left-probe ratio test is a literal neutral plane
return in the original marked palette. -/
def mixedFieldRatioDiamond (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (source : (p 0).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder)) : NativeNeutralReturn P R true :=
  (chord).mixedPowerRightChord (fun i => by fin_cases i <;> rfl) (mixedFieldRatioCopies a b)
    (fun w => by
      cases w
      · change R.leftOrder ∣ period-a.val+a.val
        rwa [Nat.sub_add_cancel a.isLt.le]
      · change R.leftOrder ∣ b.val+(period-b.val)
        rwa [Nat.add_comm,Nat.sub_add_cancel b.isLt.le])
    (mixed_field_arm_balance G a b rightDivides source)

end SymPlGH.TwoSorted.FieldReaderCycle
