module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSite

/-!
# Retain an input colour next to its charged class vector

Three ordered arms meet at one neutral vertex. The first is the
retained input, the second carries the charged class table, and
the last keeps a separate fine-colour copy on the neutral port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {current : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable (G : MarkedRectangularOperator R one[side] one[side] one[current] one[current])

/-- Read the same wire from its other end, with the corresponding
opposite current at both logical ports. -/
def turnCheckerboardWire : MarkedRectangularOperator R one[side] one[side] one[-current] one[-current] where
  gadget := G.gadget.turnOperatorCut
  entry i := by
    rw [turnOperatorCut_entryCurrent,← sub_eq_add_neg]
    exact G.exit i
  exit i := by
    rw [turnOperatorCut_exitCurrent,sub_neg_eq_add]
    exact G.entry i

/-- Turning a checkerboard wire transposes its table. -/
theorem table_turnCheckerboardWire (x y : Fin 1 → Fin l ⊕ Fin r) :
    G.turnCheckerboardWire.table x y = G.table y x :=
  G.gadget.turnOperatorCut_tensor x y

variable
    (keep : MarkedRectangularOperator R one[side] one[side] one[-current] one[-current])
    (arm : MarkedRectangularOperator R one[side] one[side] one[current] one[current])
    (unit : MarkedRectangularOperator R one[side] one[side] one[0] one[0])

abbrev rootFan := keep.parallel (arm.parallel unit)

theorem rootFan_side (i : Fin 3) : Fin.append one[side] (Fin.append one[side] one[side]) i = side := by
  fin_cases i <;> rfl

theorem rootFan_neutral : R.CurrentNeutral side
    (∑ i : Fin 3, Fin.append (one[-current] : Fin 1 → R.PortCurrent) (Fin.append one[current] one[0]) i) := by
  have pins : Fin.append one[-current] (Fin.append one[current] one[0]) = ![-current,current,0] := by
    funext i
    fin_cases i <;> rfl
  rw [pins,Fin.sum_univ_three]
  change R.CurrentNeutral side ((-current) + current + 0)
  rw [neg_add_cancel,zero_add]
  cases side <;> rfl

theorem rootFan_contour : Fin.append one[side] (Fin.append one[side] one[side]) =
    operatorContour one[side] (checkerboardTailShore side) := rfl

/-- Place the retaining wire first and leave the class and fine
outputs in their original adjacent order. -/
def checkerboardRootWithCopy : MarkedRectangularOperator R one[side] (checkerboardTailShore side)
    one[current] (Fin.append one[current] one[0]) where
  gadget := rootFan_contour ▸ (rootFan keep arm unit).copyInputs side rootFan_side rootFan_neutral
  entry i := by
    rw [castMarkedWord_current rootFan_contour
      ((rootFan keep arm unit).copyInputs side rootFan_side rootFan_neutral),copyInputs_current]
    simpa only [Fin.append_left,sub_neg_eq_add] using (rootFan keep arm unit).exit (Fin.castAdd 2 i.rev)
  exit i := by
    rw [castMarkedWord_current rootFan_contour
      ((rootFan keep arm unit).copyInputs side rootFan_side rootFan_neutral),copyInputs_current]
    simpa only [checkerboardTailShore,Fin.append_right,Nat.add_assoc] using
      (rootFan keep arm unit).exit (Fin.natAdd 1 i)

private theorem packed_root_colour (x : Fin l ⊕ Fin r) : (fun _ : Fin 3 => x) =
    Fin.append one[x] (Fin.append one[x] one[x]) := by
  funext i
  fin_cases i <;> rfl

/-- The two equality wires keep one copy of the incoming colour
at the input and one at the fine output. Only the class arm can
change the other exposed colour. -/
theorem table_checkerboardRootWithCopy (keepScale unitScale : P.field.K)
    (keepRead : ∀ x z : Fin l ⊕ Fin r, keep.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then keepScale else 0)
    (unitRead : ∀ x z : Fin l ⊕ Fin r, unit.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then unitScale else 0)
    (a c f : Fin l ⊕ Fin r) (typed : shoreSide a = side) :
    (checkerboardRootWithCopy keep arm unit).table (Fin.append one[c] one[f]) one[a] =
      (keepScale * unitScale) * (arm.table one[c] one[a] * (if f = a then 1 else 0)) := by
  change (rootFan_contour ▸ (rootFan keep arm unit).copyInputs side rootFan_side rootFan_neutral :
    ResidueBoundaryGadget R (operatorContour one[side] (checkerboardTailShore side))).tensor
      (Fin.append one[a] (Fin.append one[c] one[f])) = _
  rw [castMarkedWord_tensor rootFan_contour
    ((rootFan keep arm unit).copyInputs side rootFan_side rootFan_neutral),copyInputs_tensor]
  simp_rw [packed_root_colour,rootFan,table_parallel,keepRead]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left ⟨rfl,typed⟩,unitRead]
    by_cases same : f = a
    · subst f
      simp [typed,mul_comm,mul_assoc]
    · simp [same,Ne.symm same]
  · intro z _ distinct
    simp [distinct]
  · simp

end SymPlGH.TwoSorted.MarkedRectangularOperator
