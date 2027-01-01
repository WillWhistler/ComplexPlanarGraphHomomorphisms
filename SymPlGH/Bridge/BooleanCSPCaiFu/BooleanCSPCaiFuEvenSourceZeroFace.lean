module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalDoubledEdge
public import SymPlGH.Bridge.Palette.PalettePartialContextValue

/-!
# Pin the zero coordinates of a prescribed right source word

The pin can be an actual left boundary. An EQ₄ gadget and the right
equality wire also turn an available right zero pin into this left
resource. The iterated face retains the value of the chosen word and
of the original zero word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Diagram.OrderedGadget

noncomputable section
open scoped Classical

variable {K : Type} [Field K] {palette : Palette K 2}

def leftCopyTwoContext
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette
      (Fin.append (oppositeReversedWord (fun _ : Fin 1 => false)) (fun _ : Fin 1 => true)) :=
  (caiFuEvenDiagonalCopyPair eqFour wire).relabelColour <| by
    funext i
    fin_cases i <;> decide

/-- Move a right pin to the left shore by a unit equality copy. -/
def caiFuEvenSourceLeftZeroPin
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 1 => true) :=
  pin.partialContextContract palette (fun _ => false) (fun _ => true) (leftCopyTwoContext eqFour wire)

/-- The left zero pin built from `EQ₄`, a right equality wire and a right zero pin has the zero-pin
    value. -/
theorem caiFuEvenSourceLeftZeroPin_value
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ u : Fin 2, pin.sourceValue ![u] = if u = 0 then 1 else 0)
    (bit : Fin 2) :
    (caiFuEvenSourceLeftZeroPin eqFour wire pin).sourceValue (fun _ => bit) = if bit = 0 then 1 else 0 := by
  rw [caiFuEvenSourceLeftZeroPin, PaletteFormalBoundary.sourceValue_partialContextContract]
  simp only [leftCopyTwoContext, PaletteFormalBoundary.sourceValue_relabelColour]
  let pair (middle : Fin 1 → Fin 2) := Fin.append middle (fun _ : Fin 1 => bit)
  have indexed (middle : Fin 1 → Fin 2) : middle ∘ Fin.revPerm = ![middle 0] := by
    funext i
    fin_cases i
    rfl
  have positions (middle : Fin 1 → Fin 2) : pair middle = ![middle 0,bit] := by
    funext i
    fin_cases i <;> rfl
  change (∑ middle : Fin 1 → Fin 2, pin.sourceValue (middle ∘ Fin.revPerm) *
    (caiFuEvenDiagonalCopyPair eqFour wire).sourceValue (pair middle)) = _
  have unit (state : Fin 2) : wire.sourceValue ![state,state] = 1 := by simp [wireValue]
  simp_rw [indexed, positions, pinValue, caiFuEvenDiagonalCopyPair_value eqFour wire copyValue, unit]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => bit)]
  · simp
  · intro other _ different
    have mismatch : other 0 ≠ bit := by
      intro same
      apply different
      funext i
      fin_cases i
      exact same
    simp [mismatch]
  · intro outside
    exact (outside (Finset.mem_univ _)).elim

private def capActualZero {k : ℕ} (steps : ℕ)
    (right : PaletteFormalBoundary palette (fun _ : Fin (k+2) => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin (k+1) => false) :=
  rightFanPinLast palette k
    ((right.rotateN steps).relabelColour (caiFuAllNegative_rotateWord steps (k+2))) pin

private theorem capActualZero_value {k : ℕ} (steps : ℕ)
    (right : PaletteFormalBoundary palette (fun _ : Fin (k+2) => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ => bit) = if bit = 0 then 1 else 0)
    (bits : Fin (k+1) → Fin 2) :
    (capActualZero steps right pin).sourceValue bits =
      right.sourceValue (rotateAssignmentN steps (Fin.append (m := k+1) (n := 1) bits ![(0 : Fin 2)])) := by
  rw [capActualZero, rightFanPinLast_sourceValue_of_delta _ _ _ _ 0 pinValue,
    PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]

private theorem zero_append_rotate (k steps : ℕ) :
    rotateAssignmentN (domainCardinality := 2) steps (Fin.append (fun _ : Fin (k+1) => (0 : Fin 2)) ![0]) =
      fun _ => 0 := by
  have zero : Fin.append (fun _ : Fin (k+1) => (0 : Fin 2)) ![0] = fun _ => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · fin_cases j
      simp
  rw [zero, rotateAssignmentN_eq_iterate]
  rfl

/-- Cap exactly the zero coordinates of a nonzero prescribed word.
Both endpoint values are those of the original labelled boundary. -/
theorem caiFuActual_zeroPinFace
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ => bit) = if bit = 0 then 1 else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2) (positive : 0 < booleanHammingWeight point) :
    ∃ residual : PaletteFormalBoundary palette (fun _ : Fin (booleanHammingWeight point) => false),
      residual.sourceValue (fun _ => 0) = right.sourceValue (fun _ => 0) ∧
        residual.sourceValue (fun _ => 1) = right.sourceValue point := by
  suffices witness : ∃ (width : ℕ)
      (residual : PaletteFormalBoundary palette (fun _ : Fin width => false)),
        width = booleanHammingWeight point ∧
        residual.sourceValue (fun _ => 0) = right.sourceValue (fun _ => 0) ∧
        residual.sourceValue (fun _ => 1) = right.sourceValue point by
    obtain ⟨width, residual, size, first, last⟩ := witness
    subst width
    exact ⟨residual, first, last⟩
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    by_cases allOne : point = fun _ => 1
    · have width : booleanHammingWeight point = arity := by
        rw [allOne]
        simp [booleanHammingWeight]
      exact ⟨arity, right, width.symm, rfl, congrArg right.sourceValue allOne.symm⟩
    · have below := booleanHammingWeight_lt_arity_of_ne_ones point allOne
      cases arity with
      | zero => omega
      | succ arity =>
        cases arity with
        | zero => omega
        | succ k =>
          have someZero : ∃ i, point i = 0 := by
            by_contra noneZero
            apply allOne
            exact funext fun i => Fin.eq_one_of_ne_zero (point i) (fun h => noneZero ⟨i, h⟩)
          obtain ⟨i, zero⟩ := someZero
          obtain ⟨rest, restore⟩ := caiFuSelectedZero_preimage k i point zero
          let steps := k + 1 - i.val
          let next := capActualZero steps right pin
          have weight : booleanHammingWeight rest = booleanHammingWeight point := by
            have preserved := booleanHammingWeight_rotateAssignmentN steps
              (Fin.append (m := k+1) (n := 1) rest ![(0 : Fin 2)])
            rw [show rotateAssignmentN steps (Fin.append rest ![(0 : Fin 2)]) = point from restore,
              booleanHammingWeight_append_zero] at preserved
            exact preserved.symm
          have equalZero : next.sourceValue (fun _ => 0) = right.sourceValue (fun _ => 0) := by
            rw [show next = capActualZero steps right pin from rfl, capActualZero_value _ _ _ pinValue,
              zero_append_rotate]
          have equalPoint : next.sourceValue rest = right.sourceValue point := by
            rw [show next = capActualZero steps right pin from rfl, capActualZero_value _ _ _ pinValue]
            exact congrArg right.sourceValue restore
          obtain ⟨width, residual, dimension, first, last⟩ :=
            ih (k+1) (by omega) next rest (by omega)
          exact ⟨width, residual, dimension.trans weight, first.trans equalZero, last.trans equalPoint⟩

end

end SymPlGH.Bridge
