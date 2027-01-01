module

public import SymPlGH.Problem.Counting.CountingBooleanExpressionRelation

/-!
# One circuit for a full TM2 tableau transition

The public input consists of two adjacent width-`W` row codes. For
each coordinate, the circuit compares the totalized next-step formula
on the first row with the corresponding bit of the second row, then
conjoins all comparisons. Its size is linear in `W`, with constants
depending only on the fixed machine. Correctness and uniqueness are
stated on legal supported, width-bounded row codes.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2TransitionRelationCircuit

open scoped Classical
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2FiniteControlCircuit
open SymPlGH.Problem.TM2TotalStepCircuit
open SymPlGH.Problem.TM2MachineStepSize
open SymPlGH.Problem.TM2DeterministicTableau

/-- Number of one-hot bits in one public boundary row. -/
noncomputable abbrev rowBits (tm : Turing.FinTM2) (width : ℕ) : ℕ :=
  @Fintype.card (BitIndex tm width)
    (bitIndexFintype tm width)

/-- A fixed enumeration of the bit positions of one row. -/
noncomputable def bitList (tm : Turing.FinTM2)
    (width : ℕ) : List (BitIndex tm width) := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  exact (Finset.univ : Finset (BitIndex tm width)).toList

/-- Every bit index occurs in the bit list. -/
theorem mem_bitList (tm : Turing.FinTM2)
    (width : ℕ) (bit : BitIndex tm width) :
    bit ∈ bitList tm width := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  simp [bitList]

/-- The bit list has one entry per row bit. -/
theorem bitList_length (tm : Turing.FinTM2)
    (width : ℕ) :
    (bitList tm width).length = rowBits tm width := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  simp [bitList, rowBits]

/-- Compare the predicted next value of one bit with its second-row
input wire. -/
noncomputable def transitionBit
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width) :
    BooleanExpression (rowBits tm width + rowBits tm width) :=
  equal
    ((totalStepFormula tm width bit).reindex
      (Fin.castAdd (rowBits tm width)))
    (.input (Fin.natAdd (rowBits tm width)
      (wire tm width bit)))

/-- On a pair of rows, the transition bit evaluates to whether the step formula of that bit on the
    first row equals the second row at that bit's wire. -/
theorem transitionBit_eval
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width)
    (first second : Fin (rowBits tm width) → Bool) :
    (transitionBit tm width bit).eval
        (Fin.append first second) =
      decide ((totalStepFormula tm width bit).eval first =
        second (wire tm width bit)) := by
  rw [transitionBit, equal_eval, reindex_eval]
  have hleft :
      Fin.append first second ∘
        Fin.castAdd (rowBits tm width) = first := by
    funext index
    exact Fin.append_left first second index
  rw [hleft]
  change decide
    ((totalStepFormula tm width bit).eval first =
      Fin.append first second
        (Fin.natAdd (rowBits tm width)
          (wire tm width bit))) = _
  rw [Fin.append_right]

/-- All one-hot output coordinates are compared in one formula. -/
noncomputable def transitionFormula
    (tm : Turing.FinTM2) (width : ℕ) :
    BooleanExpression (rowBits tm width + rowBits tm width) :=
  bigAnd ((bitList tm width).map (transitionBit tm width))

/-- The transition formula holds exactly for consecutive configurations. -/
theorem transitionFormula_eval_true_iff
    (tm : Turing.FinTM2) (width : ℕ)
    (first second : Fin (rowBits tm width) → Bool) :
    (transitionFormula tm width).eval
        (Fin.append first second) = true ↔
      ∀ bit : BitIndex tm width,
        (totalStepFormula tm width bit).eval first =
          second (wire tm width bit) := by
  rw [transitionFormula, bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    have hterm := hall (transitionBit tm width bit)
      (List.mem_map.mpr
        ⟨bit, mem_bitList tm width bit, rfl⟩)
    rw [transitionBit_eval] at hterm
    exact of_decide_eq_true hterm
  · intro hall term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    rw [transitionBit_eval]
    exact decide_eq_true (hall bit)

/-- The circuit accepts every genuine adjacent boundary pair of the
official totalized TM2 tableau. -/
theorem transitionFormula_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val = totalStep tm.step cfg.val) :
    (transitionFormula tm width).eval
        (Fin.append (bitVector tm width cfg)
          (bitVector tm width next)) = true := by
  apply (transitionFormula_eval_true_iff tm width
    (bitVector tm width cfg)
    (bitVector tm width next)).2
  intro bit
  rw [bitVector_wire]
  exact totalStepFormula_correct tm width cfg next hnext bit

/-- Fixed-machine cost of one equality test, including the full
label-selection step expression. -/
noncomputable def bitFormulaBound
    (tm : Turing.FinTM2) : ℕ :=
  2 * (1 + (machineFormulaBound tm + 9) *
    (letI : Fintype tm.Λ := tm.ΛFin
     Fintype.card tm.Λ)) + 10

end SymPlGH.Problem.TM2TransitionRelationCircuit
