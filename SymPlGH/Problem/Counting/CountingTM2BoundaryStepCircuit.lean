module

public import SymPlGH.Problem.Counting.CountingTM2SymbolicMachineStep

/-!
# One-step circuits on public tableau boundaries

The symbolic interpreter uses a wider temporary stack buffer than the
public tableau row. This module restricts its output to an official
boundary bit whenever the actual next configuration again fits the
public width. Each restricted formula is compiled to an actual
sequential Boolean circuit. Its size is exactly the formula size plus
the seed gate; a uniform polynomial bound remains a separate task.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2BoundaryStepCircuit

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2WorkingBufferInput
open SymPlGH.Problem.TM2SymbolicConfiguration
open SymPlGH.Problem.TM2SymbolicMachineStep
open SymPlGH.Problem.BooleanExpression

/-- Include a public row bit among the wider temporary-buffer bits. -/
def liftBit (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity) :
    BitIndex tm width → BitIndex tm capacity
  | .inl label => .inl label
  | .inr (.inl state) => .inr (.inl state)
  | .inr (.inr ⟨k, index, candidate⟩) =>
      .inr (.inr ⟨k,
        ⟨index.val, lt_of_lt_of_le index.isLt hcapacity⟩,
        candidate⟩)

/-- Retyping a boundary row into the working buffer preserves every
public one-hot bit exactly. -/
theorem bits_liftBit
    (tm : Turing.FinTM2) (width capacity : ℕ)
    (hcapacity : width ≤ capacity)
    (cfg : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    bits tm capacity
      (widenCfg tm width capacity hcapacity cfg)
      (liftBit tm width capacity hcapacity bit) =
    bits tm width cfg bit := by
  cases bit with
  | inl label => rfl
  | inr other =>
      cases other with
      | inl state => rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          change decide
            (slot tm capacity
              (widenCfg tm width capacity hcapacity cfg)
              k ⟨index.val,
                lt_of_lt_of_le index.isLt hcapacity⟩ =
              candidate) =
            decide (slot tm width cfg k index = candidate)
          have hslot :
              slot tm capacity
                  (widenCfg tm width capacity hcapacity cfg)
                  k ⟨index.val,
                    lt_of_lt_of_le index.isLt hcapacity⟩ =
                slot tm width cfg k index := by
            rw [SymPlGH.Problem.TM2StackShiftCircuit.slot_eq_paddedSlots,
              SymPlGH.Problem.TM2StackShiftCircuit.slot_eq_paddedSlots,
              typedStack_widen]
            rfl
          rw [hslot]

/-- The formula for an official width-`W` next-row bit is correct
whenever the full physical instruction returns a width-`W` result. -/
theorem stepAtLabel_boundary_bit
    (tm : Turing.FinTM2) (width : ℕ)
    (label : tm.Λ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val =
      @Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ
        tm.kDecidableEq (tm.m label) cfg.val.var cfg.val.stk)
    (bit : BitIndex tm width) :
    ((stepAtLabel tm width label)
      (liftBit tm width (workingCapacity tm width)
        (width_le_workingCapacity tm width) bit)).eval
        (bitVector tm width cfg) =
      bits tm width next bit := by
  obtain ⟨result, hresult, hreal⟩ :=
    stepAtLabel_realizes tm width label cfg
  have hresultEq : result =
      widenCfg tm width (workingCapacity tm width)
        (width_le_workingCapacity tm width) next := by
    apply Subtype.ext
    exact hresult.trans hnext.symm
  calc
    _ = bits tm (workingCapacity tm width) result
          (liftBit tm width (workingCapacity tm width)
            (width_le_workingCapacity tm width) bit) :=
      hreal _
    _ = bits tm width next bit := by
      rw [hresultEq]
      exact bits_liftBit tm width
        (workingCapacity tm width)
        (width_le_workingCapacity tm width) next bit

end SymPlGH.Problem.TM2BoundaryStepCircuit
