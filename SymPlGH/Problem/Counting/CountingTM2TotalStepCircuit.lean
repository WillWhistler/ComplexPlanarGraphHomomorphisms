module

public import SymPlGH.Problem.Counting.CountingTM2MachineStepSize

/-!
# Full fixed-machine total-step circuits

A finite label cascade selects the statement belonging to the current
machine label. The `none` label keeps the row stationary, matching the
official totalized tableau transition. Each output bit is compiled to
a real sequential Boolean circuit whose gate budget is constant for a
fixed machine, independent of public row width.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2TotalStepCircuit

open scoped Classical
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2FiniteControlCircuit
open SymPlGH.Problem.TM2SymbolicMachineStep
open SymPlGH.Problem.TM2BoundaryStepCircuit
open SymPlGH.Problem.TM2MachineStepSize
open SymPlGH.Problem.TM2DeterministicTableau

/-- The finite set of actual machine labels, in a fixed order. -/
noncomputable def labelList (tm : Turing.FinTM2) :
    List tm.Λ := by
  letI : Fintype tm.Λ := tm.ΛFin
  exact (Finset.univ : Finset tm.Λ).toList

/-- Every label occurs in the label list. -/
theorem mem_labelList (tm : Turing.FinTM2)
    (label : tm.Λ) : label ∈ labelList tm := by
  letI : Fintype tm.Λ := tm.ΛFin
  simp [labelList]

/-- One-hot public input bit testing the current label. -/
noncomputable def labelTest (tm : Turing.FinTM2)
    (width : ℕ) (label : tm.Λ) :
    BooleanExpression
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) :=
  .input (wire tm width (.inl (some label)))

/-- The label test checks the current label. -/
theorem labelTest_eval (tm : Turing.FinTM2)
    (width : ℕ) (label : tm.Λ)
    (cfg : BoundedCfg tm width) :
    (labelTest tm width label).eval
        (bitVector tm width cfg) =
      decide (cfg.val.l = some label) := by
  simpa [labelTest, BooleanExpression.eval, bits] using
    (bitVector_wire tm width cfg
      (.inl (some label) : BitIndex tm width))

/-- Select one physical statement or, for the halted `none` label,
retain the current public bit. -/
noncomputable def totalStepFormulaAux
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width) :
    List tm.Λ →
      BooleanExpression
        (@Fintype.card (BitIndex tm width)
          (bitIndexFintype tm width))
  | [] => .input (wire tm width bit)
  | label :: rest =>
      BooleanExpression.cond
        (labelTest tm width label)
        ((stepAtLabel tm width label)
          (liftBit tm width (workingCapacity tm width)
            (width_le_workingCapacity tm width) bit))
        (totalStepFormulaAux tm width bit rest)

/-- The Boolean expression of one bit of the next configuration of a fixed machine. -/
noncomputable def totalStepFormula
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width) :
    BooleanExpression
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) :=
  totalStepFormulaAux tm width bit (labelList tm)

private theorem aux_eval_some
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width)
    (labels : List tm.Λ)
    (cfg : BoundedCfg tm width)
    (chosen : tm.Λ)
    (hchosen : cfg.val.l = some chosen)
    (hmem : chosen ∈ labels) :
    (totalStepFormulaAux tm width bit labels).eval
        (bitVector tm width cfg) =
      ((stepAtLabel tm width chosen)
        (liftBit tm width (workingCapacity tm width)
          (width_le_workingCapacity tm width) bit)).eval
        (bitVector tm width cfg) := by
  induction labels with
  | nil => cases hmem
  | cons label rest ih =>
      rcases List.mem_cons.mp hmem with hfirst | hrest
      · subst label
        simp [totalStepFormulaAux,
          BooleanExpression.eval_cond,
          labelTest_eval, hchosen]
      · by_cases heq : label = chosen
        · subst label
          simp [totalStepFormulaAux,
            BooleanExpression.eval_cond,
            labelTest_eval, hchosen]
        · have htest :
            (labelTest tm width label).eval
              (bitVector tm width cfg) = false := by
            rw [labelTest_eval, hchosen]
            exact decide_eq_false
              (fun h => heq (Option.some.inj h).symm)
          simp only [totalStepFormulaAux,
            BooleanExpression.eval_cond, htest,
            Bool.false_eq_true, ↓reduceIte]
          exact ih hrest

private theorem aux_eval_none
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width)
    (labels : List tm.Λ)
    (cfg : BoundedCfg tm width)
    (hhalt : cfg.val.l = none) :
    (totalStepFormulaAux tm width bit labels).eval
        (bitVector tm width cfg) =
      bits tm width cfg bit := by
  induction labels with
  | nil =>
      exact bitVector_wire tm width cfg bit
  | cons label rest ih =>
      have htest :
          (labelTest tm width label).eval
            (bitVector tm width cfg) = false := by
        rw [labelTest_eval, hhalt]
        simp
      simp only [totalStepFormulaAux,
        BooleanExpression.eval_cond, htest,
        Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- This formula computes the official totalized TM2 step, including
the stationary halted state, on any pair of width-`W` boundary rows. -/
theorem totalStepFormula_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val = totalStep tm.step cfg.val)
    (bit : BitIndex tm width) :
    (totalStepFormula tm width bit).eval
        (bitVector tm width cfg) =
      bits tm width next bit := by
  rcases cfg with ⟨⟨current, state, storage⟩, hbounded⟩
  cases current with
  | none =>
      have hstep :
          tm.step ({ l := none, var := state, stk := storage } :
            tm.Cfg) = none := by
        rfl
      have hcfg : next =
          (⟨{ l := none, var := state, stk := storage },
            hbounded⟩ : BoundedCfg tm width) := by
        apply Subtype.ext
        simpa [totalStep, hstep, Option.getD] using hnext
      subst next
      exact aux_eval_none tm width bit (labelList tm)
        ⟨{ l := none, var := state, stk := storage },
          hbounded⟩ rfl
  | some label =>
      have hactual : next.val =
          @Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ
            tm.kDecidableEq (tm.m label)
              state storage := by
        have hstep : tm.step
            ({ l := some label, var := state, stk := storage } :
              tm.Cfg) = some
            (@Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ
              tm.kDecidableEq (tm.m label) state storage) := by
          rfl
        simpa [totalStep, hstep, Option.getD] using hnext
      change (totalStepFormulaAux tm width bit
        (labelList tm)).eval
          (bitVector tm width
            ⟨{ l := some label, var := state, stk := storage },
              hbounded⟩) =
          bits tm width next bit
      rw [aux_eval_some tm width bit (labelList tm)
        ⟨{ l := some label, var := state, stk := storage },
          hbounded⟩ label rfl (mem_labelList tm label)]
      exact stepAtLabel_boundary_bit tm width label
        ⟨{ l := some label, var := state, stk := storage },
          hbounded⟩ next hactual bit

end SymPlGH.Problem.TM2TotalStepCircuit
