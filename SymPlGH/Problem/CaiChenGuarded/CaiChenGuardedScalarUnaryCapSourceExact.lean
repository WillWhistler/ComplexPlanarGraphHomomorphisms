module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarUnaryCapExact
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarCapGrowth

/-!
# Source-printed unary cap for exact physical scalar calls

For a fixed presentation, language, fallback colour and operation,
one standard TM2 prints a unary state cap from the original checked
CSP word and runs the physical scalar controller. The valid completed
packet stack and its per-record source-word invariant remain inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The guarded scalar program with a unary cap is exact. -/
theorem physicalGuardedScalarWithUnaryCap_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ constant exponent : ℕ,
      ∀ (input : CheckedRawCSP L)
        (stack : OriginalMarginalPacketStack P L),
      IsValidOriginalMarginalPacketStack P L fallback
        operation input stack →
      stack.length ≤ input.val.variableCount →
      (∀ record ∈ stack,
        (originalMarginalPacketRecordEncoding P L).size
          record ≤ completedPacketRecordSourceBudget P L
            ((checkedRawCSPBitEncoding L).size input)) →
      ∀ (level : ℕ) (pre : List (Fin d))
        (colour : Fin d),
      level ≤ stack.length →
      (pre.length + 1) + level =
        input.val.variableCount →
      ∃ returned : StackScalarRuntimeContext P L,
        (physicalGuardedScalarWithUnaryCap P L fallback
          operation constant exponent).run
            (input, (stack,
              (level, (pre, colour)))) =
          (constant *
              ((checkedRawCSPBitEncoding L).size input + 1) ^
                exponent,
            ([],
              (returned, some
                (suffixMarginal (rawListWeight L input)
                  level (pre ++ [colour]))))) := by
  obtain ⟨packetConstant, packetExponent,
      sumConstant, sumExponent, hexact⟩ :=
    physicalGuardedScalarFromSource_exact_upperCap
      P L fallback operation
  obtain ⟨constant, exponent, hcap⟩ :=
    guardedScalarOriginalSourceStateBudget_poly
      P L packetConstant packetExponent sumConstant
        sumExponent
  refine ⟨constant, exponent, ?_⟩
  intro input stack hvalid hdepth hrecords level pre
    colour hlevel hcount
  let S := (checkedRawCSPBitEncoding L).size input
  have hbudget :
      guardedScalarOriginalSourceStateBudget P L
        packetConstant packetExponent sumConstant
          sumExponent S ≤ constant * (S + 1) ^ exponent :=
    hcap S
  obtain ⟨returned, hrun⟩ :=
    hexact input stack hvalid hdepth hrecords level pre
      colour hlevel hcount
      (constant * (S + 1) ^ exponent)
      (by
        simpa only [guardedScalarOriginalSourceStateBudget]
          using hbudget)
  refine ⟨returned, ?_⟩
  rw [physicalGuardedScalarWithUnaryCap_run]
  exact hrun

end SymPlGH.Problem.CaiChen
