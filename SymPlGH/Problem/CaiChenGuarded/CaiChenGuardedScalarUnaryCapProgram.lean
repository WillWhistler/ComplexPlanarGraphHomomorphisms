module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarSemanticPath
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Costed unary cap from the original scalar source

The checked CSP is an encoded field of the scalar call. Its literal
bit length feeds one fixed unary monomial budget, which is passed
unchanged to the physical guarded controller.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print a fixed source-word monomial in unary from the checked CSP
field of one physical scalar call. -/
noncomputable def guardedScalarUnaryCapProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (constant exponent : ℕ) :
    Program (StackScalarRuntimeContext P L) ℕ
      (stackScalarRuntimeContextEncoding P L)
      unaryNatBitEncoding :=
  (physicalMonomialBudget (checkedRawCSPBitEncoding L)
    constant exponent).comp
    (projectFirst (checkedRawCSPBitEncoding L)
      (stackIndexedSuccessorContextEncoding P L))

/-- The unary cap is `constant * (S + 1) ^ exponent`, where `S` is the encoded size of the input. -/
@[simp] theorem guardedScalarUnaryCapProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (constant exponent : ℕ)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (guardedScalarUnaryCapProgram P L constant exponent).run
      (input, (stack, (level, (pre, colour)))) =
        constant *
          ((checkedRawCSPBitEncoding L).size input + 1) ^
            exponent := by
  change (physicalMonomialBudget
    (checkedRawCSPBitEncoding L) constant exponent).run
      input = _
  exact physicalMonomialBudget_run
    (checkedRawCSPBitEncoding L) constant exponent input

/-- One fixed standard TM2 prints the cap and runs the scalar
controller. Its public input is only the source-bearing scalar call. -/
noncomputable def physicalGuardedScalarWithUnaryCap
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (constant exponent : ℕ) :
    Program (StackScalarRuntimeContext P L)
      (ℕ × GuardedScalarControllerState P L)
      (stackScalarRuntimeContextEncoding P L)
      (cappedThreadStateEncoding
        (guardedScalarControllerStateEncoding P L)) :=
  (physicalGuardedScalarFromSourceProgram P L fallback
    operation).comp
      ((guardedScalarUnaryCapProgram P L constant
        exponent).fanout
          (Program.identity
            (stackScalarRuntimeContextEncoding P L)))

/-- The guarded scalar program with a unary cap runs the guarded scalar program from the source
    with cap `constant * (size + 1) ^ exponent`. -/
@[simp] theorem physicalGuardedScalarWithUnaryCap_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (constant exponent : ℕ)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (physicalGuardedScalarWithUnaryCap P L fallback
      operation constant exponent).run
        (input, (stack, (level, (pre, colour)))) =
      (physicalGuardedScalarFromSourceProgram P L fallback
        operation).run
          (constant *
            ((checkedRawCSPBitEncoding L).size input + 1) ^
              exponent,
            (input, (stack, (level, (pre, colour))))) := by
  simp only [physicalGuardedScalarWithUnaryCap,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, guardedScalarUnaryCapProgram_run]

end SymPlGH.Problem.CaiChen
