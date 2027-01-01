module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageNumericStructuralBound

/-!
# Iterable source-wide raw temporary-copy state

One guarded update retains the positive anchor and the complete numeric
CSP source. The current certified raw graph changes by one checked copy
substitution, or stays fixed when no temporary label remains.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

/-- The guarded update preserves the numeric CSP source of its
current host. -/
theorem RawNumericAnchoredHost.guardedStep_source
    (input : RawNumericAnchoredHost P language) :
    (input.guardedStep P language resource
      signatureEncoding).1.val.1 = input.val.2.val.1 := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.val.2.val.2
  · rw [RawNumericAnchoredHost.guardedStep_positive
      P language resource signatureEncoding input hpositive]
    rfl
  · have hzero :
        foreignVertexCount P.palette input.val.2.val.2 = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [RawNumericAnchoredHost.guardedStep_zero
      P language resource signatureEncoding input hzero]

/-- Advance the current host while keeping the fixed positive anchor
and its source equality certificate. -/
noncomputable def RawNumericAnchoredHost.step
    (input : RawNumericAnchoredHost P language) :
    RawNumericAnchoredHost P language :=
  ⟨(input.val.1,
      (input.guardedStep P language resource signatureEncoding).1),
    input.property.trans
      (input.guardedStep_source P language resource
        signatureEncoding).symm⟩

/-- One standard-TM2 state update, including the unchanged anchor and
the new certified current raw graph. -/
noncomputable def rawNumericAnchoredStateStepProgram :
    Program (RawNumericAnchoredHost P language)
      (RawNumericAnchoredHost P language)
      (rawNumericAnchoredHostBitEncoding P language)
      (rawNumericAnchoredHostBitEncoding P language) := by
  let anchor : Program _ (RawNumericCertifiedPositiveHost P language) _
      (rawNumericCertifiedPositiveHostBitEncoding P language) :=
    (projectFirst
      (rawNumericCertifiedPositiveHostBitEncoding P language)
      (rawNumericCertifiedHostBitEncoding P language)).restrictInput
        (predicate := fun pair =>
          pair.1.val.val.1 = pair.2.val.1)
  let next : Program _ (RawNumericCertifiedHost P language) _
      (rawNumericCertifiedHostBitEncoding P language) :=
    (projectFirst
      (rawNumericCertifiedHostBitEncoding P language)
      (valueBitEncoding P)).comp
        (rawNumericGuardedStepProgram P language resource
          signatureEncoding)
  let raw := anchor.fanout next
  let function := RawNumericAnchoredHost.step P language resource
    signatureEncoding
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- The anchored state step program performs one anchored step. -/
@[simp] theorem rawNumericAnchoredStateStepProgram_run
    (input : RawNumericAnchoredHost P language) :
    (rawNumericAnchoredStateStepProgram P language resource
      signatureEncoding).run input =
      input.step P language resource signatureEncoding := rfl

end SymPlGH.Bridge
