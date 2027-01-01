module

public import SymPlGH.Problem.CaiChen.CaiChenRuntimePacketAppendInterface
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant

/-!
# Finite runtime grammar for a packet stack

One fixed root printer handles the empty stack. One fixed record
printer reads the checked CSP and the current nonempty packet stack.
This is the runtime-indexed construction gate for an input-dependent
number of suffix levels. Neither program contains a per-level list
of scalar clients or a packet stack as a fixed constant.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A finite machine grammar for source-paid packets through the
nonterminal suffix levels. The root and recursive record printers
have ordinary public runtime inputs. -/
structure RuntimeIndexedPacketGrammar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) where
  root : Program (CheckedRawCSP L)
    (OriginalMarginalPacketStack P L)
    (checkedRawCSPBitEncoding L)
    (originalMarginalPacketStackEncoding P L)
  root_sourcePaid : ∀ input : CheckedRawCSP L,
    2 ≤ input.val.variableCount →
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input (root.run input) ∧
    (root.run input).length = 1
  append : UniformRuntimePacketAppendClient P L fallback
    operation

/-- Branch between the fixed root machine and the fixed runtime
record append by testing the encoded stack length. -/
noncomputable def RuntimeIndexedPacketGrammar.nextProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation) :
    Program (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L))
      (originalMarginalPacketStackEncoding P L) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let In := prodBitEncoding C Stack
  let checked : Program _ (CheckedRawCSP L) In C :=
    projectFirst C Stack
  let stack : Program _ (OriginalMarginalPacketStack P L)
      In Stack := projectSecond C Stack
  let length : Program _ ℕ In natBitEncoding :=
    (lengthFramedList
      (originalMarginalPacketRecordEncoding P L)).comp
        stack
  let one : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 1
  let isEmpty : Program _ Bool In boolBitEncoding :=
    lessThan.comp (length.fanout one)
  let root := grammar.root.comp checked
  let append := grammar.append.stepProgram
  exact (selectByBool Stack).comp
    (isEmpty.fanout (root.fanout append))

/-- The runtime grammar program computes the next packet of the stack. -/
@[simp] theorem RuntimeIndexedPacketGrammar.nextProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) :
    grammar.nextProgram.run (input, stack) =
      if stack.length < 1 then grammar.root.run input
      else grammar.append.stepProgram.run
        (input, stack) := by
  have hlength :
      ((lengthFramedList
        (originalMarginalPacketRecordEncoding P L)).comp
          (projectSecond (checkedRawCSPBitEncoding L)
            (originalMarginalPacketStackEncoding P L))).run
              (input, stack) = stack.length := by
    rfl
  simp [RuntimeIndexedPacketGrammar.nextProgram,
    hlength]

/-- The finite grammar advances any source-paid packet stack that
still has a nonterminal successor split. -/
theorem RuntimeIndexedPacketGrammar.next_sourcePaid
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hpaid : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (hroom : stack.length + 2 ≤
      input.val.variableCount) :
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input (grammar.nextProgram.run
        (input, stack)) ∧
    (grammar.nextProgram.run (input, stack)).length =
      stack.length + 1 := by
  by_cases hempty : stack.length < 1
  · have hzero : stack.length = 0 := by omega
    have htwo : 2 ≤ input.val.variableCount := by omega
    rw [grammar.nextProgram_run, ite_eq_left hempty]
    obtain ⟨hroot, hlen⟩ := grammar.root_sourcePaid input htwo
    exact ⟨hroot, by omega⟩
  · have hnonempty : 1 ≤ stack.length := by omega
    rw [grammar.nextProgram_run, ite_eq_right hempty]
    have happend := grammar.append.step_sourcePaid input stack
      hpaid hnonempty hroom
    refine ⟨happend.1, ?_⟩
    rw [grammar.append.stepProgram_run]
    simp

end SymPlGH.Problem.CaiChen
