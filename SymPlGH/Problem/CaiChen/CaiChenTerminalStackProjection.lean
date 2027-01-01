module

public import SymPlGH.Problem.CaiChen.CaiChenRecursiveStackPredecessor
public import SymPlGH.Problem.CaiChen.CaiChenTerminalMarginalScalarProgram
public import SymPlGH.Encoding.Table

/-!
# Terminal scalar source in a recursive packet-stack call

The checked CSP code is a literal encoded field of the call state.
At suffix zero the scalar client projects that code, the prefix, and
the colour into the checked terminal assignment-weight program. The
packet stack is retained as runtime input but is not needed by this
base branch.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A recursive scalar call carries its checked CSP source
separately from the completed packet stack. -/
abbrev StackScalarRuntimeContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  CheckedRawCSP L × StackIndexedSuccessorContext P L

/-- The bit encoding of `StackScalarRuntimeContext P L`. -/
noncomputable def stackScalarRuntimeContextEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (StackScalarRuntimeContext P L) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    (stackIndexedSuccessorContextEncoding P L)

/-- Project a physically encoded checked source and scalar query
into the zero-suffix terminal client. The stack and active level are
read as fields, with the terminal suffix set explicitly to zero. -/
noncomputable def terminalStackScalarSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (StackScalarRuntimeContext P L)
      (OriginalMarginalRowContext P L × Fin d)
      (stackScalarRuntimeContextEncoding P L)
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) := by
  let C := checkedRawCSPBitEncoding L
  let S := originalMarginalPacketStackEncoding P L
  let N := natBitEncoding
  let D := finBitEncoding d
  let A := listBitEncoding D
  let Tail := prodBitEncoding A D
  let Query := prodBitEncoding N Tail
  let StackCall := stackIndexedSuccessorContextEncoding P L
  let In := stackScalarRuntimeContextEncoding P L
  let input : Program _ _ In C := projectFirst C StackCall
  let call : Program _ _ In StackCall := projectSecond C StackCall
  let query : Program _ _ In Query :=
    (projectSecond S Query).comp call
  let tail : Program _ _ In Tail :=
    (projectSecond N Tail).comp query
  let pre : Program _ _ In A :=
    (projectFirst A D).comp tail
  let colour : Program _ _ In D :=
    (projectSecond A D).comp tail
  let zero : Program _ ℕ In N := constant In N 0
  exact ((input.fanout zero).fanout pre).fanout colour

/-- The terminal stack source program forgets the stack and level and returns the input with index
    `0`, the prefix and the colour. -/
@[simp] theorem terminalStackScalarSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (terminalStackScalarSourceProgram P L).run
      (input, (stack, (level, (pre, colour)))) =
        (((input, 0), pre), colour) := by
  rfl

/-- The terminal branch is the exact checked assignment
weight machine, fed by the explicit runtime source field. -/
noncomputable def terminalStackScalarProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) :
    Program (StackScalarRuntimeContext P L) P.K
      (stackScalarRuntimeContextEncoding P L)
      P.bitEncoding :=
  (terminalMarginalScalarProgram P L fallback).comp
    (terminalStackScalarSourceProgram P L)

/-- The terminal stack scalar program computes the terminal marginal scalar. -/
@[simp] theorem terminalStackScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (terminalStackScalarProgram P L fallback).run
      (input, (stack, (level, (pre, colour)))) =
        (terminalMarginalScalarProgram P L fallback).run
          (((input, 0), pre), colour) := by
  rfl

/-- At a complete assignment query, the runtime terminal branch
returns the exact zero-suffix marginal coordinate. -/
theorem terminalStackScalarProgram_exact_zero
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (pre : List (Fin d)) (colour : Fin d)
    (hcount : pre.length + 1 =
      input.val.variableCount) :
    (terminalStackScalarProgram P L fallback).run
      (input, (stack, (0, (pre, colour)))) =
        suffixMarginal (rawListWeight L input) 0
          (pre ++ [colour]) := by
  let tuple : Fin pre.length → Fin d :=
    SymPlGH.Encoding.Table.entry pre rfl
  have hword : List.ofFn tuple = pre :=
    SymPlGH.Encoding.Table.ofFn_entry pre rfl
  rw [terminalStackScalarProgram_run]
  have hterminal := terminalMarginalScalarProgram_exact
    P L fallback input pre.length (by omega :
      (pre.length + 1) + 0 = input.val.variableCount)
      tuple colour
  rwa [hword] at hterminal

end SymPlGH.Problem.CaiChen
