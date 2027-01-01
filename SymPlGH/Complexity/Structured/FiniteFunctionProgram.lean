module

public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Physical programs for fixed finite-control functions

Every finite input value is represented in a fixed table. The resulting
standard-TM2 machine searches that table and prints the precomputed output
codeword. Both encodings remain explicit.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Compile a function on a fixed finite input type into a physical
polynomial-time lookup program. -/
noncomputable def finiteFunctionProgram
    {Input Output : Type}
    [Fintype Input] [BEq Input] [LawfulBEq Input]
    [Inhabited Input]
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    Program Input Output inputEncoding outputEncoding :=
  fixedFiniteValueTableProgram
    inputEncoding outputEncoding
    Finset.univ.toList function (function default)

/-- The finite-function program computes the given function on its finite domain. -/
@[simp] theorem finiteFunctionProgram_run
    {Input Output : Type}
    [Fintype Input] [BEq Input] [LawfulBEq Input]
    [Inhabited Input]
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (value : Input) :
    (finiteFunctionProgram inputEncoding outputEncoding function).run value =
      function value := by
  exact fixedFiniteValueTableProgram_mem
    inputEncoding outputEncoding
    Finset.univ.toList function (function default)
    value (Finset.mem_toList.mpr (Finset.mem_univ value))

end SymPlGH.Complexity.Structured
