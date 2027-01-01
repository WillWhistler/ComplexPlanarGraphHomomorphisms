module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Registering a polynomial-time machine as a structured program

The polynomial output-size field follows from the finite machine itself.
This lets a public TM2 witness enter the structured-program algebra without
a separate representation-growth certificate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured.Program

/-- Package any standard polynomial-time bit-machine function as a
structured program. -/
noncomputable def ofPolytime
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (polytime : Complexity.PolytimeComputable
      inputEncoding outputEncoding function) :
    Program Input Output inputEncoding outputEncoding where
  run := function
  outputSize :=
    Complexity.TM2OutputSize.polytime_output_size polytime
  polytime := polytime

/-- The structured program obtained from a polynomial-time computable function computes that
    function. -/
@[simp]
theorem ofPolytime_run
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (polytime : Complexity.PolytimeComputable
      inputEncoding outputEncoding function)
    (input : Input) :
    (ofPolytime inputEncoding outputEncoding
      function polytime).run input = function input :=
  rfl

end SymPlGH.Complexity.Structured.Program
