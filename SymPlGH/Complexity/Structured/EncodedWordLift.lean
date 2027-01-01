module

public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Reinterpreting an exact bit-word printer as a typed output program

A word writer may already print byte-for-byte the encoding of a typed
output. This transports its same standard TM2 to that output without
decoding the word at run time or changing its bit-cost proof.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity

/-- A program printing the encoding of its output, read as a typed program to that output. -/
noncomputable def Program.ofEncodedWord
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    (outputEncoding : BitEncoding Output)
    (word : Program Input (List Bool)
      inputEncoding bitstringEncoding)
    (function : Input → Output)
    (hword : ∀ input, word.run input = outputEncoding.encode (function input)) :
    Program Input Output inputEncoding outputEncoding := by
  let witness := Classical.choice word.polytime
  have hpoly : PolytimeComputable inputEncoding outputEncoding function :=
    ⟨{ witness with
      outputsFun := fun input => by
        have h := witness.outputsFun input
        simpa [bitstringEncoding_encode, hword input] using h }⟩
  exact Program.ofPolytime inputEncoding outputEncoding function hpoly

/-- A word program that prints the encoding of a function's value, reinterpreted as a typed
    program, computes that function. -/
@[simp] theorem Program.ofEncodedWord_run
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    (outputEncoding : BitEncoding Output)
    (word : Program Input (List Bool)
      inputEncoding bitstringEncoding)
    (function : Input → Output)
    (hword : ∀ input, word.run input = outputEncoding.encode (function input))
    (input : Input) :
    (Program.ofEncodedWord outputEncoding word function hword).run input =
      function input := rfl

end SymPlGH.Complexity.Structured
