module

public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Fixed families of structured programs

A construction-time fixed list of programs can print their outputs
as a physical framed list. This construction is generic in the
semantic input and output encodings and composes only standard-TM2
programs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Assemble a fixed list of programs with the same input into one
framed-list output program. -/
noncomputable def listFixedPrograms
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output) :
    List (Program Input Output
      inputEncoding outputEncoding) →
      Program Input (List Output)
        inputEncoding (listBitEncoding outputEncoding)
  | [] =>
      constant inputEncoding
        (listBitEncoding outputEncoding) []
  | program :: programs =>
      (appendFramedList outputEncoding).comp
        (((singletonFramedList outputEncoding).comp
          program).fanout
            (listFixedPrograms inputEncoding
              outputEncoding programs))

/-- The program returns the list of outputs of the fixed programs, in order, on the given input. -/
@[simp] theorem listFixedPrograms_run
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (programs : List (Program Input Output
      inputEncoding outputEncoding))
    (input : Input) :
    (listFixedPrograms inputEncoding
      outputEncoding programs).run input =
        programs.map fun program => program.run input := by
  induction programs with
  | nil => rfl
  | cons program programs ih =>
      simp [listFixedPrograms, ih]

end SymPlGH.Complexity.Structured
