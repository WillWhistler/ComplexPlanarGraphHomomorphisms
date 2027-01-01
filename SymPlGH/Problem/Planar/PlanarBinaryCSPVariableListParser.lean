module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPVariableListWrap
public import SymPlGH.Problem.Counting.CountingOneInThreePublicListParser

/-!
# Costed separation of public CSP variable words

The statement's variable list is first wrapped by a fixed word machine.
The depth-aware list scanner then emits each variable entry as an opaque,
individually bitized word. Decoding the natural payload is a separate step.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def publicVariableListToFramedWords (n : ℕ) :
    Program (List (Fin n)) (List (Fin n))
      (bitizedEncoding (encodeList encodeVariable)
        encodeVariableList_injective)
      (listBitEncoding
        (bitizedEncoding encodeWrappedVariable
          encodeWrappedVariable_injective)) :=
  (SymPlGH.Problem.OneInThreePublicListParser.wrappedList
    encodeWrappedVariable
    encodeWrappedVariable_injective
    encodeWrappedVariableList_injective
    wrapped_encodeWrappedVariable).comp
      (wrapVariableListProgram n)

/-- The public variable list reader returns its input list. -/
@[simp] theorem publicVariableListToFramedWords_run
    (n : ℕ) (values : List (Fin n)) :
    (publicVariableListToFramedWords n).run values = values := rfl

end BinaryPlanarCSP.Statement
