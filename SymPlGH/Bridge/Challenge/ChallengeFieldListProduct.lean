module

public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Input-length products under the challenge value encoding

The public exact-value word is translated to fixed rational coordinates,
multiplied by a certified field list fold, then translated back.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Standard polynomial-time product of an arbitrary framed list of
presented-field values in the challenge's public representation. -/
noncomputable def bitizedFieldListProductProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K) P.K
      (listBitEncoding (valueBitEncoding P))
      (valueBitEncoding P) :=
  let adapters := presentation_value_encoding_adapters P
  (adapters.toStatementProgram.comp P.fieldListProduct).comp
    (mapFramedList adapters.toCoordinatesProgram)

/-- The list product program computes the product of a list of field elements. -/
@[simp] theorem bitizedFieldListProductProgram_run
    {d : ℕ} (P : Presentation d)
    (entries : List P.K) :
    (bitizedFieldListProductProgram P).run entries = entries.prod := by
  simp [bitizedFieldListProductProgram,
    ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]

end SymPlGH.Bridge
