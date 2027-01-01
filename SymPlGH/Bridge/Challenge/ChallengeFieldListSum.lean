module

public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Input-length sums under the challenge value encoding

Each value word is translated to rational coordinates, the presented
field list sum is evaluated with a certified prefix bound, and the
result is translated back to the public exact-value word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Standard polynomial-time sum of an arbitrary framed list of
presented-field values in the challenge's public representation. -/
noncomputable def bitizedFieldListSumProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K) P.K
      (listBitEncoding (valueBitEncoding P))
      (valueBitEncoding P) :=
  let adapters := presentation_value_encoding_adapters P
  (adapters.toStatementProgram.comp P.fieldListSum).comp
    (mapFramedList adapters.toCoordinatesProgram)

/-- The list sum program computes the sum of a list of field elements. -/
@[simp] theorem bitizedFieldListSumProgram_run
    {d : ℕ} (P : Presentation d)
    (entries : List P.K) :
    (bitizedFieldListSumProgram P).run entries = entries.sum := by
  simp [bitizedFieldListSumProgram,
    ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]

end SymPlGH.Bridge
