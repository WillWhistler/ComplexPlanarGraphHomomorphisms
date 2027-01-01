module

public import SymPlGH.Bridge.Challenge.ChallengeClosedCountsUniform
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelsUniform

/-!
# One program for the count, arity, flag, and label fields

The count, arity, port-flag, and vertex-label machines share the same
`RawCode` input encoding. Product fanout packages them into one uniform
polynomial-time TM2 endpoint. The attachment and pairing tables are the
two other nonconstant shape fields.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedReadyFields

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The count, arity, flag and label fields of a closed shape. -/
abbrev Fields :=
  (ℕ × ℕ) ×
    (List ℕ × (List (List ℕ) × List (Bool × ℕ)))

/-- The bit encoding of `Fields`. -/
def encoding : BitEncoding Fields :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding
      (listBitEncoding natBitEncoding)
      (prodBitEncoding
        (listBitEncoding (listBitEncoding natBitEncoding))
        (listBitEncoding ClosedLabelsUniform.labelEncoding)))

/-- The count, arity, flag and label fields of the closed shape of a code. -/
def fields (code : RawCode) : Fields :=
  (((closedRawShape code).flag_count,
      (closedRawShape code).vertexCount),
    ((closedRawShape code).arity,
      ((closedRawShape code).portFlag,
        closedRawLabelRows code)))

/-- A single proof-carrying program computes every field of `Fields`,
uniformly over the input edge count and row lengths. -/
noncomputable def program :
    Program RawCode Fields rawCodeBitEncoding encoding :=
  ((ClosedCountsUniform.flagCountProgram.fanout
      ClosedCountsUniform.vertexCountProgram).fanout
    (ClosedArityUniform.program.fanout
      (ClosedPortTableUniform.program.fanout
        ClosedLabelsUniform.program))).transport
      fields (fun _ => rfl)

end SymPlGH.Bridge.ClosedReadyFields
