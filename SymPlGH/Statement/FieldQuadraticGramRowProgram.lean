module

public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid quadratic Gram entries in a fixed exact field

A framed list of triples `(q(x+y), q(x), q(y))` is converted to its
quadratic polarization entries in the presentation field. The
machine reads every triple from its input and uses only the fixed
field multiplication and division programs. The phase triples of an
official group-copy instance are inputs.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

noncomputable abbrev GramTripleEncoding :
    BitEncoding (P.K × (P.K × P.K)) :=
  prodBitEncoding P.bitEncoding
    (prodBitEncoding P.bitEncoding P.bitEncoding)

/-- One exact field polarization entry from a source-paid triple. -/
noncomputable def Presentation.fieldQuadraticGramEntryProgram :
    Program (P.K × (P.K × P.K)) P.K
      (GramTripleEncoding P) P.bitEncoding := by
  let B := P.bitEncoding
  let pair := prodBitEncoding B B
  let numerator : Program _ _ (GramTripleEncoding P) B :=
    projectFirst B pair
  let denominator : Program _ _ (GramTripleEncoding P) B :=
    P.multiplicationProgram.comp (projectSecond B pair)
  exact P.divisionProgram.comp
    (numerator.fanout denominator)

/-- Running `P.fieldQuadraticGramEntryProgram` on `triple` returns `triple.1 / (triple.2.1 *
    triple.2.2)`. -/
@[simp] theorem Presentation.fieldQuadraticGramEntryProgram_run
    (triple : P.K × (P.K × P.K)) :
    P.fieldQuadraticGramEntryProgram.run triple =
      triple.1 / (triple.2.1 * triple.2.2) := rfl

/-- Ordered Gram entries for a framed source list of phase triples. -/
noncomputable def Presentation.fieldQuadraticGramRowProgram :
    Program (List (P.K × (P.K × P.K))) (List P.K)
      (listBitEncoding (GramTripleEncoding P))
      (listBitEncoding P.bitEncoding) :=
  mapFramedList P.fieldQuadraticGramEntryProgram

/-- The Gram row program maps each triple `(a, (b, c))` to `a / (b c)`. -/
@[simp] theorem Presentation.fieldQuadraticGramRowProgram_run
    (triples : List (P.K × (P.K × P.K))) :
    P.fieldQuadraticGramRowProgram.run triples =
      triples.map fun triple =>
        triple.1 / (triple.2.1 * triple.2.2) := by
  simp [fieldQuadraticGramRowProgram]

end SymPlGH.Statement
