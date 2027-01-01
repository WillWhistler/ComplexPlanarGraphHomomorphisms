module

public import SymPlGH.Problem.Planar.PlanarPottsPendantInput
public import SymPlGH.Statement.EncodingSize
public import Mathlib.Tactic
public import SymPlGH.Problem.Counting.CountingCircuitFieldsSerializer
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram

/-!
# Physical serializer for numbered planar Potts fields

The canonical framed pair `(dart count, concatenated numeric tables)`
is printed as exactly the official `PlanarPottsInput` word using the
natural/list encoders and pair punctuation machine. The input
tables can come from any checked planar-map construction.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarPottsPublicWordSerializer.N := natBitEncoding
open PlanarPottsPublicWordSerializer
abbrev PlanarPottsPublicWordSerializer.NL := listBitEncoding N
abbrev PlanarPottsPublicWordSerializer.B := alphabetWordBitEncoding

/-- Standard polynomial-time TM2 serializer for public Potts fields. -/
noncomputable def publicFieldsWord :
    Program (ℕ × List ℕ) (List Alphabet)
      (prodBitEncoding N NL) B :=
  CircuitFieldsSerializer.pairWords.comp
    (CircuitFieldsSerializer.naturalWord.parallel
      CircuitFieldsSerializer.naturalListWord)

/-- The public fields word is the pair encoding of a number and a number list. -/
@[simp]
theorem publicFieldsWord_run (fields : ℕ × List ℕ) :
    publicFieldsWord.run fields =
      encodePair encodeNat (encodeList encodeNat) fields := by
  rcases fields with ⟨count, table⟩
  rfl

end SymPlGH.Problem.Potts
