module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringPublicParser
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder

/-!
# Keep the public numbered graph's unary vertex budget

The binary-field parser is useful for endpoint arithmetic, but a
quadratic grid must enumerate its vertex indices from the *physical*
unary source field. This variant preserves that budget as a framed
unary natural while parsing the endpoint list into canonical numeric
frames. All transformations are checked standard-TM2 programs.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPublicParser

open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

abbrev N_numberedThreeColouringUnaryFieldsParser := natBitEncoding
abbrev NumberedThreeColouringUnaryFieldsParser.NL := listBitEncoding N_numberedThreeColouringUnaryFieldsParser
open NumberedThreeColouringUnaryFieldsParser
noncomputable abbrev NumberedThreeColouringUnaryFieldsParser.RawInput :=
  bitizedEncoding fieldsWord fieldsWord_injective
abbrev UnaryFields :=
  prodBitEncoding unaryNatBitEncoding NL

/-- Split the graph pair and retain its vertex count in a physical
framed unary representation. -/
noncomputable def rawUnaryFieldsProgram :
    Program (ℕ × List ℕ) (ℕ × List ℕ)
      RawInput UnaryFields :=
  (PublicUnaryCount.toFramed.parallel
    Potts.bitizedNaturalListToFramed).comp
      (OneInThreePublicPairParser.pairFields
        ThreeCNF.encodeUnaryCount (encodeList encodeNat)
        ThreeCNF.encodeUnaryCount_injective
        encodeNatList_injective
        (by intro width; simp [ThreeCNF.encodeUnaryCount]))

/-- Running `rawUnaryFieldsProgram` on `fields` returns `fields`. -/
@[simp] theorem rawUnaryFieldsProgram_run
    (fields : ℕ × List ℕ) :
    rawUnaryFieldsProgram.run fields = fields := by
  rcases fields with ⟨width, endpoints⟩
  change (PublicUnaryCount.toFramed.run width,
    Potts.bitizedNaturalListToFramed.run endpoints) =
      (width, endpoints)
  simp [Potts.bitizedNaturalListToFramed, Program.ofPolytime]

/-- A source-paid parser on exactly the public numbered graph word.
The unary vertex count is still available for nested physical grid
enumeration. -/
noncomputable def graphUnaryFieldsProgram :
    Program NumberedThreeColouringGraph (ℕ × List ℕ)
      numberedThreeColouringBitEncoding UnaryFields := by
  have hinput (graph : NumberedThreeColouringGraph) :
      RawInput.encode (rawFields graph) =
        numberedThreeColouringBitEncoding.encode graph := by
    rfl
  have houtput (graph : NumberedThreeColouringGraph) :
      UnaryFields.encode
          (rawUnaryFieldsProgram.run (rawFields graph)) =
        UnaryFields.encode (rawFields graph) := by
    rw [rawUnaryFieldsProgram_run]
  exact {
    run := rawFields
    outputSize := PolynomialOutputSize.transport_encoding
      rawFields rawFields hinput houtput rawUnaryFieldsProgram.outputSize
    polytime := PolytimeComputable.transport_encoding
      rawFields rawFields hinput houtput rawUnaryFieldsProgram.polytime }

/-- Running `graphUnaryFieldsProgram` on `graph` returns `(graph.vertexCount,
    graph.numericEndpoints)`. -/
@[simp] theorem graphUnaryFieldsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphUnaryFieldsProgram.run graph =
      (graph.vertexCount, graph.numericEndpoints) := rfl

end SymPlGH.Problem.NumberedThreeColouringPublicParser
