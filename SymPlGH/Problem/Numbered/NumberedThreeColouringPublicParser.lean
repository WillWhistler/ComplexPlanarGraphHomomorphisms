module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHardness
public import SymPlGH.Problem.Counting.CountingOneInThreePublicPairParser
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Complexity.EncodingTransport

/-!
# Reading an unrestricted three-colouring graph's public word

The public graph word is a pair of a unary vertex count and a wrapped
list of numeric edge endpoints. The checked pair scanner separates
these fields, and the checked unary/natural-list parsers convert both
to canonical binary representations. This is the first input step for
any source-paid graph planarizer. The endpoint stream is still raw;
validating its even length and its bounds is a later step.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPublicParser

open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

abbrev N_numberedThreeColouringPublicParser := natBitEncoding
abbrev NumberedNumberedThreeColouringPublicParser.NL := listBitEncoding N_numberedThreeColouringPublicParser
open NumberedNumberedThreeColouringPublicParser

/-- The exact two public fields, including endpoints from every
listed edge in order. -/
def rawFields (graph : NumberedThreeColouringGraph) :
    ℕ × List ℕ :=
  (graph.vertexCount, graph.numericEndpoints)

/-- The pair grammar before it is bitized. -/
def fieldsWord (fields : ℕ × List ℕ) : List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount (encodeList encodeNat) fields

/-- The public fields word of three-colouring graphs is injective. -/
theorem fieldsWord_injective : Function.Injective fieldsWord := by
  apply encodePair_injective_of_noComma
    ThreeCNF.encodeUnaryCount (encodeList encodeNat)
    ThreeCNF.encodeUnaryCount_injective
    encodeNatList_injective
  intro width
  simp [ThreeCNF.encodeUnaryCount]

noncomputable abbrev FieldsInput :=
  bitizedEncoding fieldsWord fieldsWord_injective

noncomputable abbrev FieldsOutput :=
  prodBitEncoding N_numberedThreeColouringPublicParser NL

/-- Exact pair split and field transcoders on the raw numeric pair. -/
noncomputable def rawFieldsParser :
    Program (ℕ × List ℕ) (ℕ × List ℕ)
      FieldsInput FieldsOutput :=
  (PublicUnaryCount.toBinary.parallel
    Potts.bitizedNaturalListToFramed).comp
      (OneInThreePublicPairParser.pairFields
        ThreeCNF.encodeUnaryCount (encodeList encodeNat)
        ThreeCNF.encodeUnaryCount_injective
        encodeNatList_injective
        (by intro width; simp [ThreeCNF.encodeUnaryCount]))

/-- The raw fields parser returns its input fields. -/
@[simp] theorem rawFieldsParser_run
    (fields : ℕ × List ℕ) :
    rawFieldsParser.run fields = fields := by
  rcases fields with ⟨width, endpoints⟩
  change (PublicUnaryCount.toBinary.run width,
    Potts.bitizedNaturalListToFramed.run endpoints) =
      (width, endpoints)
  simp [Potts.bitizedNaturalListToFramed, Program.ofPolytime]

/-- The same physical parser on a typed public graph input. Its
output retains the full raw endpoint stream for later validation and
planarization. -/
noncomputable def graphFieldsParser :
    Program NumberedThreeColouringGraph (ℕ × List ℕ)
      numberedThreeColouringBitEncoding FieldsOutput := by
  have hinput (graph : NumberedThreeColouringGraph) :
      FieldsInput.encode (rawFields graph) =
        numberedThreeColouringBitEncoding.encode graph := by
    rfl
  have houtput (graph : NumberedThreeColouringGraph) :
      FieldsOutput.encode (rawFieldsParser.run (rawFields graph)) =
        FieldsOutput.encode (rawFields graph) := by
    rw [rawFieldsParser_run]
  exact {
    run := rawFields
    outputSize := PolynomialOutputSize.transport_encoding
      rawFields rawFields hinput houtput rawFieldsParser.outputSize
    polytime := PolytimeComputable.transport_encoding
      rawFields rawFields hinput houtput rawFieldsParser.polytime }

/-- The graph fields parser returns the vertex count and numeric endpoint stream of the graph. -/
@[simp] theorem graphFieldsParser_run
    (graph : NumberedThreeColouringGraph) :
    graphFieldsParser.run graph =
      (graph.vertexCount, graph.numericEndpoints) := rfl

end SymPlGH.Problem.NumberedThreeColouringPublicParser
