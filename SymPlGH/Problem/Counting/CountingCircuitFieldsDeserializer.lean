module

public import SymPlGH.Problem.Counting.CountingCircuitRowsDeserializer
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.TM2.Composition

/-!
# Physical parser for the canonical public circuit fields

The public circuit code is three nested bracketed pairs, followed by
the nested gate-row table. We unpack those pairs with the standard
finite scanner, retain the two width words in their source-paid unary
representation, and parse the output index and gate rows to canonical
binary numeric frames.
-/

@[expose] public section

namespace SymPlGH.Problem.CircuitFieldsDeserializer

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Generic checked bitized-public-pair to bitized-field adapter. -/
noncomputable def bitizedPairToProduct
    {A B : Type}
    (encodeA : A → List Alphabet)
    (encodeB : B → List Alphabet)
    (hinjA : Function.Injective encodeA)
    (hinjB : Function.Injective encodeB)
    (hcomma : ∀ a, .comma ∉ encodeA a) :
    Program (A × B) (A × B)
      (bitizedEncoding (encodePair encodeA encodeB)
        (encodePair_injective_of_noComma
          encodeA encodeB hinjA hinjB hcomma))
      (prodBitEncoding
        (bitizedEncoding encodeA hinjA)
        (bitizedEncoding encodeB hinjB)) := by
  let pairWord := encodePair encodeA encodeB
  let pairInj := encodePair_injective_of_noComma
    encodeA encodeB hinjA hinjB hcomma
  let inputBits := bitizedEncoding pairWord pairInj
  let outputBits := prodBitEncoding
    (bitizedEncoding encodeA hinjA)
    (bitizedEncoding encodeB hinjB)
  have hbound (fields : A × B) :
      (pairWord fields).length ≤
        Polynomial.X.eval (inputBits.encode fields).length := by
    simp [inputBits, pairWord, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        inputBits.encode outputBits.encode
        (id : A × B → A × B)) := by
    simpa [inputBits, outputBits, pairWord,
      Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          pairWord pairInj⟩
        ⟨PublicPairUnpacker.pairPolytimeWitness
          encodeA encodeB hinjA hinjB
          (by
            intro a symbol hmem heq
            subst symbol
            exact hcomma a hmem)⟩
        Polynomial.X hbound)
  exact Program.ofPolytime inputBits outputBits id hmachine

/-- The bitized pair program returns its input pair unchanged. -/
@[simp] theorem bitizedPairToProduct_run
    {A B : Type}
    (encodeA : A → List Alphabet)
    (encodeB : B → List Alphabet)
    (hinjA : Function.Injective encodeA)
    (hinjB : Function.Injective encodeB)
    (hcomma : ∀ a, .comma ∉ encodeA a)
    (fields : A × B) :
    (bitizedPairToProduct encodeA encodeB
      hinjA hinjB hcomma).run fields = fields := rfl

abbrev CountingCircuitFieldsDeserializer.Rows := List (List ℕ)
open CountingCircuitFieldsDeserializer
abbrev CountingCircuitFieldsDeserializer.OutputRows := ℕ × Rows
abbrev GateFields := ℕ × OutputRows
abbrev CircuitFields := ℕ × GateFields

def CountingCircuitFieldsDeserializer.rowsWord : Rows → List Alphabet :=
  encodeList (encodeList encodeNat)

def CountingCircuitFieldsDeserializer.outputRowsWord : OutputRows → List Alphabet :=
  encodePair encodeNat rowsWord

def CountingCircuitFieldsDeserializer.gateFieldsWord : GateFields → List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount outputRowsWord

/-- The exact official numeric circuit-field word, before attaching
dependent gate-validity proofs. -/
def circuitFieldsWord : CircuitFields → List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount gateFieldsWord

/-- The fields word of a typed circuit is the word of its input count, gate count, output and gate
    rows. -/
@[simp] theorem circuitFieldsWord_typed
    {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates) :
    circuitFieldsWord
      (inputs, (gates,
        (circuit.output.val, circuit.rawGateRows))) =
      circuit.encode := rfl

theorem outputRowsWord_injective :
    Function.Injective outputRowsWord := by
  exact encodePair_injective_of_noComma
    encodeNat rowsWord
    encodeNat_injective
    SequentialBooleanCircuit.encodeRawGateRows_injective
    (by intro n; simp [encodeNat])

theorem gateFieldsWord_injective :
    Function.Injective gateFieldsWord := by
  exact encodePair_injective_of_noComma
    ThreeCNF.encodeUnaryCount outputRowsWord
    ThreeCNF.encodeUnaryCount_injective
    outputRowsWord_injective
    (by intro n; simp [ThreeCNF.encodeUnaryCount])

/-- Public circuit-field words are injective as numeric tuples. -/
theorem circuitFieldsWord_injective :
    Function.Injective circuitFieldsWord := by
  exact encodePair_injective_of_noComma
    ThreeCNF.encodeUnaryCount gateFieldsWord
    ThreeCNF.encodeUnaryCount_injective
    gateFieldsWord_injective
    (by intro n; simp [ThreeCNF.encodeUnaryCount])

noncomputable abbrev OutputRowsBitized :=
  bitizedEncoding outputRowsWord outputRowsWord_injective
noncomputable abbrev GateFieldsBitized :=
  bitizedEncoding gateFieldsWord gateFieldsWord_injective
/-- The bitized encoding of circuit fields. -/
noncomputable abbrev circuitFieldsBitized :=
  bitizedEncoding circuitFieldsWord circuitFieldsWord_injective

noncomputable def parseOutputRows :
    Program OutputRows OutputRows
      OutputRowsBitized
      (prodBitEncoding natBitEncoding
        (listBitEncoding (listBitEncoding natBitEncoding))) :=
  (Potts.bitizedNaturalToCanonical.parallel
    CircuitRowsDeserializer.toCanonical).comp
      (bitizedPairToProduct encodeNat rowsWord
        encodeNat_injective
        SequentialBooleanCircuit.encodeRawGateRows_injective
        (by intro n; simp [encodeNat]))

noncomputable def parseGateFields :
    Program GateFields GateFields
      GateFieldsBitized
      (prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding
        (prodBitEncoding natBitEncoding
          (listBitEncoding (listBitEncoding natBitEncoding)))) :=
  ((Program.identity ThreeCNF.bitizedUnaryCountEncoding).parallel
    parseOutputRows).comp
      (bitizedPairToProduct
        ThreeCNF.encodeUnaryCount outputRowsWord
        ThreeCNF.encodeUnaryCount_injective
        outputRowsWord_injective
        (by intro n; simp [ThreeCNF.encodeUnaryCount]))

/-- Complete checked parser. Both source widths retain their bitized
public unary words; the output gate and rows become binary frames. -/
noncomputable def parse :
    Program CircuitFields CircuitFields
      circuitFieldsBitized
      (prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding
        (prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding
          (prodBitEncoding natBitEncoding
            (listBitEncoding (listBitEncoding natBitEncoding))))) :=
  ((Program.identity ThreeCNF.bitizedUnaryCountEncoding).parallel
    parseGateFields).comp
      (bitizedPairToProduct
        ThreeCNF.encodeUnaryCount gateFieldsWord
        ThreeCNF.encodeUnaryCount_injective
        gateFieldsWord_injective
        (by intro n; simp [ThreeCNF.encodeUnaryCount]))

/-- The fields parser returns the circuit fields. -/
@[simp] theorem parse_run (fields : CircuitFields) :
    parse.run fields = fields := by
  rcases fields with ⟨inputs, gates, output, rows⟩
  rfl

end SymPlGH.Problem.CircuitFieldsDeserializer
