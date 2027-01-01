module

public import SymPlGH.Diagram.OrderedGadgetPairGlue
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthEncoding
public import SymPlGH.Diagram.RawGlueCorrectness
public import SymPlGH.Diagram.RawGlueMachine
public import SymPlGH.Diagram.CodeLabelledWordEncoding
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Encoding.Subtype

/-!
# Standard-machine closure of two fixed external ports

The raw pair-glue machine is total even on malformed records. Fixing its two
binary indices gives a finite machine on one raw shape. The machine carries
the framed vertex-label words unchanged, because pair gluing preserves every
vertex index and arity. Exact serialization transports this machine to a
typed gadget with two selected external ports.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Fix both boundary positions in the total raw pair-glue machine. -/
noncomputable def gluePairFixedProgram (first second : ℕ) :
    Program RawShapeCode RawShapeCode bitEncoding bitEncoding :=
  (gluePairProgram.comp
    ((Program.identity bitEncoding).fanout
      (constant bitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)
        (first, second)))).transport
      (fun code => code.gluePair first second)
      (by intro code; rfl)

/-- The fixed pair glue program glues the given boundary ports. -/
@[simp] theorem gluePairFixedProgram_run
    (first second : ℕ) (code : RawShapeCode) :
    (gluePairFixedProgram first second).run code =
      code.gluePair first second := rfl

end SymPlGH.Diagram.RawShapeCode

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d n : ℕ}

/-- The code port of an external port has the same number. -/
@[simp] theorem codePort_val
    (gadget : OrderedGadget R d n) (port : Fin n) :
    (gadget.codePort port).val = port.val := by
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  rfl

noncomputable def rawWordGluePairProgram
    (first second : Fin n) :
    Program
      (RawShapeCode × List (List Bool))
      (RawShapeCode × List (List Bool))
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding))
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) :=
  (RawShapeCode.gluePairFixedProgram first.val second.val).mapFirst
    (listBitEncoding bitstringEncoding)

def OrderedGadgetPairGlueMachine.rawWords
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : OrderedGadget R d n) :
    RawShapeCode × List (List Bool) :=
  (RawShapeCode.ofShapeCode gadget.shape,
    LabelledCode.encodedWords signatureEncoding gadget.toLabelledCode)
open OrderedGadgetPairGlueMachine

theorem OrderedGadgetPairGlueMachine.rawWords_input_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : OrderedGadget R d n) :
    (prodBitEncoding RawShapeCode.bitEncoding
      (listBitEncoding bitstringEncoding)).encode
        (rawWords signatureEncoding gadget) =
      (rawBackedBitEncoding signatureEncoding).encode gadget := rfl

theorem rawWords_closePair
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : Fin n) (hdistinct : first ≠ second)
    (gadget : OrderedGadget R d n) :
    rawWords signatureEncoding
        (gadget.closePair first second hdistinct) =
      ((RawShapeCode.ofShapeCode gadget.shape).gluePair
          first.val second.val,
        LabelledCode.encodedWords signatureEncoding
          gadget.toLabelledCode) := by
  apply Prod.ext
  · change RawShapeCode.ofShapeCode
      (gadget.shape.gluePair gadget.wellFormed
        (gadget.codePort first) (gadget.codePort second)
        (gadget.codePort_ne hdistinct)) = _
    rw [RawShapeCode.ofShapeCode_gluePair]
    simp
  · rfl

/-- A typed gadget and two distinct boundary ports supplied as data. The
proof is erased from its binary representation. -/
def PairClosureRequest (R : Type) (d n : ℕ) :=
  { input : OrderedGadget R d n × (Fin n × Fin n) //
      input.2.1 ≠ input.2.2 }

/-- The request uses the gadget's raw-backed bytes and canonical binary
natural codes for its two bounded port indices. -/
noncomputable def pairClosureRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PairClosureRequest R d n) :=
  BitEncoding.restrict
    (prodBitEncoding (rawBackedBitEncoding signatureEncoding)
      (prodBitEncoding (finBitEncoding n) (finBitEncoding n)))
    (fun input => input.2.1 ≠ input.2.2)

/-- Close the two certified input ports. -/
def PairClosureRequest.close
    (request : PairClosureRequest R d n) :
    OrderedGadget R d (n - 2) :=
  request.val.1.closePair request.val.2.1 request.val.2.2
    request.property

/-- Close two raw ports while retaining the opaque list of encoded vertex
signatures. The binary port indices are supplied as program input. -/
noncomputable def rawWordPairClosureProgram :
    Program
      ((RawShapeCode × List (List Bool)) × (ℕ × ℕ))
      (RawShapeCode × List (List Bool))
      (prodBitEncoding
        (prodBitEncoding RawShapeCode.bitEncoding
          (listBitEncoding bitstringEncoding))
        (prodBitEncoding natBitEncoding natBitEncoding))
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) := by
  let rawEncoding := RawShapeCode.bitEncoding
  let wordsEncoding := listBitEncoding bitstringEncoding
  let pairEncoding := prodBitEncoding natBitEncoding natBitEncoding
  let right :=
    associateRightProduct rawEncoding wordsEncoding pairEncoding
  let swapped :=
    (swapProduct wordsEncoding pairEncoding).mapSecond rawEncoding
  let left :=
    associateLeftProduct rawEncoding pairEncoding wordsEncoding
  let routed := (left.comp swapped).comp right
  exact
    ((RawShapeCode.gluePairProgram.mapFirst wordsEncoding).comp
      routed).transport
        (fun input =>
          (input.1.1.gluePair input.2.1 input.2.2,
            input.1.2))
        (by
          rintro ⟨⟨raw, words⟩, ⟨first, second⟩⟩
          rfl)

def rawRequestWords
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (request : PairClosureRequest R d n) :
    (RawShapeCode × List (List Bool)) × (ℕ × ℕ) :=
  (rawWords signatureEncoding request.val.1,
    (request.val.2.1.val, request.val.2.2.val))

theorem rawRequestWords_input_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (request : PairClosureRequest R d n) :
    (prodBitEncoding
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding))
      (prodBitEncoding natBitEncoding natBitEncoding)).encode
        (rawRequestWords signatureEncoding request) =
      (pairClosureRequestBitEncoding signatureEncoding).encode
        request := rfl

theorem rawRequestWords_output_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (request : PairClosureRequest R d n) :
    (prodBitEncoding RawShapeCode.bitEncoding
      (listBitEncoding bitstringEncoding)).encode
        (rawWordPairClosureProgram.run
          (rawRequestWords signatureEncoding request)) =
      (rawBackedBitEncoding signatureEncoding).encode
        request.close := by
  rw [← rawWords_input_encode signatureEncoding request.close]
  unfold PairClosureRequest.close
  rw [rawWords_closePair signatureEncoding
    request.val.2.1 request.val.2.2 request.property]
  simp [rawWordPairClosureProgram, rawRequestWords, rawWords]

/-- Standard polynomial-time TM2 for closing two distinct input-selected
ports of a typed gadget. The port indices are binary data, and the output
includes the unchanged vertex signature payloads. -/
noncomputable def closePairRequestProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PairClosureRequest R d n)
      (OrderedGadget R d (n - 2))
      (pairClosureRequestBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := PairClosureRequest.close
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := rawRequestWords signatureEncoding)
      (function := PairClosureRequest.close)
      (raw := rawWordPairClosureProgram.outputSize)
    · exact rawRequestWords_input_encode signatureEncoding
    · exact rawRequestWords_output_encode signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := rawRequestWords signatureEncoding)
      (function := PairClosureRequest.close)
      (raw := rawWordPairClosureProgram.polytime)
    · exact rawRequestWords_input_encode signatureEncoding
    · exact rawRequestWords_output_encode signatureEncoding

/-- The pair closure program closes the request. -/
@[simp] theorem closePairRequestProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (request : PairClosureRequest R d n) :
    (closePairRequestProgramRawBacked signatureEncoding).run
        request = request.close := rfl

/-- A certified pair-closure request at an input-selected boundary width. -/
def AnyWidthPairClosureRequest (R : Type) (d : ℕ) :=
  Σ width : ℕ, PairClosureRequest R d width

/-- The complete request representation has only the gadget record and
two binary indices. The decoder checks that both indices are bounded by the
width recovered from that record and that they are distinct. -/
noncomputable def anyWidthPairClosureRequestBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthPairClosureRequest R d) := by
  classical
  let codeEncoding :=
    LabelledCode.rawBackedBitEncoding signatureEncoding
  let wordEncoding :=
    prodBitEncoding codeEncoding
      (prodBitEncoding natBitEncoding natBitEncoding)
  exact {
    encode := fun request =>
      (pairClosureRequestBitEncoding signatureEncoding).encode
        request.2
    decode := fun bits => do
      let (code, firstNat, secondNat) ← wordEncoding.decode bits
      if hwell : code.shape.WellFormed then
        if hfirst : firstNat < code.shape.boundaryCount then
          if hsecond : secondNat < code.shape.boundaryCount then
            let first : Fin code.shape.boundaryCount :=
              ⟨firstNat, hfirst⟩
            let second : Fin code.shape.boundaryCount :=
              ⟨secondNat, hsecond⟩
            if hdistinct : first ≠ second then
              let gadget : OrderedGadget R d
                  code.shape.boundaryCount :=
                ⟨code.shape, rfl, hwell, code.signatureCode⟩
              some ⟨code.shape.boundaryCount,
                ⟨(gadget, (first, second)), hdistinct⟩⟩
            else none
          else none
        else none
      else none
    decode_encode := by
      intro ⟨width, request⟩
      rcases request with ⟨⟨gadget, ⟨first, second⟩⟩, hdistinct⟩
      rcases gadget with ⟨shape, hwidth, hwell, signature⟩
      cases hwidth
      have hvals : first.val ≠ second.val := by
        intro heq
        exact hdistinct (Fin.ext heq)
      have hbytes :
          (prodBitEncoding
            (rawBackedBitEncoding signatureEncoding)
            (prodBitEncoding
              (finBitEncoding shape.boundaryCount)
              (finBitEncoding shape.boundaryCount))).encode
                ((⟨shape, rfl, hwell, signature⟩ :
                  OrderedGadget R d shape.boundaryCount),
                  (first, second)) =
            wordEncoding.encode
              ((⟨shape, signature⟩ :
                LabelledCode (Signature R d)),
                (first.val, second.val)) := rfl
      simp only [pairClosureRequestBitEncoding,
        BitEncoding.restrict_encode]
      rw [hbytes, wordEncoding.decode_encode]
      simp [hwell, first.isLt, second.isLt, hvals]
  }

/-- Close a pair of ports at an input-selected width and retain the
resulting width in the output type. -/
def AnyWidthPairClosureRequest.close
    (request : AnyWidthPairClosureRequest R d) :
    AnyWidthGadget R d :=
  ⟨request.1 - 2, request.2.close⟩

/-- The total raw pair-glue machine also gives a uniform standard TM2 for
certified typed pair closure when the width and two ports are input data.
The output's type-level width is recovered by its decoder from the result
shape; no binary-width parameter is fixed in this program. -/
noncomputable def anyWidthPairClosureProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthPairClosureRequest R d)
      (AnyWidthGadget R d)
      (anyWidthPairClosureRequestBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) where
  run := AnyWidthPairClosureRequest.close
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun request :
        AnyWidthPairClosureRequest R d =>
          rawRequestWords signatureEncoding request.2)
      (function := AnyWidthPairClosureRequest.close)
      (raw := rawWordPairClosureProgram.outputSize)
    · intro ⟨width, request⟩
      exact rawRequestWords_input_encode
        signatureEncoding request
    · intro ⟨width, request⟩
      exact rawRequestWords_output_encode
        signatureEncoding request
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun request :
        AnyWidthPairClosureRequest R d =>
          rawRequestWords signatureEncoding request.2)
      (function := AnyWidthPairClosureRequest.close)
      (raw := rawWordPairClosureProgram.polytime)
    · intro ⟨width, request⟩
      exact rawRequestWords_input_encode
        signatureEncoding request
    · intro ⟨width, request⟩
      exact rawRequestWords_output_encode
        signatureEncoding request

/-- The any-width pair closure program closes the request. -/
@[simp] theorem anyWidthPairClosureProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (request : AnyWidthPairClosureRequest R d) :
    (anyWidthPairClosureProgramRawBacked
      signatureEncoding).run request = request.close := rfl

/-- Fixed distinct external ports can be closed by a standard polynomial-time
TM2, with a polynomial bound on the complete encoded output including all
unchanged signature payloads. -/
noncomputable def closePairProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : Fin n) (hdistinct : first ≠ second) :
    Program (OrderedGadget R d n) (OrderedGadget R d (n - 2))
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := fun gadget => gadget.closePair first second hdistinct
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := rawWords signatureEncoding)
      (function := fun gadget : OrderedGadget R d n =>
        gadget.closePair first second hdistinct)
      (raw := (rawWordGluePairProgram first second).outputSize)
    · exact rawWords_input_encode signatureEncoding
    · intro gadget
      rw [← rawWords_input_encode signatureEncoding
        (gadget.closePair first second hdistinct)]
      rw [rawWords_closePair]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := rawWords signatureEncoding)
      (function := fun gadget : OrderedGadget R d n =>
        gadget.closePair first second hdistinct)
      (raw := (rawWordGluePairProgram first second).polytime)
    · exact rawWords_input_encode signatureEncoding
    · intro gadget
      rw [← rawWords_input_encode signatureEncoding
        (gadget.closePair first second hdistinct)]
      rw [rawWords_closePair]
      rfl

/-- The pair closure program prints the gadget with the two given ports closed. -/
@[simp] theorem closePairProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : Fin n) (hdistinct : first ≠ second)
    (gadget : OrderedGadget R d n) :
    (closePairProgramRawBacked signatureEncoding
      first second hdistinct).run gadget =
      gadget.closePair first second hdistinct := rfl

end SymPlGH.Diagram.OrderedGadget
