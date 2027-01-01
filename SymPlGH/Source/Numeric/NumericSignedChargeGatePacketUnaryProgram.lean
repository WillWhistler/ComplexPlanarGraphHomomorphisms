module

public import SymPlGH.Source.Numeric.NumericSignedChargeGatePacketProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Unary-count signed charge-gate packet instance

The complexity encoding writes the CSP variable count in unary.
A binary base alone cannot pay for that output. This compiler instead
receives one framed unit marker per existing variable, and prints
one marker for each boundary variable in every supplied signed word.
It then emits the same constraint rows as the compact packet compiler
with a source-paid unary variable count.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev NumericSignedChargeGatePacketUnaryProgram.N := natBitEncoding
open NumericSignedChargeGatePacketUnaryProgram
abbrev NumericSignedChargeGatePacketUnaryProgram.B := boolBitEncoding
abbrev NumericSignedChargeGatePacketUnaryProgram.U := unitBitEncoding
abbrev NumericSignedChargeGatePacketUnaryProgram.LU := listBitEncoding U
abbrev NumericSignedChargeGatePacketUnaryProgram.LN := listBitEncoding N
abbrev NumericSignedChargeGatePacketUnaryProgram.Template := prodBitEncoding N LN
abbrev NumericSignedChargeGatePacketUnaryProgram.Templates := listBitEncoding Template
abbrev NumericSignedChargeGatePacketUnaryProgram.Letter := prodBitEncoding N B
abbrev NumericSignedChargeGatePacketUnaryProgram.Word := listBitEncoding Letter
abbrev NumericSignedChargeGatePacketUnaryProgram.Endpoints := prodBitEncoding N N
abbrev NumericSignedChargeGatePacketUnaryProgram.Request := prodBitEncoding Endpoints Word
abbrev NumericSignedChargeGatePacketUnaryProgram.Requests := listBitEncoding Request
abbrev NumericSignedChargeGatePacketUnaryProgram.Tail :=
  prodBitEncoding (prodBitEncoding Templates N) Requests
abbrev NumericSignedChargeGatePacketUnaryProgram.Input := prodBitEncoding LU Tail
abbrev NumericSignedChargeGatePacketUnaryProgram.Rows := listBitEncoding RawConstraint.bitEncoding
abbrev NumericSignedChargeGatePacketUnaryProgram.RequestValue := (ℕ × ℕ) × List (ℕ × Bool)
abbrev NumericSignedChargeGatePacketUnaryProgram.InputValue :=
  List Unit × ((List SignedGateTemplate × ℕ) ×
    List RequestValue)

/-- Print one fresh-variable marker for every signed letter and one
for the initial boundary of a chain. -/
noncomputable def numericSignedChargeWordMarkersProgram :
    Program (List (ℕ × Bool)) (List Unit) Word LU := by
  let letters : Program _ _ Word LU :=
    mapFramedList (constant Letter U ())
  let marker : Program _ _ Word U :=
    constant Word U ()
  exact (appendSingletonFramedList U).comp
    (letters.fanout marker)

/-- A word has one more marker than letters. -/
@[simp] theorem numericSignedChargeWordMarkersProgram_run
    (word : List (ℕ × Bool)) :
    (numericSignedChargeWordMarkersProgram.run word).length =
      word.length + 1 := by
  simp [numericSignedChargeWordMarkersProgram]

/-- Print the complete framed marker block for every request's
fresh interval. -/
noncomputable def numericSignedChargeRequestMarkersProgram :
    Program (List RequestValue) (List Unit)
      Requests LU :=
  (flattenFramedList U).comp
    (mapFramedList
      (numericSignedChargeWordMarkersProgram.comp
        (projectSecond Endpoints Word)))

/-- The request markers have one more than the word length per request. -/
@[simp] theorem numericSignedChargeRequestMarkersProgram_length
    (requests : List RequestValue) :
    (numericSignedChargeRequestMarkersProgram.run requests).length =
      (requests.map fun request => request.2.length + 1).sum := by
  simp only [numericSignedChargeRequestMarkersProgram,
    Program.comp_run, flattenFramedList_run,
    mapFramedList_run, List.length_flatten]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro request _
  exact numericSignedChargeWordMarkersProgram_run request.2

/-- A standard-TM2 compiler for the whole packet, with the official
dimension-witnessed unary count encoding. -/
noncomputable def numericSignedChargeGatePacketUnaryProgram :
    Program InputValue RawInstance Input
      RawInstance.complexityBitEncoding := by
  let markers : Program _ _ Input LU :=
    projectFirst LU Tail
  let tail : Program _ _ Input Tail :=
    projectSecond LU Tail
  let templatesEquality : Program _ _ Input
      (prodBitEncoding Templates N) :=
    (projectFirst (prodBitEncoding Templates N) Requests).comp
      tail
  let requests : Program _ _ Input Requests :=
    (projectSecond (prodBitEncoding Templates N) Requests).comp
      tail
  let base : Program _ _ Input N :=
    (lengthFramedList U).comp markers
  let config : Program _ _ Input
      (prodBitEncoding
        (prodBitEncoding (prodBitEncoding Templates N) N)
        Requests) :=
    ((templatesEquality.fanout base).fanout requests)
  let rows : Program _ _ Input Rows :=
    numericSignedChargeGatePacketProgram.comp config
  let freshMarkers : Program _ _ Input LU :=
    numericSignedChargeRequestMarkersProgram.comp requests
  let allMarkers : Program _ _ Input LU :=
    (appendFramedList U).comp
      (markers.fanout freshMarkers)
  let count : Program _ _ Input unaryNatBitEncoding :=
    (framedListLengthUnary U).comp allMarkers
  let fields : Program _ _ Input
      (prodBitEncoding unaryNatBitEncoding Rows) :=
    count.fanout rows
  have hencode (input : InputValue) :
      RawInstance.complexityBitEncoding.encode
          (RawInstance.deserialise (fields.run input)) =
        (prodBitEncoding unaryNatBitEncoding Rows).encode
          (fields.run input) := by
    rfl
  exact {
    run := fun input =>
      RawInstance.deserialise (fields.run input)
    outputSize := PolynomialOutputSize.transport_encoding
      id (fun input =>
        RawInstance.deserialise (fields.run input))
      (fun _ => rfl) hencode fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      id (fun input =>
        RawInstance.deserialise (fields.run input))
      (fun _ => rfl) hencode fields.polytime }

/-- The unary packet program uses the marker count as base. -/
@[simp] theorem numericSignedChargeGatePacketUnaryProgram_run
    (markers : List Unit)
    (templates : List SignedGateTemplate)
    (equalityLabel : ℕ)
    (requests : List RequestValue) :
    numericSignedChargeGatePacketUnaryProgram.run
        (markers, ((templates, equalityLabel), requests)) =
      numericSignedChargeGatePacketInstanceProgram.run
        (((templates, equalityLabel), markers.length),
          requests) := by
  apply RawInstance.ext
  · simp [numericSignedChargeGatePacketUnaryProgram,
      numericSignedChargeGatePacketInstanceProgram_run,
      numericSignedChargeRequestMarkersProgram_length]
    have hsum :
        (requests.map fun request =>
          request.2.length + 1).sum =
        (requests.map fun request =>
          request.2.length).sum + requests.length := by
      induction requests with
      | nil => simp
      | cons request rest ih =>
          simp only [List.map_cons, List.sum_cons,
            List.length_cons]
          omega
    change markers.length +
        ((requests.map fun request =>
          request.2.length).sum + requests.length) =
      markers.length +
        (requests.map fun request =>
          request.2.length + 1).sum
    omega
  · rfl

end SymPlGH.Source
