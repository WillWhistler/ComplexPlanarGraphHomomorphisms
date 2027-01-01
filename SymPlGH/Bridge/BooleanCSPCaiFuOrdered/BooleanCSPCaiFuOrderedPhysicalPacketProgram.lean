module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedQueryRequest
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Typed physical ordered path and its paid chord count

The raw numeric writer is reinterpreted on the certified source and
target using literal equality of their encoded words. The chord count
is converted to unary only against the selected original row degree.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedPhysicalPacketProgram := natBitEncoding
abbrev U_booleanCSPCaiFuOrderedPhysicalPacketProgram := unaryNatBitEncoding
private abbrev NN := prodBitEncoding N_booleanCSPCaiFuOrderedPhysicalPacketProgram N_booleanCSPCaiFuOrderedPhysicalPacketProgram
private abbrev NNN := prodBitEncoding N_booleanCSPCaiFuOrderedPhysicalPacketProgram NN

/-- One paid printer of the certified physical target and its exact
number of inserted binary chords. -/
noncomputable def caiFuOrderedPhysicalPacketProgram
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuOrderedPathRequest P.palette.right)
      (CaiFuEQcRawSource P.palette.right × ℕ)
      (caiFuOrderedPathRequestBitEncoding P.palette.right)
      (prodBitEncoding
        (caiFuEQcRawSourceBitEncoding P.palette.right) N_booleanCSPCaiFuOrderedPhysicalPacketProgram) := by
  let right := P.palette.right
  let Input := caiFuOrderedPathRequestBitEncoding right
  let Output := prodBitEncoding (caiFuEQcRawSourceBitEncoding right) N_booleanCSPCaiFuOrderedPhysicalPacketProgram
  let output (request : CaiFuOrderedPathRequest right) :=
    (caiFuOrderedRequestTarget right scalar binaryLabel htable request,
      caiFuOrderedRequestChordCount right request)
  have hpoly : PolytimeComputable Input Output output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun request : CaiFuOrderedPathRequest right => request.val)
      (function := output)
      (raw := (caiFuOrderedRawSourceWithCountProgram right
        binaryLabel.val).polytime)
    · intro request
      rfl
    · intro request
      rw [caiFuOrderedRequest_rawProgram_exact]
      change (prodBitEncoding numericCodeBitEncoding N_booleanCSPCaiFuOrderedPhysicalPacketProgram).encode
          ((caiFuOrderedRequestTarget right scalar binaryLabel htable
            request).val.toNumeric,
            caiFuOrderedRequestChordCount right request) =
        (prodBitEncoding rawCodeBitEncoding N_booleanCSPCaiFuOrderedPhysicalPacketProgram).encode
          ((caiFuOrderedRequestTarget right scalar binaryLabel htable
            request).val,
            caiFuOrderedRequestChordCount right request)
      simpa only [prodBitEncoding_encode] using
        congrArg (fun bits => productFirstFrame bits ++
          N_booleanCSPCaiFuOrderedPhysicalPacketProgram.encode (caiFuOrderedRequestChordCount right request))
          (rawCode_toNumeric_encode
            (caiFuOrderedRequestTarget right scalar binaryLabel htable
              request).val)
  exact Program.ofPolytime Input Output output hpoly

/-- The ordered physical packet program computes the physical packet. -/
@[simp] theorem caiFuOrderedPhysicalPacketProgram_run
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedPathRequest P.palette.right) :
    (caiFuOrderedPhysicalPacketProgram P scalar binaryLabel htable).run
      request =
      (caiFuOrderedRequestTarget P.palette.right scalar binaryLabel htable
        request, caiFuOrderedRequestChordCount P.palette.right request) := rfl

/-- The physical count is bounded by the selected original right-row
degree, so its unary markers can be printed from the source word. -/
theorem caiFuOrderedRequestChordCount_le_degree
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (request : CaiFuOrderedPathRequest right) :
    caiFuOrderedRequestChordCount right request ≤
      ((request.val.1.arityNormalized right).val.right.get
        request.selected).ports.length := by
  unfold caiFuOrderedRequestChordCount
  have h := caiFuOriginalAdjacentChordCount_le_length
    (request.val.1.arityNormalized right)
    (caiFuOriginalAdjacentRightPath
      (request.val.1.arityNormalized right).val request.selected
      request.val.2.2.1 request.val.2.2.2 request.bound)
  have hlen : (caiFuOriginalAdjacentRightPath
      (request.val.1.arityNormalized right).val request.selected
      request.val.2.2.1 request.val.2.2.2 request.bound).length =
      request.val.2.2.2 := by
    simp [caiFuOriginalAdjacentRightPath]
  rw [hlen] at h
  have hb := request.bound
  omega

/-- The physical output count is converted to unary against the
selected row's already paid unary degree. -/
noncomputable def caiFuOrderedChordMarkersProgram
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuOrderedPathRequest P.palette.right) (List Unit)
      (caiFuOrderedPathRequestBitEncoding P.palette.right)
      (listBitEncoding unitBitEncoding) := by
  let right := P.palette.right
  let Source := caiFuOrderedPathRequestBitEncoding right
  let Target := prodBitEncoding (caiFuEQcRawSourceBitEncoding right) N_booleanCSPCaiFuOrderedPhysicalPacketProgram
  let packet := caiFuOrderedPhysicalPacketProgram P scalar binaryLabel htable
  let count : Program _ ℕ Source N_booleanCSPCaiFuOrderedPhysicalPacketProgram :=
    (projectSecond (caiFuEQcRawSourceBitEncoding right) N_booleanCSPCaiFuOrderedPhysicalPacketProgram).comp packet
  let degree : Program _ ℕ Source U_booleanCSPCaiFuOrderedPhysicalPacketProgram :=
    (caiFuOrderedSelectedDegreeProgram right).restrictInput
      (predicate := CaiFuOrderedPathRequestValid right)
  exact unaryMarkers.comp (boundedBinaryToUnary.comp
    (count.fanout degree))

/-- The chord markers program lists one marker per inserted chord. -/
@[simp] theorem caiFuOrderedChordMarkersProgram_run
    (P : Presentation 2) (scalar : P.K)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedPathRequest P.palette.right) :
    (caiFuOrderedChordMarkersProgram P scalar binaryLabel htable).run
      request = List.replicate
        (caiFuOrderedRequestChordCount P.palette.right request) () := by
  have hdegree : (caiFuOrderedSelectedDegreeProgram
      P.palette.right).run request.val =
      ((request.val.1.arityNormalized P.palette.right).val.right.get
        request.selected).ports.length := by
    rw [caiFuOrderedSelectedDegreeProgram_run]
    rw [← request.selected_val]
    let code := (request.val.1.arityNormalized P.palette.right).val
    have hvalid : request.selected.val < code.right.length :=
      request.selected.isLt
    change ((code.right.map Row.toNumeric)[request.selected.val]?.getD
      (0, [])).2.length = (code.right.get request.selected).ports.length
    rw [List.getElem?_map, List.getElem?_eq_getElem hvalid]
    simp [Row.toNumeric]
  have hcount := caiFuOrderedRequestChordCount_le_degree
    P.palette.right request
  change List.replicate
      (min (caiFuOrderedRequestChordCount P.palette.right request)
        ((caiFuOrderedSelectedDegreeProgram P.palette.right).run
          request.val)) () = _
  rw [hdegree, min_eq_left hcount]

end SymPlGH.Bridge
