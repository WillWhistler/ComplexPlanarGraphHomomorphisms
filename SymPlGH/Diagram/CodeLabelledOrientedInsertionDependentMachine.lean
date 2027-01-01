module

public import SymPlGH.Diagram.CodeLabelledOrientedInsertionMachine
public import SymPlGH.Diagram.CodeLabelledDisjointUnionDependentMachine
public import SymPlGH.Diagram.CodeLabelledVertexExcisionDependentMachine
public import SymPlGH.Diagram.CodeLabelledGlueFoldDependentMachine
public import SymPlGH.Diagram.CodeLabelledBoundaryReverseDependentMachine

/-!
# Oriented insertion with arity-dependent vertex labels

The four elementary dependent-label constructors preserve the exact words
used by their fixed-type opaque-word counterparts. This module composes
them into oriented insertion and transports the finite two-tape
machine to a decodable, fully checked dependent-label input encoding.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured


/-- A valid host vertex and a well-formed arity-dependent labelled gadget
whose ordered boundary has the selected host arity. -/
structure ValidOrientedInsertionInputDependent
    (SignatureCode : ℕ → Type) where
  host : LabelledCode SignatureCode
  gadget : LabelledCode SignatureCode
  hostWellFormed : host.shape.WellFormed
  gadgetWellFormed : gadget.shape.WellFormed
  removed : Fin host.shape.vertexCount
  interfaceEq : gadget.shape.boundaryCount = host.shape.arity removed

/-- The vertex excision input underlying an oriented insertion: the host with its removed vertex. -/
def ValidOrientedInsertionInputDependent.hostExcision
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    ValidVertexExcisionInputDependent SignatureCode where
  code := input.host
  wellFormed := input.hostWellFormed
  removed := input.removed

/-- The encoded-word view of a certified dependent insertion input. -/
def ValidOrientedInsertionInputDependent.codeWords
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    ValidOrientedInsertionInput (List Bool) where
  host := LabelledCode.codeWords signatureEncoding input.host
  gadget := LabelledCode.codeWords signatureEncoding input.gadget
  hostWellFormed := input.hostWellFormed
  gadgetWellFormed := input.gadgetWellFormed
  removed := input.removed
  interfaceEq := input.interfaceEq

def countPairEncodingDependent : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding

noncomputable def rawInsertionInputEncodingDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding
      ((ValidVertexExcisionInputDependent SignatureCode ×
        LabelledCode SignatureCode) × (ℕ × ℕ)) :=
  prodBitEncoding
    (prodBitEncoding
      (validVertexExcisionInputDependentBitEncoding
        signatureEncoding)
      (rawBackedBitEncoding signatureEncoding))
    countPairEncodingDependent

def rawInsertionOfValidDependent
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    ((ValidVertexExcisionInputDependent SignatureCode ×
      LabelledCode SignatureCode) × (ℕ × ℕ)) :=
  ((input.hostExcision, input.gadget),
    (input.host.shape.boundaryCount,
      input.host.shape.arity input.removed))

/-- Check the gadget shape, matching boundary arity and both recorded
layout counts before reconstructing a proof-carrying insertion input. -/
def decodeRawInsertionDependent
    {SignatureCode : ℕ → Type} :
    ((ValidVertexExcisionInputDependent SignatureCode ×
      LabelledCode SignatureCode) × (ℕ × ℕ)) →
        Option (ValidOrientedInsertionInputDependent SignatureCode)
  | ((hostInput, gadget), (outer, arity)) =>
    if hgadget : gadget.shape.WellFormed then
      if hinterface : gadget.shape.boundaryCount =
          hostInput.code.shape.arity hostInput.removed then
        if _houter : outer = hostInput.code.shape.boundaryCount then
          if _harity : arity =
              hostInput.code.shape.arity hostInput.removed then
            some
              { host := hostInput.code
                gadget := gadget
                hostWellFormed := hostInput.wellFormed
                gadgetWellFormed := hgadget
                removed := hostInput.removed
                interfaceEq := hinterface }
          else none
        else none
      else none
    else none

theorem decodeRawInsertionDependent_ofValid
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    decodeRawInsertionDependent (rawInsertionOfValidDependent input) =
      some input := by
  rcases input with
    ⟨host, gadget, hhost, hgadget, removed, hinterface⟩
  unfold decodeRawInsertionDependent rawInsertionOfValidDependent
    ValidOrientedInsertionInputDependent.hostExcision
  simp only [dite_eq_left hgadget, dite_eq_left hinterface]
  rfl

/-- Complete decodable input encoding for dependent oriented insertion.
The host's selected vertex is validated by its own decoder, and the gadget
and both recorded layout counts are checked here. -/
noncomputable def validOrientedInsertionInputDependentBitEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (ValidOrientedInsertionInputDependent SignatureCode) where
  encode input :=
    (rawInsertionInputEncodingDependent signatureEncoding).encode
      (rawInsertionOfValidDependent input)
  decode bits :=
    ((rawInsertionInputEncodingDependent signatureEncoding).decode
      bits).bind decodeRawInsertionDependent
  decode_encode input := by
    rw [(rawInsertionInputEncodingDependent
      signatureEncoding).decode_encode]
    exact decodeRawInsertionDependent_ofValid input

/-- The dependent input and its opaque-word view have exactly the same
valid-insertion bitstring, including the two checked layout counts. -/
theorem codeWords_validOrientedInsertionInput_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    (validOrientedInsertionInputBitEncoding bitstringEncoding).encode
        (input.codeWords signatureEncoding) =
      (validOrientedInsertionInputDependentBitEncoding
        signatureEncoding).encode input := by
  rfl

/-- Expose the selected host ports, reverse the gadget boundary, and
concatenate the two arity-dependent label tables. -/
noncomputable def preparedOrientedUnionDependent
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    LabelledCode SignatureCode :=
  disjointUnionDependent
    (exciseDependent input.hostExcision)
    (reverseBoundaryDependent input.gadget)

/-- The prepared interface has the exact boundary layout required for
complete pairwise gluing. -/
noncomputable def prepareOrientedInsertionDependent
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    ValidInterfaceGlueInputDependent SignatureCode where
  shapeInput :=
    { outer := input.host.shape.boundaryCount
      arity := input.host.shape.arity input.removed
      input :=
        ShapeCode.prepareSubstitution
          input.host.shape input.hostWellFormed input.removed
          input.gadget.shape.reverseBoundary
          (input.gadget.shape.reverseBoundary_wellFormed
            input.gadgetWellFormed)
          input.interfaceEq }
  signatureCode :=
    (preparedOrientedUnionDependent input).signatureCode

/-- Close all paired boundary flags of the prepared interface. -/
noncomputable def insertOrientedDependent
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    LabelledCode SignatureCode :=
  glueInterfaceDependent (prepareOrientedInsertionDependent input)

/-- Converting a prepared dependent union to label words is the same as
preparing the opaque-word input directly. -/
theorem codeWords_preparedOrientedUnionDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    LabelledCode.codeWords signatureEncoding
        (preparedOrientedUnionDependent input) =
      preparedOrientedUnion
        (input.codeWords signatureEncoding) := by
  rw [preparedOrientedUnionDependent,
    codeWords_disjointUnionDependent,
    codeWords_exciseDependent,
    codeWords_reverseBoundaryDependent]
  rfl

/-- The complete valid fold input agrees with the fixed-type word view. -/
theorem codeWords_prepareOrientedInsertionDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    (prepareOrientedInsertionDependent input).codeWords
        signatureEncoding =
      prepareOrientedInsertion
        (input.codeWords signatureEncoding) := by
  dsimp only [ValidInterfaceGlueInputDependent.codeWords,
    prepareOrientedInsertionDependent,
    prepareOrientedInsertion,
    ValidOrientedInsertionInputDependent.codeWords]
  congr 1
  change
    (LabelledCode.codeWords signatureEncoding
      (preparedOrientedUnionDependent input)).signatureCode =
      (preparedOrientedUnion
        (input.codeWords signatureEncoding)).signatureCode
  exact eq_of_heq
    (LabelledCode.mk.inj
      (codeWords_preparedOrientedUnionDependent
        signatureEncoding input)).2

/-- The full dependent insertion serializes exactly as opaque-word
fixed-type insertion. -/
theorem codeWords_insertOrientedDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    LabelledCode.codeWords signatureEncoding
        (insertOrientedDependent input) =
      insertOrientedConstant (input.codeWords signatureEncoding) := by
  rw [insertOrientedDependent,
    codeWords_glueInterfaceDependent,
    codeWords_prepareOrientedInsertionDependent]
  rfl

/-- Dependent-label insertion uses the established orientation-explicit
shape substitution. -/
theorem insertOrientedDependent_shape
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    (insertOrientedDependent input).shape =
      input.host.shape.substituteReversedBoundary
        input.hostWellFormed input.removed
        input.gadget.shape input.gadgetWellFormed
        input.interfaceEq := by
  rfl

/-- The inserted dependent code has a well-formed shape. -/
theorem insertOrientedDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    (insertOrientedDependent input).shape.WellFormed :=
  glueInterfaceDependent_wellFormed
    (prepareOrientedInsertionDependent input)

/-- Oriented insertion keeps the boundary count of the host. -/
@[simp]
theorem insertOrientedDependent_boundaryCount
    {SignatureCode : ℕ → Type}
    (input : ValidOrientedInsertionInputDependent SignatureCode) :
    (insertOrientedDependent input).shape.boundaryCount =
      input.host.shape.boundaryCount := by
  rw [insertOrientedDependent_shape]
  exact ShapeCode.substituteReversedBoundary_boundaryCount
    input.host.shape input.hostWellFormed input.removed
    input.gadget.shape input.gadgetWellFormed input.interfaceEq

/-- A finite standard two-tape polynomial-time program for oriented
insertion with arbitrary arity-dependent label families. The complete
input is decoded and structurally checked; the output uses the native
raw-backed dependent-label encoding. -/
noncomputable def insertOrientedDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      (ValidOrientedInsertionInputDependent SignatureCode)
      (LabelledCode SignatureCode)
      (validOrientedInsertionInputDependentBitEncoding
        signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := insertOrientedDependent
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := ValidOrientedInsertionInputDependent.codeWords
        signatureEncoding)
      (function := insertOrientedDependent)
      (raw := (insertOrientedConstantProgramRawBacked
        bitstringEncoding).outputSize)
    · exact codeWords_validOrientedInsertionInput_encode
        signatureEncoding
    · intro input
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (insertOrientedConstant
            (input.codeWords signatureEncoding)) =
        (rawBackedBitEncoding signatureEncoding).encode
          (insertOrientedDependent input)
      rw [← codeWords_insertOrientedDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := ValidOrientedInsertionInputDependent.codeWords
        signatureEncoding)
      (function := insertOrientedDependent)
      (raw := (insertOrientedConstantProgramRawBacked
        bitstringEncoding).polytime)
    · exact codeWords_validOrientedInsertionInput_encode
        signatureEncoding
    · intro input
      change
        (rawBackedBitEncoding (fun _ => bitstringEncoding)).encode
          (insertOrientedConstant
            (input.codeWords signatureEncoding)) =
        (rawBackedBitEncoding signatureEncoding).encode
          (insertOrientedDependent input)
      rw [← codeWords_insertOrientedDependent]
      exact rawBacked_encode_eq_codeWords signatureEncoding _

end SymPlGH.Diagram.LabelledCode
