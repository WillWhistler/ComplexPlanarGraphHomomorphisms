module

public import SymPlGH.Diagram.CodeLabelledSelectedLayoutMachine
public import SymPlGH.Encoding.Subtype

/-!
# Assemble a checked dependent-label insertion word

The direct input carries a selected host and a replacement labelled code.
Its decoder checks the replacement shape and the interface width. A finite
product router combines the selected-host excision word, the replacement
word and the two layout counts read from the host. The resulting word is
exactly the checked oriented-insertion machine's input word.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

/-- Separate selected host and gadget words, with the required shape
certificates erased from their encoding. -/
def SelectedInsertionComponents (SignatureCode : ℕ → Type) :=
  { pair : SelectedVertexDependent SignatureCode ×
      LabelledCode SignatureCode //
    pair.2.shape.WellFormed ∧
      pair.2.shape.boundaryCount =
        pair.1.code.shape.arity pair.1.vertex }

/-- The bit encoding of the selected components of a dependent-label insertion word. -/
noncomputable def selectedInsertionComponentsBitEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    BitEncoding (SelectedInsertionComponents SignatureCode) :=
  BitEncoding.restrict
    (prodBitEncoding
      (selectedVertexDependentBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding))
    (fun pair => pair.2.shape.WellFormed ∧
      pair.2.shape.boundaryCount =
        pair.1.code.shape.arity pair.1.vertex)

/-- Repackage the two decodable component words as the complete checked
insertion input. -/
def SelectedInsertionComponents.toChecked
    {SignatureCode : ℕ → Type}
    (request : SelectedInsertionComponents SignatureCode) :
    ValidOrientedInsertionInputDependent SignatureCode where
  host := request.val.1.code
  gadget := request.val.2
  hostWellFormed := request.val.1.wellFormed
  gadgetWellFormed := request.property.1
  removed := request.val.1.vertex
  interfaceEq := request.property.2

noncomputable abbrev hostEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :=
  validVertexExcisionInputDependentBitEncoding signatureEncoding

abbrev codeEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :=
  rawBackedBitEncoding signatureEncoding

abbrev countEncoding : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding

noncomputable abbrev assembledEncoding
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :=
  prodBitEncoding
    (prodBitEncoding (hostEncoding signatureEncoding)
      (codeEncoding signatureEncoding))
    countEncoding

noncomputable def routeAssemblyProgram
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      ((ValidVertexExcisionInputDependent SignatureCode ×
          (ℕ × ℕ)) × LabelledCode SignatureCode)
      ((ValidVertexExcisionInputDependent SignatureCode ×
          LabelledCode SignatureCode) × (ℕ × ℕ))
      (prodBitEncoding
        (prodBitEncoding (hostEncoding signatureEncoding)
          countEncoding)
        (codeEncoding signatureEncoding))
      (assembledEncoding signatureEncoding) :=
  (associateLeftProduct
    (hostEncoding signatureEncoding)
    (codeEncoding signatureEncoding) countEncoding).comp
    (((swapProduct countEncoding
      (codeEncoding signatureEncoding)).mapSecond
        (hostEncoding signatureEncoding)).comp
      (associateRightProduct
        (hostEncoding signatureEncoding) countEncoding
        (codeEncoding signatureEncoding)))

noncomputable def rawAssemblyProgram
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      (SelectedVertexDependent SignatureCode ×
        LabelledCode SignatureCode)
      ((ValidVertexExcisionInputDependent SignatureCode ×
          LabelledCode SignatureCode) × (ℕ × ℕ))
      (prodBitEncoding
        (selectedVertexDependentBitEncoding signatureEncoding)
        (codeEncoding signatureEncoding))
      (assembledEncoding signatureEncoding) :=
  (routeAssemblyProgram signatureEncoding).comp
    (((selectedHostExcisionProgramRawBacked signatureEncoding).fanout
      (selectedLayoutCountsProgramRawBacked
        signatureEncoding)).mapFirst
          (codeEncoding signatureEncoding))

private theorem rawAssemblyProgram_run
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (host : SelectedVertexDependent SignatureCode)
    (gadget : LabelledCode SignatureCode) :
    (rawAssemblyProgram signatureEncoding).run (host, gadget) =
      ((host.toValidExcision, gadget),
        (host.code.shape.boundaryCount,
          host.code.shape.arity host.vertex)) := rfl

theorem rawAssemblyOutput_encode
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedInsertionComponents SignatureCode) :
    (assembledEncoding signatureEncoding).encode
        ((rawAssemblyProgram signatureEncoding).run request.val) =
      (validOrientedInsertionInputDependentBitEncoding
        signatureEncoding).encode request.toChecked := by
  rw [rawAssemblyProgram_run]
  rfl

/-- A standard polynomial-time TM2 assembles the fully checked insertion
input from separately encoded selected-host and gadget words. -/
noncomputable def selectedInsertionAssemblerProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program (SelectedInsertionComponents SignatureCode)
      (ValidOrientedInsertionInputDependent SignatureCode)
      (selectedInsertionComponentsBitEncoding signatureEncoding)
      (validOrientedInsertionInputDependentBitEncoding
        signatureEncoding) where
  run := SelectedInsertionComponents.toChecked
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := SelectedInsertionComponents.toChecked)
      (raw := (rawAssemblyProgram signatureEncoding).outputSize)
    · intro request
      rfl
    · exact rawAssemblyOutput_encode signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := SelectedInsertionComponents.toChecked)
      (raw := (rawAssemblyProgram signatureEncoding).polytime)
    · intro request
      rfl
    · exact rawAssemblyOutput_encode signatureEncoding

/-- The complete insertion machine from separate selected-host and
replacement words, at every boundary width. -/
noncomputable def insertFromSelectedComponentsProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program (SelectedInsertionComponents SignatureCode)
      (LabelledCode SignatureCode)
      (selectedInsertionComponentsBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) :=
  (insertOrientedDependentProgramRawBacked signatureEncoding).comp
    (selectedInsertionAssemblerProgramRawBacked signatureEncoding)

/-- The insertion assembler prints the code obtained by inserting the gadget into the selected
    host. -/
@[simp]
theorem insertFromSelectedComponentsProgramRawBacked_run
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (request : SelectedInsertionComponents SignatureCode) :
    (insertFromSelectedComponentsProgramRawBacked
      signatureEncoding).run request =
      insertOrientedDependent request.toChecked := rfl

end SymPlGH.Diagram.LabelledCode
