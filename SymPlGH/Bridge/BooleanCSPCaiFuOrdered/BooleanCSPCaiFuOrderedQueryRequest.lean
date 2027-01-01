module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedRawSourceProgram

/-!
# Encoded ordered path requests and their physical target

The public request supplies the original certified EQc raw source,
one indexed original right occurrence, and a positive in-range port
step count. Its proof fields add no bytes. The target is the actual
ordered physical path, not a virtual table relabeling.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedQueryRequest := natBitEncoding
abbrev BooleanCSPCaiFuOrderedQueryRequest.NN := prodBitEncoding N_booleanCSPCaiFuOrderedQueryRequest N_booleanCSPCaiFuOrderedQueryRequest
open BooleanCSPCaiFuOrderedQueryRequest
abbrev BooleanCSPCaiFuOrderedQueryRequest.NNN := prodBitEncoding N_booleanCSPCaiFuOrderedQueryRequest NN

/-- The request names a valid vertex and ports of its source. -/
def CaiFuOrderedPathRequestValid
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (packet : CaiFuEQcRawSource right × (ℕ × (ℕ × ℕ))) : Prop :=
  ∃ selected : Fin (packet.1.arityNormalized right).val.right.length,
    selected.val = packet.2.1 ∧
      0 < packet.2.2.2 ∧
      packet.2.2.1 + packet.2.2.2 <
        ((packet.1.arityNormalized right).val.right.get selected).ports.length

/-- Valid ordered path requests. -/
abbrev CaiFuOrderedPathRequest
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) :=
  {packet : CaiFuEQcRawSource right × (ℕ × (ℕ × ℕ)) //
    CaiFuOrderedPathRequestValid right packet}

/-- The bit encoding of `CaiFuOrderedPathRequest right`. -/
noncomputable def caiFuOrderedPathRequestBitEncoding
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) :
    BitEncoding (CaiFuOrderedPathRequest right) :=
  (prodBitEncoding (caiFuEQcRawSourceBitEncoding right) NNN).restrict
    (CaiFuOrderedPathRequestValid right)

/-- The selected vertex of a request. -/
noncomputable def CaiFuOrderedPathRequest.selected
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (request : CaiFuOrderedPathRequest right) :
    Fin (request.val.1.arityNormalized right).val.right.length :=
  request.property.choose

/-- The selected index of an ordered path request is the value stored in its request. -/
theorem CaiFuOrderedPathRequest.selected_val
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (request : CaiFuOrderedPathRequest right) :
    request.selected.val = request.val.2.1 :=
  request.property.choose_spec.1

/-- The step count of an ordered path request is positive. -/
theorem CaiFuOrderedPathRequest.steps_pos
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (request : CaiFuOrderedPathRequest right) :
    0 < request.val.2.2.2 :=
  request.property.choose_spec.2.1

/-- The start plus the step count of an ordered path request is less than the arity of the selected
    row. -/
theorem CaiFuOrderedPathRequest.bound
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (request : CaiFuOrderedPathRequest right) :
    request.val.2.2.1 + request.val.2.2.2 <
      ((request.val.1.arityNormalized right).val.right.get
        request.selected).ports.length :=
  request.property.choose_spec.2.2

/-- The actual fixed-right-palette target of the paid compiler. -/
noncomputable def caiFuOrderedRequestTarget
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedPathRequest right) :
    CaiFuEQcRawSource right :=
  (caiFuOrderedPhysicalPath right
    (request.val.1.arityNormalized right) scalar binaryLabel htable
    (caiFuOriginalAdjacentRightPath
      (request.val.1.arityNormalized right).val request.selected
      request.val.2.2.1 request.val.2.2.2 request.bound)).1

/-- The number of chords of a request. -/
noncomputable def caiFuOrderedRequestChordCount
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (request : CaiFuOrderedPathRequest right) : ℕ :=
  caiFuOriginalAdjacentChordCount
    (request.val.1.arityNormalized right)
    (caiFuOriginalAdjacentRightPath
      (request.val.1.arityNormalized right).val request.selected
      request.val.2.2.1 request.val.2.2.2 request.bound)

/-- The raw program for an ordered request writes the requested code. -/
theorem caiFuOrderedRequest_rawProgram_exact
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedPathRequest right) :
    (caiFuOrderedRawSourceWithCountProgram right binaryLabel.val).run
      request.val =
      ((caiFuOrderedRequestTarget right scalar binaryLabel htable
        request).val.toNumeric,
        caiFuOrderedRequestChordCount right request) := by
  have hphysical := caiFuOrderedRawSourceWithCountProgram_physical
    right request.val.1 request.selected request.val.2.2.1
      request.val.2.2.2 request.bound scalar binaryLabel htable
  rw [request.selected_val] at hphysical
  simpa only [caiFuOrderedRequestTarget,
    caiFuOrderedRequestChordCount] using hphysical

end SymPlGH.Bridge
