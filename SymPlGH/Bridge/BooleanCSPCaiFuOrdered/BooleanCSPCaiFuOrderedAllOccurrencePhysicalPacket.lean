module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrenceNamedArity
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Certified typed packet for the paid all-occurrence fold

The numeric writer's exact output is reinterpreted as the certified
physical source produced by the checked chronological chord path.
The encoding proof reads the same raw code and the same binary chord
count, so no search for a planarity certificate runs on the machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket := natBitEncoding
abbrev BooleanCSPCaiFuOrderedAllOccurrencePhysicalPacket.Code := numericCodeBitEncoding
open BooleanCSPCaiFuOrderedAllOccurrencePhysicalPacket

/-- The certified all-occurrence target in the original right palette,
with every named occurrence transformed in source row order. -/
noncomputable def caiFuOrderedAllOccurrenceTarget
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    CaiFuEQcRawSource right :=
  let original := input.arityNormalized right
  let pairs := caiFuOrderedNamedPairSchedule original.val
    targetLabel.val selectedEdges
    (caiFuOrderedAllOccurrence_namedArityBound right input
      targetLabel selectedEdges hedges)
  (caiFuOrderedPhysicalPath right original scalar binaryLabel
    htable pairs).1

/-- Exact number of newly inserted binary right rows in the typed
all-occurrence target. -/
noncomputable def caiFuOrderedAllOccurrenceChordCount
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity) : ℕ :=
  let original := input.arityNormalized right
  caiFuOriginalAdjacentChordCount original
    (caiFuOrderedNamedPairSchedule original.val targetLabel.val
      selectedEdges
      (caiFuOrderedAllOccurrence_namedArityBound right input
        targetLabel selectedEdges hedges))

/-- One standard-TM2 program prints the typed certified target and
the exact number of inserted binary resource rows. -/
noncomputable def caiFuOrderedAllOccurrencePhysicalPacketProgram
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuEQcRawSource P.palette.right)
      (CaiFuEQcRawSource P.palette.right × ℕ)
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      (prodBitEncoding
        (caiFuEQcRawSourceBitEncoding P.palette.right) N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket) := by
  let right := P.palette.right
  let Source := caiFuEQcRawSourceBitEncoding right
  let Target := prodBitEncoding Source N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket
  let output (input : CaiFuEQcRawSource right) :=
    (caiFuOrderedAllOccurrenceTarget right input targetLabel
      selectedEdges hedges scalar binaryLabel htable,
      caiFuOrderedAllOccurrenceChordCount right input targetLabel
        selectedEdges hedges)
  have hpoly : PolytimeComputable Source Target output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CaiFuEQcRawSource right => input)
      (function := output)
      (raw := (caiFuOrderedAllOccurrencePaidProgram right
        targetLabel.val selectedEdges binaryLabel.val).polytime)
    · intro input
      rfl
    · intro input
      have hbound := caiFuOrderedAllOccurrence_namedArityBound
        right input targetLabel selectedEdges hedges
      have hphysical :=
        caiFuOrderedAllOccurrencePaidProgram_physical
          right input targetLabel.val selectedEdges hbound scalar
          binaryLabel htable
      change
        (prodBitEncoding Code N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket).encode
          ((caiFuOrderedAllOccurrencePaidProgram right
            targetLabel.val selectedEdges binaryLabel.val).run input) =
        (prodBitEncoding Source N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket).encode (output input)
      rw [hphysical]
      change (prodBitEncoding numericCodeBitEncoding N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket).encode
          ((caiFuOrderedAllOccurrenceTarget right input targetLabel
            selectedEdges hedges scalar binaryLabel htable).val.toNumeric,
            caiFuOrderedAllOccurrenceChordCount right input targetLabel
              selectedEdges hedges) =
        (prodBitEncoding rawCodeBitEncoding N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket).encode
          ((caiFuOrderedAllOccurrenceTarget right input targetLabel
            selectedEdges hedges scalar binaryLabel htable).val,
            caiFuOrderedAllOccurrenceChordCount right input targetLabel
              selectedEdges hedges)
      simpa only [prodBitEncoding_encode] using
        congrArg (fun bits => productFirstFrame bits ++
          N_booleanCSPCaiFuOrderedAllOccurrencePhysicalPacket.encode (caiFuOrderedAllOccurrenceChordCount right input
            targetLabel selectedEdges hedges))
          (rawCode_toNumeric_encode
            (caiFuOrderedAllOccurrenceTarget right input targetLabel
              selectedEdges hedges scalar binaryLabel htable).val)
  exact Program.ofPolytime Source Target output hpoly

/-- The all-occurrence physical packet program computes the physical packet. -/
@[simp] theorem caiFuOrderedAllOccurrencePhysicalPacketProgram_run
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (input : CaiFuEQcRawSource P.palette.right) :
    (caiFuOrderedAllOccurrencePhysicalPacketProgram P targetLabel
      selectedEdges hedges scalar binaryLabel htable).run input =
      (caiFuOrderedAllOccurrenceTarget P.palette.right input
        targetLabel selectedEdges hedges scalar binaryLabel htable,
        caiFuOrderedAllOccurrenceChordCount P.palette.right input
          targetLabel selectedEdges hedges) := rfl

end SymPlGH.Bridge
