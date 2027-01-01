module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrencePhysicalPacket
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# One paid all-occurrence query with scalar recovery

The original unrestricted EQc raw source is queried once after every
named right-row occurrence has received the same fixed ordered pair
schedule. The virtual value is the exact source parity-mask fold.
The machine counts inserted binary resource rows and prints that
count in unary under the already paid selected-entry length bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev N_booleanCSPCaiFuOrderedAllOccurrenceOneQuery := natBitEncoding
abbrev U_booleanCSPCaiFuOrderedAllOccurrenceOneQuery := unaryNatBitEncoding
abbrev Entry_booleanCSPCaiFuOrderedAllOccurrenceOneQuery := prodBitEncoding N_booleanCSPCaiFuOrderedAllOccurrenceOneQuery (prodBitEncoding N_booleanCSPCaiFuOrderedAllOccurrenceOneQuery N_booleanCSPCaiFuOrderedAllOccurrenceOneQuery)
abbrev BooleanCSPCaiFuOrderedAllOccurrenceOneQuery.LEntry := listBitEncoding Entry_booleanCSPCaiFuOrderedAllOccurrenceOneQuery
open BooleanCSPCaiFuOrderedAllOccurrenceOneQuery
abbrev BooleanCSPCaiFuOrderedAllOccurrenceOneQuery.Code := numericCodeBitEncoding

/-- The exact original-source virtual value represented by the
all-occurrence parity-mask fold. -/
noncomputable def caiFuOrderedAllOccurrenceVirtualValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity)
    (input : CaiFuEQcRawSource right) : F :=
  let original := input.arityNormalized right
  let pairs := caiFuOrderedNamedPairSchedule original.val
    targetLabel.val selectedEdges
    (caiFuOrderedAllOccurrence_namedArityBound right input
      targetLabel selectedEdges hedges)
  caiFuMaskedRawValue right original.val
    (caiFuOriginalAdjacentMaskFold original pairs (fun _ => false))

/-- The physical target's actual value is the virtual all-occurrence
value multiplied by one named scalar per inserted binary chord. -/
theorem caiFuOrderedAllOccurrenceTarget_value
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    caiFuEQcRawValue right
      (caiFuOrderedAllOccurrenceTarget right input targetLabel
        selectedEdges hedges scalar binaryLabel htable) =
      scalar ^ (caiFuOrderedAllOccurrenceChordCount right input
        targetLabel selectedEdges hedges) *
        caiFuOrderedAllOccurrenceVirtualValue right targetLabel
          selectedEdges hedges input := by
  let hbound := caiFuOrderedAllOccurrence_namedArityBound
    right input targetLabel selectedEdges hedges
  have h := (caiFuOrderedAllOccurrencePaidProgram_maskedValue
    right input targetLabel.val selectedEdges hbound scalar
    binaryLabel htable).2
  have hprinted := caiFuOrderedAllOccurrencePaidProgram_physical
    right input targetLabel.val selectedEdges hbound scalar
    binaryLabel htable
  rw [hprinted] at h
  exact h

/-- The physically emitted chord count never exceeds the paid
selected-entry length. Same-left-row sectors only lower the count. -/
theorem caiFuOrderedAllOccurrenceChordCount_le_entries
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity) :
    caiFuOrderedAllOccurrenceChordCount right input targetLabel
      selectedEdges hedges ≤
      ((caiFuOrderedAllOccurrenceCodeEntriesProgram
        targetLabel.val selectedEdges).run
        (input.arityNormalized right).val.toNumeric).length := by
  let original := input.arityNormalized right
  let hbound := caiFuOrderedAllOccurrence_namedArityBound
    right input targetLabel selectedEdges hedges
  let pairs := caiFuOrderedNamedPairSchedule original.val
    targetLabel.val selectedEdges hbound
  have hcount := caiFuOriginalAdjacentChordCount_le_length
    original pairs
  have hentries := caiFuOrderedNamedPairSchedule_numeric
    original.val targetLabel.val selectedEdges hbound
  rw [hentries]
  change caiFuOriginalAdjacentChordCount original pairs ≤
    (caiFuOriginalAdjacentNumericEntries original.val pairs).length
  simpa [caiFuOriginalAdjacentNumericEntries] using hcount

/-- Convert the packet's binary chord count to unary markers using
the already scanned list length as its paid bound. -/
noncomputable def caiFuOrderedAllOccurrenceChordMarkersProgram
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuEQcRawSource P.palette.right) (List Unit)
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      (listBitEncoding unitBitEncoding) := by
  let right := P.palette.right
  let Source := caiFuEQcRawSourceBitEncoding right
  let packet := caiFuOrderedAllOccurrencePhysicalPacketProgram
    P targetLabel selectedEdges hedges scalar binaryLabel htable
  let count : Program _ ℕ Source N_booleanCSPCaiFuOrderedAllOccurrenceOneQuery :=
    (projectSecond Source N_booleanCSPCaiFuOrderedAllOccurrenceOneQuery).comp packet
  let normalized : Program _ NumericCode Source Code :=
    caiFuOrderedNormalizedNumericProgram right
  let entries : Program _ (List (ℕ × (ℕ × ℕ))) Source LEntry :=
    (caiFuOrderedAllOccurrenceCodeEntriesProgram
      targetLabel.val selectedEdges).comp normalized
  let bound : Program _ ℕ Source U_booleanCSPCaiFuOrderedAllOccurrenceOneQuery :=
    (framedListLengthUnary Entry_booleanCSPCaiFuOrderedAllOccurrenceOneQuery).comp entries
  exact unaryMarkers.comp
    (boundedBinaryToUnary.comp (count.fanout bound))

/-- The chord markers program lists one marker per inserted chord. -/
@[simp] theorem caiFuOrderedAllOccurrenceChordMarkersProgram_run
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (input : CaiFuEQcRawSource P.palette.right) :
    (caiFuOrderedAllOccurrenceChordMarkersProgram P targetLabel
      selectedEdges hedges scalar binaryLabel htable).run input =
      List.replicate
        (caiFuOrderedAllOccurrenceChordCount P.palette.right input
          targetLabel selectedEdges hedges) () := by
  have hcount := caiFuOrderedAllOccurrenceChordCount_le_entries
    P.palette.right input targetLabel selectedEdges hedges
  change List.replicate
      (min (caiFuOrderedAllOccurrenceChordCount P.palette.right input
        targetLabel selectedEdges hedges)
        ((caiFuOrderedAllOccurrenceCodeEntriesProgram
          targetLabel.val selectedEdges).run
          (input.arityNormalized P.palette.right).val.toNumeric).length)
        () = _
  rw [min_eq_left hcount]

/-- Paid inverse scalar power for the all-occurrence query. -/
noncomputable def caiFuOrderedAllOccurrenceInversePowerProgram
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuEQcRawSource P.palette.right) P.K
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding :=
  P.fieldPowerMarkersProgram.comp
    ((constant (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding scalar⁻¹).fanout
      (caiFuOrderedAllOccurrenceChordMarkersProgram P targetLabel
        selectedEdges hedges scalar binaryLabel htable))

/-- The inverse power program returns the inverse scalar to the number of inserted chords. -/
@[simp] theorem caiFuOrderedAllOccurrenceInversePowerProgram_run
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (input : CaiFuEQcRawSource P.palette.right) :
    (caiFuOrderedAllOccurrenceInversePowerProgram P targetLabel
      selectedEdges hedges scalar binaryLabel htable).run input =
      scalar⁻¹ ^
        caiFuOrderedAllOccurrenceChordCount P.palette.right input
          targetLabel selectedEdges hedges := by
  simp [caiFuOrderedAllOccurrenceInversePowerProgram]

/-- Scalar correction for the returned actual closed-value query. -/
noncomputable def caiFuOrderedAllOccurrenceRecoveryProgram
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuEQcRawSource P.palette.right × P.K) P.K
      (prodBitEncoding
        (caiFuEQcRawSourceBitEncoding P.palette.right)
        P.bitEncoding) P.bitEncoding := by
  let Source := caiFuEQcRawSourceBitEncoding P.palette.right
  let source : Program _ (CaiFuEQcRawSource P.palette.right)
      (prodBitEncoding Source P.bitEncoding) Source :=
    projectFirst Source P.bitEncoding
  let answer : Program _ P.K (prodBitEncoding Source P.bitEncoding)
      P.bitEncoding := projectSecond Source P.bitEncoding
  exact P.multiplicationProgram.comp
    (((caiFuOrderedAllOccurrenceInversePowerProgram P targetLabel
      selectedEdges hedges scalar binaryLabel htable).comp source).fanout
      answer)

/-- The recovery program multiplies the answer by the inverse scalar power. -/
@[simp] theorem caiFuOrderedAllOccurrenceRecoveryProgram_run
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (input : CaiFuEQcRawSource P.palette.right)
    (answer : P.K) :
    (caiFuOrderedAllOccurrenceRecoveryProgram P targetLabel
      selectedEdges hedges scalar binaryLabel htable).run
      (input, answer) =
      scalar⁻¹ ^
        caiFuOrderedAllOccurrenceChordCount P.palette.right input
          targetLabel selectedEdges hedges * answer := by
  simp [caiFuOrderedAllOccurrenceRecoveryProgram]

/-- One actual fixed-palette query computes the all-occurrence
virtual parity-mask value. The binary double-one resource and its
nonzero scalar are named premises; no right EQ₂ is used. -/
noncomputable def caiFuOrderedAllOccurrenceOneQuery
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    ProgramRecovery
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding P.bitEncoding
      (caiFuOrderedAllOccurrenceVirtualValue P.palette.right
        targetLabel selectedEdges hedges)
      (caiFuEQcRawValue P.palette.right) where
  transformProgram :=
    (projectFirst (caiFuEQcRawSourceBitEncoding P.palette.right) N_booleanCSPCaiFuOrderedAllOccurrenceOneQuery).comp
      (caiFuOrderedAllOccurrencePhysicalPacketProgram P targetLabel
        selectedEdges hedges scalar binaryLabel htable)
  recoverProgram := caiFuOrderedAllOccurrenceRecoveryProgram P
    targetLabel selectedEdges hedges scalar binaryLabel htable
  correct input := by
    rw [caiFuOrderedAllOccurrenceRecoveryProgram_run]
    simp only [Program.comp_run, projectFirst_run,
      caiFuOrderedAllOccurrencePhysicalPacketProgram_run]
    rw [caiFuOrderedAllOccurrenceTarget_value]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hscalar,
      one_pow, one_mul]

/-- Composable structured finite query for the unrestricted source. -/
noncomputable def caiFuOrderedAllOccurrenceStructuredOneQuery
    (P : Presentation 2)
    (targetLabel : Fin P.palette.right.length)
    (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (P.palette.right.get targetLabel).arity)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    StructuredFiniteQuery
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding P.bitEncoding
      (caiFuOrderedAllOccurrenceVirtualValue P.palette.right
        targetLabel selectedEdges hedges)
      (caiFuEQcRawValue P.palette.right) :=
  (caiFuOrderedAllOccurrenceOneQuery P targetLabel selectedEdges
    hedges scalar hscalar binaryLabel htable).toStructuredFiniteQuery 0

end SymPlGH.Bridge
