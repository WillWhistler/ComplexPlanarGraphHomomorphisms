module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrenceTypedSchedule
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedRawSourceProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPathCountProgram

/-!
# Paid physical fold across every named right occurrence

The complete EQc raw source is the only input. A fixed signature
label and fixed adjacent-sector list determine every original right
occurrence to visit. The machine prints a unary cap from the original
word and the scanner's actual output length, then runs the
certified physical chord step. Its second output counts the right
rows added by the fold, which is the exponent of the binary-resource
scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := unaryNatBitEncoding
abbrev N_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := natBitEncoding
abbrev Entry_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := prodBitEncoding N_booleanCSPCaiFuOrderedAllOccurrencePaidProgram (prodBitEncoding N_booleanCSPCaiFuOrderedAllOccurrencePaidProgram N_booleanCSPCaiFuOrderedAllOccurrencePaidProgram)
abbrev BooleanCSPCaiFuOrderedAllOccurrencePaidProgram.LEntry := listBitEncoding Entry_booleanCSPCaiFuOrderedAllOccurrencePaidProgram
open BooleanCSPCaiFuOrderedAllOccurrencePaidProgram
abbrev BooleanCSPCaiFuOrderedAllOccurrencePaidProgram.Code := numericCodeBitEncoding

/-- Print the polynomial prefix cap in unary from a complete original
source and its paid selected-entry list. -/
noncomputable def caiFuOrderedAllOccurrenceSourceCapProgram
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) :
    Program (CaiFuEQcRawSource right × List (ℕ × (ℕ × ℕ))) ℕ
      (prodBitEncoding (caiFuEQcRawSourceBitEncoding right) LEntry) U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := by
  let Src := caiFuEQcRawSourceBitEncoding right
  let Input := prodBitEncoding Src LEntry
  let source : Program _ (CaiFuEQcRawSource right) Input Src :=
    projectFirst Src LEntry
  let entries : Program _ (List (ℕ × (ℕ × ℕ))) Input LEntry :=
    projectSecond Src LEntry
  let sourceBits : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram :=
    (physicalEncodingSizeUnary Src).comp source
  let pairCount : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram :=
    (framedListLengthUnary Entry_booleanCSPCaiFuOrderedAllOccurrencePaidProgram).comp entries
  let rightCount : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := constant Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram right.length
  let four : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := constant Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram 4
  let two : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := constant Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram 2
  let twoFiveSix : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram := constant Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram 256
  let fourPairs : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram :=
    mulUnary.comp (four.fanout pairCount)
  let base : Program _ ℕ Input U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram :=
    addUnary.comp
      ((addUnary.comp
        ((addUnary.comp (sourceBits.fanout rightCount)).fanout
          fourPairs)).fanout two)
  exact mulUnary.comp (twoFiveSix.fanout ((powerUnary 3).comp base))

/-- The source cap program computes the size cap of the all-pair source. -/
@[simp] theorem caiFuOrderedAllOccurrenceSourceCapProgram_run
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (entries : List (ℕ × (ℕ × ℕ))) :
    (caiFuOrderedAllOccurrenceSourceCapProgram right).run
      (input, entries) =
      caiFuOrderedAllPairSourceCap input entries.length := by
  have hsourceSize :
      (caiFuEQcRawSourceBitEncoding right).size input =
        rawCodeBitEncoding.size input.val := rfl
  simp only [caiFuOrderedAllOccurrenceSourceCapProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    physicalEncodingSizeUnary_run, framedListLengthUnary_run,
    constant_run, addUnary_run, mulUnary_run,
    powerUnary_run, hsourceSize]
  rfl

/-- One standard-TM2 machine scans all original matching right rows,
prints its own unary cap, and runs the certified chord fold. -/
noncomputable def caiFuOrderedAllOccurrencePaidProgram
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (binaryLabel : ℕ) :
    Program (CaiFuEQcRawSource right) (NumericCode × ℕ)
      (caiFuEQcRawSourceBitEncoding right)
      (prodBitEncoding Code N_booleanCSPCaiFuOrderedAllOccurrencePaidProgram) := by
  let Src := caiFuEQcRawSourceBitEncoding right
  let source : Program _ (CaiFuEQcRawSource right) Src Src :=
    Program.identity Src
  let normalized : Program _ NumericCode Src Code :=
    caiFuOrderedNormalizedNumericProgram right
  let entries : Program _ (List (ℕ × (ℕ × ℕ))) Src LEntry :=
    (caiFuOrderedAllOccurrenceCodeEntriesProgram
      targetLabel selectedEdges).comp normalized
  let cap : Program _ ℕ Src U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram :=
    (caiFuOrderedAllOccurrenceSourceCapProgram right).comp
      (source.fanout entries)
  let payload : Program _ ((ℕ × NumericCode) ×
      List (ℕ × (ℕ × ℕ))) Src
      (prodBitEncoding (prodBitEncoding U_booleanCSPCaiFuOrderedAllOccurrencePaidProgram Code) LEntry) :=
    (cap.fanout normalized).fanout entries
  let printed : Program _ NumericCode Src Code :=
    (caiFuOrderedNumericCappedFold binaryLabel).comp payload
  let emitted : Program _ ℕ Src N_booleanCSPCaiFuOrderedAllOccurrencePaidProgram :=
    subtract.comp
      (((caiFuNumericRightLengthProgram).comp printed).fanout
        ((caiFuNumericRightLengthProgram).comp normalized))
  exact printed.fanout emitted

/-- The all-occurrence program folds the chord steps over the entries within the cap. -/
@[simp] theorem caiFuOrderedAllOccurrencePaidProgram_run
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (binaryLabel : ℕ) (input : CaiFuEQcRawSource right) :
    let source := (input.arityNormalized right).val.toNumeric
    let entries :=
      (caiFuOrderedAllOccurrenceCodeEntriesProgram
        targetLabel selectedEdges).run source
    let printed := (caiFuOrderedNumericCappedFold binaryLabel).run
      ((caiFuOrderedAllPairSourceCap input entries.length,
        source), entries)
    (caiFuOrderedAllOccurrencePaidProgram right targetLabel
      selectedEdges binaryLabel).run input =
      (printed, printed.2.2.length - source.2.2.length) := by
  dsimp only
  rfl

/-- For a fixed signature label and bounded selected ports, the paid
scanner and capped fold print exactly the physical planar chord path
for every occurrence of that label. The second output is the exact
number of binary resource rows inserted, including same-row no-ops. -/
theorem caiFuOrderedAllOccurrencePaidProgram_physical
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin (input.arityNormalized right).val.right.length,
      (((input.arityNormalized right).val.right.get row).label =
        targetLabel) →
      ∀ edge ∈ selectedEdges,
        edge + 1 <
          ((input.arityNormalized right).val.right.get row).ports.length)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    let original := input.arityNormalized right
    let pairs := caiFuOrderedNamedPairSchedule original.val
      targetLabel selectedEdges hbound
    let final := caiFuOrderedPhysicalPath right original scalar
      binaryLabel htable pairs
    (caiFuOrderedAllOccurrencePaidProgram right targetLabel
      selectedEdges binaryLabel.val).run input =
      (final.1.val.toNumeric,
        caiFuOriginalAdjacentChordCount original pairs) := by
  let original := input.arityNormalized right
  let pairs := caiFuOrderedNamedPairSchedule original.val
    targetLabel selectedEdges hbound
  have hentries := caiFuOrderedNamedPairSchedule_numeric
    original.val targetLabel selectedEdges hbound
  have hlength :
      (caiFuOriginalAdjacentNumericEntries original.val pairs).length =
        pairs.length := by
    simp [caiFuOriginalAdjacentNumericEntries]
  have hcap := caiFuOrderedAllPairSourceCap_prefixFits
    right input pairs scalar binaryLabel htable
  have hfold := caiFuOrderedNumericCappedFold_physical
    right original scalar binaryLabel htable pairs
    (caiFuOrderedAllPairSourceCap input pairs.length) hcap
  have hright := caiFuOrderedPhysicalPath_rightLength
    right original scalar binaryLabel htable pairs
  rw [caiFuOrderedAllOccurrencePaidProgram_run]
  dsimp only
  rw [hentries, hlength, hfold]
  simp only [RawCode.toNumeric, List.length_map]
  rw [hright]
  congr 1
  dsimp only [original, pairs]
  omega

/-- The same paid all-occurrence output has an exact original-source
value law. The ordered mask fold records every selected adjacent
sector on the original right occurrences; its scalar exponent is
read from the machine's emitted right-row difference. -/
theorem caiFuOrderedAllOccurrencePaidProgram_maskedValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin (input.arityNormalized right).val.right.length,
      (((input.arityNormalized right).val.right.get row).label =
        targetLabel) →
      ∀ edge ∈ selectedEdges,
        edge + 1 <
          ((input.arityNormalized right).val.right.get row).ports.length)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    let original := input.arityNormalized right
    let pairs := caiFuOrderedNamedPairSchedule original.val
      targetLabel selectedEdges hbound
    let final := caiFuOrderedPhysicalPath right original scalar
      binaryLabel htable pairs
    let printed := (caiFuOrderedAllOccurrencePaidProgram right
      targetLabel selectedEdges binaryLabel.val).run input
    printed.1 = final.1.val.toNumeric ∧
      caiFuEQcRawValue right final.1 =
        scalar ^ printed.2 *
          caiFuMaskedRawValue right original.val
            (caiFuOriginalAdjacentMaskFold original pairs
              (fun _ => false)) := by
  let original := input.arityNormalized right
  let pairs := caiFuOrderedNamedPairSchedule original.val
    targetLabel selectedEdges hbound
  let final := caiFuOrderedPhysicalPath right original scalar
    binaryLabel htable pairs
  have hprinted := caiFuOrderedAllOccurrencePaidProgram_physical
    right input targetLabel selectedEdges hbound scalar
    binaryLabel htable
  have hmask : final.2.1.liftMask (fun _ => false) =
      (fun _ => false) := by
    funext row
    rfl
  have hvalue := caiFuOrderedPhysicalPath_maskedValue
    right original scalar binaryLabel htable pairs (fun _ => false)
  change caiFuMaskedRawValue right final.1.val
      (final.2.1.liftMask (fun _ => false)) =
    scalar ^ caiFuOriginalAdjacentChordCount original pairs *
      caiFuMaskedRawValue right original.val
        (caiFuOriginalAdjacentMaskFold original pairs
          (fun _ => false)) at hvalue
  rw [hmask, caiFuMaskedRawValue_zeroMask right final.1] at hvalue
  dsimp only at hprinted ⊢
  rw [hprinted]
  exact ⟨rfl, hvalue⟩

end SymPlGH.Bridge
