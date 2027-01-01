module

public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Complexity.Structured.EncodeAsBits
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Reduction.OracleTM2ReplayNaturalRecovery

/-!
# Feed exact public GH answers to a raw oracle machine

The public challenge supplies field values to its adaptive next and
recovery functions. A PlanarHom oracle machine instead receives binary
answer words. These programs convert each field value to the literal
bitized public rational-coordinate word and preserve both transcript
list layers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

/-- Convert one field value to its exact public oracle answer word. -/
noncomputable def ghFieldAnswerToRaw
    (F : ExactFieldPresentation) :
    Program F.K (List Bool)
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      bitstringEncoding :=
  (encodeAsBits (valueBitEncoding F.toValueCodecPresentation)).comp
    (ghFieldAnswerToPublic F)

/-- The answer recoder writes the value encoding. -/
@[simp] theorem ghFieldAnswerToRaw_run
    (F : ExactFieldPresentation) (value : F.K) :
    (ghFieldAnswerToRaw F).run value =
      (valueBitEncoding F.toValueCodecPresentation).encode value := by
  rw [ghFieldAnswerToRaw]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  rw [ghFieldAnswerToPublic_run]
  exact encodeAsBits_run
    (valueBitEncoding F.toValueCodecPresentation) value

/-- The raw word is exactly the answer word of the public GH oracle. -/
theorem ghFieldAnswerToRaw_run_public
    {q : ℕ} (P : Presentation q) (value : P.field.K) :
    (ghFieldAnswerToRaw P.field).run value =
      (publicAnswerBits P).encode value := by
  rw [ghFieldAnswerToRaw_run]
  rfl

/-- Convert each ordered batch and the entire ordered transcript into
the raw answer words installed on the source oracle machine's stack. -/
noncomputable def ghFieldHistoryToRaw
    (F : ExactFieldPresentation) :
    Program (List (List F.K)) (List (List (List Bool)))
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding))
      (listBitEncoding (listBitEncoding bitstringEncoding)) :=
  mapFramedList (mapFramedList (ghFieldAnswerToRaw F))

/-- The history recoder writes the value encodings batch by batch. -/
@[simp] theorem ghFieldHistoryToRaw_run
    (F : ExactFieldPresentation) (batches : List (List F.K)) :
    (ghFieldHistoryToRaw F).run batches =
      batches.map (fun batch =>
        batch.map
          (valueBitEncoding F.toValueCodecPresentation).encode) := by
  change batches.map (fun batch =>
    batch.map (fun value => (ghFieldAnswerToRaw F).run value)) = _
  simp only [ghFieldAnswerToRaw_run]
  rfl

/-- Flatten the two batch layers into the source oracle machine's
chronological answer-word list. -/
noncomputable def ghFieldHistoryToRawFlat
    (F : ExactFieldPresentation) :
    Program (List (List F.K)) (List (List Bool))
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding))
      (listBitEncoding bitstringEncoding) :=
  (flattenFramedList bitstringEncoding).comp
    (ghFieldHistoryToRaw F)

/-- The flat history recoder writes all value encodings in order. -/
@[simp] theorem ghFieldHistoryToRawFlat_run
    (F : ExactFieldPresentation) (batches : List (List F.K)) :
    (ghFieldHistoryToRawFlat F).run batches =
      (batches.map (fun batch =>
        batch.map
          (valueBitEncoding F.toValueCodecPresentation).encode)).flatten := by
  rw [ghFieldHistoryToRawFlat]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  simp only [flattenFramedList_run,
    ghFieldHistoryToRaw_run]

/-- Adding one singleton answer batch appends precisely its raw public
answer word to the flattened source-machine history. -/
theorem ghFieldHistoryToRawFlat_append_singleton
    (F : ExactFieldPresentation)
    (batches : List (List F.K)) (value : F.K) :
    (ghFieldHistoryToRawFlat F).run
      (batches ++ [[value]]) =
      (ghFieldHistoryToRawFlat F).run batches ++
        [(ghFieldAnswerToRaw F).run value] := by
  simp [ghFieldHistoryToRawFlat_run,
    ghFieldAnswerToRaw_run]
  rfl

/-- Flattening the public batches produces exactly the public answer
codeword for each field value in chronological order. -/
theorem ghFieldHistoryToRawFlat_run_public
    {q : ℕ} (P : Presentation q)
    (batches : List (List P.field.K)) :
    (ghFieldHistoryToRawFlat P.field).run batches =
      batches.flatten.map (publicAnswerBits P).encode := by
  rw [ghFieldHistoryToRawFlat_run]
  simp only [List.map_flatten]
  rfl

end SymPlGH.GHStatement
