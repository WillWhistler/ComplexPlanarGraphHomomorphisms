module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.Challenge.ChallengeEncoding
public import SymPlGH.Encoding.Product
public import Mathlib.Tactic

/-!
# Size comparison for adaptive challenge transcripts

The structured adaptive reduction uses nested Boolean list frames.
The challenge uses nested bracketed words over its six-symbol alphabet.
The following bounds compare the actual encodings at both levels and
also account for the option tag on each next-batch decision. These are
encoding-length facts; machine translations are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)

/-- The statement's nested answer-list word fits within the doubly
framed Boolean transcript. -/
theorem adaptiveAnswerWord_length_le_framedSize
    (batches : List (List P.K)) :
    (encodeList (encodeList (encodeValue P)) batches).length ≤
      (listBitEncoding (listBitEncoding (valueBitEncoding P))).size
        batches := by
  induction batches with
  | nil =>
      simp [encodeList_length, listBitEncoding_size,
        listEncodingTokenCount]
  | cons batch batches ih =>
      rw [encodeList_length_cons, listBitEncoding_size]
      change 1 + (encodeList (encodeValue P) batch).length +
          (encodeList (encodeList (encodeValue P)) batches).length ≤
        2 * ((listBitEncoding (valueBitEncoding P)).size batch + 1 +
          listEncodingTokenCount (listBitEncoding (valueBitEncoding P)) batches)
      have hbatch := answerList_length_le_framedSize P batch
      have htail :
          (encodeList (encodeList (encodeValue P)) batches).length ≤
          2 * listEncodingTokenCount
            (listBitEncoding (valueBitEncoding P)) batches := by
        simpa only [listBitEncoding_size] using ih
      omega

/-- The public next-batch option word fits in the structured Boolean
option frame, including the `none` branch. -/
theorem adaptiveNextWord_length_le_framedSize
    (decision : Option (List (PlaneInput P))) :
    (encodeOption (encodeList (encodePlaneInput P)) decision).length ≤
      (optionBitEncoding (listBitEncoding (planeInputBitEncoding P))).size
        decision := by
  cases decision with
  | none => rfl
  | some queries =>
      simpa [encodeOption, optionBitEncoding_size_some] using
        Nat.add_le_add_left (queryList_length_le_framedSize P queries) 1

end SymPlGH.Bridge
