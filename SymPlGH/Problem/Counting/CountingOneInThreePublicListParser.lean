module

public import SymPlGH.Problem.Counting.CountingOneInThreePublicPairParser
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters

/-!
# Bitized wrapped-list parsing

The scanner reads a public list of wrapped element words and emits
opaque, individually bitized element frames. It depends on the
checked bracket-list machine and keeps element decoding separate.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreePublicListParser

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Checked standard-TM2 parser from one bitized public bracketed list
to a framed list of bitized, still opaque element words. -/
noncomputable def wrappedList
    {α : Type} (word : α → List Alphabet)
    (hinj : Function.Injective word)
    (hlistInj : Function.Injective (encodeList word))
    (hwrapped : ∀ value, WrappedBracketWord (word value)) :
    Program (List α) (List α)
      (bitizedEncoding (encodeList word) hlistInj)
      (listBitEncoding (bitizedEncoding word hinj)) := by
  have hbound (values : List α) :
      (encodeList word values).length ≤
        Polynomial.X.eval
          ((bitizedEncoding (encodeList word)
            hlistInj).encode values).length := by
    simp [bitizedEncoding_encode, encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (bitizedEncoding (encodeList word)
          hlistInj).encode
        (listBitEncoding (bitizedEncoding word hinj)).encode
        (id : List α → List α)) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          (encodeList word) hlistInj⟩
        (statement_wrapped_list_to_framed_polynomial_time
          word hinj hwrapped)
        Polynomial.X hbound)
  exact Program.ofPolytime _ _ id hmachine

/-- The wrapped list program returns its input list unchanged. -/
@[simp] theorem wrappedList_run
    {α : Type} (word : α → List Alphabet)
    (hinj : Function.Injective word)
    (hlistInj : Function.Injective (encodeList word))
    (hwrapped : ∀ value, WrappedBracketWord (word value))
    (values : List α) :
    (wrappedList word hinj hlistInj hwrapped).run values = values := rfl

end SymPlGH.Problem.OneInThreePublicListParser
