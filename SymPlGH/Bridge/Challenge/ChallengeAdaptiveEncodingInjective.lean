module

public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveSize
public import SymPlGH.Statement.EncodingProperties

/-!
# Decodability of nested adaptive challenge inputs

An adaptive recovery step receives a public pair whose second field is
a list of answer batches. The fixed presentation makes each value
self-delimiting. Framing that encoding twice preserves prefix
cancellation, so the whole public source/history word is injective.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)

/-- An exact value's public coordinate word can be cancelled even when
followed by arbitrary statement symbols. -/
theorem encodeValue_prefix_cancel_adaptive
    (first second : P.K) (tail₁ tail₂ : List Alphabet)
    (h : encodeValue P first ++ tail₁ =
      encodeValue P second ++ tail₂) :
    first = second ∧ tail₁ = tail₂ := by
  have hcode := encodeRatList_prefix_cancel
    (List.ofFn (P.coordinates first))
    (List.ofFn (P.coordinates second)) tail₁ tail₂
    (by simpa only [encodeValue] using h)
  exact ⟨P.coordinates.injective (List.ofFn_injective hcode.1), hcode.2⟩

/-- One public answer batch is a self-delimiting bracketed word. -/
theorem encodeValueList_prefix_cancel_adaptive
    (first second : List P.K) (tail₁ tail₂ : List Alphabet)
    (h : encodeList (encodeValue P) first ++ tail₁ =
      encodeList (encodeValue P) second ++ tail₂) :
    first = second ∧ tail₁ = tail₂ :=
  encodeList_prefix_cancel_of_element (encodeValue P)
    (encodeValue_prefix_cancel_adaptive P)
    first second tail₁ tail₂ h

/-- The challenge's nested exact-answer transcript encoding is
injective, including empty batches and the empty history. -/
theorem encodeAdaptiveAnswerTrace_injective :
    Function.Injective
      (encodeList (encodeList (encodeValue P))) := by
  intro first second h
  exact (encodeList_prefix_cancel_of_element
    (encodeList (encodeValue P))
    (encodeValueList_prefix_cancel_adaptive P)
    first second [] [] (by simpa using h)).1

/-- The whole public adaptive source/history input is injectively
encoded, so it can be bitized by the alphabet machines. -/
theorem encodeAdaptiveInput_injective :
    Function.Injective (encodeAdaptiveInput P) := by
  exact encodePair_injective_of_noComma encodeBits
    (encodeList (encodeList (encodeValue P)))
    encodeBits_injective (encodeAdaptiveAnswerTrace_injective P)
    (by intro bits; simp [encodeBits])

end SymPlGH.Bridge
