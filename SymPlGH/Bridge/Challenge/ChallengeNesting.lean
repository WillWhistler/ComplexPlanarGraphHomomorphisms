module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding

/-!
# Bracket structure of statement encodings

The statement's outer list serialization can be streamed only when the
brackets inside each element are properly nested. This grammar records that
property independently of any decoder or machine. In particular, every
encoded planar query and every encoded exact value has exactly one outer
bracket pair enclosing a balanced interior.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Properly nested bracket words. Bit symbols, commas and blanks carry no
bracket effect. -/
inductive BracketWord : List Alphabet → Prop
  | empty : BracketWord []
  | atom (symbol : Alphabet)
      (hbra : symbol ≠ .bra) (hket : symbol ≠ .ket) :
      BracketWord [symbol]
  | append {first second : List Alphabet}
      (hfirst : BracketWord first)
      (hsecond : BracketWord second) :
      BracketWord (first ++ second)
  | wrap {interior : List Alphabet}
      (hinterior : BracketWord interior) :
      BracketWord (.bra :: interior ++ [.ket])

/-- A single outer bracket pair around a balanced interior. -/
def WrappedBracketWord (word : List Alphabet) : Prop :=
  ∃ interior, BracketWord interior ∧
    word = .bra :: interior ++ [.ket]

/-- A wrapped bracket word is a bracket word. -/
theorem WrappedBracketWord.bracket_word {word : List Alphabet}
    (h : WrappedBracketWord word) : BracketWord word := by
  obtain ⟨interior, hinterior, rfl⟩ := h
  exact BracketWord.wrap hinterior

/-- A word of bit symbols is a bracket word. -/
theorem BracketWord.bits (bits : List Bool) :
    BracketWord (bits.map Computability.Γ'.bit) := by
  induction bits with
  | nil => exact .empty
  | cons bit bits ih =>
      exact .append (.atom (.bit bit) (by simp) (by simp)) ih

/-- Concatenating bracket words gives a bracket word. -/
theorem BracketWord.flatMap
    {α : Type} (encode : α → List Alphabet)
    (values : List α)
    (hencode : ∀ value ∈ values, BracketWord (encode value)) :
    BracketWord (values.flatMap encode) := by
  induction values with
  | nil => exact .empty
  | cons value values ih =>
      exact .append
        (hencode value (by simp))
        (ih (by
          intro tail htail
          exact hencode tail (by simp [htail])))

/-- The statement code of a natural number is a bracket word. -/
theorem bracketWord_encodeNat (n : ℕ) :
    BracketWord (encodeNat n) := by
  exact BracketWord.bits (Computability.encodeNat n)

/-- The encoding of an integer is a balanced bracket word. -/
theorem bracketWord_encodeInt (z : ℤ) :
    BracketWord (encodeInt z) := by
  change BracketWord
    ([Computability.Γ'.bit (decide (z < 0))] ++ encodeNat z.natAbs)
  exact .append
    (.atom (.bit (decide (z < 0))) (by simp) (by simp))
    (bracketWord_encodeNat _)

/-- The statement code of a pair of bracket-word values is a bracket word. -/
theorem bracketWord_encodePair
    {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet)
    (pair : α × β)
    (hA : BracketWord (encodeA pair.1))
    (hB : BracketWord (encodeB pair.2)) :
    BracketWord (encodePair encodeA encodeB pair) := by
  have hbody : BracketWord
      (encodeA pair.1 ++ [.comma] ++ encodeB pair.2) := by
    simpa only [List.append_assoc] using
      (BracketWord.append hA
        (BracketWord.append
          (BracketWord.atom .comma (by decide) (by decide)) hB))
  simpa [encodePair, List.append_assoc] using BracketWord.wrap hbody

/-- The statement code of a pair of bracket-word values is a wrapped bracket word. -/
theorem wrapped_encodePair
    {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet)
    (pair : α × β)
    (hA : BracketWord (encodeA pair.1))
    (hB : BracketWord (encodeB pair.2)) :
    WrappedBracketWord (encodePair encodeA encodeB pair) := by
  refine ⟨encodeA pair.1 ++ [.comma] ++ encodeB pair.2, ?_, ?_⟩
  · simpa only [List.append_assoc] using
      (BracketWord.append hA
        (BracketWord.append
          (BracketWord.atom .comma (by decide) (by decide)) hB))
  · simp [encodePair, List.append_assoc]

/-- The statement code of a list of bracket-word values is a bracket word. -/
theorem bracketWord_encodeList
    {α : Type} (encode : α → List Alphabet)
    (values : List α)
    (hencode : ∀ value ∈ values, BracketWord (encode value)) :
    BracketWord (encodeList encode values) := by
  have hentry (value : α) (hvalue : value ∈ values) :
      BracketWord (.comma :: encode value) := by
    change BracketWord ([.comma] ++ encode value)
    exact .append (.atom .comma (by decide) (by decide))
      (hencode value hvalue)
  have hbody := BracketWord.flatMap
    (fun value => .comma :: encode value) values hentry
  simpa only [encodeList, List.singleton_append] using
    BracketWord.wrap hbody

/-- The statement code of a list of bracket-word values is a wrapped bracket word. -/
theorem wrapped_encodeList
    {α : Type} (encode : α → List Alphabet)
    (values : List α)
    (hencode : ∀ value ∈ values, BracketWord (encode value)) :
    WrappedBracketWord (encodeList encode values) := by
  refine ⟨values.flatMap (fun value => .comma :: encode value), ?_, ?_⟩
  · apply BracketWord.flatMap
    intro value hvalue
    change BracketWord ([.comma] ++ encode value)
    exact .append (.atom .comma (by decide) (by decide))
      (hencode value hvalue)
  · simp [encodeList]

/-- The encoding of a rational is a bracket word. -/
theorem bracketWord_encodeRat (q : ℚ) :
    BracketWord (encodeRat q) := by
  exact bracketWord_encodePair encodeInt encodeNat _
    (bracketWord_encodeInt _) (bracketWord_encodeNat _)

/-- The encoding of a field value is a balanced bracket word. -/
theorem bracketWord_encodeValue {d : ℕ}
    (P : Presentation d) (value : P.K) :
    BracketWord (encodeValue P value) := by
  apply bracketWord_encodeList
  intro q _
  exact bracketWord_encodeRat q

/-- The statement code of a field value is a wrapped bracket word. -/
theorem wrapped_encodeValue {d : ℕ}
    (P : Presentation d) (value : P.K) :
    WrappedBracketWord (encodeValue P value) := by
  apply wrapped_encodeList
  intro q _
  exact bracketWord_encodeRat q

/-- The encoding of a row is a bracket word. -/
theorem bracketWord_encodeRow {edges : ℕ}
    (row : Row edges) :
    BracketWord (encodeRow row) := by
  apply bracketWord_encodePair
  · exact bracketWord_encodeNat _
  · apply bracketWord_encodeList
    intro edge _
    exact bracketWord_encodeNat edge.val

/-- The encoding of a raw code is a wrapped bracket word. -/
theorem wrapped_encodeRawCode (code : RawCode) :
    WrappedBracketWord (encodeRawCode code) := by
  have hleft : BracketWord (encodeList encodeRow code.left) := by
    apply bracketWord_encodeList
    intro row _
    exact bracketWord_encodeRow row
  have hright : BracketWord (encodeList encodeRow code.right) := by
    apply bracketWord_encodeList
    intro row _
    exact bracketWord_encodeRow row
  refine ⟨encodeNat code.edgeCount ++ [.comma] ++
    encodeList encodeRow code.left ++ [.comma] ++
    encodeList encodeRow code.right, ?_, ?_⟩
  · simpa only [List.append_assoc] using
      (BracketWord.append (bracketWord_encodeNat _)
        (BracketWord.append
          (BracketWord.atom .comma (by decide) (by decide))
          (BracketWord.append hleft
            (BracketWord.append
              (BracketWord.atom .comma (by decide) (by decide)) hright))))
  · simp [encodeRawCode, List.append_assoc]

/-- The statement code of a plane input is a wrapped bracket word. -/
theorem wrapped_encodePlaneInput {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    WrappedBracketWord (encodePlaneInput P input) :=
  wrapped_encodeRawCode input.val

/-- Encoded words with a certified outer bracket pair. The proof is erased
from both serializations. -/
abbrev WrappedWord :=
  { word : List Alphabet // WrappedBracketWord word }

/-- The bit encoding of `WrappedWord`. -/
noncomputable def wrappedWordBitEncoding : BitEncoding WrappedWord :=
  bitizedEncoding Subtype.val Subtype.val_injective

/-- The encoding of a plane input, as a bracketed word. -/
def planeInputWrappedWord {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) : WrappedWord :=
  ⟨encodePlaneInput P input, wrapped_encodePlaneInput P input⟩

/-- The encoding of a field value, as a bracketed word. -/
def valueWrappedWord {d : ℕ}
    (P : Presentation d) (value : P.K) : WrappedWord :=
  ⟨encodeValue P value, wrapped_encodeValue P value⟩

/-- The wrapped word of a plane input is its encoding. -/
@[simp] theorem planeInputWrappedWord_val {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    (planeInputWrappedWord P input).val =
      encodePlaneInput P input := rfl

/-- The wrapped word of a value is its encoding. -/
@[simp] theorem valueWrappedWord_val {d : ℕ}
    (P : Presentation d) (value : P.K) :
    (valueWrappedWord P value).val =
      encodeValue P value := rfl

/-- Entry prefixes in the statement's bracketed list. -/
def wrappedListBody : List WrappedWord → List Alphabet
  | [] => []
  | word :: words => .comma :: word.val ++ wrappedListBody words

/-- The body of a list of wrapped words is each word preceded by a comma. -/
@[simp] theorem wrappedListBody_eq_flatMap
    (words : List WrappedWord) :
    wrappedListBody words =
      words.flatMap (fun word => .comma :: word.val) := by
  induction words with
  | nil => rfl
  | cons word words ih =>
      simp [wrappedListBody, ih]

/-- The encoding of a list of wrapped words is the opening bracket, followed by the wrapped list
    body and the closing bracket. -/
theorem encodeList_wrappedWords (words : List WrappedWord) :
    encodeList Subtype.val words =
      .bra :: wrappedListBody words ++ [.ket] := by
  simp [encodeList, wrappedListBody_eq_flatMap]

end SymPlGH.Bridge
