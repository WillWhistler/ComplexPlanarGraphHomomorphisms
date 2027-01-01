module

public import SymPlGH.Problem.Counting.CountingOneInThreePublicEncoding
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Reusable bitized public-pair parser for nested one-in-three fields

The finite public-pair scanner takes a pair word whose first field has
no comma and returns two separately framed, bitized statement words.
This adapter exposes that physical scanner at the structured-program
interface, so nested clause triples can be parsed one pair at a time.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreePublicPairParser

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Checked standard-TM2 parser from one complete bitized public pair
to its two separately bitized public fields. -/
noncomputable def pairFields
    {α β : Type}
    (first : α → List Alphabet)
    (second : β → List Alphabet)
    (hfirst : Function.Injective first)
    (hsecond : Function.Injective second)
    (hnoComma : ∀ value, .comma ∉ first value) :
    Program (α × β) (α × β)
      (bitizedEncoding (encodePair first second)
        (encodePair_injective_of_noComma
          first second hfirst hsecond hnoComma))
      (prodBitEncoding (bitizedEncoding first hfirst)
        (bitizedEncoding second hsecond)) := by
  let pairWord := encodePair first second
  let pairInjective := encodePair_injective_of_noComma
    first second hfirst hsecond hnoComma
  let inputBits := bitizedEncoding pairWord pairInjective
  let outputBits := prodBitEncoding
    (bitizedEncoding first hfirst)
    (bitizedEncoding second hsecond)
  have hbound (pair : α × β) :
      (pairWord pair).length ≤
        Polynomial.X.eval (inputBits.encode pair).length := by
    simp [inputBits, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        inputBits.encode outputBits.encode
        (id : α × β → α × β)) := by
    simpa [Function.comp_def] using
      (tm2Polytime_comp_of_output_length
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          pairWord pairInjective⟩
        ⟨PublicPairUnpacker.pairPolytimeWitness
          first second hfirst hsecond
          (by intro value symbol hmem hsymbol
              subst symbol
              exact hnoComma value hmem)⟩
        Polynomial.X hbound)
  exact Program.ofPolytime inputBits outputBits id hmachine

/-- The pair fields program returns its input pair unchanged. -/
@[simp] theorem pairFields_run
    {α β : Type}
    (first : α → List Alphabet)
    (second : β → List Alphabet)
    (hfirst : Function.Injective first)
    (hsecond : Function.Injective second)
    (hnoComma : ∀ value, .comma ∉ first value)
    (fields : α × β) :
    (pairFields first second hfirst hsecond hnoComma).run
      fields = fields := rfl

end SymPlGH.Problem.OneInThreePublicPairParser
