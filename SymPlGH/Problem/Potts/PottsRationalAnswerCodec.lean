module

public import SymPlGH.Problem.Potts.PottsCanvasRecoveryProgram
public import SymPlGH.Problem.Planar.PlanarHomAnswerReverse
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeNesting
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Public rational answers in the Potts recovery codec

The public GH presentation and the Potts source both use one rational
coordinate. This file converts the challenge's bracketed answer list into
the framed rational list consumed by the checked canvas recovery program.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev sourceFieldCode :=
  PlanarHom.PottsCoefficientPrograms.fieldCode

private abbrev publicValueBits :=
  bitizedEncoding (encodeValue rationalExactField)
    (encodeValue_injective rationalExactField)

/-- Both rational bases encode the unique coordinate identically. -/
theorem rationalPotts_sourceFieldCode_eq (x : ℚ) :
    (numberFieldEncoding rationalExactField.planarHomBasis).encode x =
      sourceFieldCode.encode x := by
  change (rationalCoordinates 1).encode
      (rationalExactField.planarHomBasis.equivFun x) =
    (rationalCoordinates 1).encode
      (PlanarHom.ProperColoringPottsReduction.rationalBasis.equivFun x)
  rw [rationalExactField.planarHomBasis_coordinates]
  rfl

private theorem rationalValue_wrapped (x : ℚ) :
    WrappedBracketWord (encodeValue rationalExactField x) := by
  simpa only [rationalExactField.toValueCodecPresentation_encodeValue] using
    (wrapped_encodeValue rationalExactField.toValueCodecPresentation x)

/-- One public rational-coordinate value is converted to the source's
binary rational field word by a standard polynomial-time TM2. -/
private noncomputable def publicRationalToSource :
    Program ℚ ℚ publicValueBits sourceFieldCode.toFinEncoding := by
  have hraw := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      (encodeValue rationalExactField)
      (encodeValue_injective rationalExactField)⟩
    rationalExactField.planar_hom_answer_reader
  have hfield : Nonempty (Turing.TM2ComputableInPolyTime
      publicValueBits.encode sourceFieldCode.encode
      (id : ℚ → ℚ)) := by
    have hcodec :
        (numberFieldEncoding rationalExactField.planarHomBasis).encode =
          sourceFieldCode.encode := funext rationalPotts_sourceFieldCode_eq
    rw [hcodec] at hraw
    simpa [publicValueBits, Function.comp_def] using hraw
  exact Program.ofPolytime _ _ id hfield

/-- Convert the entire public exact-value list to local framed source
rationals without changing its mathematical entries. -/
theorem publicRationalAnswerList_to_sourceFramed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeList (encodeValue rationalExactField))
      (SymPlGH.listBitEncoding sourceFieldCode.toFinEncoding).encode
      (id : List ℚ → List ℚ)) := by
  have hparser := statement_wrapped_list_to_framed_polynomial_time
    (encodeValue rationalExactField)
    (encodeValue_injective rationalExactField)
    rationalValue_wrapped
  have hmap := (mapFramedList publicRationalToSource).polytime
  have h := TM2OutputSize.comp_polytime_witnesses hparser hmap
  have hrun : (mapFramedList publicRationalToSource).run =
      (id : List ℚ → List ℚ) := by
    funext values
    change values.map (id : ℚ → ℚ) = values
    simp
  have hcode :
      SymPlGH.Statement.encodeList (encodeValue rationalExactField) =
        encodeList (encodeValue rationalExactField) := rfl
  rw [hcode] at h
  simpa [hrun, Function.comp_def, id] using h

end SymPlGH.GHStatement
