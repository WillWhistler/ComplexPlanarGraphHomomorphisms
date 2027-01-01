module

public import SymPlGH.Problem.AdaptivePublicPrograms
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine

/-!
# Fixed-field answers in framed public GH histories

The exact fixed-field answer writer is lifted over both ordered transcript
list layers. Its polynomial output-size certificate pays for the public
answer history in terms of the structured fixed-field history.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

/-- Convert one fixed-field answer to its bitized GH public value word. -/
noncomputable def ghFieldAnswerToPublic
    (F : ExactFieldPresentation) :
    Program F.K F.K
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding F.toValueCodecPresentation) := by
  have hcode : encodeValue F =
      SymPlGH.Statement.encodeValue
        F.toValueCodecPresentation := by
    funext x
    exact (F.toValueCodecPresentation_encodeValue x).symm
  have hword := F.planar_hom_answer_writer
  rw [hcode] at hword
  have hbitize :=
    (⟨AlphabetMachine.bitizeOutputWitness
      (SymPlGH.Statement.encodeValue F.toValueCodecPresentation)
      (SymPlGH.Statement.encodeValue_injective
        F.toValueCodecPresentation)⟩ : Nonempty
      (Turing.TM2ComputableInPolyTime
        (SymPlGH.Statement.encodeValue
          F.toValueCodecPresentation)
        (valueBitEncoding F.toValueCodecPresentation).encode
        (id : F.K → F.K)))
  have h := TM2OutputSize.comp_polytime_witnesses hword hbitize
  exact Program.ofPolytime _ _ (id ∘ id) (by exact h)

/-- The answer writer returns the field value. -/
@[simp] theorem ghFieldAnswerToPublic_run
    (F : ExactFieldPresentation) (value : F.K) :
    (ghFieldAnswerToPublic F).run value = value := rfl

/-- The physical answer writer lifted to a nested ordered transcript. -/
noncomputable def ghFieldHistoryToPublic
    (F : ExactFieldPresentation) :
    Program (List (List F.K)) (List (List F.K))
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding))
      (listBitEncoding (listBitEncoding
        (valueBitEncoding F.toValueCodecPresentation))) :=
  mapFramedList (mapFramedList (ghFieldAnswerToPublic F))

/-- The history writer returns its input batches unchanged. -/
@[simp] theorem ghFieldHistoryToPublic_run
    (F : ExactFieldPresentation) (batches : List (List F.K)) :
    (ghFieldHistoryToPublic F).run batches = batches := by
  change batches.map (fun batch =>
    batch.map (fun value => (ghFieldAnswerToPublic F).run value)) = batches
  simp [ghFieldAnswerToPublic_run]

end SymPlGH.GHStatement
