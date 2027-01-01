module

public import SymPlGH.Evaluation.Ordinary.Assembly
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Problem.NonemptyComponentPrograms
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Records on connected inputs

Lemma 17.22 and Theorem 17.23: the record is built from a connected input,
and the value of a graph is the product of the values of its connected components.
`TypedParityConnectedRecords P` asks for the five hypotheses
of Theorem 12.10 only on nonempty connected public inputs, over an
extension of the coefficient field; the public value is the product of
the component values, computed by the component program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation
open PlanarCounting.Statement SymPlGH.GHStatement

/-- Lemma 17.26 on nonempty connected inputs, over an extension field. -/
def TypedParityConnectedRecords {q : ℕ} (P : Presentation q) : Prop :=
  ∃ (L : ExactFieldPresentation) (ι : P.field.K →ₐ[ℚ] L.K) (Context : Type)
    (contextBits : SymPlGH.BitEncoding Context) (d : ℕ),
    Nonempty (CommonEvaluation L nonemptyConnectedPublicGraphBits contextBits d
      (fun part => ι (value P part.val.val)))

/-- **(Lemma 17.26) with the product over components.** -/
theorem hasPolynomialTimeAlgorithm_of_typedParityConnectedRecords {q : ℕ} (P : Presentation q)
    (records : TypedParityConnectedRecords P) : HasPolynomialTimeAlgorithm P := by
  obtain ⟨L, ι, Context, contextBits, d, ⟨data⟩⟩ := records
  obtain ⟨program, exact⟩ := data.exists_program
  let embedding : P.field.toValueCodecPresentation.K →ₐ[ℚ] L.toValueCodecPresentation.K := ι
  let retract := SymPlGH.Statement.rationalLinearProgram L.toValueCodecPresentation
    P.field.toValueCodecPresentation
    (SymPlGH.Statement.fieldEmbeddingRetraction P.field.toValueCodecPresentation
      L.toValueCodecPresentation embedding)
  let one := retract.comp program
  have exactOne : ∀ part, one.run part = value P part.val.val := fun part => by
    change SymPlGH.Statement.fieldEmbeddingRetraction P.field.toValueCodecPresentation
      L.toValueCodecPresentation embedding (program.run part) = _
    rw [exact part]
    exact SymPlGH.Statement.fieldEmbeddingRetraction_apply _ _ embedding _
  let all := (mapFramedList one).comp nonemptyComponentPublicInputsProgram
  let answer := P.field.toValueCodecPresentation.fieldListProduct.comp all
  have same : answer.run = value P := by
    funext input
    have read : all.run input = (nonemptyComponentPublicInputsProgram.run input).map
        (fun part => value P part.val.val) := by
      rw [Program.comp_run, mapFramedList_run]
      exact List.map_congr_left fun part _ => exactOne part
    exact ((P.field.toValueCodecPresentation.fieldListProduct_run (all.run input)).trans
      (congrArg List.prod read)).trans (value_eq_nonemptyComponentPublicProduct P input).symm
  exact hasPolynomialTimeAlgorithm_of_valueCodecFP P (same ▸ answer.polytime)

end SymPlGH.Evaluation.Ordinary
