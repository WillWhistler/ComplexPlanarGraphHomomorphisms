module

public import SymPlGH.Problem.Graph.GraphCodeGrammar
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Reduction.StructuredFiniteQueryPromiseBridge
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Promised oracle access with fixed-field GH answers

Both public oracles use the same plane graph word. One
public query followed by the field-coordinate reader
implements the oracle with the binary number-field answer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {q : ℕ}

abbrev fixedFieldPublicProblem (P : Presentation q) : PromiseProblem :=
  structuredEncodedProblem publicInputBits.toFinEncoding
    (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)

theorem fixedFieldPublicProblem_answerBound (P : Presentation q) :
    ∃ p : Polynomial ℕ, ∀ bits, (fixedFieldPublicProblem P).valid bits →
      ((fixedFieldPublicProblem P).value bits).length ≤ p.eval bits.length := by
  obtain ⟨constant, exponent, h⟩ := ghFieldValue_polynomialOutputSize P
  refine ⟨monomialMajorant constant exponent, ?_⟩
  rintro bits ⟨input, rfl⟩
  rw [structuredEncodedProblem_value_encode, monomialMajorant_eval]
  exact h input

/-- Decode the original public reply into the binary field codec.
The input is queried exactly once on the same plane graph. -/
def fixedFieldPublicToBitOracle (P : Presentation q) :
    PromisePolyTimeTuringReduction (fixedFieldPublicProblem P) (publicBitProblem P) := by
  let B := (publicAnswerBits P).toFinEncoding
  let Q := publicInputBits.toFinEncoding
  let F := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
  have h := TM2OutputSize.comp_polytime_witnesses
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      (encodeValue P.field) (encodeValue_injective P.field)⟩
    P.field.planar_hom_answer_reader
  let codec : Program P.field.K P.field.K B F := Program.ofPolytime B F id (by
    change Nonempty (Turing.TM2ComputableInPolyTime B.encode F.encode (id : P.field.K → P.field.K))
    exact h)
  let input : ProgramRecovery Q Q F B (value P) (value P) :=
    { transformProgram := Program.identity Q
      recoverProgram := codec.comp (projectSecond Q B)
      correct := fun _ => rfl }
  let p := Classical.choose (publicBitProblem_answer_bound P)
  let hp := Classical.choose_spec (publicBitProblem_answer_bound P)
  exact (input.toStructuredFiniteQuery 0).toPromiseReduction (publicBitProblem P)
    (publicBitProblem_valid_encode P) (publicBitProblem_value_encode P) p hp

theorem countingStructuredProblem_eq (source : List Bool → ℕ) :
    structuredEncodedProblem SymPlGH.bitstringEncoding SymPlGH.natBitEncoding source =
      countingProblem source := by
  have valid : ∀ bits : List Bool,
      (structuredEncodedProblem SymPlGH.bitstringEncoding SymPlGH.natBitEncoding source).valid bits =
        (countingProblem source).valid bits :=
    fun bits => propext ⟨fun _ => trivial, fun _ => ⟨bits, rfl⟩⟩
  have evaluate (bits : List Bool) :
      (structuredEncodedProblem SymPlGH.bitstringEncoding SymPlGH.natBitEncoding source).value bits =
        (countingProblem source).value bits := by
    change (structuredEncodedProblem SymPlGH.bitstringEncoding SymPlGH.natBitEncoding source).value
      (SymPlGH.bitstringEncoding.encode bits) = _
    rw [structuredEncodedProblem_value_encode]
    exact SymPlGH.natBitEncoding_encode _
  have ext {L R : PromiseProblem} (hv : L.valid = R.valid) (he : L.value = R.value) : L = R := by
    cases L
    cases R
    cases hv
    cases he
    rfl
  exact ext (funext valid) (funext evaluate)

/-- Use the checked public graph guard to replay a charged promised
oracle reduction on the challenge's exact graph and value encodings. -/
def promisedCountingReduction_toGHAdaptive
    (P : Presentation q) (source : List Bool → ℕ)
    (reduction : PromisePolyTimeTuringReduction (countingProblem source) (publicBitProblem P)) :
    AdaptiveOracleReduction encodePlaneGraphInput (encodeValue P.field) (value P) source :=
  promisedReductionToGHAdaptiveOfGuard P source reduction
    (publicGraphCodeDecoder.toQueryGuard P) (by
      let code : PlanarCounting.Statement.GraphCode := ⟨0, []⟩
      have valid : code.Valid := fun i => i.elim0
      exact ⟨code, ⟨valid, ⟨{
        point := Fin.elim0
        point_injective := fun {v} => v.elim0
        curve := Fin.elim0
        curve_zero := fun e => e.elim0
        curve_one := fun e => e.elim0
        interior_injective := fun e => e.elim0
        interior_avoids := fun e => e.elim0
      }⟩⟩⟩)

end SymPlGH.GHStatement
