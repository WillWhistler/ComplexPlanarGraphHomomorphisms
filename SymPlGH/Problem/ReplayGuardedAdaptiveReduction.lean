module

public import SymPlGH.Problem.ReplayGuardedResponseCost
public import SymPlGH.Problem.QueryGuardFromGraphDecoder
public import SymPlGH.Problem.VerifierPairCodecEndpoint
public import SymPlGH.Problem.AdaptivePublicCost
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicQuerySerializer
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine

/-!
# Public GH adaptive reduction from a guarded promised oracle machine

The source charged-time bound, its actual-run query promise, and a
costed total raw-word guard determine the challenge's physical next
and recovery machines. No promise is required of arbitrary replayed
answer histories.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

theorem guardedReplayNext_public_polytime
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput (encodeValue P.field))
      (encodeOption (encodeList encodePlaneGraphInput))
      (ghGuardedReplayNextProgram P m p guard fallback).run) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime
    P.field
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput (ghGuardedReplayNextProgram P m p guard fallback).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore structuredGHOption_to_public_polytime
  simpa [Function.comp_def, id] using hpublic

theorem guardedReplayRecovery_public_polytime
    {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput (encodeValue P.field))
      encodeNat
      (ghReplayRecoveryProgram P.field m p).run) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime
    P.field
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput (ghReplayRecoveryProgram P.field m p).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore ⟨naturalToStatementPolytimeWitness⟩
  have hnat : SymPlGH.Statement.encodeNat =
      PlanarCounting.Statement.encodeNat := rfl
  rw [hnat] at hpublic
  simpa [Function.comp_def, id] using hpublic

/-- A promised charged source reduction with a costed raw-query guard
yields the public planar GH adaptive reduction. -/
noncomputable def promisedReductionToGHAdaptiveOfGuard
    {q : ℕ} (P : Presentation q)
    (source : List Bool → ℕ)
    (r : PromisePolyTimeTuringReduction
      (countingProblem source) (publicBitProblem P))
    (guard : PublicQueryGuard P)
    (fallback : PlaneGraphInput) :
    AdaptiveOracleReduction encodePlaneGraphInput
      (encodeValue P.field) (value P) source where
  next := (ghGuardedReplayNextProgram P r.machine r.time
    guard fallback).run
  recover := (ghReplayRecoveryProgram P.field
    r.machine r.time).run
  roundPolynomial := r.time
  nextPolynomialTime :=
    guardedReplayNext_public_polytime P r.machine r.time guard fallback
  recoveryPolynomialTime :=
    guardedReplayRecovery_public_polytime P r.machine r.time
  queryLengthBound := by
    refine ⟨Polynomial.C 2 * r.time + 5, ?_⟩
    intro input round _
    obtain ⟨steps, cost, transcript, hrun, hbudget, hvalid⟩ :=
      r.computes (publicBitProblem P).value
        (fun _ _ => rfl) input trivial
    have hbit := ghGuardedReplayNext_queryBitBound_of_chargedRun
      P r.machine r.time guard fallback
      (publicBitProblem P).value
      (fun _ _ => rfl) input
      ((countingProblem source).value input)
      steps cost transcript hrun hbudget hvalid round
    calc
      _ ≤ (optionBitEncoding
          (listBitEncoding publicInputBits.toFinEncoding)).size
            ((ghGuardedReplayNextProgram P r.machine r.time
              guard fallback).run
              (input, adaptiveAnswerTrace
                (ghGuardedReplayNextProgram P r.machine r.time
                  guard fallback).run
                (value P) input round)) :=
          ghNextWord_length_le_framedSize _
      _ ≤ 2 * r.time.eval input.length + 5 := hbit
      _ = (Polynomial.C 2 * r.time + 5).eval
            input.length := by
          simp [Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_ofNat]
    all_goals omega
  responseLengthBound := by
    refine ⟨Polynomial.C 5 * r.time + 2, ?_⟩
    intro input round hround
    obtain ⟨steps, cost, transcript, hrun, hbudget, hvalid⟩ :=
      r.computes (publicBitProblem P).value
        (fun _ _ => rfl) input trivial
    have hresponse := ghGuardedReplayResponse_lengthBound_of_chargedRun
      P r.machine r.time guard fallback
      (publicBitProblem P).value
      (fun _ _ => rfl) input
      ((countingProblem source).value input)
      steps cost transcript hrun hbudget hvalid round hround
    simpa only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_ofNat] using hresponse
  correct := by
    intro input
    obtain ⟨steps, cost, transcript, hrun, hbudget, hvalid⟩ :=
      r.computes (publicBitProblem P).value
        (fun _ _ => rfl) input trivial
    exact ghGuardedReplayRecovery_correct_of_chargedRun
      P r.machine r.time guard fallback
      (publicBitProblem P).value
      (fun _ _ => rfl) input (source input)
      steps cost transcript hrun hbudget hvalid

/-- A fixed plane graph used only as the optional-query machine's
fallback payload. An absent query remains absent. -/
private def guardedReplayFallbackPlaneGraph : PlaneGraphInput := by
  let graph : PlanarCounting.Statement.GraphCode := ⟨1, []⟩
  have hvalid : graph.Valid := by
    intro edge
    exact Fin.elim0 edge
  refine ⟨graph, hvalid, ⟨{
    point := fun _ => (0, 0)
    point_injective := ?_
    curve := fun edge => Fin.elim0 edge
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_
  }⟩⟩
  · intro u v _
    exact Subsingleton.elim u v
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge

/-- Promised #P-hardness of the public GH bit oracle transfers to the
challenge's adaptive hardness branch whenever a total costed guard
for its raw query words is supplied. -/
theorem isTuringHard_of_promisedSharpPHard_and_guard
    {q : ℕ} (P : Presentation q)
    (hard : PromisedSharpPHard (publicBitProblem P))
    (guard : PublicQueryGuard P) :
    IsTuringHard P := by
  intro problem
  obtain ⟨r⟩ := hard problem.count
    problem.planar_hom_certificate_sharp_p.sharpP
  exact Or.inr ⟨promisedReductionToGHAdaptiveOfGuard
    P problem.count r guard guardedReplayFallbackPlaneGraph⟩

/-- The source's promised hardness reaches the exact challenge branch
once a total polynomial-time decoder recovers canonical public graph
codes from raw bit words. -/
theorem isTuringHard_of_promisedSharpPHard_and_decoder
    {q : ℕ} (P : Presentation q)
    (hard : PromisedSharpPHard (publicBitProblem P))
    (decoder : PublicGraphCodeDecoder) :
    IsTuringHard P :=
  isTuringHard_of_promisedSharpPHard_and_guard P hard
    (decoder.toQueryGuard P)

end SymPlGH.GHStatement
