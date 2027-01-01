module

public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.Public.PublicFiniteQueryAlgorithmTransfer
public import SymPlGH.Reduction.StructuredAdaptiveCappedReplay
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Substituting an evaluator into an adaptive reduction

An adaptive structured reduction to an oracle, together with a polynomial
time program for the oracle, gives a polynomial time program for the
source. Each round is replayed with an empty batch of inner queries.
This is the substitution step of Section 39.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {X Q Y A : Type} {bx : BitEncoding X} {bq : BitEncoding Q}
    {by' : BitEncoding Y} {ba : BitEncoding A} {f : X → Y} {g : Q → A}

/-- A structured finite query asking no queries, which recovers the answer by running the evaluator
    program. -/
noncomputable def localBatch (p : Program Q A bq ba) (hp : ∀ z, p.run z = g z) :
    StructuredFiniteQuery bq bq ba ba g g where
  queries := fun _ => []
  recover := fun z _ => p.run z
  correct := hp
  queryProgram := constant bq (listBitEncoding bq) []
  recoveryProgram := p.comp (projectFirst bq (listBitEncoding ba))
  queryProgram_run := fun _ => rfl
  recoveryProgram_run := fun _ => rfl

/-- Replaying empty batches with a correct evaluator gives the adaptive answer trace. -/
theorem empty_batch_history (R : AdaptiveFiniteQuery f g)
    (p : Program Q A bq ba) (hp : ∀ z, p.run z = g z) (x : X) (n : ℕ) :
    R.replayHistory (localBatch p hp).toFiniteQuery x (List.replicate n []) =
    adaptiveAnswerTrace R.next g x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_add, List.replicate_one, AdaptiveFiniteQuery.replayHistory_append_one,
      ih, adaptiveAnswerTrace]
    dsimp only
    cases R.next (x, adaptiveAnswerTrace R.next g x n) with
    | none => rfl
    | some qs =>
      have h := (AdaptiveFiniteQuery.innerBatch (localBatch p hp).toFiniteQuery).correct qs
      change (AdaptiveFiniteQuery.innerBatch (localBatch p hp).toFiniteQuery).recover qs
        ((qs.flatMap (fun _ => ([] : List Q))).map g) = qs.map g at h
      have he : ∀ l : List Q, l.flatMap (fun _ => ([] : List Q)) = [] := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs hx => simp [hx]
      rw [he, List.map_nil] at h
      simp only [h]

/-- A structured adaptive finite query from `f` to `g`, together with a program computing `g`,
    gives a program computing `f`. -/
theorem program_of_evaluator (R : StructuredAdaptiveFiniteQuery bx bq by' ba f g)
    (p : Program Q A bq ba) (hp : ∀ z, p.run z = g z) (reset : X) :
    ∃ out : Program X Y bx by', ∀ x, out.run x = f x := by
  obtain ⟨B,hB⟩ := R.responseBitBound
  let cap := 2 * Polynomial.X + 1 + B
  let ticks := (fixedNaturalPolynomialEval R.roundPolynomial).comp
    (physicalEncodingSizeUnary bx)
  let dummy := (mapFramedList (constant unitBitEncoding (listBitEncoding ba) [])).comp
    (unaryMarkers.comp ticks)
  have hd (x : X) : dummy.run x = List.replicate (R.rounds x) [] := by
    simp [dummy, unaryMarkers, ticks, R.rounds_eq]
  let replay := structuredAdaptiveCappedReplayProgram R (localBatch p hp) cap reset
  let history := replay.comp ((Program.identity bx).fanout dummy)
  refine ⟨R.recoveryProgram.comp ((Program.identity bx).fanout history), fun x => ?_⟩
  change R.recoveryProgram.run (x, replay.run (x, dummy.run x)) = f x
  rw [R.recoveryProgram_run, hd]
  have bound := hB x (R.rounds x) (R.rounds_eq x).le
  have exactReplay := structuredAdaptiveCappedReplayProgram_run_of_prefixBound R
    (localBatch p hp) cap reset x (List.replicate (R.rounds x) []) (by
      intro a b hab
      have mono := replayHistory_prefix_size_le (middleValueEncoding := ba)
        R.toAdaptiveFiniteQuery (localBatch p hp).toFiniteQuery x a b
      rw [← hab, empty_batch_history] at mono
      simp only [cap, prodBitEncoding_size, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
      omega)
  change R.recover (x, replay.run (x, List.replicate (R.rounds x) [])) = f x
  rw [show replay.run _ = _ from exactReplay, empty_batch_history]
  exact R.correct x

end SymPlGH.Reduction.Exact
