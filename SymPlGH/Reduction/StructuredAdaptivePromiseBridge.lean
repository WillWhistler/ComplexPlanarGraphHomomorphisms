module

public import SymPlGH.Reduction.StructuredAdaptiveRoundQuery
public import SymPlGH.Reduction.StructuredPromisedExactIteration
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.CertificateLengthPolynomial

/-!
# Exact adaptive batches as promised oracle reductions

The charged iterator keeps the original word and the growing answer
history. Its visited states are bounded by the reduction's given
response-length polynomial. Each round is compiled against the actual
promised target, so transitivity can substitute an adaptive oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Reduction.Exact
namespace StructuredAdaptiveFiniteQuery

open Polynomial
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarHom.Complexity hiding BitEncoding

variable {A Q V B : Type} {ea : BitEncoding A} {eq : BitEncoding Q}
  {ev : BitEncoding V} {eb : BitEncoding B} {f : A → V} {g : Q → B}

local notation "History" => List (List B)
local notation "State" => A × History
local notation "HistoryCode" => listBitEncoding (listBitEncoding eb)
local notation "StateCode" => prodBitEncoding ea HistoryCode

variable (r : StructuredAdaptiveFiniteQuery ea eq ev eb f g)

def seedEncoding : BitEncoding A :=
  let pair := PlanarHom.Complexity.BitEncoding.unaryNat.prod (PlanarHom.Complexity.BitEncoding.ofLocal StateCode)
  let seed := pair.retract (fun a => (r.rounds a, (a, []))) (fun x => x.2.1) (fun _ => rfl)
  ⟨seed.encode, seed.decode, seed.decode_encode⟩

private theorem seedEncoding_sourceSize (a : A) : ea.size a ≤ r.seedEncoding.size a := by
  change ea.size a ≤ ((PlanarHom.Complexity.BitEncoding.unaryNat.prod (PlanarHom.Complexity.BitEncoding.ofLocal StateCode)).encode
    (r.rounds a, (a, []))).length
  rw [PlanarHom.Complexity.BitEncoding.prod_length]
  change ea.size a ≤ 2 * (PlanarHom.Complexity.BitEncoding.unaryNat.encode (r.rounds a)).length +
    (StateCode).size (a, []) + 1
  simp only [prodBitEncoding_size]
  omega

def seedProgram : Program A A ea r.seedEncoding := by
  let start : Program A State ea StateCode :=
    (Program.identity ea).fanout (constant ea HistoryCode [])
  have serialize : FP (PlanarHom.Complexity.BitEncoding.ofLocal ea) PlanarHom.Complexity.BitEncoding.unaryNat r.rounds := by
    have length : FP (PlanarHom.Complexity.BitEncoding.ofLocal ea) PlanarHom.Complexity.BitEncoding.unaryNat (fun a => ea.size a) :=
      ⟨PlanarHom.InputLengthMachine.computer (PlanarHom.Complexity.BitEncoding.ofLocal ea)⟩
    exact (length.comp (PlanarHom.CertificateLengthPolynomial.fp_eval r.roundPolynomial)).congr
      (fun a => (r.rounds_eq a).symm)
  have pack := serialize.pair (FP.ofLocalProgram start)
  let pairCode := PlanarHom.Complexity.BitEncoding.unaryNat.prod
    (PlanarHom.Complexity.BitEncoding.ofLocal StateCode)
  exact Program.ofPolytime ea r.seedEncoding id
    (PolytimeComputable.transport_encoding
      (rawInputEncoding := ea) (rawOutputEncoding := pairCode.toFinEncoding)
      id id (fun _ => rfl) (fun _ => rfl) pack)


def finish : A → State :=
  fun a => r.advance^[r.rounds a] (a, [])

def initialQuery (fallback : A) :
    StructuredFiniteQuery ea r.seedEncoding ev StateCode f r.finish := by
  let setup : ProgramRecovery ea r.seedEncoding ev StateCode f r.finish :=
    { transformProgram := r.seedProgram
      recoverProgram := r.recoveryProgram.comp (projectSecond ea StateCode)
      correct := by
        intro a
        change r.recoveryProgram.run (r.advance^[r.rounds a] (a, [])) = f a
        rw [r.advance_iterate, r.recoveryProgram_run]
        exact r.correct a }
  exact setup.toStructuredFiniteQuery (fallback, [])

theorem iterate_prefix_bound (p : Polynomial ℕ)
    (response : ∀ a j, j ≤ r.roundPolynomial.eval (ea.size a) →
      (HistoryCode).size (adaptiveAnswerTrace r.next g a j) ≤ p.eval (ea.size a))
    (a : A) (j : ℕ) (within : j ≤ r.rounds a) :
    (StateCode).size (r.advance^[j] (a, [])) ≤ (2 * X + 1 + p).eval (r.seedEncoding.size a) := by
  rw [r.advance_iterate, prodBitEncoding_size]
  have trace := response a j (within.trans_eq (r.rounds_eq a))
  refine le_trans ?_ (polynomial_eval_mono (2 * X + 1 + p) (r.seedEncoding_sourceSize a))
  simpa only [eval_add, eval_mul, eval_X, eval_ofNat, eval_one, Prod.fst, Prod.snd] using
    Nat.add_le_add_left trace (2 * ea.size a + 1)

/-- Compile an exact adaptive strategy to a charged promised reduction.
The target's polynomial output bound is used for each request batch.
All tested source states are actual prefixes of the strategy. -/
def toPromiseReduction (fallback : A) (oracle : PromiseProblem)
    (valid : ∀ q, oracle.valid (eq.encode q))
    (agrees : ∀ q, oracle.value (eq.encode q) = eb.encode (g q))
    (bound : Polynomial ℕ)
    (outputBound : ∀ q, oracle.valid q → (oracle.value q).length ≤ bound.eval q.length) :
    PromisePolyTimeTuringReduction (structuredEncodedProblem ea ev f) oracle := by
  let p := Classical.choose r.responseBitBound
  let response := Classical.choose_spec r.responseBitBound
  let stateBound := 2 * X + 1 + p
  let hsize := r.iterate_prefix_bound p response
  let finite := r.initialQuery fallback
  let encode := r.seedEncoding
  let seeded := structuredEncodedProblem encode StateCode r.finish
  let hseed : ∀ bits, seeded.valid bits → (seeded.value bits).length ≤ stateBound.eval bits.length := by
    rintro bits ⟨a, rfl⟩
    rw [structuredEncodedProblem_value_encode]
    exact hsize a (r.rounds a) le_rfl
  let start := finite.toPromiseReduction seeded
    (structuredEncodedProblem_valid_encode _ _ _)
    (structuredEncodedProblem_value_encode _ _ _) stateBound hseed
  let run := promisedExactIteration encode StateCode r.rounds (fun a => (a, []))
    r.advance (fun _ => rfl) stateBound hsize
  let step := r.roundFiniteQuery.toPromiseReduction oracle valid agrees bound outputBound
  exact (start.trans run).trans step

end StructuredAdaptiveFiniteQuery
end SymPlGH.Reduction.Exact
