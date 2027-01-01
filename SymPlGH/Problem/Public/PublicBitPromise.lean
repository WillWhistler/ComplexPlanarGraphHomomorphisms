module

public import SymPlGH.Problem.Planar.PlanarHomRawGraphWriter
public import SymPlGH.Problem.OracleAnswerSize
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import PlanarHom.PromisedSharpPHardness

/-!
# Public GH words as a binary promised oracle

Each public statement symbol has a fixed three-bit code. The accepted
binary words are exactly encodings of public plane graphs, and the answer
is the same exact value in the bitized rational-coordinate word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The bit encoding of `PlaneGraphInput`. -/
def publicInputBits : PlanarHom.Complexity.BitEncoding PlaneGraphInput :=
  BitEncoding.ofLocal
    (SymPlGH.Bridge.bitizedEncoding encodePlaneGraphInput
      encodePlaneGraphInput_injective)

/-- The bit encoding of `P.field.K`. -/
def publicAnswerBits {q : ℕ} (P : Presentation q) :
    PlanarHom.Complexity.BitEncoding P.field.K :=
  SymPlGH.Bridge.bitizedEncoding (encodeValue P.field)
    (encodeValue_injective P.field) |> BitEncoding.ofLocal

/-- The binary promise problem whose valid words are encoded public plane graph inputs, with their
    GH values. -/
def publicBitProblem {q : ℕ} (P : Presentation q) : PromiseProblem where
  valid bits := ∃ input : PlaneGraphInput,
    publicInputBits.encode input = bits
  value := encodedFunction publicInputBits
    (publicAnswerBits P) (value P) []

/-- The encoding of every plane graph input is a valid instance of the public bit problem. -/
@[simp] theorem publicBitProblem_valid_encode {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    (publicBitProblem P).valid (publicInputBits.encode input) :=
  ⟨input, rfl⟩

/-- The public bit problem has the GH value of the input at its encoding. -/
@[simp] theorem publicBitProblem_value_encode {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    (publicBitProblem P).value (publicInputBits.encode input) =
      (publicAnswerBits P).encode (value P input) :=
  encodedFunction_encode publicInputBits (publicAnswerBits P) (value P) [] input

/-- The bitized public answer has polynomial length in the bitized public
query word, for every accepted source query. -/
theorem publicBitProblem_answer_bound {q : ℕ} (P : Presentation q) :
    ∃ bound : Polynomial ℕ, ∀ bits : Bits,
      (publicBitProblem P).valid bits →
      ((publicBitProblem P).value bits).length ≤
        bound.eval bits.length := by
  obtain ⟨p, hp⟩ := exists_polynomial_answer_length_bound P
  refine ⟨Polynomial.C 3 * p, ?_⟩
  intro bits hbits
  obtain ⟨input, rfl⟩ := hbits
  have hvalue := hp input
  have hinput :
      (encodePlaneGraphInput input).length ≤
        (publicInputBits.encode input).length := by
    change (encodePlaneGraphInput input).length ≤
      (SymPlGH.Bridge.encodeAlphabetWord
        (encodePlaneGraphInput input)).length
    rw [SymPlGH.Bridge.encodeAlphabetWord_length]
    omega
  have hpoly := PlanarHom.MachineComposition.natPolynomial_monotone p hinput
  have hpoly' :
      p.eval (encodePlaneGraphInput input).length ≤
        p.eval (publicInputBits.encode input).length := hpoly
  rw [publicBitProblem_value_encode]
  have hanswer :
      ((publicAnswerBits P).encode (value P input)).length =
        3 * (encodeValue P.field (value P input)).length := by
    change (SymPlGH.Bridge.encodeAlphabetWord
      (encodeValue P.field (value P input))).length = _
    exact SymPlGH.Bridge.encodeAlphabetWord_length _
  rw [hanswer]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  omega

end SymPlGH.GHStatement
