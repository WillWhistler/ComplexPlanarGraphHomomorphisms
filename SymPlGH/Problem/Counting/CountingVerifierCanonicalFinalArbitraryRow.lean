module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalFinalRelationPostfix
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalExplicitBitList
public import SymPlGH.Problem.Counting.CountingTM2TargetRowCircuit
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalInitialRelationSemantics

/-!
# Final-row comparison on every raw Boolean assignment

Counting parsimony needs agreement of the direct canonical final-row
formula with the semantic target formula on every Boolean row, including
rows that do not encode a legal bounded machine configuration. Both
formulas compare all one-hot coordinates to the same fixed halt row;
their bit enumeration orders may differ.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalFinalArbitraryRow

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.BooleanExpression

/-- A canonical target literal and its old wire-order counterpart
have the same truth value on every raw row. -/
theorem literal_eval_eq_old
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (target : BoundedCfg tm width)
    (bit : BitIndex tm width)
    (row : Fin (palette.dimension width) → Bool) :
    (TM2CanonicalTargetLiteral.literal tm palette width target bit).eval
        row =
      (TM2TargetRowCircuit.targetLiteral tm width target bit).eval
        (palette.toOld width row) := by
  cases hbit : bits tm width target bit <;>
    simp [TM2CanonicalTargetLiteral.literal,
      TM2TargetRowCircuit.targetLiteral, hbit,
      BooleanExpression.eval,
      VerifierCanonicalInitialRelationSemantics.toOld_wire]

/-- The direct printed final relation equals the semantic target test
after the exact canonical-to-old wire permutation, even on malformed
one-hot rows. Unsupported fixed targets are false on both sides. -/
theorem formula_eval_eq_old
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (row : Fin (palette.dimension
      (problem.verifierStackPolynomial.eval source.length)) → Bool) :
    (VerifierCanonicalFinalRelationPostfix.formula
      problem palette source).eval row =
      (TM2TargetRowCircuit.targetFormula
        problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length)
        (problem.verifierBooleanHalt true)).eval
          (palette.toOld _ row) := by
  by_cases hsupport :
      SymPlGH.Problem.TM2FiniteAlphabet.CfgSupported problem.verifierMachine.tm
        (SymPlGH.Problem.TM2FiniteAlphabet.machineReachableSymbols problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true)
  · have hguard :
        SymPlGH.Problem.TM2FiniteAlphabet.CfgSupported problem.verifierMachine.tm
          (SymPlGH.Problem.TM2FiniteAlphabet.machineReachableSymbols problem.verifierMachine.tm)
          (problem.verifierBooleanHalt true) ∧
        ∀ k : problem.verifierMachine.tm.K,
          ((problem.verifierBooleanHalt true).stk k).length ≤ (problem.verifierStackPolynomial.eval source.length) :=
      ⟨hsupport, VerifierCanonicalFinalRelationPostfix.halt_width
        problem source⟩
    simp only [VerifierCanonicalFinalRelationPostfix.formula,
      dite_eq_left hsupport, TM2TargetRowCircuit.targetFormula,
      dite_eq_left hguard, TM2TargetRowCircuit.boundedTargetFormula]
    apply Bool.eq_iff_iff.mpr
    rw [VerifierCanonicalExplicitBitList.bigAnd_eval_true_iff]
    rw [BooleanExpression.bigAnd_eval_true_iff]
    constructor
    · intro hall term hterm
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
      rw [← literal_eval_eq_old]
      exact hall bit
    · intro hall bit
      have hmem :
          TM2TargetRowCircuit.targetLiteral problem.verifierMachine.tm (problem.verifierStackPolynomial.eval source.length)
              ⟨problem.verifierBooleanHalt true, hguard⟩ bit ∈
            (TM2TransitionRelationCircuit.bitList problem.verifierMachine.tm (problem.verifierStackPolynomial.eval source.length)).map
              (TM2TargetRowCircuit.targetLiteral problem.verifierMachine.tm (problem.verifierStackPolynomial.eval source.length)
                ⟨problem.verifierBooleanHalt true, hguard⟩) :=
        List.mem_map.mpr
          ⟨bit, TM2TransitionRelationCircuit.mem_bitList problem.verifierMachine.tm (problem.verifierStackPolynomial.eval source.length) bit,
            rfl⟩
      have hterm := hall _ hmem
      rw [← literal_eval_eq_old] at hterm
      exact hterm
  · simp [VerifierCanonicalFinalRelationPostfix.formula,
      TM2TargetRowCircuit.targetFormula, hsupport,
      BooleanExpression.eval]

end SymPlGH.Problem.VerifierCanonicalFinalArbitraryRow
