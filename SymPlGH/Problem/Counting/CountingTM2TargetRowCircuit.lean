module

public import SymPlGH.Problem.Counting.CountingVerifierTransitionRelation

/-!
# Exact circuit test for a physical TM2 target row

A target configuration need not use the fixed machine's reachable
alphabet. In that case no legal supported public row can equal it, and
the circuit is constant false. Otherwise each one-hot coordinate is
compared with the target's bit. The resulting real circuit is linear
in the public row width and is exact on all legal bounded rows.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2TargetRowCircuit

open scoped Classical
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.TM2FiniteAlphabet
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2FiniteControlCircuit
open SymPlGH.Problem.TM2TransitionRelationCircuit

/-- Test one coordinate against a supported bounded target. -/
noncomputable def targetLiteral
    (tm : Turing.FinTM2) (width : ℕ)
    (target : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    BooleanExpression (rowBits tm width) :=
  if bits tm width target bit then
    .input (wire tm width bit)
  else .neg (.input (wire tm width bit))

/-- The target literal tests one bit against the target. -/
theorem targetLiteral_eval
    (tm : Turing.FinTM2) (width : ℕ)
    (target cfg : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    (targetLiteral tm width target bit).eval
        (bitVector tm width cfg) =
      decide (bits tm width cfg bit =
        bits tm width target bit) := by
  cases htarget : bits tm width target bit <;>
    simp [targetLiteral, htarget, BooleanExpression.eval,
      bitVector_wire]

/-- Conjunction of all row-bit comparisons. -/
noncomputable def boundedTargetFormula
    (tm : Turing.FinTM2) (width : ℕ)
    (target : BoundedCfg tm width) :
    BooleanExpression (rowBits tm width) :=
  bigAnd ((bitList tm width).map
    (targetLiteral tm width target))

/-- The target formula holds exactly at the target configuration. -/
theorem boundedTargetFormula_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (target cfg : BoundedCfg tm width) :
    (boundedTargetFormula tm width target).eval
        (bitVector tm width cfg) = true ↔
      cfg = target := by
  rw [boundedTargetFormula, bigAnd_eval_true_iff]
  constructor
  · intro hall
    apply bits_injective tm width
    funext bit
    have hterm := hall (targetLiteral tm width target bit)
      (List.mem_map.mpr
        ⟨bit, mem_bitList tm width bit, rfl⟩)
    rw [targetLiteral_eval] at hterm
    exact of_decide_eq_true hterm
  · intro heq
    subst cfg
    intro term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    rw [targetLiteral_eval]
    simp

/-- Raw target rows that cannot be represented by this fixed public
code are rejected by a constant-false expression. -/
noncomputable def targetFormula
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) :
    BooleanExpression (rowBits tm width) :=
  if h : CfgSupported tm (machineReachableSymbols tm) target ∧
      ∀ k : tm.K, (target.stk k).length ≤ width then
    boundedTargetFormula tm width ⟨target, h⟩
  else .falseExpr

/-- The target formula accepts the bit vector of a bounded configuration exactly when the
    configuration is the target. -/
theorem targetFormula_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) (cfg : BoundedCfg tm width) :
    (targetFormula tm width target).eval
        (bitVector tm width cfg) = true ↔
      cfg.val = target := by
  by_cases htarget :
      CfgSupported tm (machineReachableSymbols tm) target ∧
        ∀ k : tm.K, (target.stk k).length ≤ width
  · simp only [targetFormula, dite_eq_left htarget]
    rw [boundedTargetFormula_correct]
    exact Subtype.mk_eq_mk
  · simp only [targetFormula, dite_eq_right htarget,
      BooleanExpression.eval, Bool.false_eq_true,
      false_iff]
    intro heq
    apply htarget
    subst target
    exact cfg.property

end SymPlGH.Problem.TM2TargetRowCircuit
