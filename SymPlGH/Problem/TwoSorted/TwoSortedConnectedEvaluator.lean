module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedAll
public import SymPlGH.Reduction.StructuredFiniteQueryEvaluator
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Evaluating connected bare blocks through symmetric GH

An official exact polynomial-time evaluator for the symmetric-block GH
presentation answers the finite query batch of every connected bare
two-sorted host. The resulting evaluator uses the same public graph and
exact field-value bit codes as the checked reduction.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- Convert an official GH evaluator directly to a bitized public-value
program, keeping the fixed rational-coordinate field presentation. -/
def publicGHValueProgram {q : ℕ} (P : SymPlGH.GHStatement.Presentation q)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Program PlaneGraphInput P.field.K
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      SymPlGH.GHStatement.publicInputBits.encode
      encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hbit : Nonempty (Turing.TM2ComputableInPolyTime
      (encodeValue P.field)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation).encode
      (id : P.field.K → P.field.K)) := by
    let witness := SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      (encodeValue P.field) (encodeValue_injective P.field)
    refine ⟨{ witness with outputsFun := ?_ }⟩
    intro value
    have hword :
        (SymPlGH.Bridge.valueBitEncoding
          P.field.toValueCodecPresentation).encode value =
        (SymPlGH.Bridge.bitizedEncoding
          (encodeValue P.field) (encodeValue_injective P.field)).encode value := by
      change SymPlGH.Bridge.encodeAlphabetWord
          (SymPlGH.Statement.encodeValue
            P.field.toValueCodecPresentation value) =
        SymPlGH.Bridge.encodeAlphabetWord
          (encodeValue P.field value)
      rw [P.field.toValueCodecPresentation_encodeValue]
    simp only [id_eq]
    rw [hword]
    simpa only [id_eq] using witness.outputsFun value
  have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    (SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hunbit algorithm) hbit
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (value P) := by
    change SymPlGH.Complexity.PolytimeComputable
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (value P ∘ id) at hraw
    exact hraw
  exact Program.ofPolytime _ _ (value P) hpoly

/-- The public value program of a polynomial time algorithm computes the value of the input. -/
@[simp] theorem publicGHValueProgram_run {q : ℕ}
    (P : SymPlGH.GHStatement.Presentation q)
    (algorithm : HasPolynomialTimeAlgorithm P)
    (input : PlaneGraphInput) :
    (publicGHValueProgram P algorithm).run input = value P input := rfl

end
end SymPlGH.TwoSorted
