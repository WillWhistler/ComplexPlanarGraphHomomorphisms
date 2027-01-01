module

public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardEvaluator
public import SymPlGH.Problem.Bipartite.BipartitePublicReverseEvaluator

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Polynomial-time equivalence of bare blocks and symmetric-block GH

The two costed finite-query reductions transfer exact algorithms in
both directions. The public two-sorted predicate uses the literal
statement alphabet, while the internal programs use bitized words.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured

noncomputable section

/-- Exact polynomial-time evaluation of bare `T(B)` under its literal
public graph and fixed-field value encodings. -/
def HasBarePolynomialTimeAlgorithm
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) : Prop :=
  PlanarCounting.Statement.HasPolynomialTimeAlgorithm
    encodePlaneInput (encodeValue P.field) (bareValue P)

/-- Bitize an official bare-block evaluator without changing its
mathematical input or output function. -/
def barePublicBitizedProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (algorithm : HasBarePolynomialTimeAlgorithm P) :
    Program PlaneInput P.field.K
      publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation) := by
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneInput
      (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have houtput : Nonempty (Turing.TM2ComputableInPolyTime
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
          (encodeValue P.field)
          (encodeValue_injective P.field)).encode value := by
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
      hinput algorithm) houtput
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (bareValue P) := by
    change SymPlGH.Complexity.PolytimeComputable
      publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (id ∘ bareValue P ∘ id) at hraw
    simpa only [Function.comp_def, id_eq] using hraw
  exact Program.ofPolytime _ _ (bareValue P) hpoly

/-- Running `barePublicBitizedProgram` on `input` returns `bareValue P input`. -/
@[simp] theorem barePublicBitizedProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (algorithm : HasBarePolynomialTimeAlgorithm P)
    (input : PlaneInput) :
    (barePublicBitizedProgram P algorithm).run input =
      bareValue P input := rfl

/-- Bare two-sorted blocks and their symmetric-block public GH
translation admit polynomial-time exact algorithms simultaneously. -/
theorem bareAlgorithm_iff_publicBlockAlgorithm
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    HasBarePolynomialTimeAlgorithm P ↔
      HasPolynomialTimeAlgorithm P.symmetricBlockPresentation := by
  constructor
  · intro hbare
    exact SymPlGH.GHStatement.hasPolynomialTimeAlgorithm_of_bareBlockEvaluator
      P (barePublicBitizedProgram P hbare)
      (barePublicBitizedProgram_run P hbare)
  · intro hpublic
    have hinput : Nonempty (Turing.TM2ComputableInPolyTime
        encodePlaneInput publicInputBits.encode
        (id : PlaneInput → PlaneInput)) :=
      ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
        encodePlaneInput encodePlaneInput_injective⟩
    have houtput : Nonempty (Turing.TM2ComputableInPolyTime
        (SymPlGH.Bridge.valueBitEncoding
          P.field.toValueCodecPresentation).encode
        (encodeValue P.field)
        (id : P.field.K → P.field.K)) :=
      ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
        (encodeValue P.field) (encodeValue_injective P.field)⟩
    have hmiddle : Nonempty (Turing.TM2ComputableInPolyTime
        publicInputBits.encode
        (SymPlGH.Bridge.valueBitEncoding
          P.field.toValueCodecPresentation).encode
        (bareValue P)) :=
      bareValue_polytime_of_publicBlockAlgorithm P hpublic
    have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      (SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
        hinput hmiddle) houtput
    change Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput (encodeValue P.field)
      (id ∘ bareValue P ∘ id)) at hraw
    change Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput (encodeValue P.field) (bareValue P))
    simpa only [Function.comp_def, id_eq] using hraw

end
end SymPlGH.TwoSorted
