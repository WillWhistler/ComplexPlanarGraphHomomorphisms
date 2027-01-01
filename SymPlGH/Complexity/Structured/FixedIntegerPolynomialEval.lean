module

public import SymPlGH.Complexity.Structured.IntegerListSum
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Problem.TutteDiagonalShiftStepCorrect
public import Mathlib.Tactic

/-!
# Fixed-point evaluation of signed coefficient rows

The public input is an ascending list of signed binary coefficients.
Reversal followed by a standard-TM2 Horner fold evaluates the polynomial
at one fixed integer point. The fold-state bit bound is linear in the
physical framed input because the evaluation point is fixed.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev FixedIntegerPolynomialEval.I := intBitEncoding
open FixedIntegerPolynomialEval
abbrev FixedIntegerPolynomialEval.IL := listBitEncoding I

/-- Binary integer multiplication has an additive output-size bound. -/
theorem intBitEncoding_size_mul_le
    (left right : ℤ) :
    I.size (left * right) ≤
      I.size left + I.size right + 1 := by
  have hmul := natBitEncoding_size_mul_le
    left.natAbs right.natAbs
  have hresult := integerSize_le_natAbsSize_add_one
    (left * right)
  have hleft := natAbsSize_le_integerSize left
  have hright := natAbsSize_le_integerSize right
  rw [Int.natAbs_mul] at hresult
  simp only [natBitEncoding_size_eq_natSize] at hmul
  change intBitEncoding.size (left * right) ≤
    intBitEncoding.size left + intBitEncoding.size right + 1
  omega

/-- One fixed-point Horner update has an additive bit envelope. -/
theorem fixedIntegerHornerStep_size_le
    (point state coefficient : ℤ) :
    I.size (point * state + coefficient) ≤
      I.size state + I.size coefficient +
        I.size point + 3 := by
  have hmul := intBitEncoding_size_mul_le point state
  have hadd := intBitEncoding_size_add_le
    (point * state) coefficient
  change intBitEncoding.size (point * state) ≤
    intBitEncoding.size point +
      intBitEncoding.size state + 1 at hmul
  change intBitEncoding.size (point * state + coefficient) ≤
    intBitEncoding.size state +
      intBitEncoding.size coefficient +
        intBitEncoding.size point + 3
  omega

/-- Exact local Horner step using checked signed multiplication and
addition machines. -/
noncomputable def fixedIntegerHornerStepProgram
    (point : ℤ) :
    Program (ℤ × ℤ) ℤ (prodBitEncoding I I) I := by
  let state := projectFirst I I
  let coefficient := projectSecond I I
  let fixed := constant (prodBitEncoding I I) I point
  let scaled := integerMultiplication.comp
    (fixed.fanout state)
  exact (integerAddition.comp
    (scaled.fanout coefficient)).transport
      (fun input => point * input.1 + input.2)
      (by rintro ⟨_, _⟩; rfl)

/-- One Horner step sends `(s, c)` to `x s + c` at the fixed point `x`. -/
@[simp] theorem fixedIntegerHornerStepProgram_run
    (point state coefficient : ℤ) :
    (fixedIntegerHornerStepProgram point).run
      (state, coefficient) =
      point * state + coefficient := rfl

/-- The binary size of every complete fixed-point Horner fold is
bounded by its initial state and the physical coefficient tokens. -/
theorem fixedIntegerHornerFold_size_le
    (point initial : ℤ) (entries : List ℤ) :
    I.size (entries.foldl
      (fun state coefficient => point * state + coefficient)
      initial) ≤
      I.size initial +
        (I.size point + 4) *
          listEncodingTokenCount I entries := by
  induction entries generalizing initial with
  | nil =>
      simp [listEncodingTokenCount]
  | cons coefficient entries ih =>
      have hstep := fixedIntegerHornerStep_size_le
        point initial coefficient
      have htail := ih (point * initial + coefficient)
      simp only [List.foldl_cons,
        listEncodingTokenCount] at ⊢
      have hone : 1 ≤ I.size point + 4 := by omega
      have hmul :
          I.size coefficient ≤
            (I.size point + 4) * I.size coefficient := by
        exact Nat.le_mul_of_pos_left
          (I.size coefficient) (by omega)
      nlinarith

/-- The complete physical row pays for every Horner prefix. -/
theorem fixedIntegerHornerStep_prefixBound
    (point : ℤ) :
    IntermediateStateSizeBound I I
      (fun input : ℤ × ℤ => point * input.1 + input.2)
      (monomialMajorant (I.size point + 5) 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix :
      listEncodingTokenCount I consumed ≤
        listEncodingTokenCount I entries := by
    have happend := listBitEncoding_size_append
      I consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount I remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons coefficient remaining ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hstate := fixedIntegerHornerFold_size_le
    point initial consumed
  simp only [stateAfter, monomialMajorant_eval,
    pow_one, inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  have hnonnegative :
      0 ≤ I.size initial := Nat.zero_le _
  nlinarith

/-- Standard-TM2 Horner fold over descending signed coefficients. -/
noncomputable def fixedIntegerHornerFoldProgram
    (point : ℤ) :
    Program (ℤ × List ℤ) ℤ
      (inputEncoding I I) I :=
  threadedListFold I I
    (fixedIntegerHornerStepProgram point)
    (I.size point + 5) 1
    (fixedIntegerHornerStep_prefixBound point)

/-- Evaluate one ascending signed coefficient row at a fixed integer
point, using reversal and a source-paid Horner fold. -/
noncomputable def fixedIntegerPolynomialEvalProgram
    (point : ℤ) : Program (List ℤ) ℤ IL I := by
  let reversed := reverseFramedList I
  let initial := constant IL I 0
  let prepared := initial.fanout reversed
  exact (fixedIntegerHornerFoldProgram point).comp prepared

/-- The program evaluates an ascending integer coefficient list at the fixed point by Horner's
    rule. -/
@[simp] theorem fixedIntegerPolynomialEvalProgram_run
    (point : ℤ) (coefficients : List ℤ) :
    (fixedIntegerPolynomialEvalProgram point).run coefficients =
      coefficients.reverse.foldl
        (fun state coefficient => point * state + coefficient)
        0 := rfl

/-- The physical Horner result is the ordinary evaluation of the
polynomial represented by the ascending signed coefficient row. -/
theorem fixedIntegerPolynomialEvalProgram_correct
    (point : ℤ) (coefficients : List ℤ) :
    (fixedIntegerPolynomialEvalProgram point).run coefficients =
      (SymPlGH.Problem.ascendingPolynomial
        coefficients).eval point := by
  rw [fixedIntegerPolynomialEvalProgram_run]
  induction coefficients with
  | nil => simp
  | cons coefficient rest ih =>
      simp only [List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih,
        SymPlGH.Problem.ascendingPolynomial_cons,
        Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
      ring

end SymPlGH.Complexity.Structured
