module

public import SymPlGH.Complexity.Structured.FixedIntegerPolynomialEval
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Variable-point evaluation of signed coefficient rows

The evaluation point is a signed integer in the physical input word.
The Horner state carries this point through a framed coefficient fold.
An explicit quadratic bound covers every intermediate state.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev VariableIntegerPolynomialEval.I := intBitEncoding
open VariableIntegerPolynomialEval
abbrev VariableIntegerPolynomialEval.IL := listBitEncoding I
abbrev VariableIntegerPolynomialEval.State := prodBitEncoding I I
abbrev VariableIntegerPolynomialEval.Source := prodBitEncoding IL I

/-- Carry the input point and update the Horner accumulator. -/
def variableIntegerHornerStep
    (input : (ℤ × ℤ) × ℤ) : ℤ × ℤ :=
  (input.1.1, input.1.1 * input.1.2 + input.2)

/-- One variable-point Horner update uses the checked signed
multiplication and addition machines. -/
noncomputable def variableIntegerHornerStepProgram :
    Program ((ℤ × ℤ) × ℤ) (ℤ × ℤ)
      (prodBitEncoding State I) State := by
  let previous := projectFirst State I
  let coefficient := projectSecond State I
  let point := (projectFirst I I).comp previous
  let accumulator := (projectSecond I I).comp previous
  let scaled := integerMultiplication.comp
    (point.fanout accumulator)
  let next := integerAddition.comp
    (scaled.fanout coefficient)
  exact (point.fanout next).transport
    variableIntegerHornerStep
    (by rintro ⟨⟨_, _⟩, _⟩; rfl)

/-- One Horner step keeps the point and sends the accumulator `s` to `x s + c`. -/
@[simp] theorem variableIntegerHornerStepProgram_run
    (point accumulator coefficient : ℤ) :
    variableIntegerHornerStepProgram.run
      ((point, accumulator), coefficient) =
        (point, point * accumulator + coefficient) := rfl

/-- The carried point is unchanged by any physical coefficient
prefix; the accumulator is the ordinary Horner fold at that point. -/
theorem variableIntegerHorner_stateAfter
    (point initial : ℤ) (entries : List ℤ) :
    stateAfter variableIntegerHornerStepProgram.run
      (point, initial) entries =
        (point, entries.foldl
          (fun state coefficient => point * state + coefficient)
          initial) := by
  induction entries generalizing initial with
  | nil => rfl
  | cons coefficient remaining ih =>
      change stateAfter variableIntegerHornerStepProgram.run
          (point, point * initial + coefficient) remaining = _
      exact ih (point * initial + coefficient)

/-- The variable-point Horner pair has quadratic size in the
complete input word at every physical prefix. -/
theorem variableIntegerHornerStep_prefixBound :
    IntermediateStateSizeBound State I
      variableIntegerHornerStepProgram.run
      (monomialMajorant 12 2) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨point, accumulator⟩
  have hprefix :
      listEncodingTokenCount I consumed ≤
        listEncodingTokenCount I entries := by
    have happend := listBitEncoding_size_append
      I consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount I remaining := by
      cases remaining with
      | nil => simp [listEncodingTokenCount]
      | cons value tail =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hhorner := fixedIntegerHornerFold_size_le
    point accumulator consumed
  let sourceBits :=
    (inputEncoding State I).size
      ((point, accumulator), entries)
  have hpoint : I.size point ≤ sourceBits := by
    change I.size point ≤
      (prodBitEncoding State IL).size
        ((point, accumulator), entries)
    rw [prodBitEncoding_size]
    change I.size point ≤
      2 * State.size (point, accumulator) +
        1 + IL.size entries
    rw [prodBitEncoding_size]
    change I.size point ≤
      2 * (2 * I.size point + 1 + I.size accumulator) +
        1 + IL.size entries
    omega
  have hinitial : I.size accumulator ≤ sourceBits := by
    change I.size accumulator ≤
      (prodBitEncoding State IL).size
        ((point, accumulator), entries)
    rw [prodBitEncoding_size]
    change I.size accumulator ≤
      2 * State.size (point, accumulator) +
        1 + IL.size entries
    rw [prodBitEncoding_size]
    change I.size accumulator ≤
      2 * (2 * I.size point + 1 + I.size accumulator) +
        1 + IL.size entries
    omega
  have hentries :
      listEncodingTokenCount I entries ≤ sourceBits := by
    change listEncodingTokenCount I entries ≤
      (prodBitEncoding State IL).size
        ((point, accumulator), entries)
    rw [prodBitEncoding_size]
    change listEncodingTokenCount I entries ≤
      2 * State.size (point, accumulator) + 1 +
        IL.size entries
    rw [listBitEncoding_size]
    omega
  have hconsumed :
      listEncodingTokenCount I consumed ≤ sourceBits :=
    hprefix.trans hentries
  have hproduct := Nat.mul_le_mul
    (Nat.add_le_add_right hpoint 4) hconsumed
  rw [variableIntegerHorner_stateAfter]
  simp only [monomialMajorant_eval]
  change State.size
      (point, consumed.foldl
        (fun state coefficient =>
          point * state + coefficient) accumulator) ≤
      12 * (sourceBits + 1) ^ 2
  rw [prodBitEncoding_size]
  change 2 * I.size point + 1 +
      I.size (consumed.foldl
        (fun state coefficient =>
          point * state + coefficient) accumulator) ≤
      12 * (sourceBits + 1) ^ 2
  have hsource : 0 ≤ sourceBits := Nat.zero_le _
  nlinarith

/-- A framed-list fold with a variable encoded point and a fixed
quadratic prefix-state certificate. -/
noncomputable def variableIntegerHornerFoldProgram :
    Program ((ℤ × ℤ) × List ℤ) (ℤ × ℤ)
      (inputEncoding State I) State :=
  threadedListFold State I
    variableIntegerHornerStepProgram 12 2
    variableIntegerHornerStep_prefixBound

/-- Evaluate an ascending signed coefficient row at a point supplied
in the same encoded input packet. -/
noncomputable def variableIntegerPolynomialEvalProgram :
    Program (List ℤ × ℤ) ℤ Source I := by
  let row := projectFirst IL I
  let point := projectSecond IL I
  let zero := constant Source I 0
  let initial := point.fanout zero
  let descending := (reverseFramedList I).comp row
  let folded := variableIntegerHornerFoldProgram.comp
    (initial.fanout descending)
  exact (projectSecond I I).comp folded

/-- The program evaluates an ascending integer coefficient row at the given point by Horner's rule. -/
@[simp] theorem variableIntegerPolynomialEvalProgram_run
    (row : List ℤ) (point : ℤ) :
    variableIntegerPolynomialEvalProgram.run (row, point) =
      row.reverse.foldl
        (fun state coefficient => point * state + coefficient)
        0 := by
  change (foldWords variableIntegerHornerStepProgram.run
    ((point, 0), row.reverse)).2 = _
  rw [foldWords_eq_stateAfter,
    variableIntegerHorner_stateAfter]

end SymPlGH.Complexity.Structured
