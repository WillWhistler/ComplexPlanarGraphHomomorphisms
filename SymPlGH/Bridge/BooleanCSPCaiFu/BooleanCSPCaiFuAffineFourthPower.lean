module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialClass
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIsingBinaryNonProduct

/-!
# A necessary fourth-power test for the Cai–Fu affine class

At one fixed language symbol, all nonzero entries of an affine
signature have the same fourth power. This works with arbitrary
affine support, including zero entries. It is the small obstruction
used for the unary `[1,t]`, and for the
Ising block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

private theorem fourthPhase_pow_four
    (ι : P.K) (hι : ι ^ 2 = -1) (phase : ZMod 4) :
    (fourthPhase ι phase) ^ 4 = 1 := by
  have hfour : ι ^ 4 = 1 := by
    calc
      ι ^ 4 = (ι ^ 2) ^ 2 := by ring
      _ = (-1 : P.K) ^ 2 := by rw [hι]
      _ = 1 := by ring
  calc
    (fourthPhase ι phase) ^ 4 = (ι ^ phase.val) ^ 4 := rfl
    _ = ι ^ (phase.val * 4) := (pow_mul ι phase.val 4).symm
    _ = ι ^ (4 * phase.val) := by rw [mul_comm]
    _ = (ι ^ 4) ^ phase.val := pow_mul ι 4 phase.val
    _ = 1 := by rw [hfour]; simp

private theorem caiFuPolynomial_support_of_nonzero
    {ι : P.K} (data : FixedLanguageCaiFuPolynomialData P language ι)
    (label : Fin language.signatureCount)
    (assignment : Fin (language.arity label) → Fin 2)
    (hne : language.signature label assignment ≠ 0) :
    ∀ row ∈ data.supportRows label,
      BoolParityRow.Satisfied row
        (List.ofFn fun port => decide (assignment port = 1)) := by
  by_contra hsupport
  have hvalue := data.exact label assignment
  rw [ite_eq_right hsupport] at hvalue
  exact hne hvalue

/-- Every nonzero table entry of one fixed Cai–Fu affine signature
has the same fourth power as its fixed scalar. -/
theorem caiFuPolynomial_nonzero_entry_fourthPower
    {ι : P.K} (data : FixedLanguageCaiFuPolynomialData P language ι)
    (hι : ι ^ 2 = -1)
    (label : Fin language.signatureCount)
    (assignment : Fin (language.arity label) → Fin 2)
    (hne : language.signature label assignment ≠ 0) :
    (language.signature label assignment) ^ 4 =
      (data.scalar label) ^ 4 := by
  have hsupport := caiFuPolynomial_support_of_nonzero
    P language data label assignment hne
  rw [data.exact, ite_eq_left hsupport, mul_pow,
    fourthPhase_pow_four P ι hι]
  simp

/-- The two nonzero entries of one affine signature have equal
fourth powers, without a full-support assumption. -/
theorem caiFuPolynomial_nonzero_entries_equal_fourthPower
    {ι : P.K} (data : FixedLanguageCaiFuPolynomialData P language ι)
    (hι : ι ^ 2 = -1)
    (label : Fin language.signatureCount)
    (first second : Fin (language.arity label) → Fin 2)
    (hfirst : language.signature label first ≠ 0)
    (hsecond : language.signature label second ≠ 0) :
    (language.signature label first) ^ 4 =
      (language.signature label second) ^ 4 := by
  exact (caiFuPolynomial_nonzero_entry_fourthPower
    P language data hι label first hfirst).trans
      (caiFuPolynomial_nonzero_entry_fourthPower
        P language data hι label second hsecond).symm

end SymPlGH.Bridge
