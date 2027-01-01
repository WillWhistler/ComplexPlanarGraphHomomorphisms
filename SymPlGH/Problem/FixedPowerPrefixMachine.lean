module

public import SymPlGH.Core.PolynomialPowerPrefix
public import PlanarHom.CoefficientConvolutionMachines
public import PlanarHom.ColoringEmitterCodecs
public import PlanarHom.RoutingMachinePrimitives

/-!
# One polynomial-root prefix step in a fixed exact field

The positive root exponent is part of the fixed problem. A step uses a
fixed number of coefficient convolutions, reads one ascending coefficient,
and appends its correction to the already recovered prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom Complexity PairProjectionMachines CoefficientListAlgebra

variable {K : Type} [Field K]

/-- Ascending coefficients of a fixed power, including harmless trailing zeros. -/
def fixedCoefficientPower : ℕ → List K → List K
  | 0, _ => [1]
  | exponent + 1, xs => convolution xs (fixedCoefficientPower exponent xs)

/-- The polynomial of the fixed coefficient power is the power of the polynomial. -/
theorem polynomial_fixedCoefficientPower (exponent : ℕ) (xs : List K) :
    polynomial (fixedCoefficientPower exponent xs) = (polynomial xs)^exponent := by
  induction exponent with
  | zero => simp [fixedCoefficientPower, polynomial]
  | succ exponent ih =>
    rw [fixedCoefficientPower, convolution_polynomial, ih, pow_succ']

variable [Algebra ℚ K] {d : ℕ} (basis : Module.Basis (Fin d) ℚ K)

/-- Each fixed exponent is a fixed composition of actual polynomial-time
coefficient-list convolution machines. -/
theorem fp_fixedCoefficientPower (exponent : ℕ) :
    FP (numberFieldEncoding basis).list (numberFieldEncoding basis).list
      (fixedCoefficientPower (K := K) exponent) := by
  induction exponent with
  | zero => exact fp_const _ _ [1]
  | succ exponent ih =>
    exact ((fp_id _).pair ih).comp (CoefficientConvolutionMachines.fp_fieldConvolution basis)

/-- The next missing coefficient uses the retained list of power
coefficients, the fixed divisor, and the ascending recovered prefix. -/
def rootPrefixNext (exponent : ℕ) (input : (List K × K) × List K) : K :=
  let n := input.2.length
  (input.1.1[n]?.getD 0 - (fixedCoefficientPower exponent input.2)[n]?.getD 0) / input.1.2

/-- One materialized coefficient is appended, without recomputing any
earlier coefficient of the recovered prefix. -/
def rootPrefixStep (exponent : ℕ) (input : (List K × K) × List K) : List K :=
  input.2 ++ [rootPrefixNext exponent input]

/-- The framed power coefficients and divisor, followed by the current prefix. -/
def rootPrefixInputEncoding : PlanarHom.Complexity.BitEncoding ((List K × K) × List K) :=
  let E := numberFieldEncoding basis
  (E.list.prod E).prod E.list

private theorem fp_rootPrefixNext (exponent : ℕ) :
    FP (rootPrefixInputEncoding basis) (numberFieldEncoding basis) (rootPrefixNext (K := K) exponent) := by
  let E := numberFieldEncoding basis
  let table := fp_fst (E.list.prod E) E.list
  let current := fp_snd (E.list.prod E) E.list
  let coeffs := table.comp (fp_fst E.list E)
  let divisor := table.comp (fp_snd E.list E)
  let index := current.comp (ListCodecMachines.fp_length E)
  let wanted := (coeffs.pair index).comp (ColoringEmitter.fp_getD E 0)
  let priorPower := current.comp (fp_fixedCoefficientPower basis exponent)
  let known := (priorPower.pair index).comp (ColoringEmitter.fp_getD E 0)
  exact (((wanted.pair known).comp (FixedFieldArithmetic.fp_subtraction basis)).pair divisor).comp
    (FixedFieldArithmetic.fp_division basis)

/-- A full root-prefix update has an exact standard-machine
implementation on arbitrary materialized lists and divisor. -/
theorem fp_rootPrefixStep (exponent : ℕ) :
    FP (rootPrefixInputEncoding basis) (numberFieldEncoding basis).list (rootPrefixStep (K := K) exponent) := by
  let E := numberFieldEncoding basis
  exact ((fp_snd (E.list.prod E) E.list).pair
    (PositiveBlockProgram.fp_singleton (rootPrefixInputEncoding basis) E _ (fp_rootPrefixNext basis exponent))).comp
      (ListMutationMachines.fp_append E)

omit [Algebra ℚ K] in
/-- The emitted coefficient is exactly the algebraic prefix recurrence
at index equal to the current prefix length. -/
theorem rootPrefixNext_eq_polynomial (exponent : ℕ) (input : (List K × K) × List K) :
    rootPrefixNext exponent input =
      ((polynomial input.1.1).coeff input.2.length -
        ((polynomial input.2)^exponent).coeff input.2.length) / input.1.2 := by
  dsimp only [rootPrefixNext]
  rw [← polynomial_coeff, ← polynomial_coeff, polynomial_fixedCoefficientPower]

end SymPlGH.SheetSelector
