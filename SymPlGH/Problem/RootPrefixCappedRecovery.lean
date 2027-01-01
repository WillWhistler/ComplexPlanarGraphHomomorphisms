module

public import SymPlGH.Problem.FixedPowerPrefixMachine
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Statement.EncodingSize
public import PlanarHom.MaterializedFieldListMachines

/-!
# Capped execution of the exact polynomial root recurrence

The power and the divisor are retained throughout the fold.
Each recovered prefix stores its ascending coefficients once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open PlanarHom PlanarHom.Complexity PairProjectionMachines CoefficientListAlgebra
open Polynomial

variable {K : Type} [Field K]

abbrev PrefixState (K : Type) := (List K × K) × List K

/-- The retained power coefficients and divisor, with the known constant. -/
def rootPrefixInitial (coefficients : List K) (exponent : ℕ) (constant : K) : PrefixState K :=
  ((coefficients, (exponent : K) * constant^(exponent-1)), [constant])

def advancePrefix (exponent : ℕ) (state : PrefixState K) : PrefixState K :=
  (state.1, rootPrefixStep exponent state)

/-- The materialized ascending prefix includes its constant coefficient. -/
def rootPrefixCoefficients (root : Polynomial K) (degree : ℕ) : List K :=
  List.ofFn fun i : Fin (degree+1) => root.coeff i.val

/-- There are `degree + 1` root prefix coefficients. -/
@[simp] theorem rootPrefixCoefficients_length (root : Polynomial K) (degree : ℕ) :
    (rootPrefixCoefficients root degree).length = degree+1 := List.length_ofFn

private theorem rootPrefixCoefficients_polynomial [CharZero K] (root : Polynomial K) (exponent degree : ℕ)
    (positive : 0 < exponent) (live : root.coeff 0 ≠ 0) :
    polynomial (rootPrefixCoefficients root degree) =
      recoverPowerPrefix (root^exponent) exponent (root.coeff 0) degree := by
  ext i
  rw [polynomial_coeff]
  by_cases below : i < degree+1
  · have bound : i < (rootPrefixCoefficients root degree).length := by simpa only [rootPrefixCoefficients_length] using below
    rw [List.getElem?_eq_getElem bound, Option.getD_some]
    simpa only [rootPrefixCoefficients, List.getElem_ofFn] using
      (recoverPowerPrefix_coeff root positive live degree i (Nat.le_of_lt_succ below)).symm
  · have bound : (rootPrefixCoefficients root degree).length ≤ i := by
      simpa only [rootPrefixCoefficients_length] using (Nat.le_of_not_gt below)
    rw [List.getElem?_eq_none bound, Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt ((recoverPowerPrefix_natDegree_le _ _ _ degree).trans_lt (by omega))).symm

private theorem initialPrefix_data (power : List K) (exponent : ℕ) (root : Polynomial K) :
    rootPrefixInitial power exponent (root.coeff 0) =
      ((power, (exponent : K) * root.coeff 0^(exponent-1)), rootPrefixCoefficients root 0) := by
  simp [rootPrefixInitial, rootPrefixCoefficients, List.ofFn_succ]

private theorem advancePrefix_correct [CharZero K] (root : Polynomial K) (power : List K) {exponent : ℕ}
    (positive : 0 < exponent) (live : root.coeff 0 ≠ 0) (powerEq : polynomial power = root^exponent) (degree : ℕ) :
    advancePrefix exponent ((power, (exponent : K) * root.coeff 0^(exponent-1)), rootPrefixCoefficients root degree) =
      ((power, (exponent : K) * root.coeff 0^(exponent-1)), rootPrefixCoefficients root (degree+1)) := by
  let p := recoverPowerPrefix (root^exponent) exponent (root.coeff 0) degree
  have vanish : p.coeff (degree+1) = 0 := coeff_eq_zero_of_natDegree_lt
    ((recoverPowerPrefix_natDegree_le _ _ _ degree).trans_lt (Nat.lt_succ_self degree))
  have read := recoverPowerPrefix_coeff root positive live (degree+1) (degree+1) (Nat.le_refl _)
  rw [recoverPowerPrefix, coeff_add, coeff_monomial, Finsupp.single_apply, ite_eq_left rfl, vanish, zero_add] at read
  have next := rootPrefixNext_eq_polynomial exponent
    ((power, (exponent : K) * root.coeff 0^(exponent-1)), rootPrefixCoefficients root degree)
  simp only [rootPrefixCoefficients_length, powerEq, rootPrefixCoefficients_polynomial root exponent degree positive live] at next
  have appendValue := next.trans read
  simp only [advancePrefix, rootPrefixStep, appendValue]
  congr 1
  symm
  simpa only [rootPrefixCoefficients, Fin.val_castSucc, Fin.val_last, List.concat_eq_append] using
    List.ofFn_succ' (fun i : Fin (degree+1+1) => root.coeff i.val)

variable [Algebra ℚ K] {d : ℕ} (basis : Module.Basis (Fin d) ℚ K)

abbrev RootPrefixCappedRecovery.stateBits : SymPlGH.BitEncoding (PrefixState K) := (rootPrefixInputEncoding basis).toFinEncoding
open RootPrefixCappedRecovery

theorem fp_advancePrefix (exponent : ℕ) :
    FP (rootPrefixInputEncoding basis) (rootPrefixInputEncoding basis) (advancePrefix exponent) :=
  (fp_fst ((numberFieldEncoding basis).list.prod (numberFieldEncoding basis)) (numberFieldEncoding basis).list).pair
    (fp_rootPrefixStep basis exponent)

def prefixTick (exponent : ℕ) :
    Program (PrefixState K × Unit) (PrefixState K)
      (prodBitEncoding (stateBits basis) unitBitEncoding) (stateBits basis) :=
  (Program.ofPolytime (stateBits basis) (stateBits basis) (advancePrefix exponent) (fp_advancePrefix basis exponent)).comp
    (projectFirst (stateBits basis) unitBitEncoding)

private theorem prefixTick_run (exponent : ℕ) (state : PrefixState K) (tick : Unit) :
    (prefixTick basis exponent).run (state,tick) = advancePrefix exponent state := rfl

private theorem prefixTicks_correct [CharZero K] (root : Polynomial K) (power : List K) {exponent : ℕ}
    (positive : 0 < exponent) (live : root.coeff 0 ≠ 0) (powerEq : polynomial power = root^exponent)
    (ticks : List Unit) :
    stateAfter (prefixTick basis exponent).run (rootPrefixInitial power exponent (root.coeff 0)) ticks =
      ((power, (exponent : K) * root.coeff 0^(exponent-1)), rootPrefixCoefficients root ticks.length) := by
  induction ticks using List.reverseRecOn with
  | nil => exact initialPrefix_data power exponent root
  | append_singleton ticks tick ih =>
    rw [stateAfter_append_singleton, ih, prefixTick_run, List.length_append, List.length_singleton]
    exact advancePrefix_correct root power positive live powerEq ticks.length

/-- Recover a prefix with a cap on the complete encoded state and
one charged input tick for each nonconstant coefficient. -/
def rootPrefixCappedProgram (exponent : ℕ) :
    Program ((ℕ × PrefixState K) × List Unit) (ℕ × PrefixState K)
      (inputEncoding (cappedThreadStateEncoding (stateBits basis)) unitBitEncoding)
      (cappedThreadStateEncoding (stateBits basis)) :=
  cappedThreadFold (stateBits basis) unitBitEncoding (prefixTick basis exponent) (([],0),[])

/-- A genuine power with bounded honest prefixes recovers every
coefficient through the last tick, including any trailing zeros. -/
theorem rootPrefixCappedProgram_exact [CharZero K] (root : Polynomial K) (power : List K)
    {exponent : ℕ} (positive : 0 < exponent) (live : root.coeff 0 ≠ 0)
    (powerEq : polynomial power = root^exponent) (cap : ℕ) (ticks : List Unit)
    (fits : ∀ n ≤ ticks.length, (stateBits basis).size
      ((power, (exponent : K) * root.coeff 0^(exponent-1)), rootPrefixCoefficients root n) ≤ cap) :
    (rootPrefixCappedProgram basis exponent).run ((cap, rootPrefixInitial power exponent (root.coeff 0)), ticks) =
      (cap, ((power, (exponent : K) * root.coeff 0^(exponent-1)), rootPrefixCoefficients root ticks.length)) := by
  have allowed : ∀ consumed remaining, ticks = consumed ++ remaining →
      (stateBits basis).size (stateAfter (prefixTick basis exponent).run
        (rootPrefixInitial power exponent (root.coeff 0)) consumed) ≤ cap := by
    intro consumed remaining split
    rw [prefixTicks_correct basis root power positive live powerEq consumed]
    exact fits consumed.length (by rw [split, List.length_append]; omega)
  have exactFold := cappedThreadFold_run_of_prefixBound (stateBits basis) unitBitEncoding
    (prefixTick basis exponent) (([],0),[]) (rootPrefixInitial power exponent (root.coeff 0)) cap ticks allowed
  exact exactFold.trans (congrArg (cap, ·) (prefixTicks_correct basis root power positive live powerEq ticks))

/-- Include the complete framed list and the retained power and divisor
in the cap, even when some recovered coefficients vanish. -/
def rootPrefixEncodedCap (power : List K) (divisor : K) (count coefficientBits : ℕ) : ℕ :=
  let E := numberFieldEncoding basis
  2 * (((E.list.prod E).encode (power,divisor)).length) + count * (2 * coefficientBits + 3) + 4

/-- The root prefix coefficients have linearly bounded encoded size. -/
theorem rootPrefixCoefficients_size_le (root : Polynomial K) (n coefficientBits : ℕ)
    (bound : ∀ i ≤ n, ((numberFieldEncoding basis).encode (root.coeff i)).length ≤ coefficientBits) :
    ((numberFieldEncoding basis).list.encode (rootPrefixCoefficients root n)).length ≤
      (n+1)*(2*coefficientBits+3)+3 := by
  let E := numberFieldEncoding basis
  have head := SymPlGH.Statement.encodeNat_length_le_self_add_one (n+1)
  have values : (((rootPrefixCoefficients root n).map E.encode).map List.length).sum ≤ (n+1)*coefficientBits := by
    rw [rootPrefixCoefficients, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    change (∑ i : Fin (n+1), (E.encode (root.coeff i.val)).length) ≤ _
    calc
      _ ≤ ∑ _ : Fin (n+1), coefficientBits := Finset.sum_le_sum fun i _ => bound _ (Nat.le_of_lt_succ i.isLt)
      _ = _ := by simp
  simp only [PlanarHom.Complexity.BitEncoding.list, List.length_append, PlanarHom.Complexity.BitEncoding.frame_length,
    PlanarHom.Complexity.BitEncoding.frames_length, List.length_map, rootPrefixCoefficients_length]
  have header : (PlanarHom.Complexity.BitEncoding.nat.encode (n+1)).length ≤ n+2 := by
    simpa only [PlanarHom.Complexity.BitEncoding.nat, SymPlGH.Statement.encodeNat_length] using head
  change 2 * (PlanarHom.Complexity.BitEncoding.nat.encode (n+1)).length + 1 +
    (2 * (((rootPrefixCoefficients root n).map E.encode).map List.length).sum + (n+1)) ≤ _
  rw [show (n+1)*(2*coefficientBits+3)+3 = 2*((n+1)*coefficientBits)+3*(n+1)+3 by ring]
  omega

/-- A uniform bound on the canonical coefficient codes suffices for
the honest prefixes to fit the cap. -/
theorem rootPrefixCappedProgram_exact_of_coefficientBits [CharZero K] (root : Polynomial K) (power : List K)
    {exponent : ℕ} (positive : 0 < exponent) (live : root.coeff 0 ≠ 0) (powerEq : polynomial power = root^exponent)
    (ticks : List Unit) (coefficientBits : ℕ)
    (bound : ∀ i ≤ ticks.length, ((numberFieldEncoding basis).encode (root.coeff i)).length ≤ coefficientBits) :
    let divisor := (exponent : K) * root.coeff 0^(exponent-1)
    let cap := rootPrefixEncodedCap basis power divisor (ticks.length+1) coefficientBits
    (rootPrefixCappedProgram basis exponent).run ((cap, rootPrefixInitial power exponent (root.coeff 0)), ticks) =
      (cap, ((power, divisor), rootPrefixCoefficients root ticks.length)) := by
  intro divisor cap
  apply rootPrefixCappedProgram_exact basis root power positive live powerEq cap ticks
  intro n inside
  have len := rootPrefixCoefficients_size_le basis root n coefficientBits (fun i hi => bound i (hi.trans inside))
  have budget : (n+1)*(2*coefficientBits+3) ≤ (ticks.length+1)*(2*coefficientBits+3) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ inside)
  change ((rootPrefixInputEncoding basis).encode ((power,divisor), rootPrefixCoefficients root n)).length ≤ cap
  simp only [rootPrefixInputEncoding, PlanarHom.Complexity.BitEncoding.prod_length, rootPrefixEncodedCap, cap]
  omega

/-- Read the recovered value at one by summing the ascending coefficients. -/
def rootPrefixValueProgram (exponent : ℕ) :
    Program ((ℕ × PrefixState K) × List Unit) K
      (inputEncoding (cappedThreadStateEncoding (stateBits basis)) unitBitEncoding)
      (numberFieldEncoding basis).toFinEncoding :=
  let E := numberFieldEncoding basis
  let coefficients := Program.ofPolytime (stateBits basis) E.list.toFinEncoding
    (fun state => state.2) (fp_snd (E.list.prod E) E.list)
  let sum := Program.ofPolytime E.list.toFinEncoding E.toFinEncoding List.sum
    (MaterializedFieldListMachines.fp_sum basis)
  sum.comp (coefficients.comp ((projectSecond unaryNatBitEncoding (stateBits basis)).comp
    (rootPrefixCappedProgram basis exponent)))

omit [Algebra ℚ K] in
private theorem eval_one_polynomial (coefficients : List K) :
    (polynomial coefficients).eval 1 = coefficients.sum := by
  induction coefficients with
  | nil => simp [polynomial]
  | cons c rest ih => simp [polynomial, ih]

/-- If `power` lists the coefficients of the `exponent`-th power of a polynomial with nonzero
    constant coefficient and degree at most the tick count, the root prefix program returns the
    value of that polynomial at 1. -/
theorem rootPrefixValueProgram_exact [CharZero K] (root : Polynomial K) (power : List K)
    {exponent : ℕ} (positive : 0 < exponent) (live : root.coeff 0 ≠ 0) (powerEq : polynomial power = root^exponent)
    (ticks : List Unit) (degree : root.natDegree ≤ ticks.length) (coefficientBits : ℕ)
    (bound : ∀ i ≤ ticks.length, ((numberFieldEncoding basis).encode (root.coeff i)).length ≤ coefficientBits) :
    let divisor := (exponent : K) * root.coeff 0^(exponent-1)
    let cap := rootPrefixEncodedCap basis power divisor (ticks.length+1) coefficientBits
    (rootPrefixValueProgram basis exponent).run ((cap, rootPrefixInitial power exponent (root.coeff 0)), ticks) =
      root.eval 1 := by
  intro divisor cap
  have recovered := rootPrefixCappedProgram_exact_of_coefficientBits basis root power positive live powerEq
    ticks coefficientBits bound
  change ((rootPrefixCappedProgram basis exponent).run
    ((cap, rootPrefixInitial power exponent (root.coeff 0)), ticks)).2.2.sum = root.eval 1
  rw [recovered]
  change (rootPrefixCoefficients root ticks.length).sum = root.eval 1
  rw [← eval_one_polynomial, rootPrefixCoefficients_polynomial root exponent ticks.length positive live,
    recoverPowerPrefix_eq root positive live degree]

end SymPlGH.SheetSelector
