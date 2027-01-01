module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentEntryHeight
public import SymPlGH.Problem.Record.RecordFixedTreeHeight
public import SymPlGH.Problem.Record.RecordEntryProgram

/-!
# Common coordinate bounds for record marginals

The terms of a suffix sum use a common denominator, so summing
over the suffix scales only the numerator bound. Fixed record
trees supply such a denominator for every completion, including
after a fixed linear root evaluation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement
open scoped BigOperators

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)
variable (arity : Context → ℕ)

local notation "P" => F.toMatrixValuePresentation d

/-- A paid support witness already pays for the variable-count
markers in the original context. -/
theorem recordArity_poly_of_supportProgram
    (witness : Program Context (List Unit × List (List (Fin d))) contextBits (physicalTypeSearchSourceEncoding d))
    (sounds : ∀ source, IsRecordSupportSource F contextBits entry arity (source, witness.run source)) :
    PolynomiallyBoundedBy arity contextBits.size := by
  obtain ⟨constant, exponent, size⟩ := witness.outputSize
  refine ⟨constant, exponent, ?_⟩
  intro source
  have markers := length_le_listBitEncodingSize unitBitEncoding (witness.run source).1
  have count := (sounds source).arity
  change (witness.run source).1.length = arity source at count
  have whole := size source
  dsimp only at whole
  simp only [physicalTypeSearchSourceEncoding, prodBitEncoding_size] at whole
  omega

/-- Shared denominator and numerator powers in the entry family
suffice for one uniform encoded size bound on all its marginals. -/
theorem recordMarginalBitHeight_of_sharedPowers
    (denScale denBase numScale numBase : ℕ)
    (denScalePos : 0 < denScale) (denBasePos : 0 < denBase)
    (cost : Context → ℕ)
    (arityPoly : PolynomiallyBoundedBy arity contextBits.size)
    (costPoly : PolynomiallyBoundedBy cost contextBits.size)
    (entries : ∀ source pre, pre.length = arity source →
      (P).CoordinateBound (denBase ^ cost source * denScale) (numBase ^ cost source * numScale)
        (entry.run (source, pre))) :
    ∃ constant exponent : ℕ, RecordMarginalBitHeight F contextBits entry arity constant exponent := by
  let scalarBits (source : Context) :=
    arity source * Nat.size d + cost source * (Nat.size denBase + Nat.size numBase) +
      (Nat.size denScale + Nat.size numScale + 4)
  let fieldBudget (source : Context) := 2 * ((P).dimension * (3 * scalarBits source + 4) + 1)
  have bounded : PolynomiallyBoundedBy fieldBudget contextBits.size := by
    unfold fieldBudget scalarBits
    repeat' (first
      | exact arityPoly
      | exact costPoly
      | exact PolynomiallyBoundedBy.const _
      | apply PolynomiallyBoundedBy.add
      | apply PolynomiallyBoundedBy.mul)
  obtain ⟨constant, exponent, budget⟩ := bounded
  refine ⟨constant, exponent, ?_⟩
  intro source suffix pre aligned
  let weight (tail : Fin suffix → Fin d) : (P).K :=
    entry.run (source, pre ++ List.ofFn tail)
  let denom := denBase ^ cost source * denScale
  let numer := numBase ^ cost source * numScale
  have denomPositive : 0 < denom := Nat.mul_pos (pow_pos denBasePos _) denScalePos
  have terms : ∀ tail ∈ (Finset.univ : Finset (Fin suffix → Fin d)),
      (P).CoordinateBound denom numer (weight tail) := by
    intro tail _
    apply entries source (pre ++ List.ofFn tail)
    simpa only [List.length_append, List.length_ofFn] using aligned
  have sum := Presentation.CoordinateBound.finset_sum P Finset.univ weight denom numer denomPositive terms
  have height : (P).CoordinateBound denom (d ^ suffix * numer) (∑ tail, weight tail) := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using sum
  have output := (P).fieldSize_le_of_coordinateBound height
  have den := natBitEncoding_size_mul_le (denBase ^ cost source) denScale
  have num := natBitEncoding_size_mul_le (numBase ^ cost source) numScale
  have combine := natBitEncoding_size_mul_le (d ^ suffix) numer
  simp only [natBitEncoding_size_eq_natSize] at den num combine
  have lengthBound : Nat.size (d ^ suffix * numer) + Nat.size denom + 1 ≤ scalarBits source := by
    have p₁ := natSize_pow_le d suffix
    have p₂ := natSize_pow_le denBase (cost source)
    have p₃ := natSize_pow_le numBase (cost source)
    have suffixBound : suffix ≤ arity source := by omega
    have hmul := Nat.mul_le_mul_right (Nat.size d) suffixBound
    simp only [denom, numer] at *
    unfold scalarBits
    rw [Nat.mul_add]
    omega
  have sourceBound : (P).bitEncoding.size (∑ tail, weight tail) ≤ fieldBudget source := by
    exact output.trans (by unfold fieldBudget; gcongr)
  have value :
      (suffixMarginal (fun a => entry.run (source, a)) suffix pre : (P).K) =
        ∑ tail, weight tail :=
    suffixMarginal_eq_assignmentSum (fun a => entry.run (source, a)) suffix pre
  exact (congrArg (P).bitEncoding.size value).le.trans (sourceBound.trans (budget source))

end SymPlGH.Problem.CaiChen

namespace SymPlGH.Record.FixedRecordTables

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement
open SymPlGH.Problem.CaiChen
open scoped BigOperators

variable {d width : ℕ}
variable {Local Leaf Unary Binary : Type} [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (F : ExactFieldPresentation)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)

/-- The coefficients of the fixed root. -/
def fixedRootCoefficients : Finset F.K := by
  classical
  exact Finset.univ.image (fun i : Fin width => root (Pi.single i 1))

local notation "P" => F.toMatrixValuePresentation d
local notation "C" => fixedRootCoefficients F root

end SymPlGH.Record.FixedRecordTables
