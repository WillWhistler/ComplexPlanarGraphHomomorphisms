module

public import SymPlGH.Statement.CoordinateBoundArithmetic
public import SymPlGH.Statement.CoordinateVariableProductSize
public import SymPlGH.Complexity.Structured.FinitePiPermutation

/-!
# Height bounds for exact record contractions

A binary contraction shares a denominator across all its coefficient terms.
After multiplication and summation, its denominator exponent is the sum of
the children's exponents plus one. Its canonical vector word has length
linear in that exponent at fixed presentation and width.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

/-- The extra factor can incorporate a common denominator for all leaf tables. -/
def contractionDenominator (coefficients : Finset P.K) (extra : ℕ) : ℕ :=
  commonDenominator P.structureValues * commonDenominator (P.heightValues coefficients) * extra

/-- The numerator factor for one finite contraction sum at the common denominator. -/
def contractionNumeratorFactor (coefficients : Finset P.K) (extra terms : ℕ) : ℕ :=
  terms * P.dimension ^ 3 * commonNumeratorBound P.structureValues *
    commonNumeratorBound (P.heightValues coefficients) * extra

/-- All entries of fixed leaf tables can use the same initial denominator.
`leafCoordinates` contains their rational coordinates in the chosen basis. -/
theorem coordinateBound_contractionLeaf (coefficients : Finset P.K)
    (leafCoordinates : Finset ℚ) (B : ℕ) (x : P.K)
    (leaf : ∀ i, P.coordinates x i ∈ leafCoordinates)
    (budget : commonNumeratorBound leafCoordinates *
      (commonDenominator P.structureValues * commonDenominator (P.heightValues coefficients)) ≤ B) :
    P.CoordinateBound (contractionDenominator P coefficients (commonDenominator leafCoordinates)) B x := by
  have bound : P.CoordinateBound (commonDenominator leafCoordinates) (commonNumeratorBound leafCoordinates) x := by
    refine ⟨commonDenominator_pos _, fun i => ⟨commonNumerator leafCoordinates (P.coordinates x i), ?_, ?_⟩⟩
    · exact (commonNumerator_eq leafCoordinates (leaf i)).symm
    · exact commonNumerator_natAbs_le leafCoordinates (leaf i)
  have enlarged := bound.scale_denominator P
    (commonDenominator P.structureValues * commonDenominator (P.heightValues coefficients))
    (Nat.mul_pos (commonDenominator_pos _) (commonDenominator_pos _))
  simpa only [contractionDenominator, Nat.mul_comm (commonDenominator leafCoordinates)] using
    enlarged.mono_numerator P budget

/-- Each entry of the binary contraction is a fixed sum of scalar
coefficients times products of child entries. With a uniform power bound on
each child, the exponents add and the local contraction costs one unit. -/
theorem coordinateBound_contraction {Term : Type} (terms : Finset Term)
    (left right coefficient : Term → P.K) (coefficients : Finset P.K)
    (extra B nl nr : ℕ) (extraPositive : 0 < extra)
    (coefficientMem : ∀ t ∈ terms, coefficient t ∈ coefficients)
    (budget : contractionNumeratorFactor P coefficients extra terms.card ≤ B)
    (leftBound : ∀ t ∈ terms, P.CoordinateBound (contractionDenominator P coefficients extra ^ nl)
      (B ^ nl) (left t))
    (rightBound : ∀ t ∈ terms, P.CoordinateBound (contractionDenominator P coefficients extra ^ nr)
      (B ^ nr) (right t)) :
    P.CoordinateBound (contractionDenominator P coefficients extra ^ (nl + nr + 1))
      (B ^ (nl + nr + 1)) (∑ t ∈ terms, coefficient t * (left t * right t)) := by
  let D := contractionDenominator P coefficients extra
  let denominator := D ^ nl * D ^ nr * commonDenominator P.structureValues *
    commonDenominator (P.heightValues coefficients) * extra
  let numerator := P.dimension * (P.dimension * P.dimension * B ^ nl * B ^ nr *
    commonNumeratorBound P.structureValues) * commonNumeratorBound (P.heightValues coefficients) * extra
  have exactDenominator : denominator = D ^ (nl + nr + 1) := by
    simp only [denominator, pow_succ, pow_add]
    unfold D contractionDenominator
    ac_rfl
  have positive : 0 < denominator := by
    rw [exactDenominator]
    exact pow_pos (Nat.mul_pos (Nat.mul_pos (commonDenominator_pos _) (commonDenominator_pos _)) extraPositive) _
  have termBound (t : Term) (ht : t ∈ terms) :
      P.CoordinateBound denominator numerator (coefficient t * (left t * right t)) :=
    (((leftBound t ht).mul P (rightBound t ht)).mul_left P coefficients (coefficientMem t ht)).scale_denominator
      P extra extraPositive
  have sumBound := Presentation.CoordinateBound.finset_sum P terms
    (fun t => coefficient t * (left t * right t)) denominator numerator positive termBound
  rw [exactDenominator] at sumBound
  apply sumBound.mono_numerator P
  calc
    terms.card * numerator = (B ^ nl * B ^ nr) * contractionNumeratorFactor P coefficients extra terms.card := by
      unfold numerator contractionNumeratorFactor
      ring
    _ ≤ (B ^ nl * B ^ nr) * B := Nat.mul_le_mul_left _ budget
    _ = B ^ (nl + nr + 1) := by rw [pow_succ, pow_add]

/-- An affine bit bound for a full message with a shared power bound on every entry. -/
theorem messageSize_le_of_coordinatePowers {width : ℕ} (word : Fin width → P.K)
    (D B exponent : ℕ) (entries : ∀ i, P.CoordinateBound (D ^ exponent) (B ^ exponent) (word i)) :
    (homogeneousFinitePiEncoding P.bitEncoding width).size word ≤
      2 * (width *
        (2 * (P.dimension * (3 * (exponent * (Nat.size D + Nat.size B) + 3) + 4) + 1) + 1) + 1) := by
  apply finitePiBitEncoding_size_le
  intro i
  apply (P.fieldSize_le_of_coordinateBound (entries i)).trans
  have den := natSize_pow_le D exponent
  have num := natSize_pow_le B exponent
  have together : Nat.size (B ^ exponent) + Nat.size (D ^ exponent) + 1 ≤
      exponent * (Nat.size D + Nat.size B) + 3 := by
    rw [Nat.mul_add]
    omega
  gcongr

end SymPlGH.Record
