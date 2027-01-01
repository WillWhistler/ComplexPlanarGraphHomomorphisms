module

public import SymPlGH.Problem.DeterminantFieldOutputSize
public import SymPlGH.Statement.CoordinateWeightHeightSize

/-!
# Input-dependent determinant factor heights

The determinant's common rational denominator is formed from the two
signs and the actual matrix entries. Its binary size is bounded using
the fixed presentation's coordinate multiplication table.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- There are at most `2 + n ^ 2` determinant factors. -/
theorem presentationDeterminantFactors_card_le
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    (presentationDeterminantFactors P n M).card ≤ 2 + n ^ 2 := by
  classical
  let entries : Finset P.K :=
    (Finset.univ : Finset (Fin n × Fin n)).image
      (fun pair => M pair.1 pair.2)
  have hfirst := Finset.card_insert_le (-1 : P.K) entries
  have hsecond := Finset.card_insert_le (1 : P.K) (insert (-1) entries)
  have himage := Finset.card_image_le
    (s := (Finset.univ : Finset (Fin n × Fin n)))
    (f := fun pair => M pair.1 pair.2)
  have hcard : (Finset.univ : Finset (Fin n × Fin n)).card =
      n ^ 2 := by simp [pow_two]
  change entries.card ≤
    (Finset.univ : Finset (Fin n × Fin n)).card at himage
  rw [hcard] at himage
  change (insert (1 : P.K) (insert (-1) entries)).card ≤ _
  omega

/-- Maximum coordinate height among the signed determinant factors. -/
noncomputable def presentationDeterminantFactorCoordinateHeight
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) : ℕ :=
  max (P.coordinateHeight (P.coordinates (1 : P.K)))
    (max (P.coordinateHeight (P.coordinates (-1 : P.K)))
      ((Finset.univ : Finset (Fin n × Fin n)).sup
        (fun ij => P.coordinateHeight (P.coordinates (M ij.1 ij.2)))))

/-- Each determinant factor has bounded coordinate height. -/
theorem presentationDeterminantFactor_coordinateHeight_le
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K)
    {a : P.K} (ha : a ∈ presentationDeterminantFactors P n M) :
    P.coordinateHeight (P.coordinates a) ≤
      presentationDeterminantFactorCoordinateHeight P n M := by
  classical
  simp only [presentationDeterminantFactors, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and] at ha
  rcases ha with rfl | rfl | ⟨ij, hij⟩
  · exact Nat.le_max_left _ _
  · exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  · subst a
    have h := Finset.le_sup
      (f := fun ij : Fin n × Fin n =>
        P.coordinateHeight (P.coordinates (M ij.1 ij.2)))
      (Finset.mem_univ ij)
    exact h.trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

/-- Largest encoded field entry; the complete matrix word controls it. -/
noncomputable def presentationDeterminantMatrixInputSize
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin n)).sup
    (fun ij => P.bitEncoding.size (M ij.1 ij.2))

/-- The size bound on the sign factors of a determinant over the presented field. -/
noncomputable def presentationDeterminantSignHeightSize
    {d : ℕ} (P : Presentation d) : ℕ :=
  max (Nat.size (P.coordinateHeight (P.coordinates (1 : P.K))))
    (Nat.size (P.coordinateHeight (P.coordinates (-1 : P.K))))

/-- The factor coordinate height has bounded size. -/
theorem presentationDeterminant_factorCoordinateHeight_size_le
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    Nat.size (presentationDeterminantFactorCoordinateHeight P n M) ≤
      presentationDeterminantSignHeightSize P +
        presentationDeterminantMatrixInputSize P n M + 2 := by
  let s : Finset (Fin n × Fin n) := Finset.univ
  let h (ij : Fin n × Fin n) :=
    P.coordinateHeight (P.coordinates (M ij.1 ij.2))
  let S := presentationDeterminantMatrixInputSize P n M
  have hentry (ij : Fin n × Fin n) (hij : ij ∈ s) :
      Nat.size (h ij) ≤ S + 2 := by
    have hsize := P.coordinateHeight_size_le_fieldSize (M ij.1 ij.2)
    have hsup := Finset.le_sup
      (f := fun pair : Fin n × Fin n =>
        P.bitEncoding.size (M pair.1 pair.2)) hij
    dsimp [h, S, presentationDeterminantMatrixInputSize, s] at *
    omega
  have hmax := Statement.size_finset_sup_le s h (S + 2) hentry
  change Nat.size (max
    (P.coordinateHeight (P.coordinates (1 : P.K)))
    (max (P.coordinateHeight (P.coordinates (-1 : P.K)))
      (s.sup h))) ≤ _
  rw [Statement.size_max, Statement.size_max]
  dsimp [presentationDeterminantSignHeightSize]
  omega

/-- Binary size of the rational coefficient-height bound is polynomial
in the largest encoded matrix entry and fixed presentation constants. -/
noncomputable def presentationDeterminantCoefficientSizeBudget
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) : ℕ :=
  let A := presentationDeterminantSignHeightSize P +
    presentationDeterminantMatrixInputSize P n M + 2
  2 + Nat.size (P.coordinateHeight (P.coordinates (1 : P.K))) +
    P.dimension * (P.dimension *
      (A + Nat.size P.matrixBasisHeight +
        Nat.size P.structureHeight + 5) + 4)

/-- The coefficient height has bounded size. -/
theorem presentationDeterminant_coefficientHeight_size_le
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    Nat.size (P.weightCoefficientHeight
      (presentationDeterminantFactorCoordinateHeight P n M)) ≤
      presentationDeterminantCoefficientSizeBudget P n M := by
  exact P.weightCoefficientHeight_size_le _ _
    (presentationDeterminant_factorCoordinateHeight_size_le P n M)

/-- The common denominator has bounded size. -/
theorem presentationDeterminant_denominator_size_le
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    Nat.size (commonDenominator
      (P.heightValues (presentationDeterminantFactors P n M))) ≤
      1 + (1 + (2 + n ^ 2) * P.dimension ^ 2 + P.dimension) *
        Nat.size (P.weightCoefficientHeight
          (presentationDeterminantFactorCoordinateHeight P n M)) := by
  let factors := presentationDeterminantFactors P n M
  let S := Nat.size (P.weightCoefficientHeight
    (presentationDeterminantFactorCoordinateHeight P n M))
  have hbase := P.heightValues_denominator_size_le factors
    (presentationDeterminantFactorCoordinateHeight P n M)
    (by intro a ha
        exact presentationDeterminantFactor_coordinateHeight_le P n M ha)
  have hcard := presentationDeterminantFactors_card_le P n M
  change factors.card ≤ 2 + n ^ 2 at hcard
  have hcardMul := Nat.mul_le_mul_right (P.dimension ^ 2) hcard
  have htotal :
      1 + factors.card * P.dimension ^ 2 + P.dimension ≤
        1 + (2 + n ^ 2) * P.dimension ^ 2 + P.dimension := by
    omega
  have htotalMul := Nat.mul_le_mul_right S htotal
  dsimp [factors, S] at *
  omega

/-- The common numerator bound has bounded size. -/
theorem presentationDeterminant_numeratorBound_size_le
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    Nat.size (commonNumeratorBound
      (P.heightValues (presentationDeterminantFactors P n M))) ≤
      3 + ((1 + (2 + n ^ 2) * P.dimension ^ 2 +
        P.dimension) + 1) *
        Nat.size (P.weightCoefficientHeight
          (presentationDeterminantFactorCoordinateHeight P n M)) := by
  let factors := presentationDeterminantFactors P n M
  let S := Nat.size (P.weightCoefficientHeight
    (presentationDeterminantFactorCoordinateHeight P n M))
  have hbase := P.heightValues_numeratorBound_size_le factors
    (presentationDeterminantFactorCoordinateHeight P n M)
    (by intro a ha
        exact presentationDeterminantFactor_coordinateHeight_le P n M ha)
  have hcard := presentationDeterminantFactors_card_le P n M
  change factors.card ≤ 2 + n ^ 2 at hcard
  have hcardMul := Nat.mul_le_mul_right (P.dimension ^ 2) hcard
  have htotal :
      (1 + factors.card * P.dimension ^ 2 + P.dimension) + 1 ≤
        (1 + (2 + n ^ 2) * P.dimension ^ 2 + P.dimension) + 1 := by
    omega
  have htotalMul := Nat.mul_le_mul_right S htotal
  dsimp [factors, S] at *
  omega

/-- A polynomial-shaped bound in matrix dimension and largest encoded
entry. The field presentation is fixed before the matrix varies. -/
noncomputable def presentationDeterminantInputOutputBudget
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) : ℕ :=
  let N := 1 + (2 + n ^ 2) * P.dimension ^ 2 + P.dimension
  let T := presentationDeterminantCoefficientSizeBudget P n M
  let numSize := 3 + (N + 1) * T
  let denSize := 1 + N * T
  2 + P.dimension * (5 + 2 *
    (n * Nat.size n + numSize +
      (n + 1) * (Nat.size P.dimension + numSize) +
      (n + 2) * denSize + 8))

/-- The output budget of an `n × n` determinant with entries of a given size. -/
noncomputable def presentationDeterminantOutputBudgetBySize
    {d : ℕ} (P : Presentation d) (n entrySize : ℕ) : ℕ :=
  let A := presentationDeterminantSignHeightSize P + entrySize + 2
  let T := 2 + Nat.size
      (P.coordinateHeight (P.coordinates (1 : P.K))) +
    P.dimension * (P.dimension *
      (A + Nat.size P.matrixBasisHeight +
        Nat.size P.structureHeight + 5) + 4)
  let N := 1 + (2 + n ^ 2) * P.dimension ^ 2 + P.dimension
  let numSize := 3 + (N + 1) * T
  let denSize := 1 + N * T
  2 + P.dimension * (5 + 2 *
    (n * Nat.size n + numSize +
      (n + 1) * (Nat.size P.dimension + numSize) +
      (n + 2) * denSize + 8))

/-- The determinant input-output budget is the output budget by size at the matrix input size. -/
theorem presentationDeterminantInputOutputBudget_eq_bySize
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    presentationDeterminantInputOutputBudget P n M =
      presentationDeterminantOutputBudgetBySize P n
        (presentationDeterminantMatrixInputSize P n M) := by
  rfl

/-- The determinant output budget is monotone. -/
theorem presentationDeterminantOutputBudgetBySize_mono
    {d : ℕ} (P : Presentation d)
    {n k entrySize largerEntrySize : ℕ}
    (hn : n ≤ k) (hentry : entrySize ≤ largerEntrySize) :
    presentationDeterminantOutputBudgetBySize P n entrySize ≤
      presentationDeterminantOutputBudgetBySize P k largerEntrySize := by
  dsimp only [presentationDeterminantOutputBudgetBySize]
  gcongr
  exact Nat.size_le_size hn

/-- The encoded determinant is bounded by the input budget. -/
theorem encodeValue_determinant_length_le_inputBudget
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K) :
    (encodeValue P M.det).length ≤
      presentationDeterminantInputOutputBudget P n M := by
  let values := P.heightValues (presentationDeterminantFactors P n M)
  let B := commonNumeratorBound values
  let D := commonDenominator values
  let N := 1 + (2 + n ^ 2) * P.dimension ^ 2 + P.dimension
  let S := Nat.size (P.weightCoefficientHeight
    (presentationDeterminantFactorCoordinateHeight P n M))
  let T := presentationDeterminantCoefficientSizeBudget P n M
  let numSize := 3 + (N + 1) * T
  let denSize := 1 + N * T
  have hS : S ≤ T :=
    presentationDeterminant_coefficientHeight_size_le P n M
  have hB0 : Nat.size B ≤ 3 + (N + 1) * S := by
    simpa only [B, N, S, values] using
      presentationDeterminant_numeratorBound_size_le P n M
  have hD0 : Nat.size D ≤ 1 + N * S := by
    simpa only [D, N, S, values] using
      presentationDeterminant_denominator_size_le P n M
  have hSmulB := Nat.mul_le_mul_left (N + 1) hS
  have hSmulD := Nat.mul_le_mul_left N hS
  have hB : Nat.size B ≤ numSize := by dsimp [numSize]; omega
  have hD : Nat.size D ≤ denSize := by dsimp [denSize]; omega
  let A := n.factorial * (B * (P.dimension * B) ^ (n + 1))
  let C := D ^ (n + 2)
  have hA : Nat.size A ≤
      n * Nat.size n + Nat.size B +
        (n + 1) * (Nat.size P.dimension + Nat.size B) + 4 := by
    have hfact := size_factorial_le n
    have houter := natBitEncoding_size_mul_le
      n.factorial (B * (P.dimension * B) ^ (n + 1))
    have hinner := natBitEncoding_size_mul_le B
      ((P.dimension * B) ^ (n + 1))
    have hbase := natBitEncoding_size_mul_le P.dimension B
    have hpow := natSize_pow_le (P.dimension * B) (n + 1)
    have hbaseMul := Nat.mul_le_mul_left (n + 1) hbase
    simp only [natBitEncoding_size_eq_natSize] at houter hinner hbase
    simp only [natBitEncoding_size_eq_natSize] at hbaseMul
    change Nat.size (n.factorial *
      (B * (P.dimension * B) ^ (n + 1))) ≤ _
    omega
  have hC : Nat.size C ≤ (n + 2) * Nat.size D + 1 :=
    natSize_pow_le D (n + 2)
  have hBmul := Nat.mul_le_mul_left (n + 1)
    (Nat.add_le_add_left hB (Nat.size P.dimension))
  have hDmul := Nat.mul_le_mul_left (n + 2) hD
  have hmax : Nat.size (max A C) ≤
      n * Nat.size n + numSize +
        (n + 1) * (Nat.size P.dimension + numSize) +
        (n + 2) * denSize + 8 := by
    by_cases hAC : A ≤ C
    · rw [max_eq_right hAC]
      omega
    · have hCA : C ≤ A := by omega
      rw [max_eq_left hCA]
      omega
  have hvalue := encodeValue_determinant_length_le P M
  change (encodeValue P M.det).length ≤
    2 + P.dimension * (5 + 2 * Nat.size (max A C)) at hvalue
  change (encodeValue P M.det).length ≤
    2 + P.dimension * (5 + 2 *
      (n * Nat.size n + numSize +
        (n + 1) * (Nat.size P.dimension + numSize) +
        (n + 2) * denSize + 8))
  exact hvalue.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left P.dimension (by omega)) 2)

end SymPlGH.Problem
