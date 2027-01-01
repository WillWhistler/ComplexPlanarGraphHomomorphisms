module

public import SymPlGH.Statement.CoordinateVariableProductSize
public import SymPlGH.Statement.CoordinateInputHeightSize

/-!
# Bit size of rational coefficients from a variable weight family

The rational coordinate matrix for multiplication by a weight is a
fixed-dimensional bilinear formula. This file bounds all those matrix
coefficients, and their shared denominator, in terms of the coordinate
heights of a finite family of field weights.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical

/-- A fixed height bound for all basis vectors of one presentation. -/
noncomputable def Presentation.matrixBasisHeight {d : ℕ}
    (P : Presentation d) : ℕ :=
  1 + (Finset.univ : Finset (Fin P.dimension)).sup
    (fun j => P.coordinateHeight (P.coordinates (P.basisVector j)))

/-- Basis vectors have coordinate height at most the matrix basis height. -/
theorem Presentation.basisVector_coordinateHeight_le_matrixBasisHeight
    {d : ℕ} (P : Presentation d) (j : Fin P.dimension) :
    P.coordinateHeight (P.coordinates (P.basisVector j)) ≤
      P.matrixBasisHeight := by
  unfold Presentation.matrixBasisHeight
  have h := Finset.le_sup
    (f := fun k : Fin P.dimension =>
      P.coordinateHeight (P.coordinates (P.basisVector k)))
    (Finset.mem_univ j)
  omega

/-- A height bound for every rational constant used when multiplying by
members of `weights`. `bound` controls each weight's coordinate height. -/
noncomputable def Presentation.weightCoefficientHeight
    {d : ℕ} (P : Presentation d) (bound : ℕ) : ℕ :=
  max 1 (max (P.coordinateHeight (P.coordinates (1 : P.K)))
    ((2 * (2 * (bound * P.matrixBasisHeight * P.structureHeight)) ^
      P.dimension) ^ P.dimension))

/-- Height values of bounded weights have bounded height. -/
theorem Presentation.ratHeight_heightValue_le
    {d : ℕ} (P : Presentation d)
    (weights : Finset P.K) (bound : ℕ)
    (hbound : ∀ a ∈ weights,
      P.coordinateHeight (P.coordinates a) ≤ bound)
    {q : ℚ} (hq : q ∈ P.heightValues weights) :
    ratHeight q ≤ P.weightCoefficientHeight bound := by
  classical
  unfold Presentation.heightValues at hq
  rw [Finset.mem_insert, Finset.mem_union] at hq
  rcases hq with rfl | hcoeff | hone
  · simp [ratHeight, Presentation.weightCoefficientHeight]
  · obtain ⟨⟨⟨a, ha⟩, i, j⟩, _, rfl⟩ := Finset.mem_image.mp hcoeff
    have hmul := P.ratHeight_coordinateMul_le
      (P.coordinates a) (P.coordinates (P.basisVector j)) i
    rw [← P.coordinates_mul_eq_coordinateMul] at hmul
    have hb := P.basisVector_coordinateHeight_le_matrixBasisHeight j
    have hproduct :
        P.coordinateHeight (P.coordinates a) *
          P.coordinateHeight (P.coordinates (P.basisVector j)) *
          P.structureHeight ≤
        bound * P.matrixBasisHeight * P.structureHeight := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (hbound a ha) hb)
        (le_refl _)
    have hpower := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hproduct)
          P.dimension))
      P.dimension
    exact hmul.trans (hpower.trans
      ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hone
    exact (P.ratHeight_le_coordinateHeight (P.coordinates 1) i).trans
      ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))

/-- The rational coefficient height itself has a binary length linear in
the binary length of the variable weight bound; the presentation factors
are constants. -/
theorem Presentation.weightCoefficientHeight_size_le
    {d : ℕ} (P : Presentation d)
    (bound boundSize : ℕ) (hbound : Nat.size bound ≤ boundSize) :
    Nat.size (P.weightCoefficientHeight bound) ≤
      2 + Nat.size (P.coordinateHeight (P.coordinates (1 : P.K))) +
        P.dimension * (P.dimension *
          (boundSize + Nat.size P.matrixBasisHeight +
            Nat.size P.structureHeight + 5) + 4) := by
  let B := P.matrixBasisHeight
  let R := P.structureHeight
  let Q := bound * B * R
  let n := P.dimension
  have hmulFB := natBitEncoding_size_mul_le bound B
  have hmulQ := natBitEncoding_size_mul_le (bound * B) R
  simp only [natBitEncoding_size_eq_natSize] at hmulFB hmulQ
  have hQ : Nat.size Q ≤ boundSize + Nat.size B + Nat.size R + 2 := by
    dsimp [Q]
    omega
  have hinnerMul := natBitEncoding_size_mul_le 2 Q
  simp only [natBitEncoding_size_eq_natSize] at hinnerMul
  have hsize2 : Nat.size 2 = 2 := by decide
  rw [hsize2] at hinnerMul
  have hinnerSize : Nat.size (2 * Q) ≤
      boundSize + Nat.size B + Nat.size R + 5 := by omega
  have hinnerPow := natSize_pow_le (2 * Q) n
  have hinnerPowMul := Nat.mul_le_mul_left n hinnerSize
  have hinnerPowSize : Nat.size ((2 * Q) ^ n) ≤
      n * (boundSize + Nat.size B + Nat.size R + 5) + 1 := by omega
  have houterMul := natBitEncoding_size_mul_le 2 ((2 * Q) ^ n)
  simp only [natBitEncoding_size_eq_natSize] at houterMul
  rw [hsize2] at houterMul
  have houterSize : Nat.size (2 * (2 * Q) ^ n) ≤
      n * (boundSize + Nat.size B + Nat.size R + 5) + 4 := by omega
  have houterPow := natSize_pow_le (2 * (2 * Q) ^ n) n
  have houterPowMul := Nat.mul_le_mul_left n houterSize
  have hpow : Nat.size ((2 * (2 * Q) ^ n) ^ n) ≤
      n * (n * (boundSize + Nat.size B + Nat.size R + 5) + 4) + 1 := by
    omega
  change Nat.size (max 1
    (max (P.coordinateHeight (P.coordinates (1 : P.K)))
      ((2 * (2 * Q) ^ n) ^ n))) ≤ _
  rw [size_max, size_max]
  have hsize1 : Nat.size 1 = 1 := by decide
  rw [hsize1]
  change max 1
    (max (Nat.size (P.coordinateHeight (P.coordinates (1 : P.K))))
      (Nat.size ((2 * (2 * Q) ^ n) ^ n))) ≤
    2 + Nat.size (P.coordinateHeight (P.coordinates (1 : P.K))) +
      n * (n * (boundSize + Nat.size B + Nat.size R + 5) + 4)
  omega

/-- Each field weight contributes at most one rational coefficient per
ordered pair of basis coordinates. -/
theorem Presentation.heightValues_card_le {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    (P.heightValues weights).card ≤
      1 + weights.card * P.dimension ^ 2 + P.dimension := by
  classical
  let coeffs : Finset ℚ :=
    (Finset.univ : Finset
      (weights × Fin P.dimension × Fin P.dimension)).image
      (fun triple => P.mulCoeff triple.1.val triple.2.1 triple.2.2)
  let ones : Finset ℚ :=
    (Finset.univ : Finset (Fin P.dimension)).image
      (fun i => P.coordinates 1 i)
  have hzero := Finset.card_insert_le (0 : ℚ) (coeffs ∪ ones)
  have hunion := Finset.card_union_le coeffs ones
  have hcoeff := Finset.card_image_le
    (s := (Finset.univ : Finset
      (weights × Fin P.dimension × Fin P.dimension)))
    (f := fun triple => P.mulCoeff triple.1.val triple.2.1 triple.2.2)
  have hones := Finset.card_image_le
    (s := (Finset.univ : Finset (Fin P.dimension)))
    (f := fun i => P.coordinates 1 i)
  change coeffs.card ≤ _ at hcoeff
  change ones.card ≤ _ at hones
  have hcoeffCard :
      (Finset.univ : Finset
        (weights × Fin P.dimension × Fin P.dimension)).card =
      weights.card * P.dimension ^ 2 := by simp [pow_two]
  have honesCard :
      (Finset.univ : Finset (Fin P.dimension)).card =
      P.dimension := by simp
  rw [hcoeffCard] at hcoeff
  rw [honesCard] at hones
  change (insert (0 : ℚ) (coeffs ∪ ones)).card ≤ _
  omega

/-- Binary size of the common denominator used by a finite weight family. -/
theorem Presentation.heightValues_denominator_size_le
    {d : ℕ} (P : Presentation d) (weights : Finset P.K)
    (bound : ℕ)
    (hbound : ∀ a ∈ weights,
      P.coordinateHeight (P.coordinates a) ≤ bound) :
    Nat.size (commonDenominator (P.heightValues weights)) ≤
      1 + (1 + weights.card * P.dimension ^ 2 + P.dimension) *
        Nat.size (P.weightCoefficientHeight bound) := by
  let values := P.heightValues weights
  let S := Nat.size (P.weightCoefficientHeight bound)
  have hentry (q : ℚ) (hq : q ∈ values) :
      Nat.size q.den ≤ S :=
    (Nat.size_le_size (den_le_ratHeight q)).trans
      (Nat.size_le_size (P.ratHeight_heightValue_le
        weights bound hbound hq))
  have hsum : (∑ q ∈ values, Nat.size q.den) ≤
      values.card * S := by
    calc
      _ ≤ ∑ _q ∈ values, S := by
        apply Finset.sum_le_sum
        intro q hq
        exact hentry q hq
      _ = _ := by simp
  have hden := size_commonDenominator_le values
  have hcard := P.heightValues_card_le weights
  have hcardMul := Nat.mul_le_mul_right S hcard
  dsimp [values, S] at *
  omega

/-- Binary size of the common numerator bound for the same family. -/
theorem Presentation.heightValues_numeratorBound_size_le
    {d : ℕ} (P : Presentation d) (weights : Finset P.K)
    (bound : ℕ)
    (hbound : ∀ a ∈ weights,
      P.coordinateHeight (P.coordinates a) ≤ bound) :
    Nat.size (commonNumeratorBound (P.heightValues weights)) ≤
      3 + ((1 + weights.card * P.dimension ^ 2 + P.dimension) + 1) *
        Nat.size (P.weightCoefficientHeight bound) := by
  let values := P.heightValues weights
  let S := Nat.size (P.weightCoefficientHeight bound)
  have hentry (q : ℚ) (hq : q ∈ values) :
      Nat.size (ratHeight q) ≤ S :=
    Nat.size_le_size (P.ratHeight_heightValue_le
      weights bound hbound hq)
  have hnum := size_commonNumeratorBound_le values S hentry
  have hcard := P.heightValues_card_le weights
  have hcardMul := Nat.mul_le_mul_right S (Nat.add_le_add_right hcard 1)
  dsimp [values, S] at *
  omega

end SymPlGH.Statement
