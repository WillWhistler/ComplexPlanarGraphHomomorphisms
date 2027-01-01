module

public import SymPlGH.Core.Rational.RationalNormalizedPositiveMinor

/-!
# A source-bounded rational witness for normalized feasibility

Minimal positive support has independent source columns. Cramer's rule
on selected original rows then bounds every coordinate of that basic
feasible point by one quadratic polynomial in the complete augmented
source word. This is a semantic witness-size theorem; it does not
compute the witness.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- An independent selected column family has a source-relative bit
bound on every coordinate of its unique selected-row solution. -/
theorem rationalAugmented_independentColumns_coordinate_bitSize_le
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (columns : Fin k → Fin n)
    (x : Fin k → ℚ)
    (hcols : LinearIndependent ℚ
      (fun j : Fin k => fun r : Fin m => A r (columns j)))
    (hsolve : ∀ r : Fin m,
      ∑ j : Fin k, A r (columns j) * x j = b r)
    (i : Fin k) :
    ratBitEncoding.size (x i) ≤
      128 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
  let C : Matrix (Fin m) (Fin k) ℚ :=
    fun r j => A r (columns j)
  have hC : LinearIndependent ℚ C.col := by
    have hcolEq : C.col =
        (fun j : Fin k => fun r : Fin m => A r (columns j)) := by
      funext j r
      rfl
    rw [hcolEq]
    exact hcols
  obtain ⟨rows, hrowsInj, hdetR⟩ :=
    exists_nonzero_rowMinor_of_independent_columns C hC
  have horder : k ≤ m := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective rows hrowsInj)
  have hdetR' : (Matrix.det (fun r j : Fin k =>
      A (rows r) (columns j))) ≠ 0 := by
    have hminorEq : C.submatrix rows id =
        (fun r j : Fin k => A (rows r) (columns j)) := by
      ext r j
      rfl
    rw [hminorEq] at hdetR
    exact hdetR
  have hcast := rationalAugmentedClearedMinor_cast
    A b k rows (fun j : Fin k => (columns j).castSucc)
  have hcast' :
      ((Matrix.det (fun r j : Fin k =>
        rationalAugmentedClearedEntry A b
          (rows r) (columns j).castSucc) : ℤ) : ℚ) =
        (rationalAugmentedGlobalDenominator A b : ℚ) ^ k *
          Matrix.det (fun r j : Fin k =>
            A (rows r) (columns j)) := by
    simpa only [rationalAugmentedMatrix_castSucc] using hcast
  have hdet : (Matrix.det (fun r j : Fin k =>
      rationalAugmentedClearedEntry A b
        (rows r) (columns j).castSucc)) ≠ 0 := by
    intro hz
    have hD : (rationalAugmentedGlobalDenominator A b : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt
        (rationalAugmentedGlobalDenominator_pos A b)
    have hzero : (rationalAugmentedGlobalDenominator A b : ℚ) ^ k *
        Matrix.det (fun r j : Fin k =>
          A (rows r) (columns j)) = 0 := by
      simpa [hz] using hcast'.symm
    exact hdetR'
      ((mul_eq_zero.mp hzero).resolve_left
        (pow_ne_zero _ hD))
  exact rationalAugmentedSelected_solution_coordinate_bitSize_le
    A b rows columns x horder hdet
      (fun r => hsolve (rows r)) i

/-- A feasible normalized rational system with an explicit unit row
has a feasible point whose every coordinate has quadratic encoded
size in the complete source word. -/
theorem rationalNormalized_exists_sourceBounded_feasible
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (hunit : ∀ j, A unitRow j = 1)
    (hunitRHS : b unitRow = 1)
    (x : Fin n → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧
      (∑ j : Fin n, y j) = 1 ∧
      (∀ j : Fin n,
        ratBitEncoding.size (y j) ≤
          128 *
            ((listBitEncoding
              (listBitEncoding ratBitEncoding)).size
                (List.ofFn fun row : Fin m =>
                  List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2) := by
  have hmass : (∑ j : Fin n, x j) = 1 := by
    have hrow := congrFun hsolve unitRow
    change (∑ j : Fin n, A unitRow j * x j) = b unitRow at hrow
    simpa [hunit, hunitRHS] using hrow
  have hchosen : ∃ chosen : Fin n, 0 < x chosen := by
    have hsum : 0 < ∑ j : Fin n, x j := by
      rw [hmass]
      norm_num
    obtain ⟨j, _, hj⟩ :=
      (Finset.sum_pos_iff_of_nonneg
        (fun j hj => hx j)).mp hsum
    exact ⟨j, hj⟩
  obtain ⟨chosen, hchosen⟩ := hchosen
  obtain ⟨y, hy, hysolve, _, hyindependent⟩ :=
    rationalNormalized_exists_independentPositiveSupport
      A b unitRow x chosen hunit hx hsolve hchosen
  let support := rationalPositiveSupport y
  let e : Fin support.card ≃ support :=
    (Finset.equivFin support).symm
  let columns : Fin support.card → Fin n :=
    fun j => (e j).val
  let selected : Fin support.card → ℚ :=
    fun j => y (columns j)
  have hcols : LinearIndependent ℚ
      (fun j : Fin support.card =>
        fun r : Fin m => A r (columns j)) := by
    have hli : LinearIndependent ℚ
        (fun j : support => fun r : Fin m => A r j) :=
      hyindependent
    exact hli.comp e e.injective
  have hselectedSolve : ∀ r : Fin m,
      ∑ j : Fin support.card,
        A r (columns j) * selected j = b r := by
    intro r
    have hfull := congrFun hysolve r
    change (∑ j : Fin n, A r j * y j) = b r at hfull
    have hsupport :
        (∑ j : Fin n, A r j * y j) =
          ∑ j ∈ support, A r j * y j := by
      apply (Finset.sum_subset (Finset.filter_subset
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun j => 0 < y j)) ?_).symm
      intro j _ hj
      have hnot : ¬ 0 < y j := by
        intro hp
        exact hj ((mem_rationalPositiveSupport y j).mpr hp)
      have hzero : y j = 0 :=
        le_antisymm (le_of_not_gt hnot) (hy j)
      simp [hzero]
    rw [hsupport] at hfull
    have hsum :
        (∑ j : Fin support.card,
          A r (columns j) * selected j) =
            ∑ j ∈ support, A r j * y j := by
      calc
        (∑ j : Fin support.card,
          A r (columns j) * selected j) =
            ∑ t : support, A r t * y t := by
          apply Fintype.sum_equiv e
          intro j
          rfl
        _ = ∑ j ∈ support, A r j * y j := by
          rw [← support.sum_attach]
          simp
    rw [hsum]
    exact hfull
  have hyMass : (∑ j : Fin n, y j) = 1 := by
    have hrow := congrFun hysolve unitRow
    change (∑ j : Fin n, A unitRow j * y j) = b unitRow at hrow
    simpa [hunit, hunitRHS] using hrow
  refine ⟨y, hy, hysolve, hyMass, ?_⟩
  intro j
  by_cases hj : j ∈ support
  · let index : Fin support.card := e.symm ⟨j, hj⟩
    have hcolumn : columns index = j := by
      simp [columns, index]
    have hsize :=
      rationalAugmented_independentColumns_coordinate_bitSize_le
        A b columns selected hcols hselectedSolve index
    simpa only [selected, hcolumn] using hsize
  · have hnot : ¬ 0 < y j := by
      intro hp
      exact hj ((mem_rationalPositiveSupport y j).mpr hp)
    have hzero : y j = 0 :=
      le_antisymm (le_of_not_gt hnot) (hy j)
    rw [hzero]
    have hzeroSize : ratBitEncoding.size (0 : ℚ) ≤ 128 := by
      decide
    have hbase : 1 ≤
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
      have hpos : 0 <
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size
              (List.ofFn fun row : Fin m =>
                List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
        positivity
      omega
    omega

end SymPlGH.Core
