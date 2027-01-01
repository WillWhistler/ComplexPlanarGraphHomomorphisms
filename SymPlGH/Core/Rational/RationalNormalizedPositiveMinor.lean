module

public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerCramerPositiveCoordinateBound
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# A nonzero minor for independent positive columns

Independent columns of a finite rectangular rational matrix admit an
equal-sized selection of original rows with a nonzero determinant.
This supplies the square subsystem used by the source-word Cramer
coordinate bound.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix

/-- Select original rows witnessing the full rank of a family of
independent rational columns. -/
theorem exists_nonzero_rowMinor_of_independent_columns
    {m k : ℕ} (C : Matrix (Fin m) (Fin k) ℚ)
    (hcols : LinearIndependent ℚ C.col) :
    ∃ rows : Fin k → Fin m,
      Function.Injective rows ∧
      (C.submatrix rows id).det ≠ 0 := by
  classical
  have htrans : LinearIndependent ℚ Cᵀ.row := by
    simpa only [Matrix.row, Matrix.transpose_apply, Matrix.col] using hcols
  have hrank : C.rank = k := by
    simpa only [Matrix.rank_transpose, Fintype.card_fin] using
      htrans.rank_matrix
  have hfinrank :
      Module.finrank ℚ (Submodule.span ℚ (Set.range C.row)) = k := by
    simpa only [Matrix.rank_eq_finrank_span_row] using hrank
  have hex : ∃ f : Fin k → (Fin k → ℚ),
      (∀ i, f i ∈ Set.range C.row) ∧
      LinearIndependent ℚ f := by
    have hraw := Submodule.exists_fun_fin_finrank_span_eq
      ℚ (Set.range C.row)
    rw [hfinrank] at hraw
    obtain ⟨f, hf, _, hli⟩ := hraw
    exact ⟨f, hf, hli⟩
  obtain ⟨f, hfmem, hfli⟩ := hex
  choose rows hrows using hfmem
  have hrowsLI : LinearIndependent ℚ
      (C.submatrix rows id).row := by
    convert hfli using 1
    ext i j
    simpa [Matrix.row, Matrix.submatrix_apply] using
      (congrFun (hrows i) j)
  have hrowsInj : Function.Injective rows := by
    intro i j hij
    apply hfli.injective
    rw [← hrows i, ← hrows j, hij]
  have hunit : IsUnit (C.submatrix rows id) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hrowsLI
  exact ⟨rows, hrowsInj,
    isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit)⟩

/-- Independent selected columns and their exact selected equations
give the source-relative positive-coordinate gap. The selected rows
are obtained from the column independence rather than supplied as a
minor certificate. -/
theorem rationalAugmented_independentColumns_positive_lower_bound
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (columns : Fin k → Fin n)
    (x : Fin k → ℚ)
    (hcols : LinearIndependent ℚ
      (fun j : Fin k => fun r : Fin m => A r (columns j)))
    (hsolve : ∀ r : Fin m,
      ∑ j : Fin k, A r (columns j) * x j = b r)
    (i : Fin k) (hi : 0 < x i) :
    (1 : ℚ) / (2 ^ (8 *
      ((listBitEncoding
        (listBitEncoding ratBitEncoding)).size
          (List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2) : ℕ) ≤
      x i := by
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
    have hzero :
        (rationalAugmentedGlobalDenominator A b : ℚ) ^ k *
          Matrix.det (fun r j : Fin k =>
            A (rows r) (columns j)) = 0 := by
      simpa [hz] using hcast'.symm
    exact hdetR'
      ((mul_eq_zero.mp hzero).resolve_left
        (pow_ne_zero _ hD))
  exact rationalAugmentedSelected_positive_coordinate_lower_bound
    A b rows columns x horder hdet
      (fun r => hsolve (rows r)) i hi

private theorem sum_eq_sum_positiveSupport
    {n : ℕ} (y : Fin n → ℚ)
    (hy : ∀ j, 0 ≤ y j) (f : Fin n → ℚ) :
    (∑ j : Fin n, f j * y j) =
      ∑ j ∈ rationalPositiveSupport y, f j * y j := by
  classical
  apply (Finset.sum_subset
    (Finset.filter_subset
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => 0 < y j)) ?_).symm
  intro j _ hj
  have hnot : ¬ 0 < y j := by
    intro hp
    exact hj ((mem_rationalPositiveSupport y j).mpr hp)
  have hzero : y j = 0 :=
    le_antisymm (le_of_not_gt hnot) (hy j)
  simp [hzero]

/-- In a normalized rational system, any coordinate that is positive
in some feasible point is positive by a source-relative rational gap
in another feasible point. The normalization row and its unit RHS are
part of the exact source matrix. -/
theorem rationalNormalized_positiveCoordinate_sourceGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (x : Fin n → ℚ) (chosen : Fin n)
    (hunit : ∀ j, A unitRow j = 1)
    (hunitRHS : b unitRow = 1)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hchosen : 0 < x chosen) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      (∑ j : Fin n, y j) = 1 ∧
      (1 : ℚ) / (2 ^ (8 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2) : ℕ) ≤
        y chosen := by
  classical
  obtain ⟨y, hy, hysolve, hychosen, hyindependent⟩ :=
    rationalNormalized_exists_independentPositiveSupport
      A b unitRow x chosen hunit hx hsolve hchosen
  let support := rationalPositiveSupport y
  let e : Fin support.card ≃ support :=
    (Finset.equivFin support).symm
  let columns : Fin support.card → Fin n :=
    fun j => (e j).val
  let selected : Fin support.card → ℚ :=
    fun j => y (columns j)
  have hchosenMem : chosen ∈ support := by
    exact (mem_rationalPositiveSupport y chosen).mpr hychosen
  let chosenIndex : Fin support.card :=
    e.symm ⟨chosen, hchosenMem⟩
  have hchosenEq : columns chosenIndex = chosen := by
    simp [columns, chosenIndex]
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
    rw [sum_eq_sum_positiveSupport y hy (fun j => A r j)] at hfull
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
  have hgap := rationalAugmented_independentColumns_positive_lower_bound
    A b columns selected hcols hselectedSolve chosenIndex
      (by simpa [selected, hchosenEq] using hychosen)
  have hmass : (∑ j : Fin n, y j) = 1 := by
    have hrow := congrFun hysolve unitRow
    change (∑ j : Fin n, A unitRow j * y j) = b unitRow at hrow
    simpa [hunit, hunitRHS] using hrow
  refine ⟨y, hy, hysolve, hmass, ?_⟩
  simpa [selected, hchosenEq] using hgap

end SymPlGH.Core
