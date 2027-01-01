module

public import SymPlGH.Problem.ClassDiamondAgreement
public import SymPlGH.Problem.ClassDiamondCoordinates

/-!
# Factorization from matching column-class partitions

Local column blocks supply gauged Hadamard tables and their
row partitions. Agreement of those partitions allows the row
labels of the local tables to be aligned. Orthogonality of the
whole matrix gives the outside Hadamard factors. A rank-one
entrywise power gives the required period in the inside factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix Classical

private theorem hadamard_of_unit_entries_and_orthogonal_rows {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (positive : 0 < n)
    (units : ∀ i j, M i j ∈ unitary ℂ)
    (orthogonal : ∀ i j, i ≠ j → complexRowPairing M i j = 0) : M.IsHadamard := by
  have card : (n : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  have hcast : (Fintype.card (Fin n) : ℂ) ≠ 0 := by simpa using card
  apply Matrix.IsHadamard.of_mul_conjTranspose units _ (isRegular_iff_ne_zero.mpr hcast)
  ext i j
  change complexRowPairing M i j =
    ((Fintype.card (Fin n) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j
  by_cases same : i = j
  · subst j
    have one (k : Fin n) : M i k * star (M i k) = 1 :=
      Unitary.mul_star_self_of_mem (units i k)
    simp only [complexRowPairing, one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true]
  · rw [orthogonal i j same]
    simp [same]

/-- Unitary row and column gauges preserve the Hadamard laws. -/
theorem gaugeCore_hadamard {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (positive : 0 < n) (hadamard : M.IsHadamard)
    (left right : Fin n → ℂ) (leftUnit : ∀ i, left i ∈ unitary ℂ)
    (rightUnit : ∀ j, right j ∈ unitary ℂ) :
    (show Matrix (Fin n) (Fin n) ℂ from gaugeCore M left right).IsHadamard := by
  apply hadamard_of_unit_entries_and_orthogonal_rows _ positive
  · intro i j
    exact mul_mem (mul_mem (leftUnit i) (hadamard.apply_mem i j)) (rightUnit j)
  · intro i j different
    refine (complexRowPairing_gaugeCore (fun x y => M x y) left right rightUnit i j).trans ?_
    change _ * complexRowPairing M i j = 0
    rw [complexRowPairing_hadamard M hadamard, ite_eq_right different, mul_zero]

/-- A unitary Hadamard table with rank-one entrywise power has unitary
gauges making all entries roots of the prescribed order. -/
theorem exists_hadamard_gauges_of_rankOnePower {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (positive : 0 < n) (hadamard : M.IsHadamard) (d : ℕ)
    (rankOne : ∃ l r : Fin n → ℂ, ∀ i j, M i j ^ d = l i * r j) :
    ∃ (H : Matrix (Fin n) (Fin n) ℂ) (left right : Fin n → ℂ),
      H.IsHadamard ∧ (∀ i, left i ∈ unitary ℂ) ∧ (∀ j, right j ∈ unitary ℂ) ∧
      (∀ i j, H i j ^ d = 1) ∧ (∀ i j, M i j = left i * H i j * right j) := by
  obtain ⟨l, r, rank⟩ := rankOne
  let anchor : Fin n := ⟨0, positive⟩
  let left (i : Fin n) := M i anchor
  let right (j : Fin n) := M anchor j * star (M anchor anchor)
  let H : Matrix (Fin n) (Fin n) ℂ :=
    gaugeCore M (fun i => star (left i)) (fun j => star (right j))
  have leftUnit (i : Fin n) : left i ∈ unitary ℂ := hadamard.apply_mem _ _
  have rightUnit (j : Fin n) : right j ∈ unitary ℂ :=
    mul_mem (hadamard.apply_mem _ _) (Unitary.star_mem (hadamard.apply_mem _ _))
  refine ⟨H, left, right, gaugeCore_hadamard M positive hadamard _ _
    (fun i => Unitary.star_mem (leftUnit i)) (fun j => Unitary.star_mem (rightUnit j)),
    leftUnit, rightUnit, ?_, ?_⟩
  · intro i j
    have cross : M i j ^ d * M anchor anchor ^ d = M i anchor ^ d * M anchor j ^ d := by
      simp only [rank]
      ring
    have cancelAnchor : M anchor anchor ^ d * star (M anchor anchor) ^ d = 1 := by
      rw [← mul_pow, Unitary.mul_star_self_of_mem (hadamard.apply_mem _ _), one_pow]
    have split : M i j ^ d = left i ^ d * right j ^ d := by
      calc
        M i j ^ d = (M i j ^ d * M anchor anchor ^ d) * star (M anchor anchor) ^ d := by
          rw [mul_assoc, cancelAnchor, mul_one]
        _ = _ := by rw [cross]; simp [left, right, mul_pow, mul_assoc]
    have hl : star (left i) ^ d * left i ^ d = 1 := by
      rw [← mul_pow, Unitary.star_mul_self_of_mem (leftUnit i), one_pow]
    have hr : right j ^ d * star (right j) ^ d = 1 := by
      rw [← mul_pow, Unitary.mul_star_self_of_mem (rightUnit j), one_pow]
    change (star (left i) * M i j * star (right j)) ^ d = 1
    rw [mul_pow, mul_pow, split]
    calc
      _ = (star (left i) ^ d * left i ^ d) * (right j ^ d * star (right j) ^ d) := by ring
      _ = _ := by rw [hl, hr, one_mul]
  · intro i j
    change M i j = left i * (star (left i) * M i j * star (right j)) * right j
    calc
      _ = (left i * star (left i)) * M i j * (star (right j) * right j) := by
        rw [Unitary.mul_star_self_of_mem (leftUnit i), Unitary.star_mul_self_of_mem (rightUnit j),
          one_mul, mul_one]
      _ = _ := by ring

private theorem exists_partitionLabelEquiv {q b : ℕ} (p p' : Fin q → Fin b)
    (surj : Function.Surjective p) (surj' : Function.Surjective p') (same : SamePartition p p') :
    ∃ e : Fin b ≃ Fin b, ∀ i, e (p i) = p' i := by
  obtain ⟨sectionOf, sectionRight⟩ := surj.hasRightInverse
  let relabel (a : Fin b) := p' (sectionOf a)
  have heq (i : Fin q) : relabel (p i) = p' i :=
    (same (sectionOf (p i)) i).mp (sectionRight (p i))
  have inj : Function.Injective relabel := fun a b h => by
    have equal := (same (sectionOf a) (sectionOf b)).mpr h
    simpa only [sectionRight a, sectionRight b] using equal
  have onto : Function.Surjective relabel := fun a => by
    obtain ⟨i, rfl⟩ := surj' a
    exact ⟨p i, heq i⟩
  exact ⟨Equiv.ofBijective relabel ⟨inj, onto⟩, heq⟩

private theorem exists_partitionCoordinates {q b t : ℕ} (p : Fin q → Fin b)
    (size : ∀ r, Nat.card {i : Fin q // p i = r} = t) :
    ∃ e : Fin q ≃ Fin b × Fin t, ∀ i, (e i).1 = p i := by
  let fibre (r : Fin b) := {i : Fin q // p i = r}
  let number (r : Fin b) : fibre r ≃ Fin t := by
    let _ : Fintype (fibre r) := Fintype.ofFinite _
    exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact size r)
  exact ⟨((Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight number)).trans
    (Equiv.sigmaEquivProd (Fin b) (Fin t)), fun _ => rfl⟩

/-- A local Hadamard description on each supplied column class.
The entrywise powers of the inside tables are given in rank-one form. -/
structure ColumnClassHadamardFactors {q t b : ℕ} (K : Fin q → Fin q → ℂ) (d : ℕ) where
  columns : Fin q ≃ Fin t × Fin b
  rowBlock : Fin t → Fin q → Fin b
  blockSize : ∀ w r, Nat.card {i : Fin q // rowBlock w i = r} = t
  rowFactor : Fin t → Fin q → ℂ
  columnFactor : Fin t → Fin b → ℂ
  rowUnit : ∀ w i, rowFactor w i ∈ unitary ℂ
  columnUnit : ∀ w y, columnFactor w y ∈ unitary ℂ
  localTable : Fin t → Matrix (Fin b) (Fin b) ℂ
  localHadamard : ∀ w, (localTable w).IsHadamard
  rankOnePower : ∀ w, ∃ l r : Fin b → ℂ, ∀ i j, localTable w i j ^ d = l i * r j
  table : ∀ i w y, K i (columns.symm (w, y)) =
    rowFactor w i * localTable w (rowBlock w i) y * columnFactor w y

namespace ColumnClassHadamardFactors

variable {q t b d : ℕ} {K : Fin q → Fin q → ℂ}

private theorem rowBlock_surjective (C : ColumnClassHadamardFactors (t := t) (b := b) K d)
    (positive : 0 < t) (w : Fin t) : Function.Surjective (C.rowBlock w) := by
  intro r
  let _ : Fintype {i : Fin q // C.rowBlock w i = r} := Fintype.ofFinite _
  have card : 0 < Fintype.card {i : Fin q // C.rowBlock w i = r} := by
    rw [← Nat.card_eq_fintype_card, C.blockSize]
    exact positive
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp card
  exact ⟨i.val, i.property⟩

/-- Align the common row partitions and recover the factorization
with Hadamard outside tables and periodic, gauged inside tables. -/
theorem exists_classDiamondFactorization_withOuterRead
    (C : ColumnClassHadamardFactors (t := t) (b := b) K d)
    (outsidePositive : 0 < t) (insidePositive : 0 < b)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from K).IsHadamard)
    (agree : ∀ w w', SamePartition (C.rowBlock w) (C.rowBlock w')) :
    ∃ D : ClassDiamondFactorization (t := t) (b := b) K d,
      ∀ r i w, D.outer r i w = C.rowFactor w (D.rowIndex.symm (r,i)) := by
  let base : Fin t := ⟨0, outsidePositive⟩
  choose permutation align using fun w => exists_partitionLabelEquiv (C.rowBlock base) (C.rowBlock w)
    (C.rowBlock_surjective outsidePositive base) (C.rowBlock_surjective outsidePositive w) (agree base w)
  obtain ⟨rows, read⟩ := exists_partitionCoordinates (C.rowBlock base) (C.blockSize base)
  have readRow (w : Fin t) (r : Fin b) (i : Fin t) :
      C.rowBlock w (rows.symm (r, i)) = permutation w r := by
    rw [← align w, ← read, Equiv.apply_symm_apply]
  let outside (r : Fin b) : Matrix (Fin t) (Fin t) ℂ := fun i w => C.rowFactor w (rows.symm (r, i))
  have outsideHadamard (r : Fin b) : (outside r).IsHadamard := by
    apply hadamard_of_unit_entries_and_orthogonal_rows _ outsidePositive (fun i w => C.rowUnit w _)
    intro i j different
    have distinct : rows.symm (r, i) ≠ rows.symm (r, j) :=
      fun h => different (congrArg Prod.snd (rows.symm.injective h))
    have globalGram := complexRowPairing_hadamard (show Matrix (Fin q) (Fin q) ℂ from K)
      hadamard (rows.symm (r, i)) (rows.symm (r, j))
    rw [ite_eq_right distinct] at globalGram
    let cell (w : Fin t) (y : Fin b) := C.localTable w (permutation w r) y * C.columnFactor w y
    have unit (w : Fin t) (y : Fin b) : cell w y ∈ unitary ℂ :=
      mul_mem ((C.localHadamard w).apply_mem _ _) (C.columnUnit w y)
    have factor (i : Fin t) (w : Fin t) (y : Fin b) :
        K (rows.symm (r, i)) (C.columns.symm (w, y)) = outside r i w * cell w y := by
      rw [C.table, readRow]
      exact mul_assoc _ _ _
    have readGram : complexRowPairing K (rows.symm (r, i)) (rows.symm (r, j)) =
        (b : ℂ) * complexRowPairing (outside r) i j := by
      unfold complexRowPairing
      rw [← C.columns.symm.sum_comp (fun y =>
        K (rows.symm (r, i)) y * star (K (rows.symm (r, j)) y)), Fintype.sum_prod_type,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have each (y : Fin b) :
          K (rows.symm (r, i)) (C.columns.symm (w, y)) *
            star (K (rows.symm (r, j)) (C.columns.symm (w, y))) =
          outside r i w * star (outside r j w) := by
        rw [factor i w y, factor j w y, star_mul]
        calc
          _ = (outside r i w * star (outside r j w)) * (cell w y * star (cell w y)) := by ring
          _ = _ := by rw [Unitary.mul_star_self_of_mem (unit w y), mul_one]
      simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change complexRowPairing K _ _ = 0 at globalGram
    rw [readGram] at globalGram
    exact (mul_eq_zero.mp globalGram).resolve_left (by exact_mod_cast insidePositive.ne')
  choose inside left right insideHad leftUnit rightUnit periodic localEq using fun w =>
    exists_hadamard_gauges_of_rankOnePower (C.localTable w) insidePositive (C.localHadamard w)
      d (C.rankOnePower w)
  refine ⟨{
    rowIndex := rows
    columnIndex := C.columns
    outer := outside
    inner := fun w => Matrix.reindex (permutation w).symm (Equiv.refl _) (inside w)
    outerHadamard := outsideHadamard
    innerHadamard := fun w => (insideHad w).reindex (permutation w).symm (Equiv.refl _)
    left := fun w r => left w (permutation w r)
    right := fun w y => right w y * C.columnFactor w y
    leftUnit := fun w r => leftUnit w (permutation w r)
    rightUnit := fun w y => mul_mem (rightUnit w y) (C.columnUnit w y)
    innerPeriod := fun w r y => periodic w (permutation w r) y
    table := ?_
  },fun _ _ _ => rfl⟩
  intro i j
  obtain ⟨⟨w, y⟩, rfl⟩ := C.columns.symm.surjective j
  simp only [Equiv.apply_symm_apply, Matrix.reindex_apply, Equiv.symm_symm, Equiv.refl_symm,
    Matrix.submatrix_apply, Equiv.refl_apply, outside]
  have sameRow : permutation w (rows i).1 = C.rowBlock w i := by rw [read, align w]
  have hi : rows.symm ((rows i).1, (rows i).2) = i := rows.symm_apply_apply i
  rw [hi, sameRow, C.table, localEq]
  ring

end ColumnClassHadamardFactors
end SymPlGH.TwoSorted
