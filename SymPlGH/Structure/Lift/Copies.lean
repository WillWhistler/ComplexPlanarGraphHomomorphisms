module

public import SymPlGH.Structure.Lift.Tests

/-!
# Copies of colours with endpoint factors

Lemma 20.5, last paragraph: the lift repeats each colour, keeps the
entries up to the endpoint corrections, and therefore keeps the
proportionality partition, the rank and the twin ratios up to the factors.

For a table `A`, copy maps `E : Fin m → Fin l`, `E' : Fin n → Fin r` and
nonzero endpoint factors `w, w'`, `copyTable A E E' w w' i j =
A (E i) (E' j) * w (E i) * w' (E' j)`. With surjective copy maps:

* two copied rows are proportional exactly when their originals are;
* the rank is unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators Matrix

variable {l r m n : ℕ}

/-- The table on copies with endpoint factors. -/
def copyTable (A : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
    (w : Fin l → ℂ) (w' : Fin r → ℂ) : Fin m → Fin n → ℂ :=
  fun i j => A (E i) (E' j) * w (E i) * w' (E' j)

variable (A : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
  (w : Fin l → ℂ) (w' : Fin r → ℂ)

/-- Transposing a copy table is the copy table of the transpose with the two sides exchanged. -/
theorem copyTable_transpose :
    transposeTable (copyTable A E E' w w') = copyTable (transposeTable A) E' E w' w := by
  funext j i
  simp only [transposeTable, copyTable]
  ring

/-- Proportional copied rows are exactly copies of proportional rows. -/
theorem rowsProportional_copyTable_iff (onto' : Function.Surjective E')
    (hw : ∀ x, w x ≠ 0) (hw' : ∀ y, w' y ≠ 0) (i i' : Fin m) :
    RowsProportional (copyTable A E E' w w') i i' ↔ RowsProportional A (E i) (E i') := by
  constructor
  · rintro ⟨c, hc, hrow⟩
    refine ⟨c * w (E i') / w (E i), div_ne_zero (mul_ne_zero hc (hw _)) (hw _), fun y => ?_⟩
    obtain ⟨j, rfl⟩ := onto' y
    have h := hrow j
    simp only [copyTable] at h
    field_simp [hw (E i), hw' (E' j)] at h ⊢
    linear_combination h
  · rintro ⟨c, hc, hrow⟩
    refine ⟨c * w (E i) / w (E i'), div_ne_zero (mul_ne_zero hc (hw _)) (hw _), fun j => ?_⟩
    simp only [copyTable]
    rw [hrow (E' j)]
    field_simp [hw (E i')]

/-- The ratio of proportional copied rows. -/
theorem copyTable_ratio (onto' : Function.Surjective E') (hw : ∀ x, w x ≠ 0)
    (hw' : ∀ y, w' y ≠ 0) (i i' : Fin m) (c : ℂ)
    (hrow : ∀ j, copyTable A E E' w w' i j = c * copyTable A E E' w w' i' j) :
    ∀ y, A (E i) y = (c * w (E i') / w (E i)) * A (E i') y := by
  intro y
  obtain ⟨j, rfl⟩ := onto' y
  have h := hrow j
  simp only [copyTable] at h
  field_simp [hw (E i), hw' (E' j)] at h ⊢
  linear_combination h

/-- Duplication and nonzero endpoint factors keep the rank. -/
theorem rank_copyTable (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (hw : ∀ x, w x ≠ 0) (hw' : ∀ y, w' y ≠ 0) :
    (Matrix.of (copyTable A E E' w w')).rank = (Matrix.of A).rank := by
  classical
  let S : Matrix (Fin m) (Fin n) ℂ := (Matrix.of A).submatrix E E'
  have scaled : Matrix.of (copyTable A E E' w w') =
      Matrix.diagonal (fun i => w (E i)) * S * Matrix.diagonal (fun j => w' (E' j)) := by
    ext i j
    simp only [Matrix.of_apply, copyTable, Matrix.mul_diagonal, Matrix.diagonal_mul, S,
      Matrix.submatrix_apply]
    ring
  have unscaled : S = Matrix.diagonal (fun i => (w (E i))⁻¹) * Matrix.of (copyTable A E E' w w') *
      Matrix.diagonal (fun j => (w' (E' j))⁻¹) := by
    ext i j
    simp only [Matrix.of_apply, copyTable, Matrix.mul_diagonal, Matrix.diagonal_mul, S,
      Matrix.submatrix_apply]
    field_simp [hw (E i), hw' (E' j)]
  have upper : (Matrix.of (copyTable A E E' w w')).rank ≤ S.rank := by
    rw [scaled]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have lower : S.rank ≤ (Matrix.of (copyTable A E E' w w')).rank := by
    rw [unscaled]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have same : S.rank = (Matrix.of A).rank := by
    apply le_antisymm (Matrix.rank_submatrix_le _ _ _)
    have back : (Matrix.of A) = S.submatrix (Function.surjInv onto) (Function.surjInv onto') := by
      ext x y
      simp [S, Function.surjInv_eq]
    calc (Matrix.of A).rank = (S.submatrix (Function.surjInv onto)
          (Function.surjInv onto')).rank := by rw [← back]
      _ ≤ S.rank := Matrix.rank_submatrix_le _ _ _
  rw [← same]
  exact le_antisymm upper lower

open Classical in
/-- The class of a copied row consists of the copies of the class. -/
theorem rowClassSize_copyTable (onto' : Function.Surjective E') (hw : ∀ x, w x ≠ 0)
    (hw' : ∀ y, w' y ≠ 0) (i : Fin m) :
    rowClassSize (copyTable A E E' w w') i =
      (Finset.univ.filter (fun i' => RowsProportional A (E i') (E i))).card := by
  unfold rowClassSize
  convert congrArg Finset.card (Finset.filter_congr (s := Finset.univ) fun i' _ =>
    rowsProportional_copyTable_iff A E E' w w' onto' hw hw' i' i)

/-- The number of row classes of the copied table. -/
theorem rowClassCount_copyTable (onto : Function.Surjective E)
    (onto' : Function.Surjective E') (hw : ∀ x, w x ≠ 0) (hw' : ∀ y, w' y ≠ 0) :
    rowClassCount (copyTable A E E' w w') = rowClassCount A := by
  classical
  unfold rowClassCount
  -- classes of copies correspond to classes of originals through `rowRep`
  have key : ∀ i i', rowRep (copyTable A E E' w w') i = rowRep (copyTable A E E' w w') i' ↔
      rowRep A (E i) = rowRep A (E i') := by
    intro i i'
    rw [← rowsProportional_iff_rowRep_eq, ← rowsProportional_iff_rowRep_eq]
    exact rowsProportional_copyTable_iff A E E' w w' onto' hw hw' i i'
  let F : Fin m → Fin l := fun i => rowRep A (E i)
  have image : Finset.univ.image F = Finset.univ.image (rowRep A) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, F]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨E i, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨i, rfl⟩ := onto x
      exact ⟨i, rfl⟩
  rw [← image]
  apply Finset.card_bij (fun z hz => F (Classical.choose (Finset.mem_image.mp hz)))
  · intro z hz
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro z₁ h₁ z₂ h₂ same
    obtain ⟨_, e₁⟩ := Classical.choose_spec (Finset.mem_image.mp h₁)
    obtain ⟨_, e₂⟩ := Classical.choose_spec (Finset.mem_image.mp h₂)
    rw [← e₁, ← e₂]
    exact (key _ _).mpr same
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨rowRep (copyTable A E E' w w') i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    obtain ⟨_, e⟩ := Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ :
        rowRep (copyTable A E E' w w') i ∈ Finset.univ.image (rowRep (copyTable A E E' w w'))))
    exact (key _ _).mp e

end SymPlGH.Structure

end
