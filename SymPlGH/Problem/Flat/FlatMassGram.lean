module

public import SymPlGH.Problem.Flat.FlatReturnBlockSize

/-!
# Flat nonnegative Gram matrices with uniform positive masses

View zero rows and columns as zero-weight colours. Uniform positive
row and column masses determine the scalar in a nonzero flat Gram.
Its constant active diagonal then saturates every live entry.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] in
private theorem sum_row_mul_matrix {Z : Type*} [Fintype Z]
    (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) (x : X) :
    ∑ z, (A * B) x z = ∑ y, A x y * ∑ z, B y z := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype X] in
private theorem sum_rowDifference_sq (M : Matrix X Y ℝ) (x y : X) :
    ∑ z, (M x z - M y z)^2 =
      (M * Mᵀ) x x + (M * Mᵀ) y y - 2 * (M * Mᵀ) x y := by
  calc
    ∑ z, (M x z - M y z)^2 =
      ∑ z, (M x z * M x z + M y z * M y z - 2 * (M x z * M y z)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Matrix.mul_apply, Matrix.transpose_apply]

/-- A scaled idempotent with a common live row sum and a common
live diagonal saturates every entry bounded by that diagonal. -/
theorem zero_or_active_diagonal_of_scaled_idempotent
    (G : Matrix X X ℝ) (gnn : ∀ i j, 0 ≤ G i j) (symmetric : ∀ i j, G i j = G j i)
    (mass d scale : ℝ) (mpos : 0 < mass)
    (rowMass : ∀ i, (∑ j, G i j) = 0 ∨ (∑ j, G i j) = mass)
    (diagonal : ∀ i, (∑ j, G i j) ≠ 0 → G i i = d)
    (bound : ∀ i j, G i j ≤ d) (flat : G * G = scale • G) :
    ∀ i j, G i j = 0 ∨ G i j = d := by
  have gzero (i j : X) (h : (∑ a, G i a) = 0) : G i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => gnn i a)).mp h j (Finset.mem_univ _)
  intro i j
  by_cases hi : (∑ a, G i a) = 0
  · exact Or.inl (gzero i j hi)
  have hri := (rowMass i).resolve_left hi
  have rheq : scale * mass = mass * mass := by
    have lhs : (∑ k, (scale • G) i k) = scale * mass := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hri]
    have rhs : (∑ k, (G * G) i k) = mass * mass := by
      rw [sum_row_mul_matrix]
      calc
        _ = ∑ k, G i k * mass := by
          apply Finset.sum_congr rfl
          intro k _
          rcases rowMass k with h | h
          · rw [symmetric i k, gzero k i h, zero_mul, zero_mul]
          · rw [h]
        _ = _ := by rw [← Finset.sum_mul, hri]
    have hs := congrArg (fun H : Matrix X X ℝ => ∑ k, H i k) flat
    exact lhs.symm.trans (hs.symm.trans rhs)
  have hscale := mul_right_cancel₀ mpos.ne' rheq
  have sqsum : ∑ k, G i k * G i k = scale * d := by
    have hs := congrArg (fun H : Matrix X X ℝ => H i i) flat
    change (∑ k, G i k * G k i) = scale * G i i at hs
    rw [diagonal i hi] at hs
    simpa only [symmetric i] using hs
  have sumTerm : ∑ k, G i k * (d - G i k) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sqsum, hri, hscale, sub_self]
  have nonnegative (k : X) : 0 ≤ G i k * (d - G i k) :=
    mul_nonneg (gnn i k) (sub_nonneg.mpr (bound i k))
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nonnegative k)).mp sumTerm j
    (Finset.mem_univ j)
  rcases mul_eq_zero.mp z with hz | hd
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp hd).symm

/-- Constant live row sum and diagonal for a nonnegative PSD binary
with equal positive eigenvalues. -/
theorem zero_or_active_diagonal_of_flat [DecidableEq X]
    (G : Matrix X X ℝ) (gnn : ∀ i j, 0 ≤ G i j)
    (mass d : ℝ) (mpos : 0 < mass)
    (rowMass : ∀ i, (∑ j, G i j) = 0 ∨ (∑ j, G i j) = mass)
    (diagonal : ∀ i, (∑ j, G i j) ≠ 0 → G i i = d)
    (bound : ∀ i j, G i j ≤ d) (psd : G.PosSemidef)
    (flat : ∀ i j, 0 < psd.isHermitian.eigenvalues i → 0 < psd.isHermitian.eigenvalues j →
      psd.isHermitian.eigenvalues i = psd.isHermitian.eigenvalues j) :
    ∀ i j, G i j = 0 ∨ G i j = d := by
  classical
  have existsScale :
      ∃ scale : ℝ, ∀ i, psd.isHermitian.eigenvalues i = 0 ∨ psd.isHermitian.eigenvalues i = scale := by
    by_cases pos : ∃ i, 0 < psd.isHermitian.eigenvalues i
    · obtain ⟨j, hj⟩ := pos
      refine ⟨psd.isHermitian.eigenvalues j, fun i => ?_⟩
      rcases (psd.eigenvalues_nonneg i).eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (flat i j h hj)
    · push Not at pos
      exact ⟨0, fun i => Or.inl (le_antisymm (pos i) (psd.eigenvalues_nonneg i))⟩
  obtain ⟨scale, eigenvalues⟩ := existsScale
  have square : G * G = scale • G :=
    TwoSorted.square_eq_smul_of_eigenvalues_eq_zero_or G psd.isHermitian scale eigenvalues
  have symmetric (i j : X) : G i j = G j i :=
    congrArg (fun A : Matrix X X ℝ => A j i) psd.isHermitian.isSymm
  exact zero_or_active_diagonal_of_scaled_idempotent
    G gnn symmetric mass d scale mpos rowMass diagonal bound square

/-- Uniform positive row, column and squared row masses force flat
Gram entries to be zero or equal to the active diagonal. -/
theorem rowGram_zero_or_active_diagonal_of_flat [DecidableEq X]
    (M : Matrix X Y ℝ) (nn : ∀ i j, 0 ≤ M i j)
    (r c d : ℝ) (rpos : 0 < r) (cpos : 0 < c) (dpos : 0 < d)
    (rowMass : ∀ i, (∑ j, M i j) = 0 ∨ (∑ j, M i j) = r)
    (colMass : ∀ j, (∑ i, M i j) = 0 ∨ (∑ i, M i j) = c)
    (diagonal : ∀ i, (∑ j, M i j) ≠ 0 → (M * Mᵀ) i i = d)
    (psd : (M * Mᵀ).PosSemidef)
    (flat : ∀ i j, 0 < psd.isHermitian.eigenvalues i → 0 < psd.isHermitian.eigenvalues j →
      psd.isHermitian.eigenvalues i = psd.isHermitian.eigenvalues j) :
    ∀ i j, (M * Mᵀ) i j = 0 ∨ (M * Mᵀ) i j = d := by
  let G := M * Mᵀ
  have symmetric (i j : X) : G i j = G j i := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have gzero (i j : X) (zero : (∑ a, M i a) = 0) : G i j = 0 := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => nn i a)).mp zero
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, z _ (Finset.mem_univ _),
      zero_mul, Finset.sum_const_zero]
  have gnn (i j : X) : 0 ≤ G i j := by
    change 0 ≤ ∑ a, M i a * M j a
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (nn i a) (nn j a))
  have bound (i j : X) : G i j ≤ d := by
    by_cases hi : (∑ a, M i a) = 0
    · rw [gzero i j hi]
      exact dpos.le
    by_cases hj : (∑ a, M j a) = 0
    · rw [symmetric i j, gzero j i hj]
      exact dpos.le
    have h := Finset.sum_nonneg (fun a (_ : a ∈ (Finset.univ : Finset Y)) =>
      sq_nonneg (M i a - M j a))
    rw [sum_rowDifference_sq, diagonal i hi, diagonal j hj] at h
    change G i j ≤ d
    linarith
  have gmass (i : X) : ∑ j, G i j = c * ∑ a, M i a := by
    rw [show G = M * Mᵀ from rfl, sum_row_mul_matrix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.transpose_apply]
    rcases colMass a with z | h
    · have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i a)).mp z i
        (Finset.mem_univ i)
      rw [z, he, zero_mul, mul_zero]
    · rw [h, mul_comm]
  apply zero_or_active_diagonal_of_flat G gnn (c * r) d (mul_pos cpos rpos) _ _ bound psd flat
  · intro i
    rw [gmass i]
    rcases rowMass i with h | h <;> simp [h]
  · intro i hi
    rw [gmass i] at hi
    exact diagonal i (fun h => hi (by simp [h]))

omit [Fintype X] in
/-- Two rows with a common positive entry agree on every column
when their squared norms equal the only positive Gram entry. -/
theorem row_eq_of_shared_positive_gram
    (M : Matrix X Y ℝ) (nn : ∀ i j, 0 ≤ M i j) (d : ℝ)
    (diagonal : ∀ i, (∑ j, M i j) ≠ 0 → (M * Mᵀ) i i = d)
    (gramRange : ∀ i j, (M * Mᵀ) i j = 0 ∨ (M * Mᵀ) i j = d)
    {i i' : X} {j : Y} (hi : 0 < M i j) (hi' : 0 < M i' j) :
    M i = M i' := by
  have mass (k : X) (hk : 0 < M k j) : 0 < ∑ a, M k a :=
    Finset.sum_pos' (fun a _ => nn k a) ⟨j, Finset.mem_univ _, hk⟩
  have gramPos : 0 < (M * Mᵀ) i i' := by
    change 0 < ∑ a, M i a * M i' a
    exact Finset.sum_pos' (fun a _ => mul_nonneg (nn i a) (nn i' a))
      ⟨j, Finset.mem_univ _, mul_pos hi hi'⟩
  have zero : ∑ a, (M i a - M i' a)^2 = 0 := by
    rw [sum_rowDifference_sq, diagonal i (mass i hi).ne', diagonal i' (mass i' hi').ne',
      (gramRange i i').resolve_left gramPos.ne']
    ring
  funext a
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (M i b - M i' b))).mp
    zero a (Finset.mem_univ a)
  nlinarith

/-- All positive entries have common value `d/r` and every nonzero
row has `r²/d` positive columns. The row-equivalence lemma identifies
the support rectangles, including the original zero rows. -/
theorem positive_entry_eq_and_support_card_of_flat_mass
    (M : Matrix X Y ℝ) (nn : ∀ i j, 0 ≤ M i j) (r c d : ℝ)
    (rpos : 0 < r) (dpos : 0 < d)
    (rowMass : ∀ i, (∑ j, M i j) = 0 ∨ (∑ j, M i j) = r)
    (colMass : ∀ j, (∑ i, M i j) = 0 ∨ (∑ i, M i j) = c)
    (diagonal : ∀ i, (∑ j, M i j) ≠ 0 → (M * Mᵀ) i i = d)
    (gramRange : ∀ i j, (M * Mᵀ) i j = 0 ∨ (M * Mᵀ) i j = d)
    {i : X} {j : Y} (positive : 0 < M i j) :
    M i j = d / r ∧
      ((Finset.univ.filter (fun a => 0 < M i a)).card : ℝ) = r ^ 2 / d := by
  classical
  let I := Finset.univ.filter (fun k => M k = M i)
  let J := Finset.univ.filter (fun a => 0 < M i a)
  have iIn : i ∈ I := by simp [I]
  have iCount : (I.card : ℝ) ≠ 0 := by
    have h := Finset.card_pos.mpr ⟨i, iIn⟩
    exact_mod_cast h.ne'
  have col (a : Y) (ha : 0 < M i a) :
      c = (I.card : ℝ) * M i a := by
    have hpos : 0 < ∑ k, M k a :=
      Finset.sum_pos' (fun k _ => nn k a) ⟨i, Finset.mem_univ _, ha⟩
    calc
      c = ∑ k, M k a := ((colMass a).resolve_left hpos.ne').symm
      _ = ∑ k ∈ I, M k a := by
        symm
        apply Finset.sum_subset (Finset.subset_univ I)
        intro k _ outside
        by_contra hn
        have same := row_eq_of_shared_positive_gram M nn d diagonal gramRange
          (lt_of_le_of_ne (nn k a) (ne_comm.mp hn)) ha
        exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩)
      _ = ∑ _ ∈ I, M i a := by
        apply Finset.sum_congr rfl
        intro k hk
        exact congrFun (Finset.mem_filter.mp hk).2 a
      _ = _ := by simp [nsmul_eq_mul]
  have constant (a : Y) (ha : 0 < M i a) : M i a = M i j :=
    mul_left_cancel₀ iCount ((col a ha).symm.trans (col j positive))
  have rowPos : 0 < ∑ a, M i a :=
    Finset.sum_pos' (fun a _ => nn i a) ⟨j, Finset.mem_univ _, positive⟩
  have row := (rowMass i).resolve_left rowPos.ne'
  have dEq : d = M i j * r := by
    rw [← diagonal i rowPos.ne', ← row, Finset.mul_sum]
    change (∑ a, M i a * M i a) = ∑ a, M i j * M i a
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0 < M i a
    · exact congrArg (· * M i a) (constant a h)
    · have z := le_antisymm (le_of_not_gt h) (nn i a)
      rw [z, mul_zero, mul_zero]
  have cardinal : (J.card : ℝ) * M i j = r := by
    rw [← row]
    calc
      _ = ∑ a ∈ J, M i j := by simp [nsmul_eq_mul]
      _ = ∑ a, if 0 < M i a then M i j else 0 := Finset.sum_filter _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs with h
        · exact (constant a h).symm
        · exact (le_antisymm (le_of_not_gt h) (nn i a)).symm
  refine ⟨(eq_div_iff rpos.ne').2 dEq.symm, (eq_div_iff dpos.ne').2 ?_⟩
  change (J.card : ℝ) * d = r ^ 2
  rw [dEq, ← mul_assoc, cardinal, pow_two]

end SymPlGH
