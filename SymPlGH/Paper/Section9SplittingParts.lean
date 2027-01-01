module

public import SymPlGH.Paper.SplittingPrinted

/-!
# Theorem 9.2 with the two parts of `H`

Theorem 9.2 of the paper, as printed: besides the splitting `H((α,x),(β,y)) = χ(α,β) C(x,y)` of
`splitting_of_conditionF`, the factor `C` has a row and a column of ones (those of the first row
and the first column of `H`), and in these coordinates the odd part and the two-power part of
`H` are `H_odd = χ ⊗ J_n` and `H_two = J_{|Ξ|} ⊗ C`: the pair `(α, x)` of a row is the pair of
its class of equal rows of `H_odd` and its class of equal rows of `H_two`, and likewise for the
columns.

The parts are the entrywise powers `H_odd = H^{j_odd}` and `H_two = H^{j_two}` for exponents
with `j_odd ≡ 1 (mod m)`, `j_odd ≡ 0 (mod 2^a)`, `j_two ≡ 0 (mod m)`, `j_two ≡ 1 (mod 2^a)`,
where the entries of `H` are `m 2^a`th roots of unity with `m` odd (Section 9.1).

* `rows_eq_of_mul_eq_one`, `cols_eq_of_mul_eq_one`: an invertible matrix has distinct rows and
  distinct columns.
* `splitting_parts_of_conditionF`: Theorem 9.2.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Matrix

section Distinct

variable {K : Type*} [Field K] {q : ℕ}

/-- Two equal rows of a matrix with a right inverse have the same index. -/
theorem rows_eq_of_mul_eq_one {A B : Matrix (Fin q) (Fin q) K} (h : A * B = 1) {i i' : Fin q}
    (hr : ∀ j, A i j = A i' j) : i = i' := by
  by_contra hne
  have e := congrFun (congrFun h i) i
  have e' := congrFun (congrFun h i') i
  rw [Matrix.mul_apply] at e e'
  have : ∑ k, A i k * B k i = ∑ k, A i' k * B k i := Finset.sum_congr rfl fun k _ => by rw [hr k]
  rw [this, e', Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at e
  exact zero_ne_one e

/-- Two equal columns of a matrix with a right inverse have the same index. -/
theorem cols_eq_of_mul_eq_one {A B : Matrix (Fin q) (Fin q) K} (h : A * B = 1) {j j' : Fin q}
    (hc : ∀ i, A i j = A i j') : j = j' := by
  have h' : B * A = 1 := mul_eq_one_comm.mp h
  by_contra hne
  have e := congrFun (congrFun h' j) j
  have e' := congrFun (congrFun h' j) j'
  rw [Matrix.mul_apply] at e e'
  have : ∑ k, B j k * A k j = ∑ k, B j k * A k j' := Finset.sum_congr rfl fun k _ => by rw [hc k]
  rw [this, e', Matrix.one_apply_eq, Matrix.one_apply_ne hne] at e
  exact zero_ne_one e

end Distinct

/-- An `x` with `x^m = 1` and `j ≡ 1 (mod m)` has `x^j = x`. -/
theorem pow_eq_self_of_modEq_one {K : Type*} [Monoid K] {x : K} {m j : ℕ} (hx : x ^ m = 1)
    (hj : j ≡ 1 [MOD m]) : x ^ j = x := by
  rw [pow_eq_pow_mod j hx, show j % m = 1 % m from hj, ← pow_eq_pow_mod 1 hx, pow_one]

/-- An `x` with `x^m = 1` and `j ≡ 0 (mod m)` has `x^j = 1`. -/
theorem pow_eq_one_of_modEq_zero {K : Type*} [Monoid K] {x : K} {m j : ℕ} (hx : x ^ m = 1)
    (hj : j ≡ 0 [MOD m]) : x ^ j = 1 := by
  rw [pow_eq_pow_mod j hx, show j % m = 0 % m from hj, ← pow_eq_pow_mod 0 hx, pow_zero]

/-- **Theorem 9.2, the splitting `H = χ_Ξ ⊗ C`, with the two parts.** Let `H` be a Hadamard
matrix over the algebraic numbers whose row `i₀` and column `j₀` consist of ones, whose entries
are `m 2^a`th roots of unity with `m` odd and `a ≥ 1`, and let Condition F hold on both sides.
Then there are an abelian group `Ξ` of odd order, an integer `n ≥ 1` with `q = |Ξ| n`, a
bijection of the rows of `H` with `Ξ × [n]` and one of its columns with `Ξ^ × [n]` (read through
`Fin t ≃ Ξ` and `Fin t ≃ Ξ^`) such that `H((α,x),(β,y)) = χ(α,β) C(x,y)`, where `χ(α,β) = β(α)`
is the character table of `Ξ` and `C` is a Hadamard matrix of order `n` whose entries have
two-power order and which has a row and a column of ones, those of the row `i₀` and the column
`j₀`. In these coordinates `H_odd = χ ⊗ J_n` and `H_two = J_{|Ξ|} ⊗ C`, and the pair `(α, x)`
of a row is the pair of its class of equal rows of `H_odd` and its class of equal rows of
`H_two`, and likewise for the columns. -/
theorem splitting_parts_of_conditionF {q : ℕ} (H : Fin q → Fin q → Qbar) (qPos : 0 < q)
    (had : IsButsonHadamard (Matrix.of H))
    (m a : ℕ) (mOdd : Odd m) (aPos : 0 < a) (root : ∀ i j, H i j ^ (m * 2 ^ a) = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (hF : ConditionF (Matrix.of H) (m * 2 ^ a)) :
    ∃ (t n : ℕ) (χ : Matrix (Fin t) (Fin t) Qbar) (C : Matrix (Fin n) (Fin n) Qbar)
      (row column : Fin q ≃ Fin t × Fin n) (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (oddRows : Fin t ≃ G) (oddColumns : Fin t ≃ (G →* ℂˣ)),
      Odd (Nat.card G) ∧ 0 < n ∧ q = Nat.card G * n ∧
      (∀ i j, H i j = χ (row i).1 (column j).1 * C (row i).2 (column j).2) ∧
      (∀ α β, SymPlGH.Bridge.qbarComplexEmbedding (χ α β) = (oddColumns β (oddRows α) : ℂ)) ∧
      (∀ α β, χ α β ^ m = 1) ∧
      IsButsonHadamard C ∧ (∀ x y, C x y ^ (2 ^ a : ℕ) = 1) ∧
      (∀ y, C (row i₀).2 y = 1) ∧ (∀ x, C x (column j₀).2 = 1) ∧
      (∀ jo : ℕ, jo ≡ 1 [MOD m] → jo ≡ 0 [MOD 2 ^ a] →
        (∀ i j, H i j ^ jo = χ (row i).1 (column j).1) ∧
        (∀ i i', (row i).1 = (row i').1 ↔ ∀ j, H i j ^ jo = H i' j ^ jo) ∧
        (∀ j j', (column j).1 = (column j').1 ↔ ∀ i, H i j ^ jo = H i j' ^ jo)) ∧
      (∀ jt : ℕ, jt ≡ 0 [MOD m] → jt ≡ 1 [MOD 2 ^ a] →
        (∀ i j, H i j ^ jt = C (row i).2 (column j).2) ∧
        (∀ i i', (row i).2 = (row i').2 ↔ ∀ j, H i j ^ jt = H i' j ^ jt) ∧
        (∀ j j', (column j).2 = (column j').2 ↔ ∀ i, H i j ^ jt = H i j' ^ jt)) := by
  obtain ⟨t, n, χ, C, row, column, G, iG, fG, oddRows, oddColumns, oddG, nPos, card, tensor,
      readχ, χroot, hadC, Croot⟩ :=
    splitting_of_conditionF H qPos had m a mOdd aPos root i₀ j₀ firstRow firstColumn hF
  have cop : Nat.Coprime m (2 ^ a) :=
    (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr mOdd)).symm
  -- a number that is an `m`th and a `2^a`th root of unity is `1`
  have one_of : ∀ v : Qbar, v ^ m = 1 → v ^ (2 ^ a) = 1 → v = 1 := fun v h1 h2 => by
    have := (pow_gcd_eq_one (m := m) (n := 2 ^ a)).mpr ⟨h1, h2⟩
    rwa [cop, pow_one] at this
  have split_one : ∀ (α β : Fin t) (x y : Fin n), χ α β * C x y = 1 → C x y = 1 := by
    intro α β x y h
    have hv : C x y = (χ α β)⁻¹ := eq_inv_of_mul_eq_one_right h
    refine one_of _ ?_ (Croot x y)
    rw [hv, inv_pow, χroot, inv_one]
  -- the inverse matrix of `H`
  have hH : Matrix.of H * (Matrix.of fun k b => (H b k)⁻¹ / (q : Qbar)) = 1 := by
    have qne : (q : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr qPos.ne'
    ext i j
    rw [Matrix.mul_apply]
    have e := had.2 i j
    simp only [Matrix.of_apply] at e ⊢
    have : ∑ k, H i k * ((H j k)⁻¹ / (q : Qbar)) = (∑ k, H i k * (H j k)⁻¹) / q := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, e, Matrix.one_apply]
    split_ifs <;> simp [qne]
  have rowEq : ∀ {i i' : Fin q}, (∀ j, H i j = H i' j) → i = i' := fun hr =>
    rows_eq_of_mul_eq_one hH fun j => by simpa using hr j
  have colEq : ∀ {j j' : Fin q}, (∀ i, H i j = H i j') → j = j' := fun hc =>
    cols_eq_of_mul_eq_one hH fun i => by simpa using hc i
  -- the rows of `C` at `i₀` and the column of `C` at `j₀`
  have Crow : ∀ y, C (row i₀).2 y = 1 := fun y => by
    have h := firstRow (column.symm ((row i₀).1, y))
    rw [tensor, Equiv.apply_symm_apply] at h
    exact split_one _ _ _ _ h
  have Ccol : ∀ x, C x (column j₀).2 = 1 := fun x => by
    have h := firstColumn (row.symm ((column j₀).1, x))
    rw [tensor, Equiv.apply_symm_apply] at h
    exact split_one _ _ _ _ (by rw [mul_comm]; simpa [mul_comm] using h)
  refine ⟨t, n, χ, C, row, column, G, iG, fG, oddRows, oddColumns, oddG, nPos, card, tensor,
    readχ, χroot, hadC, Croot, Crow, Ccol, ?_, ?_⟩
  · intro jo h1 h0
    have hodd : ∀ i j, H i j ^ jo = χ (row i).1 (column j).1 := fun i j => by
      rw [tensor, mul_pow, pow_eq_self_of_modEq_one (χroot _ _) h1,
        pow_eq_one_of_modEq_zero (Croot _ _) h0, mul_one]
    refine ⟨hodd, fun i i' => ?_, fun j j' => ?_⟩
    · simp only [hodd]
      constructor
      · intro h j; rw [h]
      · intro h
        let i'' := row.symm ((row i').1, (row i).2)
        have e : i'' = i := by
          refine rowEq fun j => ?_
          have hj := h (column.symm (column j))
          simp only [Equiv.apply_symm_apply] at hj
          simp only [i'', tensor, Equiv.apply_symm_apply, hj]
        have := congrArg (fun r => (row r).1) e
        simpa [i''] using this.symm
    · simp only [hodd]
      constructor
      · intro h i; rw [h]
      · intro h
        let j'' := column.symm ((column j').1, (column j).2)
        have e : j'' = j := by
          refine colEq fun i => ?_
          have hi := h (row.symm (row i))
          simp only [Equiv.apply_symm_apply] at hi
          simp only [j'', tensor, Equiv.apply_symm_apply, hi]
        have := congrArg (fun r => (column r).1) e
        simpa [j''] using this.symm
  · intro jt h0 h1
    have htwo : ∀ i j, H i j ^ jt = C (row i).2 (column j).2 := fun i j => by
      rw [tensor, mul_pow, pow_eq_one_of_modEq_zero (χroot _ _) h0,
        pow_eq_self_of_modEq_one (Croot _ _) h1, one_mul]
    refine ⟨htwo, fun i i' => ?_, fun j j' => ?_⟩
    · simp only [htwo]
      constructor
      · intro h j; rw [h]
      · intro h
        let i'' := row.symm ((row i).1, (row i').2)
        have e : i'' = i := by
          refine rowEq fun j => ?_
          have hj := h (column.symm (column j))
          simp only [Equiv.apply_symm_apply] at hj
          simp only [i'', tensor, Equiv.apply_symm_apply, hj]
        have := congrArg (fun r => (row r).2) e
        simpa [i''] using this.symm
    · simp only [htwo]
      constructor
      · intro h i; rw [h]
      · intro h
        let j'' := column.symm ((column j).1, (column j').2)
        have e : j'' = j := by
          refine colEq fun i => ?_
          have hi := h (row.symm (row i))
          simp only [Equiv.apply_symm_apply] at hi
          simp only [j'', tensor, Equiv.apply_symm_apply, hi]
        have := congrArg (fun r => (column r).2) e
        simpa [j''] using this.symm

end SymPlGH.Paper
