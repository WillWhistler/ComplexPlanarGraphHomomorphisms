module

public import SymPlGH.Paper.ReductionTypeOnlyIfPrinted

/-!
# Theorem 11.1(b) with the printed hypotheses

Theorem 11.1(b) in the standing hypothesis of Section 11 as printed: an even period
`N = N_odd 2^t` with `N_odd` odd, the split `K = χ ⊗ C` with `χ` the character table of an
abelian group of odd order and `C` a Hadamard matrix with `2^t`th roots of unity as entries,
and the moments in the product form `μ_d = c_d g_d f_d`, `μ'_d = c'_d g'_d f'_d` with `g_d`,
`g'_d` of the form (Q) and `f_d`, `f'_d` with the values `0` and `2^t`th roots of unity, where
`f_d = 0` whenever the moment `μ_d` is the zero function and `f'_d = 0` whenever `μ'_d` is.
That `t ≥ 1` and that the entries of `χ` are `N_odd`th roots of unity follow from these
hypotheses.

* `TwinnedHadamardBlock.twoExp_pos`: `t ≥ 1`, since the period is even.
* `TwinnedHadamardBlock.outer_pow_oddPeriod`: the entries of `χ` are `N_odd`th roots of unity.
* `TwinnedHadamardBlock.theorem_11_1_b`: Theorem 11.1(b).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}

/-- The exponent of `2` in an even period `N = N_odd 2^t`, `N_odd` odd, is positive. -/
theorem twoExp_pos (T : TwinnedHadamardBlock Ψ) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t) :
    0 < t := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    have he := hN.even
    rw [period, pow_zero, mul_one] at he
    exact absurd he (Nat.not_even_iff_odd.mpr oddPeriodOdd)
  · exact h

/-- In the split `K = χ ⊗ C` at the period `N = N_odd 2^t`, with `χ` the character table of an
abelian group of odd order and `C` with `2^t`th roots of unity as entries, the entries of `χ`
are `N_odd`th roots of unity. -/
theorem outer_pow_oddPeriod (T : TwinnedHadamardBlock Ψ) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (a b : Fin m) : χ a b ^ oddPeriod = 1 := by
  let i0 : Fin T.order := ⟨0, T.order_pos⟩
  have hcore := hN.core_pow (row.symm (a, (row i0).2)) (column.symm (b, (row i0).2))
  rw [tensor, mul_pow, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hcore
  have hC : Cm (row i0).2 (row i0).2 ^ N = 1 := by
    rw [period, mul_comm, pow_mul, innerRoots, one_pow]
  rw [hC, mul_one] at hcore
  have hG : χ a b ^ Nat.card G = 1 := by
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [map_pow, read, map_one, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one',
      map_one, Units.val_one]
  have hgcd : χ a b ^ Nat.gcd N (Nat.card G) = 1 := pow_gcd_eq_one.mpr ⟨hcore, hG⟩
  have hcop : Nat.Coprime (2 ^ t) (Nat.card G) :=
    Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr oddG))
  rw [period, Nat.Coprime.gcd_mul_right_cancel oddPeriod hcop] at hgcd
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left oddPeriod (Nat.card G)
  rw [hk, pow_mul, hgcd, one_pow]

variable (T : TwinnedHadamardBlock Ψ) in
/-- **Theorem 11.1(b)**, with the hypotheses as printed. Let `Ψ` be a bipartite twinned
Hadamard matrix with an even period `N = N_odd 2^t`, `N_odd` odd, with `K = χ ⊗ C` for the
character table `χ` of an abelian group of odd order and a Hadamard matrix `C` whose entries
are `2^t`th roots of unity, and for every degree `d`
`μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`, `μ'_{(β,y)}(d) = c'_d g'_d(β) f'_d(y)` with `g_d`, `g'_d`
of the form (Q) and `f_d`, `f'_d` with the values `0` and `2^t`th roots of unity, where
`f_d = 0` whenever the moment `μ_d` is the zero function and `f'_d = 0` whenever `μ'_d` is.
Then `Ψ` has finite type if and only if the weighted Hadamard matrix `𝒲` with the matrix `C`,
the period `2^t` and the weights built from the functions `f_d`, `f'_d` has finite type. -/
theorem theorem_11_1_b {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (zeroL : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ x, f 0 d x = 0)
    (zeroR : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ x, f 1 d x = 0) :
    FiniteTypeBlock (Matrix.of Ψ) ↔
      (twoPart Cm (T.twoExp_pos hN oddPeriodOdd period) hadC innerRoots f froot).FiniteType :=
  T.finiteTypeBlock_iff_twoPart hN oddPeriodOdd period (T.twoExp_pos hN oddPeriodOdd period) χ Cm
    row column oddRows oddColumns oddG read
    (T.outer_pow_oddPeriod hN period χ Cm row column oddRows oddColumns oddG read innerRoots tensor)
    hadC innerRoots tensor c c' g g' f left right gq gq' froot zeroL zeroR

end TwinnedHadamardBlock

end SymPlGH.Paper
