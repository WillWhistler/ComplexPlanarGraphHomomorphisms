module

public import SymPlGH.Structure.Primary.LinkAlgebra
public import SymPlGH.Core.Finite.FiniteGroupQuadraticDerivative
public import SymPlGH.Paper.QuadraticPhaseSums
public import SymPlGH.Paper.QuadraticPhaseModFour
public import SymPlGH.Paper.PrintedForms.QuadraticSumRatio
public import SymPlGH.Paper.QuadraticPhaseClosure
public import SymPlGH.Paper.QuadraticOddPartPrinted

/-!
# Printed statements of Section 10, each as one theorem

* `lemma_10_3_printed`: Lemma 10.3 (the link).
* `lemma_10_7_printed`: Lemma 10.7 (the bicharacter).
* `lemma_10_8_printed`: Lemma 10.8 (quadratic sums).
* `lemma_10_9_printed`: Lemma 10.9 (closure of the form (Q)).
* `lemma_10_10_printed`: Lemma 10.10 (the odd parts are quadratic phases).
-/

@[expose] public section

noncomputable section

universe u v

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH SymPlGH.TwoSorted SymPlGH.Core
open SymPlGH.Paper.QuadraticPhase
open scoped Classical Matrix BigOperators

/-- **Lemma 10.3** (the link). Let `H = A ⊗ C` in the coordinates `row`, `col`, the colour `i`
having the class `(α, x) = row i`. With the multiplicities of the two bundles `j_two` and
`-j_two` (exponents that kill `A` and are orthogonal for the rows of `C`), the sum over the
new vertex is `|Ξ| n [x = x'] = m [x = x']`, whatever `α, α'`; with `j_odd` and `-j_odd`
(exponents that kill `C` and are orthogonal for the rows of `A`) it is `m [α = α']`,
whatever `x, x'`. In both cases the new vertex is neutral: its degree `j + (-j)` is divisible by
every period `N` (also with `-j` read as the multiplicity `N - j`, for `j ≤ N`). -/
theorem lemma_10_3_printed {K : Type} [Field K] {m n' q : ℕ} (A : Fin m → Fin m → K)
    (C : Fin n' → Fin n' → K) (row col : Fin q ≃ Fin m × Fin n') :
    (∀ α β : ℕ, (∀ a b, A a b ^ α = 1) → (∀ a b, A a b ^ β = 1) →
      (∀ x x', ∑ y, C x y ^ α * C x' y ^ β = if x = x' then (n' : K) else 0) →
      ∀ i i', (∑ j, (A (row i).1 (col j).1 * C (row i).2 (col j).2) ^ α *
          (A (row i').1 (col j).1 * C (row i').2 (col j).2) ^ β) =
        (m : K) * if (row i).2 = (row i').2 then (n' : K) else 0) ∧
    (∀ α β : ℕ, (∀ x y, C x y ^ α = 1) → (∀ x y, C x y ^ β = 1) →
      (∀ a a', ∑ b, A a b ^ α * A a' b ^ β = if a = a' then (m : K) else 0) →
      ∀ i i', (∑ j, (A (row i).1 (col j).1 * C (row i).2 (col j).2) ^ α *
          (A (row i').1 (col j).1 * C (row i').2 (col j).2) ^ β) =
        (n' : K) * if (row i).1 = (row i').1 then (m : K) else 0) ∧
    (∀ (N : ℕ) (j : ℤ), (N : ℤ) ∣ j + -j) ∧
    (∀ N j : ℕ, j ≤ N → N ∣ j + (N - j)) := by
  refine ⟨fun α β hα hβ orth i i' => Structure.Primary.linkFactor A C row col α β hα hβ orth i i',
    fun α β hα hβ orth i i' => ?_, fun N j => by rw [add_neg_cancel]; exact dvd_zero _,
    fun N j hj => by rw [Nat.add_sub_cancel' hj]⟩
  have := Structure.Primary.linkFactor C A (row.trans (Equiv.prodComm _ _))
    (col.trans (Equiv.prodComm _ _)) α β hα hβ orth i i'
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at this
  refine (Finset.sum_congr rfl fun j _ => by ring).trans (this.trans ?_)
  congr 1

/-- **Lemma 10.7** (quadratic phases: the bicharacter). Let `z` be a function on an abelian group with values in
a commutative group (for instance of absolute value one in `ℂ`), with `z(0) = 1`, and let
`β(u, v) = z(u + v) / (z(u) z(v))`. Then `β` is a bicharacter if and only if the second
difference `Δ_u Δ_v z(x)` does not depend on `x`, for all `u, v`; and it is then equal to
`β(u, v)`. -/
theorem lemma_10_7_printed {A : Type u} {C : Type v} [AddCommGroup A] [CommGroup C] (z : A → C)
    (zero : z 0 = 1) :
    ((∀ a b c, groupPolar z (a + b) c = groupPolar z a c * groupPolar z b c) ∧
        (∀ a b c, groupPolar z a (b + c) = groupPolar z a b * groupPolar z a c) ↔
      ∀ u v x x', groupSecondDerivative z u v x = groupSecondDerivative z u v x') ∧
    ((∀ u v x x', groupSecondDerivative z u v x = groupSecondDerivative z u v x') →
      ∀ u v x, groupSecondDerivative z u v x = groupPolar z u v) := by
  have atZero (u v : A) : groupSecondDerivative z u v 0 = groupPolar z u v := by
    simp only [groupSecondDerivative, groupPolar, zero, zero_add]
    rw [div_div, one_div, inv_mul_eq_div]
  have key : (∀ u v x x', groupSecondDerivative z u v x = groupSecondDerivative z u v x') →
      ∀ u v x, groupSecondDerivative z u v x = groupPolar z u v :=
    fun h u v x => (h u v x 0).trans (atZero u v)
  refine ⟨?_, key⟩
  rw [← groupSecondDerivative_constant_iff_bicharacter]
  exact ⟨fun h u v x x' => (h u v x).trans (h u v x').symm, key⟩

/-- **Lemma 10.8** (sums of quadratic phases). (a) Let `z` be a quadratic phase on a coset `a₀ + K`
(for instance on the whole group, with `z(0) = 1`), with the radical of its bicharacter: the
sum of `z` against a character `ψ` (for instance the trivial one) is zero if
`z ψ` is not identically one on the radical, and otherwise has the squared absolute value
`|K| |rad β|`. (b) For `Φ` of the form (Q) on `Ξ × Ξ'`, any two nonzero values of
`u ↦ ∑_{u'} Φ(u, u')` differ by a root of unity whose order divides twice the exponent of `Ξ`.
(c) For a quadratic phase with fourth roots of unity as values on a vector space over `𝔽₂`
of finite dimension, the sum is zero or a fourth root of unity times a power of `1 + i`. -/
theorem lemma_10_8_printed :
    (∀ {A : Type u} [AddCommGroup A] [Fintype A] {K : AddSubgroup A} {a₀ : A} {z : A → ℂ}
      (hz : IsQuadraticPhase K a₀ z) (ψ : AddChar A ℂ),
      ((Complex.normSq (cosetSum K a₀ z ψ) : ℝ) : ℂ) =
        if ∀ w : hz.radical, normalized K a₀ z w * ψ (w : K) = 1 then
          (Fintype.card K * Fintype.card hz.radical : ℂ) else 0) ∧
    (∀ {A B : Type u} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
      {Φ : A × B → ℂ}, IsQuadraticMark Φ → ∀ {u u' : A},
      ∑ v : B, Φ (u, v) ≠ 0 → ∑ v : B, Φ (u', v) ≠ 0 →
      IsOfFinOrder ((∑ v : B, Φ (u, v)) / ∑ v : B, Φ (u', v)) ∧
        orderOf ((∑ v : B, Φ (u, v)) / ∑ v : B, Φ (u', v)) ∣ 2 * AddMonoid.exponent A) ∧
    (∀ {V : Type u} [AddCommGroup V] [Fintype V], (∀ x : V, 2 • x = 0) →
      ∀ (Q : V → ZMod 4), IsQuadraticPhase ⊤ 0 (fun x => Complex.I ^ (Q x).val) →
      (∑ x, Complex.I ^ (Q x).val) = 0 ∨
        ∃ (k : ℕ) (w : ℂ), w ^ 4 = 1 ∧ (∑ x, Complex.I ^ (Q x).val) = w * (1 + Complex.I) ^ k) := by
  refine ⟨fun hz ψ => hz.normSq_cosetSum ψ, fun hΦ _ _ hu hu' => hΦ.orderOf_sum_snd_div_dvd hu hu',
    fun h2 Q hz => (quadSum_modFour h2 Q hz).2⟩

/-- **Lemma 10.9** (closure of quadratic phases). The functions of the form (Q) on finite abelian
groups are closed under products of two functions on one group, under composition with a
homomorphism, and under summing one coordinate of a product. -/
theorem lemma_10_9_printed :
    (∀ {A : Type u} [AddCommGroup A] {f g : A → ℂ}, IsQuadraticMark f → IsQuadraticMark g →
      IsQuadraticMark (fun a => f a * g a)) ∧
    (∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] {f : A → ℂ}, IsQuadraticMark f →
      ∀ φ : B →+ A, IsQuadraticMark (fun b => f (φ b))) ∧
    (∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
      {m : A × B → ℂ}, IsQuadraticMark m → IsQuadraticMark (fun a => ∑ b : B, m (a, b))) :=
  ⟨fun hf hg => hf.mul hg, fun hf φ => hf.comp φ, fun hm => hm.sum_snd⟩

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock Ψ}

/-- **Lemma 10.10** (the odd part of a moment is a quadratic phase). Let `Ψ` be a bipartite twinned
Hadamard matrix of finite type, in the setting of Theorem 10.1. For all degrees
`d₁, …, d_k` the product `g_{d₁} ⋯ g_{d_k}` of the functions of Theorem 10.1 for the left side,
read on `Ξ`, is zero, or a quadratic phase on a coset of a subgroup and zero outside it; and
the same holds for the right side, read on `Ξ^`. In particular (one degree) each `g_d` is a
quadratic phase on its coset. -/
theorem lemma_10_10_printed (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2) :
    (∀ g : ℕ → Fin m → Qbar,
      (∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ a, g d a = 1) →
      (∀ d, (∃ i, T.sideMoment 0 i d ≠ 0) → ∃ (c : Qbar) (f : Fin n → Qbar), c ≠ 0 ∧
        (∀ a b, T.sideMoment 0 (row.symm (a, b)) d = c * g d a * f b) ∧
        (∀ a, g d a ≠ 0 → g d a ^ oddPeriod = 1)) →
      ∀ ds : List ℕ,
        let z := fun a : Additive G =>
          SymPlGH.Bridge.qbarComplexEmbedding ((ds.map fun d => g d (oddRows.symm a.toMul)).prod)
        (∀ a, z a = 0) ∨ ∃ (K : AddSubgroup (Additive G)) (a₀ : Additive G),
          (∀ a, z a ≠ 0 ↔ a - a₀ ∈ K) ∧ IsQuadraticPhase K a₀ z) ∧
    (∀ g : ℕ → Fin m → Qbar,
      (∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ a, g d a = 1) →
      (∀ d, (∃ i, T.sideMoment 1 i d ≠ 0) → ∃ (c : Qbar) (f : Fin n → Qbar), c ≠ 0 ∧
        (∀ a b, T.sideMoment 1 (column.symm (a, b)) d = c * g d a * f b) ∧
        (∀ a, g d a ≠ 0 → g d a ^ oddPeriod = 1)) →
      ∀ ds : List ℕ,
        let z := fun a : Additive (G →* ℂˣ) =>
          SymPlGH.Bridge.qbarComplexEmbedding
            ((ds.map fun d => g d (oddColumns.symm a.toMul)).prod)
        (∀ a, z a = 0) ∨ ∃ (K : AddSubgroup (Additive (G →* ℂˣ))) (a₀ : Additive (G →* ℂˣ)),
          (∀ a, z a ≠ 0 ↔ a - a₀ ∈ K) ∧ IsQuadraticPhase K a₀ z) :=
  ⟨fun g zero form ds => leftOddPart_quadratic ft hN oddPeriodOdd period χ Cm row column oddRows
      oddColumns oddG read outerRoots hadC innerRoots tensor g zero form ds,
    fun g zero form ds => rightOddPart_quadratic ft hN oddPeriodOdd period χ Cm row column
      oddRows oddColumns oddG read outerRoots hadC innerRoots tensor g zero form ds⟩

end TwinnedHadamardBlock

end SymPlGH.Paper
