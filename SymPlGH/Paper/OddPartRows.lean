module

public import SymPlGH.Structure.Primary.FieldsPhase

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd part of a moment sees only `α`, on both sides (Lemma 10.6)

At the splitting `H((α, x), (β, y)) = χ(α, β) C(x, y)` of Theorem 9.2 (the row and column
bijections `row`, `column`), the quotient `w` of a moment by one of its nonzero entries has
values `0` and `ℓ`-th roots of unity, `ℓ = ℓ_odd 2^ν`, and its odd part is trivial exactly when
its `2^ν`-th power is `1`. Lemma 10.6 says that for `α` in the support the odd part of
`w(α, x)` is the same for all `x` in the support: two nonzero entries `μ(α, x)`, `μ(α, x')` of
one moment have equal `2^ν`-th powers. `oddPart_column` states it for the moments of the right
(column) classes; `oddPart_row` states it for the moments of the left (row) classes, through the
exchange of the two sides; `oddPart_moment` states both.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}

/-- **Lemma 10.6 for the rows.** The odd part of a moment of the left classes is constant on its
section at every `α`: two nonzero entries of the moment at `(α, x)` and `(α, x')` have equal
`2^ν`-th powers. -/
theorem oddPart_row (D : TwinPhaseCompletionData F l r q q) (C : Fin n → Fin n → F.K)
    (row : Fin q ≃ Fin m × Fin n) (sector : Fin m)
    {A : Fin m → Fin m → F.K} {column : Fin q ≃ Fin m × Fin n} {oddPeriod t : ℕ}
    (oddPeriodOdd : Odd oddPeriod)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ oddPeriod = 1) (Croot : ∀ x y, C x y ^ (2 ^ t : ℕ) = 1)
    (hadamard : (Matrix.of fun x y => F.complexEmbedding (C x y)).IsHadamard)
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (divides : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite)
    (d : ℕ) (i j : Fin n)
    (hi : D.normalizedMomentAt false d (row.symm (sector, i)) ≠ 0)
    (hj : D.normalizedMomentAt false d (row.symm (sector, j)) ≠ 0) :
    D.normalizedMomentAt false d (row.symm (sector, i)) ^ (2 ^ t : ℕ) =
      D.normalizedMomentAt false d (row.symm (sector, j)) ^ (2 ^ t : ℕ) := by
  let D' := D.shoreExchanged
  have split' (j i : Fin q) : D'.core j i = (fun x y => A y x) (column j).1 (row i).1 *
      (fun x y => C y x) (column j).2 (row i).2 := split i j
  have roots' : ∀ side d i, D'.normalizedMomentAt side d i = 0 ∨
      D'.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1 := by
    intro side d i
    cases side
    · exact roots true d i
    · exact roots false d i
  have finite' : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D'.normalizedCompletedPalette word).Finite :=
    fun arity word =>
      finite_unmarkedRays_transpose D.normalizedCompletedPalette (fun i => !word i) word (by simp)
        (finite arity _)
  exact oddPart_column D' (fun x y => C y x) row sector (A := fun x y => A y x) (row := column)
    oddPeriodOdd split' (fun x y => Aroot y x) (fun x y => Croot y x) hadamard.transpose
    outerHadamard.transpose divides roots' finite' d i j hi hj

/-- **Lemma 10.6 (the odd part sees only `α`).** On either side, two nonzero entries of a moment
at `(α, x)` and `(α, x')` have equal `2^ν`-th powers: the odd part of the moment divided by one of
its nonzero entries depends on `α` only. `side = true` is the side of the columns, read through
`column`; `side = false` is the side of the rows, read through `row`. -/
theorem oddPart_moment (D : TwinPhaseCompletionData F l r q q) (A : Fin m → Fin m → F.K)
    (C : Fin n → Fin n → F.K) (row column : Fin q ≃ Fin m × Fin n) {oddPeriod t : ℕ}
    (oddPeriodOdd : Odd oddPeriod)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ a b, A a b ^ oddPeriod = 1) (Croot : ∀ x y, C x y ^ (2 ^ t : ℕ) = 1)
    (hadamard : (Matrix.of fun x y => F.complexEmbedding (C x y)).IsHadamard)
    (outerHadamard : Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)))
    (divides : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite)
    (side : Bool) (d : ℕ) (sector : Fin m) (i j : Fin n) :
    let index : Fin m × Fin n → Fin q := if side then column.symm else row.symm
    D.normalizedMomentAt side d (index (sector, i)) ≠ 0 →
      D.normalizedMomentAt side d (index (sector, j)) ≠ 0 →
      D.normalizedMomentAt side d (index (sector, i)) ^ (2 ^ t : ℕ) =
        D.normalizedMomentAt side d (index (sector, j)) ^ (2 ^ t : ℕ) := by
  intro index hi hj
  cases side
  · exact oddPart_row D C row sector oddPeriodOdd split Aroot Croot hadamard outerHadamard divides
      roots finite d i j hi hj
  · exact oddPart_column D C column sector oddPeriodOdd split Aroot Croot hadamard outerHadamard
      divides roots finite d i j hi hj

end SymPlGH.Structure.Primary
