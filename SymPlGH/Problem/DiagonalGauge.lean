module

public import SymPlGH.Problem.MatrixRelabelMeasure
public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# Diagonal gauges of a symmetric GH interaction

An edge of `D_t M D_t` contributes one factor of `t` at each end. The
resulting vertex factor is `t` raised to the incidence degree, including
both ends of a loop. A nowhere-zero gauge preserves the proportional-row
classes used by the GH induction measure.
-/

@[expose] public section

namespace PlanarCounting.Statement.MultiGraph

/-- The incidence sum counts both ends of each edge, including a loop. -/
theorem sum_degree {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph V E) :
    (∑ v : V, G.degree v) = 2 * Fintype.card E := by
  classical
  have hsrc :
      (∑ v : V,
        (Finset.univ.filter (fun e : E => G.src e = v)).card) =
        Fintype.card E := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ) (t := Finset.univ)
        (f := G.src) (by simp)).symm
  have hdst :
      (∑ v : V,
        (Finset.univ.filter (fun e : E => G.dst e = v)).card) =
        Fintype.card E := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ) (t := Finset.univ)
        (f := G.dst) (by simp)).symm
  simp only [degree, Finset.sum_add_distrib]
  omega

end PlanarCounting.Statement.MultiGraph

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- A diagonal congruence of a symmetric interaction. -/
def SymmetricInteraction.diagonalGauge {K : Type} [CommSemiring K]
    {q : ℕ} (M : SymmetricInteraction K q) (t : Fin q → K) :
    SymmetricInteraction K q where
  table i j := t i * M.table i j * t j
  symmetric i j := by
    rw [M.symmetric]
    ring

/-- Keep the exact field presentation while gauging its matrix. -/
def Presentation.diagonalGauge {q : ℕ} (P : Presentation q)
    (t : Fin q → P.field.K) : Presentation q where
  field := P.field
  interaction := P.interaction.diagonalGauge t

/-- Two symmetric interactions with the same table are equal. -/
theorem SymmetricInteraction.ext_table {K : Type} {q : ℕ}
    {M N : SymmetricInteraction K q}
    (h : ∀ i j, M.table i j = N.table i j) : M = N := by
  cases M with
  | mk a ha =>
    cases N with
    | mk b hb =>
      have hab : a = b := funext fun i => funext fun j => h i j
      cases hab
      rfl

/-- A nowhere-zero diagonal gauge changes row scalars but not the
proportional-row relation. This includes zero rows. -/
theorem rowProportional_diagonalGauge_iff {K : Type} [Field K]
    {q : ℕ} (M : SymmetricInteraction K q) (t : Fin q → K)
    (ht : ∀ i, t i ≠ 0) (i j : Fin q) :
    RowProportional (M.diagonalGauge t) i j ↔
      RowProportional M i j := by
  constructor
  · rintro ⟨scalar, hscalar, hrow⟩
    refine ⟨(t j / t i) * scalar,
      mul_ne_zero (div_ne_zero (ht j) (ht i)) hscalar, ?_⟩
    intro k
    have hk := hrow k
    change t i * M.table i k * t k =
      scalar * (t j * M.table j k * t k) at hk
    have hcancel : t i * M.table i k =
        scalar * (t j * M.table j k) := by
      apply mul_right_cancel₀ (ht k)
      simpa only [mul_assoc] using hk
    apply (mul_left_cancel₀ (ht i))
    calc
      t i * M.table i k = scalar * (t j * M.table j k) := hcancel
      _ = t i * (((t j / t i) * scalar) * M.table j k) := by
        field_simp [ht i]
  · rintro ⟨scalar, hscalar, hrow⟩
    refine ⟨(t i / t j) * scalar,
      mul_ne_zero (div_ne_zero (ht i) (ht j)) hscalar, ?_⟩
    intro k
    change t i * M.table i k * t k =
      ((t i / t j) * scalar) *
        (t j * M.table j k * t k)
    rw [hrow k]
    field_simp [ht j]

end SymPlGH.GHStatement
