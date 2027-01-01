module

public import SymPlGH.Problem.MatrixRelabelMeasure
public import SymPlGH.Problem.DiagonalGauge

/-!
# Moment-gauged twin splitting

The splitting construction uses a quotient with diagonal
entries one, nonzero twin amplitudes and a package of incidence moments.
This module records that exact algebraic resource and the derived matrix
`X_f = D_f N D_f`. The strict measure decrease uses the factorization
and the quotient's reduced rows; it does not assume that a canonical
representative quotient already has diagonal entries one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- A normalized reduced quotient and nonzero row factors for a fixed
GH interaction. The class map is onto, so no unused quotient colour
affects the induction measure. -/
structure TwinSplitDatum {q : ℕ} (P : Presentation q) (m : ℕ) where
  classOf : Fin q → Fin m
  classOf_surjective : Function.Surjective classOf
  amplitude : Fin q → P.field.K
  amplitude_ne_zero : ∀ i, amplitude i ≠ 0
  quotient : SymmetricInteraction P.field.K m
  quotient_reduced : ∀ c d, RowProportional quotient c d → c = d
  quotient_diagonal_one : ∀ c, quotient.table c c = 1
  factorization : ∀ i j,
    P.interaction.table i j =
      amplitude i * amplitude j * quotient.table (classOf i) (classOf j)

/-- All but the last package degrees are positive and even; the last
degree is positive and odd. The list order is retained for a
physical path gadget. -/
structure TwinMomentPackage where
  evenDegrees : List ℕ
  evenDegrees_positive : ∀ n ∈ evenDegrees, 0 < n
  evenDegrees_even : ∀ n ∈ evenDegrees, Even n
  oddDegree : ℕ
  oddDegree_positive : 0 < oddDegree
  oddDegree_odd : Odd oddDegree

/-- The exact moment of one quotient class at a specified incidence
degree, summing the original labelled colours in that class. -/
def TwinSplitDatum.moment {q m : ℕ} {P : Presentation q}
    (D : TwinSplitDatum P m) (c : Fin m) (degree : ℕ) : P.field.K :=
  ∑ i : Fin q,
    if D.classOf i = c then D.amplitude i ^ degree else 0

/-- The supplied factorization contracts the original GH value to
the displayed quotient with its exact incidence moments. -/
theorem TwinSplitDatum.value_eq_degreeWeighted_quotient {q m : ℕ}
    {P : Presentation q} (D : TwinSplitDatum P m)
    (input : PlaneGraphInput) :
    value P input =
      degreeWeightedValue
        (⟨P.field, D.quotient⟩ : Presentation m)
        D.moment input := by
  rw [value_eq_contractedDegreeWeighted P D.quotient D.classOf
    D.amplitude D.factorization input]
  congr 1
  funext c degree
  simp [TwinSplitDatum.moment, contractedWeight]

end SymPlGH.GHStatement
