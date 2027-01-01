module

public import SymPlGH.Problem.Two.TwoColumnFactorHolant
public import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
public import SymPlGH.Problem.Twin.TwinQuotient

/-!
# Row classes of a rank-two GH factorization

When `M = A Aᵀ` has rank two, the map sending a two-coordinate row of
`A` to the corresponding row of `M` is injective. Thus two rows of
`M` are proportional by a nonzero scalar exactly when their rows in
`A` are. This includes the zero-row class. The induced quotient
equivalence preserves the number of classes used by the GH induction
measure. These are the row-class assertions.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

variable {K : Type} [Field K] {q : ℕ}

/-- Two rows of the factor are proportional by a nonzero scalar. -/
def FactorRowProportional (A : Matrix (Fin q) (Fin 2) K)
    (i j : Fin q) : Prop :=
  ∃ scalar : K, scalar ≠ 0 ∧
    ∀ b : Fin 2, A i b = scalar * A j b

/-- The equivalence of rows of the factor by proportionality. -/
def factorRowSetoid (A : Matrix (Fin q) (Fin 2) K) : Setoid (Fin q) where
  r := FactorRowProportional A
  iseqv := by
    constructor
    · intro i
      refine ⟨1, one_ne_zero, ?_⟩
      intro b
      simp
    · intro i j h
      obtain ⟨scalar, hscalar, hrow⟩ := h
      refine ⟨scalar⁻¹, inv_ne_zero hscalar, ?_⟩
      intro b
      calc
        A j b = scalar⁻¹ * (scalar * A j b) := by simp [hscalar]
        _ = scalar⁻¹ * A i b := by rw [← hrow b]
    · intro i j k hij hjk
      obtain ⟨left, hleft, hleftRow⟩ := hij
      obtain ⟨right, hright, hrightRow⟩ := hjk
      refine ⟨left * right, mul_ne_zero hleft hright, ?_⟩
      intro b
      calc
        A i b = left * A j b := hleftRow b
        _ = left * (right * A k b) := by rw [hrightRow b]
        _ = (left * right) * A k b := by ring

/-- The proportionality classes of rows of the factor. -/
def FactorRowClass (A : Matrix (Fin q) (Fin 2) K) : Type :=
  Quotient (factorRowSetoid A)

/-- `FactorRowClass A` is finite. -/
noncomputable instance factorRowClassFintype
    (A : Matrix (Fin q) (Fin 2) K) : Fintype (FactorRowClass A) := by
  classical
  exact Quotient.fintype (factorRowSetoid A)

end SymPlGH.GHStatement
