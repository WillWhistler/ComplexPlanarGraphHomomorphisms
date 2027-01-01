module

public import SymPlGH.Core.RectangularTraceRadical
public import SymPlGH.Core.VisibleTraceForm
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Finite-domain matrix operator families

A family gives a linear space of matrices between each pair of boundary
widths. It contains identity matrices and is closed under matrix
composition. The generic rectangular trace construction then supplies
negligible subspaces at every pair of widths. These subspaces are stable
under composition and form an ideal of the operator family.

The structure records only algebraic closure, not that actual planar
gadgets populate the family.
-/

@[expose] public section

namespace SymPlGH

/-- A collection of linear operator spaces on finite-domain boundary
states, with identities and vertical-composition closure. -/
structure MatrixOperatorFamily (F : Type*) [Field F] (d : ℕ) where
  hom : (input output : ℕ) →
    Submodule F (Matrix (Fin output → Fin d) (Fin input → Fin d) F)
  identity_mem : ∀ width,
    (1 : Matrix (Fin width → Fin d) (Fin width → Fin d) F) ∈
      hom width width
  compose_mem : ∀ {a b c : ℕ}
      {X : Matrix (Fin b → Fin d) (Fin a → Fin d) F}
      {Y : Matrix (Fin c → Fin d) (Fin b → Fin d) F},
    X ∈ hom a b → Y ∈ hom b c → Y * X ∈ hom a c

namespace MatrixOperatorFamily

variable {F : Type*} [Field F] {d : ℕ}
variable (P : MatrixOperatorFamily F d)

/-- The trace-negligible operators between two widths. -/
def negligible (a b : ℕ) : Submodule F (P.hom a b) :=
  matrixTraceLeftRadical (P.hom a b) (P.hom b a)

/-- A negligible operator stays negligible after composing an operator
on its output side. -/
theorem negligible_comp_left
    {a b c : ℕ}
    (x : P.hom a b) (hx : x ∈ P.negligible a b)
    (y : P.hom b c) :
    (⟨y.1 * x.1, P.compose_mem x.2 y.2⟩ : P.hom a c) ∈
      P.negligible a c := by
  apply matrixTraceLeftRadical_mul_left
    (P.hom a b) (P.hom b a)
    (P.hom a c) (P.hom c a) y.1
    (by
      intro z hz
      exact P.compose_mem hz y.2)
    (by
      intro z hz
      exact P.compose_mem y.2 hz)
    x hx

/-- A negligible operator stays negligible after composing an operator
on its input side. -/
theorem negligible_comp_right
    {a b c : ℕ}
    (x : P.hom a b) (hx : x ∈ P.negligible a b)
    (y : P.hom c a) :
    (⟨x.1 * y.1, P.compose_mem y.2 x.2⟩ : P.hom c b) ∈
      P.negligible c b := by
  apply matrixTraceLeftRadical_mul_right
    (P.hom a b) (P.hom b a)
    (P.hom c b) (P.hom b c) y.1
    (by
      intro z hz
      exact P.compose_mem y.2 hz)
    (by
      intro z hz
      exact P.compose_mem hz y.2)
    x hx

/-- The square operator space is an algebra of matrices. -/
def endAlgebra (width : ℕ) :
    Subalgebra F (Matrix (Fin width → Fin d) (Fin width → Fin d) F) where
  carrier := P.hom width width
  zero_mem' := (P.hom width width).zero_mem
  add_mem' := (P.hom width width).add_mem
  one_mem' := P.identity_mem width
  mul_mem' := by
    intro x y hx hy
    exact P.compose_mem hy hx
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact (P.hom width width).smul_mem c (P.identity_mem width)

/-- A matrix lies in the endomorphism algebra exactly when it lies in the square hom space. -/
@[simp]
theorem mem_endAlgebra_iff (width : ℕ)
    (M : Matrix (Fin width → Fin d) (Fin width → Fin d) F) :
    M ∈ P.endAlgebra width ↔ M ∈ P.hom width width := Iff.rfl

/-- The square hom space and its matrix subalgebra have the same
underlying operators and linear structure. -/
def endHomEquiv (width : ℕ) :
    P.hom width width ≃ₗ[F] P.endAlgebra width where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

end MatrixOperatorFamily

end SymPlGH
