module

public import SymPlGH.Paper.OrderEight.PlanarValuesHadamard
public import SymPlGH.Paper.QuadraticPhaseTypeTwins

/-!
# Symmetric matrices of order at most eight over the fourth roots of unity

The vocabulary of the classification of Section 46.4 of the paper, for symmetric matrices with
entries in `{±1, ±i}` whose rows are pairwise orthogonal or proportional.

* `IsQuaternaryTwinnedHadamard M`: `M` is symmetric, its entries are fourth roots of unity, and
  any two of its rows are orthogonal or proportional.
* `familyExponent e j k l`: the exponents of the family `C^{ε,j,k,l}` around the matrix of
  order eight, with `ε = (-1)^e`: `C^{ε,j,k,l}(x, x') = C(x, x') ε^{x₁ x'₁} φ(x) φ(x')` and
  `φ(x) = i^{j x₁ + 2 k x₀ + l (x₀ + 2 x₂ + 2 x₀ x₁)}`.
* `EquivalentHere M N`: `M` is obtained from `N` by a renumbering of the colours, a scalar in
  `{±1, ±i}` and possibly complex conjugation.
* `IsOfGroupType M`: for some abelian group `Γ`, a map of the colours onto `Γ` (the twin classes),
  roots of unity `φ` on the colours (the phases), a scalar and a symmetric bicharacter `β` of `Γ`
  of absolute value one whose matrix is Hadamard, `M y z = c φ(y) φ(z) β(a y, a z)`, and every
  moment `γ ↦ ∑_{a y = γ} φ(y)^d` is of the form (Q) (a quadratic mark).
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.OrderEight SymPlGH.Paper.QuadraticPhase
open scoped ComplexConjugate

/-! ### The class of matrices -/

/-- The four fourth roots of unity. -/
def IsFourthRoot (z : ℂ) : Prop := z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I

/-- A symmetric matrix with entries in `{±1, ±i}` whose rows are pairwise orthogonal or
proportional: a nonbipartite twinned Hadamard matrix with such entries. -/
structure IsQuaternaryTwinnedHadamard {C : Type} [Fintype C] (M : Matrix C C ℂ) : Prop where
  symm : ∀ x y, M x y = M y x
  entry : ∀ x y, IsFourthRoot (M x y)
  rows : ∀ x y, (∑ z, M x z * conj (M y z) = 0) ∨ ∃ t : ℂ, ∀ z, M x z = t * M y z

/-! ### The family around the matrix of order eight -/

/-- The phase exponent `j x₁ + 2 k x₀ + l (x₀ + 2 x₂ + 2 x₀ x₁)` of `φ`. -/
def familyPhase (j : ZMod 4) (k l : ZMod 2) (a : Fin 8) : ZMod 4 :=
  j * lift (bits a).2.1 + 2 * lift k * lift (bits a).1 +
    lift l * (lift (bits a).1 + 2 * lift (bits a).2.2 + 2 * lift (bits a).1 * lift (bits a).2.1)

/-- The exponent of `C^{ε,j,k,l}(a, b)`, with `ε = (-1)^e`. -/
def familyExponent (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a b : Fin 8) : ZMod 4 :=
  exponent a b + 2 * lift e * lift (bits a).2.1 * lift (bits b).2.1 +
    familyPhase j k l a + familyPhase j k l b

/-- `i ^ k` in `ℂ` for `k ∈ ℤ/4`. -/
noncomputable def cpow (k : ZMod 4) : ℂ := Complex.I ^ k.val

/-- A complex matrix from a matrix of exponents in `ℤ/4`. -/
noncomputable def ofExponents {C : Type} (E : C → C → ZMod 4) : Matrix C C ℂ :=
  fun a b => cpow (E a b)

/-- **The family** `C^{ε,j,k,l}`, `ε = (-1)^e`; `C = C^{1,0,0,0}`. -/
noncomputable def family (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) : Matrix (Fin 8) (Fin 8) ℂ :=
  ofExponents (familyExponent e j k l)

/-! ### Equivalence -/

/-- A scalar and complex conjugation: `z ↦ s z` or `z ↦ s conj z`. -/
noncomputable def twist (s : ℂ) (c : Bool) (z : ℂ) : ℂ := s * (if c then conj z else z)

/-- `M` is **equivalent here** to `N`: it is obtained from `N` by a renumbering of the colours, a
scalar in `{±1, ±i}` and possibly complex conjugation. -/
def EquivalentHere {C D : Type} (M : Matrix C C ℂ) (N : Matrix D D ℂ) : Prop :=
  ∃ (σ : C ≃ D) (s : ℂ) (c : Bool), IsFourthRoot s ∧ ∀ x y, M x y = twist s c (N (σ x) (σ y))

/-! ### Group type -/

open scoped Classical in
/-- **Group type**: `M y z = c φ(y) φ(z) β(a y, a z)` with `a` a map of the colours onto a finite
abelian group `Γ`, `φ` roots of unity of a common order, `β` a symmetric bicharacter of `Γ` of
absolute value one whose matrix is Hadamard, and every moment of the form (Q). -/
def IsOfGroupType {C : Type} [Fintype C] (M : Matrix C C ℂ) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ) (a : C → Γ) (φ : C → ℂ) (N : ℕ)
    (β : Γ → Γ → ℂ) (c : ℂ),
    Function.Surjective a ∧ 0 < N ∧ (∀ y, φ y ^ N = 1) ∧ IsUnitBichar β ∧
    (∀ u v, β u v = β v u) ∧
    (∀ u v, ∑ w, β u w * conj (β v w) = if u = v then (Fintype.card Γ : ℂ) else 0) ∧
    (∀ d, IsQuadraticMark (twinMoment a φ d)) ∧
    ∀ y z, M y z = c * φ y * φ z * β (a y) (a z)

end SymPlGH.Paper.OrderEightFamily
