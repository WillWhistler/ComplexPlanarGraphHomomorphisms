module

public import SymPlGH.Evaluation.Ordinary.FermionicFibre

/-!
# Multiplication by a vector of a fibre

Lemma 17.27 (left and right multiplication by the two odd generators are commuting odd involutions `l`, `r`),
Theorem 17.23 (left and right multiplication by neutral states give commuting finite-dimensional star algebras);
Lemma 17.16 (the product `F'(μ) J` of a fibre).

On a regular fibre a generated map `μ : N ⊗ A → A` and a vector `x` of the fibre of `N` at `(a, m)` multiply the
vectors of `A` at `(m, b)` on the left (`leftMul`), and a vector of the fibre of `N` at `(m, b)` multiplies on the
right through `ν : A ⊗ N → A` (`rightMul`). A generated map `g` with `g μ = μ' (1 ⊗ g)` carries the left multiplication
by `x` through `μ` to that through `μ'` (`leftMul_natural`), and one with `g ν = ν' (g ⊗ 1)` the right multiplication
(`rightMul_natural`). This holds on every regular fibre, in particular on the fibre over the pairs with vectors of
either exponent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **Left multiplication by a vector of the fibre of `N`** through `μ : N ⊗ A → A`. -/
def leftMul {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a m : Lab} (x : R.Idx N a m → ℂ) (b : Lab)
    (v : R.Idx A m b → ℂ) : R.Idx A a b → ℂ :=
  R.map μ a b *ᵥ (R.J N A a b *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx A k b) m x v)

/-- **Right multiplication by a vector of the fibre of `N`** through `ν : A ⊗ N → A`. -/
def rightMul {N A : Word L} (ν : F.homSpan (.tensor A N) A) {m b : Lab} (x : R.Idx N m b → ℂ) (a : Lab)
    (v : R.Idx A a m → ℂ) : R.Idx A a b → ℂ :=
  R.map ν a b *ᵥ (R.J A N a b *ᵥ relTensorVec (I₁ := fun k => R.Idx A a k) (I₂ := fun k => R.Idx N k b) m v x)

/-- **A generated map intertwining two products carries the left multiplications**: `g μ = μ' (1 ⊗ g)`. -/
theorem leftMul_natural {N A A' : Word L} (μ : F.homSpan (.tensor N A) A) (μ' : F.homSpan (.tensor N A') A')
    (g : F.homSpan A A') (h : g.1 * μ.1 = μ'.1 * ((1 : Mat F.dim N N) ⊗ₖ g.1)) {a m : Lab} (x : R.Idx N a m → ℂ)
    (b : Lab) (v : R.Idx A m b → ℂ) :
    R.map g a b *ᵥ R.leftMul μ x b v = R.leftMul μ' x b (R.map g m b *ᵥ v) := by
  have e : R.map g a b * R.map μ a b =
      R.map μ' a b * R.map ⟨(1 : Mat F.dim N N) ⊗ₖ g.1, F.tensor_mem (F.one_mem N) g.2⟩ a b := by
    rw [← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext h
  simp only [leftMul]
  rw [mulVec_mulVec, e, ← mulVec_mulVec, R.j_natural ⟨1, F.one_mem N⟩ g a b m, R.map_one, one_mulVec]

/-- **A generated map intertwining two right products carries the right multiplications**: `g ν = ν' (g ⊗ 1)`. -/
theorem rightMul_natural {N A A' : Word L} (ν : F.homSpan (.tensor A N) A) (ν' : F.homSpan (.tensor A' N) A')
    (g : F.homSpan A A') (h : g.1 * ν.1 = ν'.1 * (g.1 ⊗ₖ (1 : Mat F.dim N N))) {m b : Lab} (x : R.Idx N m b → ℂ)
    (a : Lab) (v : R.Idx A a m → ℂ) :
    R.map g a b *ᵥ R.rightMul ν x a v = R.rightMul ν' x a (R.map g a m *ᵥ v) := by
  have e : R.map g a b * R.map ν a b =
      R.map ν' a b * R.map ⟨g.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem g.2 (F.one_mem N)⟩ a b := by
    rw [← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext h
  simp only [rightMul]
  rw [mulVec_mulVec, e, ← mulVec_mulVec, R.j_natural g ⟨1, F.one_mem N⟩ a b m, R.map_one, one_mulVec]

/-- **Left multiplication is associative** for an associative product `μ : A ⊗ A → A`: multiplying by `y` and then by
`x` is multiplying by the product of `x` and `y`. -/
theorem leftMul_assoc {A : Word L} (μ : F.homSpan (.tensor A A) A)
    (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim A A)) =
      μ.1 * ((1 : Mat F.dim A A) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim A) (Index F.dim A)))
    {a m m' : Lab} (x : R.Idx A a m → ℂ) (y : R.Idx A m m' → ℂ) (b : Lab) (v : R.Idx A m' b → ℂ) :
    R.leftMul μ x b (R.leftMul μ y b v) = R.leftMul μ (R.leftMul μ x m' y) b v := by
  simp only [leftMul]
  have h1 := R.j_natural ⟨1, F.one_mem A⟩ μ a b m x
    (R.J A A m b *ᵥ relTensorVec (I₁ := fun k => R.Idx A m k) (I₂ := fun k => R.Idx A k b) m' y v)
  have h2 := R.j_natural μ ⟨1, F.one_mem A⟩ a b m'
    (R.J A A a m' *ᵥ relTensorVec (I₁ := fun k => R.Idx A a k) (I₂ := fun k => R.Idx A k m') m x y) v
  rw [R.map_one, one_mulVec] at h1 h2
  have key : R.map μ a b * R.map (⟨(1 : Mat F.dim A A) ⊗ₖ μ.1, F.tensor_mem (F.one_mem A) μ.2⟩ :
        F.homSpan (.tensor A (.tensor A A)) (.tensor A A)) a b *
      R.map (⟨ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim A) (Index F.dim A)), F.read_mem (.assoc A A A)⟩ :
        F.homSpan (.tensor (.tensor A A) A) (.tensor A (.tensor A A))) a b =
      R.map μ a b * R.map (⟨μ.1 ⊗ₖ (1 : Mat F.dim A A), F.tensor_mem μ.2 (F.one_mem A)⟩ :
        F.homSpan (.tensor (.tensor A A) A) (.tensor A A)) a b := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext (by simp only [Matrix.mul_assoc] at hμ ⊢; exact hμ.symm)
  rw [← h1, ← R.J_assoc A A A a m m' b x y v, ← h2]
  simp only [mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, key, Matrix.mul_assoc]

/-- **The unit vector multiplies as the identity** for a unital product `μ (η ⊗ 1) = λ`. -/
theorem leftMul_unit {A : Word L} (μ : F.homSpan (.tensor A A) A) (η : F.homSpan .empty A)
    (hη : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim A A)) = ofEquiv (Equiv.uniqueProd (Index F.dim A) Unit))
    (a b : Lab) (v : R.Idx A a b → ℂ) :
    R.leftMul μ (R.map η a a *ᵥ Pi.single (R.unitPt a) 1) b v = v := by
  simp only [leftMul]
  have h1 := R.j_natural η ⟨1, F.one_mem A⟩ a b a (Pi.single (R.unitPt a) 1) v
  rw [R.map_one, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← R.map_comp]
  have e : (⟨μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim A A)), F.comp_mem (F.tensor_mem η.2 (F.one_mem A)) μ.2⟩ :
      F.homSpan (.tensor .empty A) A) = ⟨ofEquiv (Equiv.uniqueProd (Index F.dim A) Unit), F.read_mem (.unitL A)⟩ :=
    Subtype.ext hη
  rw [e]
  exact R.J_unitL A a b v

end RegularFibre

end SymPlGH.Evaluation.Ordinary
