module

public import SymPlGH.Core.GroupedReferenceProductSupport

/-!
# Interchange in a rectangular four-word cut

The two outside words are spectators. An equality at the
original middle crossing therefore gives a rectangular
naturality square at the ordered four-word cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

local notation "I[" T "]" => (1 : Matrix T T ℂ)

/-- Interleave the two different pairs by their middle crossing. -/
abbrev orderedInterchange (A D : Type) [DecidableEq A] [DecidableEq D]
    {B C : Type} (e : Matrix (C × B) (B × C) ℂ) :
    Matrix ((A × C) × (B × D)) ((A × B) × (C × D)) ℂ :=
  let mid := (I[A] ⊗ₖ e).submatrix (Equiv.prodAssoc A C B) (Equiv.prodAssoc A B C)
  (mid ⊗ₖ I[D]).submatrix (Equiv.prodAssoc (A × C) B D).symm (Equiv.prodAssoc (A × B) C D).symm

variable {A B C D A' B' C' D' : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [Fintype C'] [Fintype D'] [DecidableEq D']

omit [Fintype A'] [DecidableEq A'] [Fintype B'] [Fintype C'] [Fintype D'] [DecidableEq D'] in
/-- The spectator placement preserves both inverses of the
actual middle crossing. -/
theorem orderedInterchange_unitary (e : Matrix (C × B) (B × C) ℂ) (iso : eᴴ*e=1) :
    (orderedInterchange A D e)ᴴ * orderedInterchange A D e = 1 ∧
      orderedInterchange A D e * (orderedInterchange A D e)ᴴ = 1 := by
  let mid := (I[A] ⊗ₖ e).submatrix (Equiv.prodAssoc A C B) (Equiv.prodAssoc A B C)
  have midIso : midᴴ * mid = 1 := by
    dsimp only [mid]
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,iso,
      Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  have h : (orderedInterchange A D e)ᴴ * orderedInterchange A D e = 1 := by
    change ((mid ⊗ₖ I[D]).submatrix _ _)ᴴ * (mid ⊗ₖ I[D]).submatrix _ _ = _
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,midIso,
      Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  exact ⟨h,(Matrix.mul_eq_one_comm_of_equiv (Equiv.prodProdProdComm A B C D)).mp h⟩

omit [DecidableEq B] [DecidableEq C] in
/-- The first and final maps keep their original positions
while only the middle maps travel through the exchange. -/
theorem orderedInterchange_natural
    (f : Matrix A A' ℂ) (g : Matrix B B' ℂ) (h : Matrix C C' ℂ) (k : Matrix D D' ℂ)
    (e : Matrix (C × B) (B × C) ℂ) (e' : Matrix (C' × B') (B' × C') ℂ)
    (cross : e * (g ⊗ₖ h) = (h ⊗ₖ g) * e') :
    orderedInterchange A D e * ((f ⊗ₖ g) ⊗ₖ (h ⊗ₖ k)) =
      ((f ⊗ₖ h) ⊗ₖ (g ⊗ₖ k)) * orderedInterchange A' D' e' := by
  let in₀ := (Equiv.prodAssoc (A × B) C D).symm
  let in₁ := (Equiv.prodAssoc (A' × B') C' D').symm
  let out₀ := (Equiv.prodAssoc (A × C) B D).symm
  let out₁ := (Equiv.prodAssoc (A' × C') B' D').symm
  let p₀ := Equiv.prodAssoc A C B
  let p₁ := Equiv.prodAssoc A' C' B'
  let q₀ := Equiv.prodAssoc A B C
  let q₁ := Equiv.prodAssoc A' B' C'
  let left := (I[A] ⊗ₖ e).submatrix p₀ q₀
  let right := (I[A'] ⊗ₖ e').submatrix p₁ q₁
  let U := (f ⊗ₖ (g ⊗ₖ h)).submatrix q₀ q₁
  let V := (f ⊗ₖ (h ⊗ₖ g)).submatrix p₀ p₁
  have first : left * U = V * right := by
    dsimp only [left,U,V,right]
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,cross]
  have enter : ((f ⊗ₖ g) ⊗ₖ (h ⊗ₖ k)) = (U ⊗ₖ k).submatrix in₀ in₁ := by
    ext ⟨⟨a,b⟩,c,d⟩ ⟨⟨a',b'⟩,c',d'⟩
    change (f a a' * g b b') * (h c c' * k d d') = (f a a' * (g b b' * h c c')) * k d d'
    ring
  have exit : ((f ⊗ₖ h) ⊗ₖ (g ⊗ₖ k)) = (V ⊗ₖ k).submatrix out₀ out₁ := by
    ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
    change (f a a' * h c c') * (g b b' * k d d') = (f a a' * (h c c' * g b b')) * k d d'
    ring
  rw [enter,exit]
  change (left ⊗ₖ I[D]).submatrix out₀ in₀ * (U ⊗ₖ k).submatrix in₀ in₁ =
    (V ⊗ₖ k).submatrix out₀ out₁ * (right ⊗ₖ I[D']).submatrix out₁ in₁
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,first]

end SymPlGH.CopyPartition
