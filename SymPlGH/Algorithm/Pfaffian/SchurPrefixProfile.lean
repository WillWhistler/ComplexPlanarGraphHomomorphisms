module

public import SymPlGH.Algorithm.Pfaffian.AdaptiveSchurPrefixExtension

/-!
# Profiles for an iterated adaptive Pfaffian Schur elimination

The eliminated index type grows by one two-vertex block at each
successful pivot. A profile records a permutation of the fixed original
matrix into eliminated and residual indices, invertibility of its
eliminated principal block, and equality of the physical current matrix
with the resulting Schur complement.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- A nested finite index for the pivot pairs eliminated so far. -/
def PfaffianPrefixIndex : ℕ → Type
  | 0 => Fin 0
  | k + 1 => Sum (PfaffianPrefixIndex k) (Fin 2)

instance (k : ℕ) : Fintype (PfaffianPrefixIndex k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ k ih =>
      change Fintype (PfaffianPrefixIndex k ⊕ Fin 2)
      letI : Fintype (PfaffianPrefixIndex k) := ih
      infer_instance

instance (k : ℕ) :
    DecidableEq (PfaffianPrefixIndex k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq (Fin 0))
  | succ k ih =>
      change DecidableEq (PfaffianPrefixIndex k ⊕ Fin 2)
      letI : DecidableEq (PfaffianPrefixIndex k) := ih
      infer_instance

instance : IsEmpty (PfaffianPrefixIndex 0) :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- The prefix index type of length `k` has `2 * k` elements. -/
theorem card_pfaffianPrefixIndex (k : ℕ) :
    Fintype.card (PfaffianPrefixIndex k) =
      2 * k := by
  induction k with
  | zero =>
      exact Fintype.card_eq_zero
        (α := PfaffianPrefixIndex 0)
  | succ k ih =>
      simp only [PfaffianPrefixIndex,
        Fintype.card_sum, Fintype.card_fin,
        ih]
      omega

/-- The algebraic state invariant for the current physical matrix. -/
structure PfaffianSchurProfile
    {K : Type*} [Field K]
    (N k m : ℕ)
    (original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K)
    (current : Matrix (Fin (2 * m))
      (Fin (2 * m)) K) where
  order : Sum (PfaffianPrefixIndex k)
    (Fin (2 * m)) ≃ Fin (2 * N)
  prefixInvertible : Invertible
    ((original.submatrix order order).toBlocks₁₁)
  current_eq :
    let O := original.submatrix order order
    letI : Invertible O.toBlocks₁₁ := prefixInvertible
    current = O.toBlocks₂₂ -
      O.toBlocks₂₁ * ⅟O.toBlocks₁₁ * O.toBlocks₁₂

/-- A Schur profile uses at most half the original size of pivots. -/
theorem PfaffianSchurProfile.pivots_le_original_halfSize
    {K : Type*} [Field K]
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K}
    {current : Matrix (Fin (2 * m))
      (Fin (2 * m)) K}
    (profile : PfaffianSchurProfile N k m
      original current) : k ≤ N := by
  have hcard := Fintype.card_congr profile.order
  simp only [Fintype.card_sum,
    Fintype.card_fin,
    card_pfaffianPrefixIndex] at hcard
  omega

/-- The empty eliminated prefix is invertible, and its Schur residual
is the entire original matrix. -/
noncomputable def PfaffianSchurProfile.initial
    {K : Type*} [Field K]
    (N : ℕ)
    (original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K) :
    PfaffianSchurProfile N 0 N original original := by
  let order : Sum (PfaffianPrefixIndex 0)
      (Fin (2 * N)) ≃ Fin (2 * N) :=
    Equiv.emptySum _ _
  let O := original.submatrix order order
  have hA : O.toBlocks₁₁ =
      (1 : Matrix (PfaffianPrefixIndex 0)
        (PfaffianPrefixIndex 0) K) := by
    ext i
    exact isEmptyElim i
  let prefixInvertible : Invertible O.toBlocks₁₁ := by
    rw [hA]
    exact invertibleOne
  refine ⟨order, prefixInvertible, ?_⟩
  letI : Invertible O.toBlocks₁₁ :=
    prefixInvertible
  have hC : O.toBlocks₂₁ = 0 := by
    ext i j
    exact isEmptyElim j
  have hD : O.toBlocks₂₂ = original := by
    ext i j
    rfl
  change original = O.toBlocks₂₂ -
    O.toBlocks₂₁ * ⅟O.toBlocks₁₁ * O.toBlocks₁₂
  rw [hC, hD]
  simp

end SymPlGH.Algorithm.Pfaffian
