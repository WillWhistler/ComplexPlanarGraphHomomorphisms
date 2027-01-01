module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherPhysicalOne
public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery

/-!
# Algebraic interpolation of diagonal recognizers

Kowalczyk's Lemma 50 replaces every occurrence of one diagonal
recognizer `[x,0,y]` by the same selected two-port finisher
`[xᵢ,0,yᵢ]`. With `n` occurrences, each answer is a homogeneous
degree-`n` polynomial in its two nonzero diagonal weights. The
matrix below is the exact interpolation system. Distinct projective
slopes and nonzero second weights make it invertible. Producing those
finisher signatures and printing their planar queries remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix BigOperators

variable {K : Type*} [Field K]

/-- A value with `n` identical diagonal recognizer occurrences,
grouped by the number assigned zero. -/
def guoWilliamsDiagonalHomogeneousValue
    {n : ℕ} (coefficient : Fin (n + 1) → K) (x y : K) : K :=
  ∑ j : Fin (n + 1),
    coefficient j * x ^ j.val * y ^ (n - j.val)

/-- Group any finite assignment sum by its number of zero-coloured
diagonal recognizers. The base weights may contain all other vertices
and edges of a Holant instance. -/
noncomputable def guoWilliamsDiagonalGroupedCoefficient
    {n : ℕ} {A : Type*} [Fintype A]
    (weight : A → K) (zeroCount : A → Fin (n + 1))
    (j : Fin (n + 1)) : K := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => zeroCount a = j),
    weight a

/-- The full finite assignment sum has the exact homogeneous form
used by the diagonal interpolation matrix. -/
theorem guoWilliamsDiagonalAssignmentSum_eq_homogeneous
    {n : ℕ} {A : Type*} [Fintype A]
    (weight : A → K) (zeroCount : A → Fin (n + 1))
    (x y : K) :
    (∑ a : A, weight a * x ^ (zeroCount a).val *
      y ^ (n - (zeroCount a).val)) =
      guoWilliamsDiagonalHomogeneousValue
        (guoWilliamsDiagonalGroupedCoefficient weight zeroCount) x y := by
  classical
  simp only [guoWilliamsDiagonalHomogeneousValue,
    guoWilliamsDiagonalGroupedCoefficient]
  symm
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [mul_assoc]

end SymPlGH.Bridge
