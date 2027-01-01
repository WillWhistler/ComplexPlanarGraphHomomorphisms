module

public import SymPlGH.Algorithm.Pfaffian.MatchingNormalization

/-!
# Signed Pfaffian expansion by perfect edge sets

The ordered Pfaffian matching sum can be grouped by its underlying
labelled perfect edge set without assuming any Kasteleyn sign property.
Each set receives the normalized sum of the signs of its ordered
representations. This isolates the exact coefficient that a planar sign
theorem must control.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- The normalized signed coefficient of a perfect labelled edge set in
the Pfaffian expansion. -/
def matchingCoefficient
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e)) : K :=
  (2 ^ m * (Nat.factorial m : K))⁻¹ *
    ∑ representation : OrderedRepresentation edges selected,
      ((matchingSign edges representation.val.1
        representation.val.2 : ℤ) : K)

/-- Regroup the signed ordered terms by their perfect selected set. -/
theorem signedMatching_sum_by_fiber
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    (∑ σ : Equiv.Perm (Fin (2 * m)),
      ∑ choice : {choice : Fin m → Fin e //
          IsMatchingChoice edges σ choice},
        (matchingSign edges σ choice.val : ℤ) *
          ∏ edge ∈ selectedEdges choice.val,
            (edges edge).weight) =
      ∑ selected : {selected : Finset (Fin e) //
          IsPerfectSelection edges selected},
        ∑ representation : OrderedRepresentation edges selected.val,
          (matchingSign edges representation.val.1
            representation.val.2 : ℤ) *
            ∏ edge ∈ selected.val, (edges edge).weight := by
  classical
  let leftWeight : OrderedMatching edges → K := fun representation =>
    (matchingSign edges representation.1 representation.2.val : ℤ) *
      ∏ edge ∈ selectedEdges representation.2.val,
        (edges edge).weight
  let rightWeight : PerfectMatchingFibers edges → K := fun fiber =>
    (matchingSign edges fiber.2.val.1 fiber.2.val.2 : ℤ) *
      ∏ edge ∈ fiber.1.val, (edges edge).weight
  have hsum := Fintype.sum_equiv (matchingFiberEquiv edges)
    leftWeight rightWeight (fun representation => rfl)
  rw [Fintype.sum_sigma] at hsum
  conv_rhs at hsum => rw [Fintype.sum_sigma]
  simpa only [leftWeight, rightWeight] using hsum

/-- The skew-adjacency Pfaffian is a signed weighted sum over perfect
labelled edge sets. No orientation or planarity hypothesis is used. -/
theorem pfaffian_eq_signed_perfectSelections
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    pfaffian (skewAdjacency edges) =
      ∑ selected : {selected : Finset (Fin e) //
          IsPerfectSelection edges selected},
        matchingCoefficient edges selected.val *
          ∏ edge ∈ selected.val, (edges edge).weight := by
  classical
  have hordered :
      pfaffian (skewAdjacency edges) =
        (2 ^ m * (Nat.factorial m : K))⁻¹ *
          ∑ σ : Equiv.Perm (Fin (2 * m)),
            ∑ choice : {choice : Fin m → Fin e //
                IsMatchingChoice edges σ choice},
              (matchingSign edges σ choice.val : ℤ) *
                ∏ edge ∈ selectedEdges choice.val,
                  (edges edge).weight := by
    rw [pfaffian_skewAdjacency_matching_sign]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro choice _
    rw [matchingChoice_weight_prod edges σ choice.val choice.property]
  rw [hordered, signedMatching_sum_by_fiber, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected _
  simp only [matchingCoefficient]
  rw [← Finset.sum_mul]
  ring

/-- A constant sign on the ordered representations of one perfect edge
set becomes exactly that set's coefficient after normalization. -/
theorem matchingCoefficient_eq_of_constant_sign
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (sign : K)
    (hconstant : ∀ representation : OrderedRepresentation edges selected,
      ((matchingSign edges representation.val.1
        representation.val.2 : ℤ) : K) = sign) :
    matchingCoefficient edges selected = sign := by
  classical
  have hcard := orderedRepresentation_card edges selected hperfect
  have hnormalization :
      (2 ^ m * (Nat.factorial m : K)) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  unfold matchingCoefficient
  simp_rw [hconstant]
  rw [Finset.sum_const, Finset.card_univ, hcard]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ hnormalization, one_mul]

/-- Zero-weight perfect selections do not impose a sign equation. This
is the coefficient interface needed when loop rows are represented by
zero-weight placeholder edges. -/
theorem pfaffian_eq_sign_mul_normalizedMatchingPartition_of_supported_coefficients
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (sign : K)
    (hconstant : ∀ selected : Finset (Fin e),
      ∀ _hperfect : IsPerfectSelection edges selected,
        (∏ row ∈ selected, (edges row).weight) ≠ 0 →
          matchingCoefficient edges selected = sign) :
    pfaffian (skewAdjacency edges) =
      sign * normalizedMatchingPartition edges := by
  rw [pfaffian_eq_signed_perfectSelections,
    normalizedMatchingPartition_eq_perfectSelections,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro selected _
  by_cases hweight :
      (∏ row ∈ selected.val, (edges row).weight) = 0
  · simp [hweight]
  · rw [hconstant selected.val selected.property hweight]

end
end SymPlGH.Algorithm.Pfaffian
