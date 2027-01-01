module

public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationFiber

/-!
# Cancelling the ordered-pairing multiplicity

The unsigned Pfaffian matching expansion divides by `2^m * m!`.
Reindexing its ordered terms by their selected perfect edge set exposes
exactly that many representations of each set. Over characteristic zero,
the normalization cancels and leaves one weight product per matching.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- A valid ordered labelled-edge matching. -/
abbrev OrderedMatching {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) : Type :=
  Σ σ : Equiv.Perm (Fin (2 * m)),
    {choice : Fin m → Fin e // IsMatchingChoice edges σ choice}

/-- A perfect selected edge set together with one of its ordered
representations. -/
abbrev PerfectMatchingFibers {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) : Type :=
  Σ selected : {selected : Finset (Fin e) //
      IsPerfectSelection edges selected},
    OrderedRepresentation edges selected.val

/-- Group ordered representations by their underlying labelled edge set. -/
def matchingFiberEquiv {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    OrderedMatching edges ≃ PerfectMatchingFibers edges where
  toFun representation :=
    ⟨⟨selectedEdges representation.2.val,
        matchingChoice_perfectSelection edges representation.1
          representation.2.val representation.2.property⟩,
      ⟨(representation.1, representation.2.val),
        representation.2.property, rfl⟩⟩
  invFun fiber :=
    ⟨fiber.2.val.1, ⟨fiber.2.val.2, fiber.2.property.1⟩⟩
  left_inv representation := by
    cases representation
    rfl
  right_inv fiber := by
    rcases fiber with ⟨⟨selected, hperfect⟩,
      ⟨⟨σ, choice⟩, hmatching, hselected⟩⟩
    cases hselected
    rfl

/-- The ordered sum is the sum of one identical weight over every
representation of each perfect selected set. -/
theorem orderedMatching_sum_by_fiber
    {K : Type} [CommSemiring K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    (∑ σ : Equiv.Perm (Fin (2 * m)),
      ∑ choice : {choice : Fin m → Fin e //
          IsMatchingChoice edges σ choice},
        ∏ edge ∈ selectedEdges choice.val,
          (edges edge).weight) =
      ∑ selected : {selected : Finset (Fin e) //
          IsPerfectSelection edges selected},
        ∑ _representation : OrderedRepresentation edges selected.val,
          ∏ edge ∈ selected.val, (edges edge).weight := by
  classical
  let leftWeight : OrderedMatching edges → K := fun representation =>
    ∏ edge ∈ selectedEdges representation.2.val,
      (edges edge).weight
  let rightWeight : PerfectMatchingFibers edges → K := fun fiber =>
    ∏ edge ∈ fiber.1.val, (edges edge).weight
  have hsum := Fintype.sum_equiv (matchingFiberEquiv edges)
    leftWeight rightWeight (fun representation => rfl)
  rw [Fintype.sum_sigma] at hsum
  conv_rhs at hsum => rw [Fintype.sum_sigma]
  simpa only [leftWeight, rightWeight] using hsum

/-- The normalized unsigned Pfaffian matching sum is the ordinary
weighted sum over perfect labelled-edge sets. The characteristic-zero
hypothesis makes the natural normalization scalar invertible. -/
theorem normalizedMatchingPartition_eq_perfectSelections
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    normalizedMatchingPartition edges =
      ∑ selected : {selected : Finset (Fin e) //
          IsPerfectSelection edges selected},
        ∏ edge ∈ selected.val, (edges edge).weight := by
  classical
  rw [normalizedMatchingPartition_eq_selectedEdges_sum,
    orderedMatching_sum_by_fiber]
  have hnormalization :
      (2 ^ m * (Nat.factorial m : K)) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hcard (selected : {selected : Finset (Fin e) //
      IsPerfectSelection edges selected}) :
      Fintype.card (OrderedRepresentation edges selected.val) =
        2 ^ m * Nat.factorial m :=
    orderedRepresentation_card edges selected.val selected.property
  simp_rw [Finset.sum_const, Finset.card_univ, hcard]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hnormalization, one_mul]

end
end SymPlGH.Algorithm.Pfaffian
