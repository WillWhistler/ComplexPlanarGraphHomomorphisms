module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCubeWeights

/-!
# Five powers or a small root for Cai–Fu Theorem 7.11

A nonzero projective unary weight either gives five distinct
normalized powers `[1,w^j]` for `0 ≤ j < 5`, or it has order at
most four. The four possible small-order equations are exposed
without choosing roots of unity or invoking an infinite-order
classification.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

private theorem caiFuSmallPowCollision_cases
    {K : Type} [Field K]
    (weight : K) (hweight : weight ≠ 0)
    (first second : Fin 5)
    (hlt : first.val < second.val)
    (heq : weight ^ first.val = weight ^ second.val) :
    weight = 1 ∨ weight = -1 ∨
      weight ^ 2 + weight + 1 = 0 ∨
      weight ^ 2 = -1 := by
  let gap := second.val - first.val
  have hgapLower : 1 ≤ gap := by
    dsimp [gap]
    omega
  have hgapUpper : gap ≤ 4 := by
    dsimp [gap]
    omega
  have hsum : first.val + gap = second.val := by
    dsimp [gap]
    omega
  have hpowGap : weight ^ gap = 1 := by
    have hmul :
        weight ^ first.val * 1 =
          weight ^ first.val * weight ^ gap := by
      calc
        weight ^ first.val * 1 =
            weight ^ first.val := by ring
        _ = weight ^ second.val := heq
        _ = weight ^ first.val * weight ^ gap := by
          rw [← pow_add, hsum]
    exact mul_left_cancel₀ (pow_ne_zero _ hweight) hmul.symm
  interval_cases gap
  · exact Or.inl (by simpa using hpowGap)
  · have hfactor :
        (weight - 1) * (weight + 1) = 0 := by
      calc
        (weight - 1) * (weight + 1) =
            weight ^ 2 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr (by simpa using hpowGap)
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (by linear_combination h))
  · have hfactor :
        (weight - 1) *
            (weight ^ 2 + weight + 1) = 0 := by
      calc
        (weight - 1) *
            (weight ^ 2 + weight + 1) =
            weight ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr (by simpa using hpowGap)
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inr (Or.inl h))
  · have hfactor :
        (weight ^ 2 - 1) *
            (weight ^ 2 + 1) = 0 := by
      calc
        (weight ^ 2 - 1) *
            (weight ^ 2 + 1) =
            weight ^ 4 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr (by simpa using hpowGap)
    rcases mul_eq_zero.mp hfactor with h | h
    · have htwo : weight ^ 2 = 1 := sub_eq_zero.mp h
      have hfactorTwo :
          (weight - 1) * (weight + 1) = 0 := by
        calc
          (weight - 1) * (weight + 1) =
              weight ^ 2 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr htwo
      rcases mul_eq_zero.mp hfactorTwo with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (Or.inr
        (by linear_combination h)))

/-- A nonzero weight gives five pairwise independent normalized
unary powers, unless it is 1, −1, a primitive cube root, or a
fourth root with square −1. -/
theorem caiFuFivePowers_or_smallRoot
    {K : Type} [Field K]
    (weight : K) (hweight : weight ≠ 0) :
    Function.Injective
      (fun index : Fin 5 => weight ^ index.val) ∨
    weight = 1 ∨ weight = -1 ∨
      weight ^ 2 + weight + 1 = 0 ∨
      weight ^ 2 = -1 := by
  by_cases hinjective : Function.Injective
      (fun index : Fin 5 => weight ^ index.val)
  · exact Or.inl hinjective
  · right
    simp only [Function.Injective, not_forall] at hinjective
    obtain ⟨first, second, heq, hne⟩ := hinjective
    by_cases hlt : first.val < second.val
    · exact caiFuSmallPowCollision_cases
        weight hweight first second hlt heq
    · have hreverse : second.val < first.val := by
        have hvne : first.val ≠ second.val := by
          intro h
          exact hne (Fin.ext h)
        omega
      exact caiFuSmallPowCollision_cases
        weight hweight second first hreverse heq.symm

end SymPlGH.Bridge
