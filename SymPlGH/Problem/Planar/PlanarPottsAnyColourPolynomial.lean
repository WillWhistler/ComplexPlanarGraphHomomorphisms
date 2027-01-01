module

public import SymPlGH.Problem.Planar.PlanarPottsPolynomial

/-!
# The planar Potts spin polynomial at an arbitrary colour count

The three-colour polynomial is the `q = 3` case. A fixed
integer `q ≥ 4` in E5 needs its own exact spin sum on the same public
plane-map source. The zero-temperature identity here is independent of
any hardness theorem at that value of `q`.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Polynomial

/-- A proper `q`-colouring represented on the darts of a map. -/
def ProperQColouring (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q) : Prop :=
  (∀ dart, colour (code.rotation dart) = colour dart) ∧
    (∀ dart, colour (code.pairing dart) ≠ colour dart)

instance (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q) :
    Decidable (ProperQColouring q code colour) := by
  unfold ProperQColouring
  infer_instance

/-- The number of proper `q`-colourings of the public plane map. -/
def planarQColouringCount (q : ℕ) (input : PlanarPottsInput) : ℕ :=
  ∑ colour : Fin input.val.dartCount → Fin q,
    if ProperQColouring q input.val colour then 1 else 0

/-- The edge factor at an arbitrary number of spin states. -/
noncomputable def planarPottsQEdgePolynomial
    (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q)
    (dart : Fin code.dartCount) : Polynomial ℤ :=
  if colour (code.pairing dart) = colour dart then 1 + X else 1

/-- The `q`-state planar Potts spin polynomial, on the same rotation
system and edge representatives as the checked three-state source. -/
noncomputable def planarPottsQPolynomial
    (q : ℕ) (input : PlanarPottsInput) : Polynomial ℤ :=
  ∑ colour : Fin input.val.dartCount → Fin q,
    if ∀ dart, colour (input.val.rotation dart) = colour dart then
      ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        planarPottsQEdgePolynomial q input.val colour dart
    else 0

/-- At `-1`, the edge polynomial is the indicator that the two colours differ. -/
theorem planarPottsQEdgePolynomial_eval_neg_one
    (q : ℕ) (code : MapCode)
    (colour : Fin code.dartCount → Fin q)
    (dart : Fin code.dartCount) :
    (planarPottsQEdgePolynomial q code colour dart).eval (-1) =
      if colour (code.pairing dart) = colour dart then 0 else 1 := by
  by_cases h : colour (code.pairing dart) = colour dart
  · simp [planarPottsQEdgePolynomial, h]
  · simp [planarPottsQEdgePolynomial, h]

/-- Testing one dart per edge is equivalent to testing both darts. -/
theorem planarPottsEdgeRepresentatives_cover_q
    (q : ℕ) (input : PlanarPottsInput)
    (colour : Fin input.val.dartCount → Fin q) :
    (∀ dart,
      colour (input.val.pairing dart) ≠ colour dart) ↔
    (∀ dart ∈ planarPottsEdgeRepresentatives input.val,
      colour (input.val.pairing dart) ≠ colour dart) := by
  constructor
  · intro h dart _
    exact h dart
  · intro h dart
    by_cases hlt : dart < input.val.pairing dart
    · exact h dart (by simp [planarPottsEdgeRepresentatives, hlt])
    · have hne : input.val.pairing dart ≠ dart :=
        input.property.1.2.2 dart
      have hreverse : input.val.pairing dart < dart :=
        lt_of_le_of_ne (le_of_not_gt hlt) hne
      have hinv : input.val.pairing
          (input.val.pairing dart) = dart :=
        input.property.1.2.1 dart
      have hrep : input.val.pairing dart ∈
          planarPottsEdgeRepresentatives input.val := by
        simp [planarPottsEdgeRepresentatives, hinv, hreverse]
      have hpair := h (input.val.pairing dart) hrep
      rw [hinv] at hpair
      exact hpair.symm

/-- At edge weight `-1`, the `q`-state spin polynomial is exactly the
proper `q`-colouring count, including the cases `q = 0` and `q = 1`. -/
theorem planarPottsQPolynomial_eval_neg_one
    (q : ℕ) (input : PlanarPottsInput) :
    (planarPottsQPolynomial q input).eval (-1) =
      (planarQColouringCount q input : ℤ) := by
  classical
  have hedge (colour : Fin input.val.dartCount → Fin q) :
      (∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          planarPottsQEdgePolynomial q input.val colour dart).eval (-1) =
        if ∀ dart,
            colour (input.val.pairing dart) ≠ colour dart
        then 1 else 0 := by
    rw [eval_prod]
    simp only [planarPottsQEdgePolynomial_eval_neg_one]
    split_ifs with h
    · apply Finset.prod_eq_one
      intro dart hdart
      simp [h dart]
    · have hnot : ¬ ∀ dart ∈
          planarPottsEdgeRepresentatives input.val,
          colour (input.val.pairing dart) ≠ colour dart := by
        intro hrep
        exact h ((planarPottsEdgeRepresentatives_cover_q
          q input colour).mpr hrep)
      push Not at hnot
      obtain ⟨dart, hdart, heq⟩ := hnot
      apply Finset.prod_eq_zero hdart
      simp [heq]
  unfold planarPottsQPolynomial planarQColouringCount
  rw [eval_finsetSum]
  simp only [apply_ite, eval_zero, hedge]
  rw [Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hrotation :
      ∀ dart, colour (input.val.rotation dart) = colour dart
  · simp [hrotation, ProperQColouring]
  · simp [hrotation, ProperQColouring]

/-- The 3-colouring count is the planar three-colouring count. -/
theorem planarQColouringCount_three (input : PlanarPottsInput) :
    planarQColouringCount 3 input =
      planarThreeColouringCount input := rfl

end SymPlGH.Problem
