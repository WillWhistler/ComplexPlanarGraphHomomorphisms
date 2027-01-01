module

public import SymPlGH.Core.Rational.RationalNormalizedSmallWitness
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow

/-!
# Whole-word bound for a normalized rational LP witness

The mass-one row is part of the complete augmented source word. If
the normalized system is feasible, it has a rational feasible point
whose entire framed coordinate vector has cubic source-bit size.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

set_option maxRecDepth 2048

/-- The explicit unit row pays for every coordinate position in the
complete augmented matrix source. -/
theorem rationalNormalizedUnitSource_columnCount_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    n ≤
      (listBitEncoding
        (listBitEncoding ratBitEncoding)).size
          (List.ofFn fun row : Fin (m + 1) =>
            List.ofFn (rationalAugmentedMatrix
              (rationalWithUnitRow A)
              (rationalWithUnitRHS b) row)) := by
  let source := List.ofFn fun row : Fin (m + 1) =>
    List.ofFn (rationalAugmentedMatrix
      (rationalWithUnitRow A)
      (rationalWithUnitRHS b) row)
  have hmem :
      List.ofFn (rationalAugmentedMatrix
        (rationalWithUnitRow A)
        (rationalWithUnitRHS b) (Fin.last m)) ∈ source := by
    exact List.mem_ofFn.mpr ⟨Fin.last m, rfl⟩
  have hlength : n + 1 ∈ (source.map List.length) := by
    simpa only [List.length_ofFn] using
      (List.mem_map_of_mem (f := List.length) hmem)
  have hle : n + 1 ≤ (source.map List.length).sum :=
    List.le_sum_of_mem hlength
  have hsource := sum_lengths_le_nestedListBitEncodingSize
    ratBitEncoding source
  change n ≤ (listBitEncoding
      (listBitEncoding ratBitEncoding)).size source
  omega

/-- A feasible rational equality system with nonnegative coordinates
and total mass one has a feasible witness whose complete framed word
has cubic bit size in the canonically unit-augmented source. -/
theorem rationalNormalized_exists_wholeSourceBounded_feasible
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hne : ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧
      (∑ j : Fin n, y j) = 1 ∧
      (listBitEncoding ratBitEncoding).size (List.ofFn y) ≤
        512 *
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size
              (List.ofFn fun row : Fin (m + 1) =>
                List.ofFn (rationalAugmentedMatrix
                  (rationalWithUnitRow A)
                  (rationalWithUnitRHS b) row)) + 1) ^ 3 := by
  obtain ⟨x, hx, hsolve, hmass⟩ := hne
  have hsolveUnit :
      rationalWithUnitRow A *ᵥ x =
        rationalWithUnitRHS b :=
    (rationalWithUnitRow_mulVec_iff A b x).mpr
      ⟨hsolve, hmass⟩
  obtain ⟨y, hy, hyUnit, _, hyBits⟩ :=
    rationalNormalized_exists_sourceBounded_feasible
      (rationalWithUnitRow A) (rationalWithUnitRHS b)
      (Fin.last m) (rationalWithUnitRow_last A)
      (rationalWithUnitRHS_last b) x hx hsolveUnit
  obtain ⟨hySolve, hyMass⟩ :=
    (rationalWithUnitRow_mulVec_iff A b y).mp hyUnit
  refine ⟨y, hy, hySolve, hyMass, ?_⟩
  let S :=
    (listBitEncoding
      (listBitEncoding ratBitEncoding)).size
        (List.ofFn fun row : Fin (m + 1) =>
          List.ofFn (rationalAugmentedMatrix
            (rationalWithUnitRow A)
            (rationalWithUnitRHS b) row))
  have hn : n ≤ S :=
    rationalNormalizedUnitSource_columnCount_le A b
  have hword := listBitEncoding_size_le
    ratBitEncoding (List.ofFn y)
      (128 * (S + 1) ^ 2) (by
        intro entry hentry
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hentry
        exact hyBits j)
  simp only [List.length_ofFn] at hword
  have hmul := Nat.mul_le_mul_right
    (128 * (S + 1) ^ 2 + 1) hn
  have hmajor :
      2 * (S * (128 * (S + 1) ^ 2 + 1) + 1) ≤
        512 * (S + 1) ^ 3 := by
    have hsq : 1 ≤ (S + 1) ^ 2 :=
      Nat.one_le_pow 2 (S + 1) (by omega)
    have hcube : 1 ≤ (S + 1) ^ 3 :=
      Nat.one_le_pow 3 (S + 1) (by omega)
    have hcap : 128 * (S + 1) ^ 2 + 1 ≤
        129 * (S + 1) ^ 2 := by omega
    have hfirst :
        S * (128 * (S + 1) ^ 2 + 1) ≤
          (S + 1) * (128 * (S + 1) ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsecond :
        (S + 1) * (128 * (S + 1) ^ 2 + 1) ≤
          (S + 1) * (129 * (S + 1) ^ 2) :=
      Nat.mul_le_mul_left _ hcap
    have heq :
        2 * ((S + 1) * (129 * (S + 1) ^ 2) + 1) =
          258 * (S + 1) ^ 3 + 2 := by ring
    omega
  exact hword.trans ((Nat.mul_le_mul_left 2
    (Nat.add_le_add_right hmul 1)).trans hmajor)

end SymPlGH.Core
