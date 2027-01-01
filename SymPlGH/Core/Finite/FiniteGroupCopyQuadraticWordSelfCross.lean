module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticGeneratorWordValue
public import SymPlGH.Core.Finite.FiniteGroupCopyIndexedUpperPairs

/-!
# Separate self and cross factors of an ordered quadratic word

The recursive generator-word formula can be printed as one framed
self-factor row and one framed strict-upper-triangular cross-factor
row. This is the algebraic target of the paid coefficient-word packet
compiler.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- One term for every generator position. -/
noncomputable def groupCopyQuadraticSelfFactors
    (L : AddSubgroup A) (phase : L → ℂ)
    (word : List (L × ℕ)) : List ℂ :=
  word.map fun entry =>
    phase entry.1 ^ entry.2 *
      groupCopyPolarization L phase entry.1 entry.1 ^
        (entry.2.choose 2)

/-- One term for every strict upper-triangular ordered generator
pair. Head-to-tail factors precede the tail's own cross factors. -/
noncomputable def groupCopyQuadraticCrossFactors
    (L : AddSubgroup A) (phase : L → ℂ) :
    List (L × ℕ) → List ℂ
  | [] => []
  | entry :: tail =>
      (tail.map fun right =>
        groupCopyPolarization L phase
          entry.1 right.1 ^ (entry.2 * right.2)) ++
      groupCopyQuadraticCrossFactors L phase tail

/-- The recursive cross row is exactly a mapped strict-upper-pair
list. This matches the physical Cartesian/filter packet compiler. -/
theorem groupCopyQuadraticCrossFactors_eq_recursivePairs
    (word : List (L × ℕ)) :
    groupCopyQuadraticCrossFactors L phase word =
      (recursiveUpperPairs word).map fun pair =>
        groupCopyPolarization L phase
          pair.1.1 pair.2.1 ^
            (pair.1.2 * pair.2.2) := by
  induction word with
  | nil => rfl
  | cons entry tail ih =>
      simp [groupCopyQuadraticCrossFactors,
        recursiveUpperPairs, ih,
        List.map_map, Function.comp_def]

/-- The exact quadratic generator-word value is the
product of its self row and its strict upper-triangular cross row. -/
theorem groupCopyQuadraticGeneratorWordValue_eq_self_cross
    (word : List (L × ℕ)) :
    groupCopyQuadraticGeneratorWordValue L phase word =
      (groupCopyQuadraticSelfFactors L phase word).prod *
        (groupCopyQuadraticCrossFactors L phase word).prod := by
  induction word with
  | nil => simp [groupCopyQuadraticGeneratorWordValue,
      groupCopyQuadraticSelfFactors,
      groupCopyQuadraticCrossFactors]
  | cons entry tail ih =>
      simp only [groupCopyQuadraticGeneratorWordValue,
        groupCopyQuadraticSelfFactors,
        groupCopyQuadraticCrossFactors,
        List.map_cons, List.prod_cons, List.prod_append]
      rw [ih]
      simp only [groupCopyQuadraticSelfFactors]
      ring_nf

end SymPlGH.Core
