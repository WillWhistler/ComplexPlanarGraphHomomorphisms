module

public import SymPlGH.Problem.Nonplanar.NonplanarPurifiedRows

/-!
# Simultaneous root-compatible purifications

A simultaneous purification uses one map on the union of the values
of a family of realizable functions. The property needed for finite
type is simple: it preserves zero, sends each occurring nonzero value
to a nonzero complex value, and respects root-of-unity ratios among
occurring values. Every member then becomes one common-scale
rescaling of its normalized root phases. The row and modulus
conclusions hold for every member of the family at once.

The arithmetic construction of the Cai–Chen prime purification and
its encoded reductions is a separate task; this module proves the
full row conclusion under its exact root-ratio interface.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d : ℕ} {I : Type*}

/-- Root-ratio compatibility of one map on all values occurring in a
family of potentially different-arity functions. -/
def IsRootCompatibleFamilyPurification
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (pure : P.K → ℂ) : Prop :=
  pure 0 = 0 ∧
  (∀ i assignment,
    family i assignment ≠ 0 →
      pure (family i assignment) ≠ 0) ∧
  ∀ i j first second,
    family i first ≠ 0 →
    family j second ≠ 0 →
    (∃ k : ℕ, 0 < k ∧
      (family i first / family j second) ^ k = 1) →
    pure (family i first) =
      pure (family j second) *
        embedding (family i first / family j second)

/-- Every nonzero family member has the one-scale normalized-root
description used by the purified row theorem. -/
theorem rootPhaseRescaling_of_compatibleFamily
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (hactual : ∀ i,
      NonplanarRealizable L (rowArity i + 1) (family i))
    (pure : P.K → ℂ)
    (hpure : IsRootCompatibleFamilyPurification
      P embedding rowArity family pure)
    (i : I)
    (pivot : Fin (rowArity i + 1) → Fin d)
    (hpivot : family i pivot ≠ 0) :
    IsRootPhaseRescaling P embedding (family i)
      (fun assignment => pure (family i assignment)) := by
  obtain ⟨hzero, hnonzero, hratio⟩ := hpure
  refine ⟨pivot, hpivot, pure (family i pivot),
    hnonzero i pivot hpivot, ?_⟩
  intro assignment
  by_cases ha : family i assignment = 0
  · simp [ha, hzero]
  · have hroot :=
      NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
        L hfinite (hactual i) ha hpivot
    exact hratio i i assignment pivot ha hpivot hroot

/-- The row alternative holds for every member of a simultaneously
root-compatible purified family, including zero functions. -/
theorem compatibleFamilyPurification_rows
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (hactual : ∀ i,
      NonplanarRealizable L (rowArity i + 1) (family i))
    (pure : P.K → ℂ)
    (hpure : IsRootCompatibleFamilyPurification
      P embedding rowArity family pure)
    (i : I) (x y : Fin (rowArity i) → Fin d) :
    (∃ scalar : ℂ, scalar ≠ 0 ∧
      ∀ colour : Fin d,
        pure (family i (Fin.snoc x colour)) =
          scalar * pure (family i (Fin.snoc y colour))) ∨
      ComplexBlockOrthogonal
        (fun colour =>
          pure (family i (Fin.snoc x colour)))
        (fun colour =>
          pure (family i (Fin.snoc y colour))) := by
  by_cases hex : ∃ pivot, family i pivot ≠ 0
  · obtain ⟨pivot, hpivot⟩ := hex
    have hrescale := rootPhaseRescaling_of_compatibleFamily
      P L hfinite embedding rowArity family hactual
      pure hpure i pivot hpivot
    exact (hactual i).rootPhaseRescaling_rows
      P L hfinite embedding _ hrescale x y
  · right
    have hzero (assignment : Fin (rowArity i + 1) → Fin d) :
        family i assignment = 0 := by
      by_contra hnonzero
      exact hex ⟨assignment, hnonzero⟩
    intro level hlevel
    simp [hzero, hpure.1]

/-- The modulus rows of every simultaneously purified member are
equal when they meet and otherwise have disjoint support. -/
theorem compatibleFamilyPurification_rowModuli
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (hactual : ∀ i,
      NonplanarRealizable L (rowArity i + 1) (family i))
    (pure : P.K → ℂ)
    (hpure : IsRootCompatibleFamilyPurification
      P embedding rowArity family pure)
    (i : I) (x y : Fin (rowArity i) → Fin d) :
    (∀ colour : Fin d,
      ‖pure (family i (Fin.snoc x colour))‖ =
        ‖pure (family i (Fin.snoc y colour))‖) ∨
      Disjoint (nonplanarRowSupport (family i) x)
        (nonplanarRowSupport (family i) y) := by
  by_cases hex : ∃ pivot, family i pivot ≠ 0
  · obtain ⟨pivot, hpivot⟩ := hex
    have hrescale := rootPhaseRescaling_of_compatibleFamily
      P L hfinite embedding rowArity family hactual
      pure hpure i pivot hpivot
    exact (hactual i).rootPhaseRescaling_rowModuli
      P L hfinite embedding _ hrescale x y
  · left
    have hzero (assignment : Fin (rowArity i + 1) → Fin d) :
        family i assignment = 0 := by
      by_contra hnonzero
      exact hex ⟨assignment, hnonzero⟩
    intro colour
    simp [hzero, hpure.1]

end SymPlGH.Problem
