module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundleDelta

/-!
# Explicit sum for an opposite-shore planar bundle

The consecutive physical closures at one opposite-shore seam are one
sum over the complete internal word. The negative source's consumed
suffix is reversed, while the positive source's consumed prefix is in
forward order. This is the exact ordered interface needed when one
port of a right tensor is left exposed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped BigOperators

variable {F : Type} [Field F] {d : ℕ}

/-- The recursive physical bundle contraction as one finite sum of
the two source tensors, with the actual seam port order. -/
theorem parallelBundleContract_product_sum (a b : ℕ) :
    ∀ (m : ℕ)
      (negative : (Fin (a + m) → Domain d) → F)
      (positive : (Fin (b + m) → Domain d) → F)
      (left : Fin a → Domain d)
      (right : Fin b → Domain d),
      parallelBundleContract a b m
        (juxtaposeBoundaryTensor (a + m) (b + m)
          negative positive)
        (Fin.append left right) =
      ∑ middle : Fin m → Domain d,
        negative (Fin.append left (middle ∘ Fin.revPerm)) *
          positive (Fin.append middle right ∘
            Fin.cast (by omega : b + m = m + b)) := by
  intro m
  induction m with
  | zero =>
      intro negative positive left right
      simp [parallelBundleContract, juxtaposeBoundaryTensor,
        Fin.append_right_nil, Fin.append_left_nil]
      congr 1
      · congr 1
        funext i
        exact Fin.append_left _ _ i
      · congr 1
        funext i
        change (Fin.append left right) (Fin.natAdd a i) = right i
        exact Fin.append_right _ _ i
  | succ m ih =>
      intro negative positive left right
      let nextNegative (x : Domain d)
          (assignment : Fin (a + m) → Domain d) :=
        negative (Fin.snoc assignment x)
      let nextPositive (x : Domain d)
          (assignment : Fin (b + m) → Domain d) :=
        positive (Fin.cons x assignment)
      have hnext :
          (fun current : Fin ((a + m) + (b + m)) → Domain d =>
            ∑ x : Domain d,
              juxtaposeBoundaryTensor (a + (m + 1)) (b + (m + 1))
                negative positive
                (Fin.append
                  (Fin.snoc (current ∘ Fin.castAdd (b + m)) x)
                  (Fin.cons x (current ∘ Fin.natAdd (a + m))))) =
          fun current =>
            ∑ x : Domain d,
              juxtaposeBoundaryTensor (a + m) (b + m)
                (nextNegative x) (nextPositive x) current := by
        funext current
        apply Finset.sum_congr rfl
        intro x _
        simp only [juxtaposeBoundaryTensor, nextNegative,
          nextPositive]
        congr 1
        · congr 1
          funext i
          exact Fin.append_left _ _ i
        · congr 1
          funext i
          exact Fin.append_right _ _ i
      change parallelBundleContract a b m
        (fun current => ∑ x : Domain d,
          juxtaposeBoundaryTensor (a + (m + 1)) (b + (m + 1))
            negative positive
            (Fin.append
              (Fin.snoc (current ∘ Fin.castAdd (b + m)) x)
              (Fin.cons x (current ∘ Fin.natAdd (a + m)))))
        (Fin.append left right) = _
      rw [hnext, parallelBundleContract_sum]
      simp_rw [ih]
      let reindex :
          (Domain d × (Fin m → Domain d)) ≃
            (Fin (m + 1) → Domain d) :=
        Fin.consEquiv (fun _ => Domain d)
      calc
        (∑ x : Domain d,
          ∑ middle : Fin m → Domain d,
            nextNegative x (Fin.append left (middle ∘ Fin.revPerm)) *
              nextPositive x (Fin.append middle right ∘
                Fin.cast (by omega : b + m = m + b))) =
          ∑ pair : Domain d × (Fin m → Domain d),
            nextNegative pair.1
                (Fin.append left (pair.2 ∘ Fin.revPerm)) *
              nextPositive pair.1 (Fin.append pair.2 right ∘
                Fin.cast (by omega : b + m = m + b)) := by
                  rw [Fintype.sum_prod_type]
        _ = ∑ middle : Fin (m + 1) → Domain d,
              negative (Fin.append left (middle ∘ Fin.revPerm)) *
                positive (Fin.append middle right ∘
                  Fin.cast (by omega : b + (m + 1) = (m + 1) + b)) := by
          apply Fintype.sum_equiv reindex
          intro pair
          rcases pair with ⟨x, tail⟩
          change
            nextNegative x (Fin.append left (tail ∘ Fin.rev)) *
              nextPositive x (Fin.append tail right ∘
                Fin.cast (by omega : b + m = m + b)) =
              negative (Fin.append left (Fin.cons x tail ∘ Fin.rev)) *
                positive (Fin.append (Fin.cons x tail) right ∘
                  Fin.cast (by omega : b + (m + 1) = (m + 1) + b))
          simp only [nextNegative, nextPositive]
          rw [Fin.cons_comp_rev, Fin.append_snoc, Fin.append_cons]
          congr 1
          congr 1
          funext i
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp

/-- Physical joining of two opposite-shore boundaries expands to
the same single ordered internal-word sum. -/
theorem joinNegativePositiveBundle_explicit_sum
    (palette : Palette F d)
    (a b m : ℕ) (ha : 0 < a)
    (negative : PaletteFormalBoundary palette
      (fun _ : Fin (a + m) => false))
    (positive : PaletteFormalBoundary palette
      (fun _ : Fin (b + m) => true))
    (left : Fin a → Domain d)
    (right : Fin b → Domain d) :
    (joinNegativePositiveBundle palette a b m ha
      negative positive).sourceValue (Fin.append left right) =
      ∑ middle : Fin m → Domain d,
        negative.sourceValue
          (Fin.append left (middle ∘ Fin.revPerm)) *
        positive.sourceValue
          (Fin.append middle right ∘
            Fin.cast (by omega : b + m = m + b)) := by
  rw [congrFun (joinNegativePositiveBundle_value palette a b m
    ha negative positive) (Fin.append left right)]
  exact parallelBundleContract_product_sum a b m
    negative.sourceValue positive.sourceValue left right

end SymPlGH.Bridge
