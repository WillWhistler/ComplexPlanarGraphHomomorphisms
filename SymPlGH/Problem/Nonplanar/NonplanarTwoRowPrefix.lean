module

public import SymPlGH.Problem.Nonplanar.NonplanarMultiSum
public import SymPlGH.Problem.Nonplanar.NonplanarGram

/-!
# Summing the suffixes of two nonplanar rows

For a function on two rows of length `front + suffix`, retain the two
front blocks and sum both suffix blocks. A fixed coordinate permutation
puts the summed variables at the end, so the multi-sum closure theorem
proves this is an actual nonplanar operation.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {F : Type*} [Field F] {d front suffix : ℕ}

/-- Reorder `(first-front, first-suffix, second-front,
second-suffix)` to `(first-front, second-front, first-suffix,
second-suffix)` at the level of coordinate indices. -/
def twoRowPrefixIndex (front suffix : ℕ) :
    Fin ((front + suffix) + (front + suffix)) →
      Fin ((front + front) + (suffix + suffix)) :=
  Fin.append
    (Fin.append
      (fun i : Fin front =>
        Fin.castAdd (suffix + suffix) (Fin.castAdd front i))
      (fun i : Fin suffix =>
        Fin.natAdd (front + front) (Fin.castAdd suffix i)))
    (Fin.append
      (fun i : Fin front =>
        Fin.castAdd (suffix + suffix) (Fin.natAdd front i))
      (fun i : Fin suffix =>
        Fin.natAdd (front + front) (Fin.natAdd suffix i)))

/-- The coordinate permutation has the intended effect on all four
blocks of an assignment. -/
theorem twoRowPrefixIndex_assignment
    (a b : Fin front → Fin d)
    (u v : Fin suffix → Fin d) :
    (Fin.append (Fin.append a b) (Fin.append u v)) ∘
        twoRowPrefixIndex front suffix =
      Fin.append (Fin.append a u) (Fin.append b v) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
      cases i using Fin.addCases with
      | left j => simp [twoRowPrefixIndex]
      | right j => simp [twoRowPrefixIndex]
  | right i =>
      cases i using Fin.addCases with
      | left j =>
          simp only [Function.comp_apply, twoRowPrefixIndex,
            Fin.append_right, Fin.append_left]
      | right j =>
          simp only [Function.comp_apply, twoRowPrefixIndex,
            Fin.append_right]

/-- The two-row kernel after summing both row suffixes, retaining the
two front blocks in their original order. -/
def nonplanarTwoRowPrefixSum
    (kernel :
      (Fin ((front + suffix) + (front + suffix)) → Fin d) → F) :
    (Fin (front + front) → Fin d) → F :=
  nonplanarSumSuffix (a := front + front) (b := suffix + suffix)
    (fun assignment => kernel
      (assignment ∘ twoRowPrefixIndex front suffix))

/-- Every actual nonplanar two-row kernel remains actual after both
suffix blocks are summed. -/
theorem NonplanarRealizable.two_row_prefix_sum
    (L : WeightedLanguage F d)
    {kernel :
      (Fin ((front + suffix) + (front + suffix)) → Fin d) → F}
    (hkernel : NonplanarRealizable L
      ((front + suffix) + (front + suffix)) kernel) :
    NonplanarRealizable L (front + front)
      (nonplanarTwoRowPrefixSum kernel) := by
  have hreindexed : NonplanarRealizable L
      ((front + front) + (suffix + suffix))
      (fun assignment => kernel
        (assignment ∘ twoRowPrefixIndex front suffix)) :=
    hkernel.reindex (twoRowPrefixIndex front suffix)
  exact hreindexed.sum_suffix L

/-- On named front assignments, this operation is exactly the double
sum over the two independent suffix assignments. -/
theorem nonplanarTwoRowPrefixSum_append
    (kernel :
      (Fin ((front + suffix) + (front + suffix)) → Fin d) → F)
    (a b : Fin front → Fin d) :
    nonplanarTwoRowPrefixSum kernel (Fin.append a b) =
      ∑ u : Fin suffix → Fin d,
        ∑ v : Fin suffix → Fin d,
          kernel (Fin.append (Fin.append a u)
            (Fin.append b v)) := by
  classical
  let e : (Fin suffix → Fin d) × (Fin suffix → Fin d) ≃
      (Fin (suffix + suffix) → Fin d) :=
    Fin.appendEquiv suffix suffix
  calc
    nonplanarTwoRowPrefixSum kernel (Fin.append a b) =
        ∑ uv : (Fin suffix → Fin d) × (Fin suffix → Fin d),
          kernel
            ((Fin.append (Fin.append a b)
              (Fin.append uv.1 uv.2)) ∘
                twoRowPrefixIndex front suffix) := by
      unfold nonplanarTwoRowPrefixSum nonplanarSumSuffix
      exact (e.sum_comp (fun suffixAssignment =>
        kernel ((Fin.append (Fin.append a b) suffixAssignment) ∘
          twoRowPrefixIndex front suffix))).symm
    _ = ∑ u : Fin suffix → Fin d,
          ∑ v : Fin suffix → Fin d,
            kernel (Fin.append (Fin.append a u)
              (Fin.append b v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [twoRowPrefixIndex_assignment]

end SymPlGH.Problem
