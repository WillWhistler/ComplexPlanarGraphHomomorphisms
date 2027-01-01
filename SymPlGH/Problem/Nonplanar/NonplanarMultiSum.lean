module

public import SymPlGH.Problem.Nonplanar.NonplanarFrame
public import Mathlib.Tactic

/-!
# Summing a block of nonplanar boundary variables

The basic nonplanar closure sums one last variable. Iterating it
realizes a whole ordered suffix block, which is needed for the two
suffix sums in the Type Partition count matrix.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {F : Type*} [Field F] {d a b : ℕ}

/-- Sum a specified suffix block while retaining the first `a`
variables as ordered boundary variables. -/
def nonplanarSumSuffix
    (f : (Fin (a + b) → Fin d) → F) :
    (Fin a → Fin d) → F :=
  fun front => ∑ suffix : Fin b → Fin d,
    f (Fin.append front suffix)

/-- Summing an empty suffix does nothing. -/
theorem nonplanarSumSuffix_zero
    (f : (Fin (a + 0) → Fin d) → F) :
    nonplanarSumSuffix f = f := by
  funext front
  simp [nonplanarSumSuffix, Fin.append_right_nil]

/-- Appending a suffix and then one last entry agrees with appending
the suffix after it has received that last entry. -/
theorem snoc_append_eq_append_snoc
    (front : Fin a → Fin d) (suffix : Fin b → Fin d)
    (last : Fin d) :
    Fin.snoc (Fin.append front suffix) last =
      Fin.append front (Fin.snoc suffix last) := by
  simp [Fin.snoc_eq_append, Fin.append_assoc]

/-- The sum over a nonempty suffix splits into a sum over the previous
suffix and its last colour. -/
theorem nonplanarSumSuffix_succ
    (f : (Fin (a + (b + 1)) → Fin d) → F)
    (front : Fin a → Fin d) :
    nonplanarSumSuffix f front =
      ∑ suffix : Fin b → Fin d,
        ∑ last : Fin d,
          f (Fin.snoc (Fin.append front suffix) last) := by
  classical
  let e : (Fin d × (Fin b → Fin d)) ≃
      (Fin (b + 1) → Fin d) :=
    Fin.snocEquiv (fun _ => Fin d)
  calc
    nonplanarSumSuffix f front =
        ∑ pair : Fin d × (Fin b → Fin d),
          f (Fin.append front (Fin.snoc pair.2 pair.1)) := by
      unfold nonplanarSumSuffix
      exact (e.sum_comp (fun suffix =>
        f (Fin.append front suffix))).symm
    _ = ∑ suffix : Fin b → Fin d,
          ∑ last : Fin d,
            f (Fin.snoc (Fin.append front suffix) last) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro suffix _
      apply Finset.sum_congr rfl
      intro last _
      rw [snoc_append_eq_append_snoc]

/-- Summation over any finite suffix block preserves actual
nonplanar realizability. -/
theorem NonplanarRealizable.sum_suffix
    (L : WeightedLanguage F d)
    {f : (Fin (a + b) → Fin d) → F}
    (hf : NonplanarRealizable L (a + b) f) :
    NonplanarRealizable L a (nonplanarSumSuffix f) := by
  induction b generalizing a with
  | zero =>
      rw [nonplanarSumSuffix_zero]
      exact hf
  | succ b ih =>
      let g : (Fin (a + b) → Fin d) → F :=
        fun assignment => ∑ last : Fin d,
          f (Fin.snoc assignment last)
      have hg : NonplanarRealizable L (a + b) g :=
        hf.sumLast
      have hsum := ih (a := a) (f := g) hg
      have heq : nonplanarSumSuffix f =
          nonplanarSumSuffix g := by
        funext front
        exact nonplanarSumSuffix_succ f front
      rw [heq]
      exact hsum

end SymPlGH.Problem
