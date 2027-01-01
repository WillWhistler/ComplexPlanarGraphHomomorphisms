module

public import Mathlib.GroupTheory.Perm.Sign
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar
/-!
# Short positive words in adjacent transpositions

The word order here is the same multiplication order used by physical
adjacent-swap routing. The construction first breaks a permutation into
at most one transposition per coordinate, then walks each transposition
along adjacent positions. No cost claim for computing the witness is made.
-/

@[expose] public section

namespace SymPlGH.Core

private def adjacentGenerator (n : ℕ) (i : Fin n) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

private theorem exists_adjacentWord_swap_lt (n : ℕ) :
    ∀ j : Fin (n + 1), ∀ i : Fin (n + 1), i < j →
      ∃ word : List (Fin n),
        (word.map (adjacentGenerator n)).prod = Equiv.swap i j ∧
        word.length ≤ 2 * j.val := by
  intro j
  induction j using Fin.induction with
  | zero =>
      intro i hi
      exact False.elim ((Fin.not_lt_zero i) hi)
  | succ j ih =>
      intro i hi
      have hle : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hi
      rcases hle.eq_or_lt with heq | hlt
      · subst i
        refine ⟨[j], ?_, ?_⟩
        · simp [adjacentGenerator]
        · simp only [List.length_singleton, Fin.val_succ]
          omega
      · obtain ⟨word, hprod, hlength⟩ := ih i hlt
        refine ⟨j :: word ++ [j], ?_, ?_⟩
        · simp only [List.map_cons, List.map_append,
            List.prod_cons, List.prod_append]
          rw [hprod]
          dsimp [adjacentGenerator]
          rw [Equiv.swap_comm i j.succ]
          simpa only [List.map_nil, List.prod_nil, mul_one, mul_assoc] using
            (Equiv.swap_mul_swap_mul_swap hlt.ne hi.ne)
        · simp only [List.length_cons, List.length_append,
            List.length_nil, Fin.val_succ, Nat.zero_add]
          have hbound : word.length ≤ 2 * j.val := by
            simpa only [Fin.val_castSucc] using hlength
          omega

private theorem exists_adjacentWord_swap (n : ℕ)
    (i j : Fin (n + 1)) :
    ∃ word : List (Fin n),
      (word.map (adjacentGenerator n)).prod = Equiv.swap i j ∧
      word.length ≤ 2 * n + 1 := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨word, hprod, hlength⟩ := exists_adjacentWord_swap_lt n j i hlt
    refine ⟨word, hprod, ?_⟩
    omega
  · subst j
    exact ⟨[], by simp [Equiv.swap_self]; rfl, by simp⟩
  · obtain ⟨word, hprod, hlength⟩ := exists_adjacentWord_swap_lt n i j hgt
    refine ⟨word, ?_, ?_⟩
    · rw [Equiv.swap_comm]
      exact hprod
    · omega

private theorem swapFactorsAux_length_le
    {α : Type} [DecidableEq α]
    (letters : List α) (permutation : Equiv.Perm α)
    (support : ∀ {x}, permutation x ≠ x → x ∈ letters) :
    (Equiv.Perm.swapFactorsAux letters permutation support).val.length ≤
      letters.length := by
  induction letters generalizing permutation with
  | nil =>
      simp [Equiv.Perm.swapFactorsAux]
  | cons x rest ih =>
      by_cases hfixed : x = permutation x
      · rw [Equiv.Perm.swapFactorsAux]
        simp only [dite_eq_left hfixed, List.length_cons]
        have hrec := ih permutation (by
            intro y hy
            have hymem := support hy
            have hyx : y ≠ x := by
              intro heq
              subst y
              exact hy hfixed.symm
            exact List.mem_of_ne_of_mem hyx hymem)
        omega
      · rw [Equiv.Perm.swapFactorsAux]
        simp only [dite_eq_right hfixed, List.length_cons]
        have hrec := ih (Equiv.swap x (permutation x) * permutation) (by
            intro y hy
            have hy' := Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hy
            exact List.mem_of_ne_of_mem hy'.2 (support hy'.1))
        omega

private theorem exists_adjacentWord_of_swapFactors (n : ℕ)
    (factors : List (Equiv.Perm (Fin (n + 1))))
    (hswap : ∀ factor ∈ factors, Equiv.Perm.IsSwap factor) :
    ∃ word : List (Fin n),
      (word.map (adjacentGenerator n)).prod = factors.prod ∧
      word.length ≤ (2 * n + 1) * factors.length := by
  induction factors with
  | nil =>
      exact ⟨[], by simp, by simp⟩
  | cons factor rest ih =>
      obtain ⟨i, j, _hij, hfactor⟩ := hswap factor (by simp)
      obtain ⟨front, hfront, hfrontLength⟩ :=
        exists_adjacentWord_swap n i j
      obtain ⟨back, hback, hbackLength⟩ :=
        ih (by
          intro other hother
          exact hswap other (List.mem_cons_of_mem factor hother))
      refine ⟨front ++ back, ?_, ?_⟩
      · simp only [List.map_append, List.prod_append, List.prod_cons]
        rw [hfront, hback, hfactor]
      · simp only [List.length_append, List.length_cons]
        rw [Nat.mul_add]
        omega

/-- Every permutation of `Fin (n+1)` has a positive adjacent-swap word
of quadratic length. The product order matches chronological physical
adjacent routing. This is a structural length bound, not an encoded
algorithm for finding the word. -/
theorem exists_adjacentTranspositionQuadraticWord
    (n : ℕ) (permutation : Equiv.Perm (Fin (n + 1))) :
    ∃ word : List (Fin n),
      (word.map fun i => Equiv.swap i.castSucc i.succ).prod = permutation ∧
      word.length ≤ (n + 1) * (2 * n + 1) := by
  let support : ∀ {x : Fin (n + 1)}, permutation x ≠ x →
      x ∈ List.finRange (n + 1) := by
    intro x _
    exact List.mem_finRange x
  let factors :=
    Equiv.Perm.swapFactorsAux (List.finRange (n + 1)) permutation support
  have hfactorProduct : factors.val.prod = permutation := factors.property.1
  have hfactorSwap : ∀ factor ∈ factors.val, Equiv.Perm.IsSwap factor :=
    factors.property.2
  have hfactorLength : factors.val.length ≤ n + 1 := by
    simpa only [List.length_finRange] using
      (swapFactorsAux_length_le (List.finRange (n + 1)) permutation support)
  obtain ⟨word, hword, hlength⟩ :=
    exists_adjacentWord_of_swapFactors n factors.val hfactorSwap
  refine ⟨word, ?_, ?_⟩
  · change (word.map (adjacentGenerator n)).prod = permutation
    exact hword.trans hfactorProduct
  · calc
      word.length ≤ (2 * n + 1) * factors.val.length := hlength
      _ ≤ (2 * n + 1) * (n + 1) :=
        Nat.mul_le_mul_left _ hfactorLength
      _ = (n + 1) * (2 * n + 1) := Nat.mul_comm _ _

end SymPlGH.Core
