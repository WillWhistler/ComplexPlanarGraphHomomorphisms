module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Degree residues of a private vertex split

Neutral bundles supply enough slots for consecutive nonempty
blocks of the incidence row with prescribed residual degrees.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators

/-- A sufficiently long incidence row can be partitioned into positive
blocks with the prescribed residues. -/
theorem exists_vertexSplitSizes_of_modEq_of_room {n degree grade : ℕ}
    (residue : Fin (n+1) → ℕ) (legal : (∑ i, residue i) ≡ degree [MOD grade])
    (gradePos : 0 < grade)
    (room : (∑ i : Fin n, (residue i.castSucc + grade)) < degree) :
    ∃ count : Fin (n+1) → ℕ, (∑ i, count i) = degree ∧
      ∀ i, 0 < count i ∧ count i ≡ residue i [MOD grade] := by
  let initial (i : Fin n) := residue i.castSucc + grade
  let initialTotal := ∑ i : Fin n, initial i
  have neutral : grade ≡ 0 [MOD grade] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have early : initialTotal ≡ (∑ i : Fin n, residue i.castSucc) [MOD grade] := by
    unfold initialTotal initial
    rw [Finset.sum_add_distrib]
    have pad : (∑ _ : Fin n, grade) ≡ 0 [MOD grade] := Nat.modEq_zero_iff_dvd.mpr (by simp)
    simpa only [add_zero] using (Nat.ModEq.refl (∑ i : Fin n, residue i.castSucc)).add pad
  have agrees := legal.symm
  let count : Fin (n+1) → ℕ := Fin.snoc initial (degree-initialTotal)
  have result : (∑ i, count i) = degree := by
    rw [Fin.sum_univ_castSucc]
    simp only [count,Fin.snoc_castSucc,Fin.snoc_last]
    exact Nat.add_sub_of_le room.le
  refine ⟨count,result,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [count,Fin.snoc_last]
    refine ⟨Nat.sub_pos_of_lt room,?_⟩
    rw [Fin.sum_univ_castSucc] at agrees
    apply Nat.ModEq.add_left_cancel early
    rw [Nat.add_sub_of_le room.le]
    exact agrees
  · simp only [count,Fin.snoc_castSucc,initial]
    refine ⟨by omega,?_⟩
    simpa only [add_zero] using (Nat.ModEq.refl (residue j.castSucc)).add neutral

end SymPlGH.TwoSorted
