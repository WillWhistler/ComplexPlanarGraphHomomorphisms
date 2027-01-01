module

public import SymPlGH.Even.Direct.PassageTable
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# Passage blocks of the table from actual passages

See Theorem 14.1. An actual passage of a strand with `q`
colours through a carrier of dimension `n` is a unitary `p : A ⊗ X → X ⊗ A`; it is natural for the
COPY of the strand exactly when its blocks form a magic array (`CheckerboardBlockProjections`, the
operator form). The replay table stores the blocks with natural-number indices (`Blocks`), zero
outside the ranges; `natBlock` is this reading, and `magicBlocks_of_checkerboard` gives the magic
laws of the table (`MagicBlocks`) from the operator laws, letter by letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition
open scoped BigOperators Matrix

/-- The block entries of a passage with natural-number indices: `natBlock p j i a b` is the entry
`(a, b)` of the block at input colour `i` and output colour `j`, zero outside the ranges. -/
def natBlock {n q : ℕ} (p : Matrix (Fin n × Fin q) (Fin q × Fin n) ℂ) (j i a b : ℕ) : ℂ :=
  if h : a < n ∧ b < n ∧ j < q ∧ i < q then passageBlock p ⟨j, h.2.2.1⟩ ⟨i, h.2.2.2⟩ ⟨a, h.1⟩ ⟨b, h.2.1⟩
  else 0

/-- The natural block at indices in range is the passage block. -/
theorem natBlock_lt {n q : ℕ} (p : Matrix (Fin n × Fin q) (Fin q × Fin n) ℂ) {j i a b : ℕ}
    (hj : j < q) (hi : i < q) (ha : a < n) (hb : b < n) :
    natBlock p j i a b = passageBlock p ⟨j, hj⟩ ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [natBlock, ha, hb, hj, hi]

/-- **The magic laws of the table from actual passages** (Theorem 14.1): if every listed letter's
blocks are read from a passage whose blocks are orthogonal projections forming row and column
resolutions of the identity, the blocks satisfy `MagicBlocks`. -/
theorem magicBlocks_of_checkerboard {dim : ℕ → ℕ} {letters : List ℕ} {q : ℕ} {h : Blocks ℂ}
    (p : ∀ x : Letter, Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ)
    (laws : ∀ x : Letter, x.1 ∈ letters → CheckerboardBlockProjections (p x))
    (read : ∀ x : Letter, x.1 ∈ letters → h x = natBlock (p x)) :
    MagicBlocks dim letters q h where
  idempotent x hx j i hj hi a b ha hb := by
    rw [read x hx]
    have e := congrFun (congrFun ((laws x hx).rowProduct ⟨j, hj⟩ ⟨i, hi⟩ ⟨i, hi⟩) ⟨a, ha⟩) ⟨b, hb⟩
    simp only [ite_true, Matrix.mul_apply] at e
    rw [natBlock_lt _ hj hi ha hb, ← e]
    exact Finset.sum_congr rfl fun c _ => by rw [natBlock_lt _ hj hi ha c.isLt, natBlock_lt _ hj hi c.isLt hb]
  selfAdjoint x hx j i a b := by
    rw [read x hx]
    unfold natBlock
    by_cases h1 : a < dim x.1 ∧ b < dim x.1 ∧ j < q ∧ i < q
    · have h2 : b < dim x.1 ∧ a < dim x.1 ∧ j < q ∧ i < q := ⟨h1.2.1, h1.1, h1.2.2⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      have e := congrFun (congrFun ((laws x hx).hermitian ⟨j, h1.2.2.1⟩ ⟨i, h1.2.2.2⟩) ⟨b, h1.2.1⟩) ⟨a, h1.1⟩
      rw [← e]
      rfl
    · have h2 : ¬ (b < dim x.1 ∧ a < dim x.1 ∧ j < q ∧ i < q) := fun h' => h1 ⟨h'.2.1, h'.1, h'.2.2⟩
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), star_zero]
  orthogonal x hx j k i hj hk hi ne a b ha hb := by
    rw [read x hx]
    have hne : (⟨j, hj⟩ : Fin q) ≠ ⟨k, hk⟩ := fun e => ne (congrArg Fin.val e)
    have e := congrFun (congrFun ((laws x hx).columnProduct ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩) ⟨a, ha⟩) ⟨b, hb⟩
    simp only [hne, ite_false, Matrix.mul_apply, Matrix.zero_apply] at e
    rw [← e]
    exact Finset.sum_congr rfl fun c _ => by
      rw [natBlock_lt _ hj hi ha c.isLt, natBlock_lt _ hk hi c.isLt hb]
  rowOrthogonal x hx j i k hj hi hk a b ha hb := by
    rw [read x hx]
    have e := congrFun (congrFun ((laws x hx).rowProduct ⟨j, hj⟩ ⟨i, hi⟩ ⟨k, hk⟩) ⟨a, ha⟩) ⟨b, hb⟩
    simp only [Matrix.mul_apply] at e
    have lhs : ∑ c : Fin (dim x.1), natBlock (p x) j i a c * natBlock (p x) j k c b =
        ∑ c : Fin (dim x.1), passageBlock (p x) ⟨j, hj⟩ ⟨i, hi⟩ ⟨a, ha⟩ c *
          passageBlock (p x) ⟨j, hj⟩ ⟨k, hk⟩ c ⟨b, hb⟩ :=
      Finset.sum_congr rfl fun c _ => by
        rw [natBlock_lt _ hj hi ha c.isLt, natBlock_lt _ hj hk c.isLt hb]
    rw [lhs, e]
    by_cases same : i = k
    · subst same
      simp only [ite_true]
      rw [natBlock_lt _ hj hi ha hb]
    · have hne : (⟨i, hi⟩ : Fin q) ≠ ⟨k, hk⟩ := fun e => same (congrArg Fin.val e)
      simp [hne, same]
  column x hx i hi a b ha hb := by
    rw [read x hx]
    have e := congrFun (congrFun ((laws x hx).columnSum ⟨i, hi⟩) ⟨a, ha⟩) ⟨b, hb⟩
    simp only [Matrix.sum_apply, Matrix.one_apply, Fin.mk.injEq] at e
    rw [← e]
    exact Finset.sum_congr rfl fun c _ => by
      rw [natBlock_lt _ c.isLt hi ha hb]
  row x hx j hj a b ha hb := by
    rw [read x hx]
    have e := congrFun (congrFun ((laws x hx).rowSum ⟨j, hj⟩) ⟨a, ha⟩) ⟨b, hb⟩
    simp only [Matrix.sum_apply, Matrix.one_apply, Fin.mk.injEq] at e
    rw [← e]
    exact Finset.sum_congr rfl fun c _ => by
      rw [natBlock_lt _ hj c.isLt ha hb]

end SymPlGH.Record.Direct
