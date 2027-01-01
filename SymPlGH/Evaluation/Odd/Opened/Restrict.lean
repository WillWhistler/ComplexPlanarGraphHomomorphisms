module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# Reindexing and restricting a magic array of passage blocks

Lemma 13.28 and Section 15 (the regular projection passes every old-opened
physical object), Section 13 (codes in coordinates).

* `reindexPass e pass`: the passage relabelled along a bijection of the labels; it is magic when
  `pass` is (`reindexPass_magic`).
* `restrictPass S pass`: the passage on a subset `S` of the labels. If no block connects a label of
  `S` with a label outside `S` (the regular projection passes the carrier, Lemma 13.28), the
  restriction is again magic (`restrictPass_magic`): this is the passage of the regular ideal
  `o K^+ = K` read from the passage of the full power.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Opened

open Matrix SymPlGH.CopyPartition

variable {C C' X : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype X]
  [DecidableEq X]

/-- Relabel the code labels along a bijection `e : C' ≃ C`. -/
def reindexPass (e : C' ≃ C) (pass : Matrix (X × C) (C × X) ℂ) : Matrix (X × C') (C' × X) ℂ :=
  fun yb cz => pass (yb.1, e yb.2) (e cz.1, cz.2)

/-- The blocks of a reindexed passage are the reindexed blocks. -/
theorem passageBlock_reindexPass (e : C' ≃ C) (pass : Matrix (X × C) (C × X) ℂ) (a c : C') :
    passageBlock (reindexPass e pass) a c = passageBlock pass (e a) (e c) := rfl

/-- Reindexing preserves checkerboard block projections. -/
theorem reindexPass_magic (e : C' ≃ C) {pass : Matrix (X × C) (C × X) ℂ}
    (h : CheckerboardBlockProjections pass) : CheckerboardBlockProjections (reindexPass e pass) := by
  refine ⟨fun a c => by rw [passageBlock_reindexPass]; exact h.hermitian _ _, fun a x z => ?_, fun x a c => ?_, fun a => ?_, fun x => ?_⟩
  · simp only [passageBlock_reindexPass, h.rowProduct, e.injective.eq_iff]
  · simp only [passageBlock_reindexPass, h.columnProduct, e.injective.eq_iff]
  · simp only [passageBlock_reindexPass]
    rw [← h.rowSum (e a)]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · simp only [passageBlock_reindexPass]
    rw [← h.columnSum (e x)]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The passage on the labels of a subset `S`. -/
def restrictPass (S : Set C) [DecidablePred (· ∈ S)] (pass : Matrix (X × C) (C × X) ℂ) :
    Matrix (X × S) (S × X) ℂ :=
  fun yb cz => pass (yb.1, yb.2.val) (cz.1.val, cz.2)

/-- The blocks of a restricted passage are the blocks at the restricted indices. -/
theorem passageBlock_restrictPass (S : Set C) [DecidablePred (· ∈ S)]
    (pass : Matrix (X × C) (C × X) ℂ) (a c : S) :
    passageBlock (restrictPass S pass) a c = passageBlock pass a.val c.val := rfl

/-- **Section 15, the regular restriction of a magic array.** -/
theorem restrictPass_magic (S : Set C) [DecidablePred (· ∈ S)] {pass : Matrix (X × C) (C × X) ℂ}
    (h : CheckerboardBlockProjections pass)
    (out_in : ∀ a c, a ∈ S → c ∉ S → passageBlock pass a c = 0)
    (in_out : ∀ a c, a ∉ S → c ∈ S → passageBlock pass a c = 0) :
    CheckerboardBlockProjections (restrictPass S pass) := by
  refine ⟨fun a c => by rw [passageBlock_restrictPass]; exact h.hermitian _ _, fun a x z => ?_, fun x a c => ?_, fun a => ?_, fun x => ?_⟩
  · simp only [passageBlock_restrictPass, h.rowProduct, Subtype.ext_iff]
  · simp only [passageBlock_restrictPass, h.columnProduct, Subtype.ext_iff]
  · simp only [passageBlock_restrictPass]
    rw [← h.rowSum a.val, ← Fintype.sum_subtype_add_sum_subtype (fun c => c ∈ S)]
    have zero : ∑ c : {c // c ∉ S}, passageBlock pass a.val c.val = 0 :=
      Finset.sum_eq_zero fun c _ => out_in _ _ a.2 c.2
    rw [zero, add_zero]
  · simp only [passageBlock_restrictPass]
    rw [← h.columnSum x.val, ← Fintype.sum_subtype_add_sum_subtype (fun c => c ∈ S)]
    have zero : ∑ c : {c // c ∉ S}, passageBlock pass c.val x.val = 0 :=
      Finset.sum_eq_zero fun c _ => in_out _ _ c.2 x.2
    rw [zero, add_zero]

end SymPlGH.Evaluation.Odd.Opened
