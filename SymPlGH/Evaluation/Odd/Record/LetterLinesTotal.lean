module

public import SymPlGH.Evaluation.Odd.Record.ActionReaderTwoSided

/-!
# Two-sided lines read by action readers of rank one are total

See Section 14.

For an opened action reader `Θ_i = ∑_x R(h_(i,x)) ⊗ E_x` whose fibres `E_x` all have trace one, the left multiplicity
of every block is its size: `tr(λ(e_b) Θ_i) = ∑_x tr(L_(e_b) R_(h_(i,x))) = tr(L_(e_b)) = n_b`, that is `m n = n` for
the multiplicity matrix `m` of the selected bimodule (`LetterLines.mult_row_of_actionForms`). So every row of `m` has
an entry. For a two-sided line every column has at most one entry (`LetterLines.partialPerm_of_twoSided`), so the
blocks map injectively to blocks by their rows, hence onto, and every column has an entry
(`LetterLines.mult_total_of_rows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open scoped Kronecker Matrix

variable {C : ComplexRecordData} {U : C.ReferenceUnits}

/-- **Every row of the multiplicity matrix of an action reader with fibres of trace one has an
entry** (for Lemma 14.32):
the left multiplicity of the block `b` is `∑_x tr(L_(e_b) R_(h_(i,x))) = tr(L_(e_b)) = n_b`. -/
theorem LetterLines.mult_row_of_actionForms (laws : C.Laws) (M : C.LetterLines U) (a : Fin C.letters)
    (i : Fin (C.slots (C.letterSort a))) {X : Type} [Fintype X] (h : X → Fin C.rdim → ℂ)
    (E : X → Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ) (hsum : ∑ x, h x = C.unit)
    (Etrace : ∀ x, (E x).trace = 1) (hΘ : C.reader a i = ∑ x, C.rightMul (h x) ⊗ₖ E x) (b : Fin U.blocks) :
    ∃ c, 0 < M.mult a i b c := by
  set e := U.unit b (U.first b) (U.first b)
  have split : C.lam a e * C.reader a i = ∑ x, (C.leftMul e * C.rightMul (h x)) ⊗ₖ E x := by
    rw [hΘ, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lam, ← mul_kronecker_mul, Matrix.one_mul]
  have tr : (C.lam a e * C.reader a i).trace = U.size b := by
    rw [split, Matrix.trace_sum]
    simp only [Matrix.trace_kronecker, Etrace, mul_one]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, rightMul_sum_one laws h hsum, Matrix.mul_one, trace_leftMul_unit U b]
  rw [trace_lam_reader M a i b] at tr
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have zero : ∑ c, (M.mult a i b c : ℂ) * U.size c = 0 :=
    Finset.sum_eq_zero fun c _ => by rw [Nat.le_zero.mp (hne c), Nat.cast_zero, zero_mul]
  rw [zero] at tr
  exact (Nat.cast_ne_zero.mpr (U.size_pos b).ne') tr.symm

/-- **A two-sided line whose rows all have an entry is total** (for Lemma 14.32): its columns have at most one entry, so
the blocks map injectively to blocks by their rows, hence onto, and every column has an entry. -/
theorem LetterLines.mult_total_of_rows (M : C.LetterLines U) {a : Fin C.letters} (hline : TwoSidedLine U a)
    (i : Fin (C.slots (C.letterSort a))) (rows : ∀ b, ∃ c, 0 < M.mult a i b c) (c : Fin U.blocks) :
    ∃ b, 0 < M.mult a i b c := by
  obtain ⟨-, col⟩ := M.partialPerm_of_twoSided hline i
  choose g hg using rows
  have inj : Function.Injective g := fun b b' e => col b b' (g b) (hg b) (by rw [e]; exact hg b')
  obtain ⟨b, rfl⟩ := Finite.injective_iff_surjective.mp inj c
  exact ⟨b, hg b⟩

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
