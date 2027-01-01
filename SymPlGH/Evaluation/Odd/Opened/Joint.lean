module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The joint reference of two codes (Section 15)

See Section 15.

Two codes on finite sets `C` and `E` pass a carrier `X` by magic arrays `P`, `Q` whose blocks
commute (the mixed half-braid with literal exchange, Theorem 15.11). The cabled passage of the
joint code on `C × E` has the blocks `P_{ac} Q_{bd}` (`jointPass`), and it is again a magic array
(`jointPass_magic`), so the opened carrier of `Opened/Free.lean` applies to the joint reference
and its point cuts are the products of the two (`passageBlock_jointPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Opened

open Matrix SymPlGH.CopyPartition

variable {C E X : Type} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] [Fintype X]
  [DecidableEq X]

/-- The cabled passage of the joint code: blocks `P_{ac} Q_{bd}`. -/
def jointPass (P : Matrix (X × C) (C × X) ℂ) (Q : Matrix (X × E) (E × X) ℂ) :
    Matrix (X × (C × E)) ((C × E) × X) ℂ :=
  fun yab cdz => (passageBlock P yab.2.1 cdz.1.1 * passageBlock Q yab.2.2 cdz.1.2) yab.1 cdz.2

variable {P : Matrix (X × C) (C × X) ℂ} {Q : Matrix (X × E) (E × X) ℂ}

/-- The blocks of the joint passage are the products of the blocks of the two passages. -/
theorem passageBlock_jointPass (a c : C) (b d : E) :
    passageBlock (jointPass P Q) (a, b) (c, d) = passageBlock P a c * passageBlock Q b d := by
  ext y z; rfl

/-- **(for Lemma 15.17), the joint passage is magic.** -/
theorem jointPass_magic (hP : CheckerboardBlockProjections P) (hQ : CheckerboardBlockProjections Q)
    (comm : ∀ a c b d, passageBlock P a c * passageBlock Q b d =
      passageBlock Q b d * passageBlock P a c) :
    CheckerboardBlockProjections (jointPass P Q) := by
  -- products of commuting blocks
  have prod : ∀ a c a' c' b d b' d',
      passageBlock P a c * passageBlock Q b d * (passageBlock P a' c' * passageBlock Q b' d') =
        passageBlock P a c * passageBlock P a' c' * (passageBlock Q b d * passageBlock Q b' d') := by
    intro a c a' c' b d b' d'
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock Q b d), ← comm, Matrix.mul_assoc,
      Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩
    rw [passageBlock_jointPass]
    unfold IsHermitian
    rw [conjTranspose_mul, (hQ.hermitian b d).eq, (hP.hermitian a c).eq, comm]
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨c', d'⟩
    simp only [passageBlock_jointPass]
    rw [prod, hP.rowProduct, hQ.rowProduct]
    by_cases hc : c = c' <;> by_cases hd : d = d' <;> simp [hc, hd]
  · rintro ⟨c, d⟩ ⟨a, b⟩ ⟨a', b'⟩
    simp only [passageBlock_jointPass]
    rw [prod, hP.columnProduct, hQ.columnProduct]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  · rintro ⟨a, b⟩
    simp only [Fintype.sum_prod_type, passageBlock_jointPass, ← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [hP.rowSum, hQ.rowSum, Matrix.mul_one]
  · rintro ⟨c, d⟩
    simp only [Fintype.sum_prod_type, passageBlock_jointPass]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hP.columnSum, hQ.columnSum, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Opened
