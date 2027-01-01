module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutSectors

/-!
# The sector of the leg of `A` of the root

See Lemma 17.27.

A generator of type Q at one position acts on the rows of a matrix by the toggle of the bit there times the sign of
the generator at the matrix part (`posOp_qOp_mul_apply`). So when the left and the right generators agree at the
output of a matrix with one output letter whose sign is carried by the right generator (the port law of the root), the
nonzero bit blocks of the matrix have the sector zero at that letter (`sec_zero_of_root_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- **A generator at one position acts on the rows by the toggle of the bit there and the sign of the generator.** -/
theorem posOp_qOp_mul_apply {wo wi : List (Fin n)} (m : ℕ) (P : Bool)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (r : WordIdx K.dim wo) (c : WordIdx K.dim wi) :
    (posOp wo (PosFam.single m (qOp C sec rS P)) * X) r c =
      posDiag (qd C sec rS P) wo m (splitW C.sp wo r).1 *
        X ((splitW C.sp wo).symm ((splitW C.sp wo r).1, togAt C.μx wo m (splitW C.sp wo r).2)) c := by
  rw [posOp_single_qOp, Matrix.mul_apply,
    Finset.sum_eq_single ((splitW C.sp wo).symm ((splitW C.sp wo r).1, togAt C.μx wo m (splitW C.sp wo r).2))]
  · rw [krW_apply, Equiv.apply_symm_apply, Matrix.diagonal_apply_eq, Matrix.submatrix_apply, id,
      Matrix.one_apply_eq, mul_one]
  · intro r' _ hr'
    rw [krW_apply]
    by_cases h1 : (splitW C.sp wo r').1 = (splitW C.sp wo r).1
    · by_cases h2 : togAt C.μx wo m (splitW C.sp wo r).2 = (splitW C.sp wo r').2
      · exact absurd (by rw [← h1, h2, Prod.mk.eta, Equiv.symm_apply_apply]) hr'
      · rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne h2, mul_zero, zero_mul]
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm h1), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The port law of the root forces the sector zero**: when the left and right generators agree at the only output
of a matrix, the letter there having its sign carried by the right generator, its nonzero bit blocks have the sector
zero there. -/
theorem sec_zero_of_root_law {wi : List (Fin n)} (xa : Fin n) (hrS : rS xa = true)
    (X : Matrix (WordIdx K.dim [xa]) (WordIdx K.dim wi) ℂ) (h : KHolds C sec rS X (.out false true 0 0 0))
    (j : WordIdx C.dim₀ [xa]) (i : WordIdx C.dim₀ wi) (hne : bitBlk C.sp X j i ≠ 0) : sec xa j.1 = 0 := by
  obtain ⟨b', b, hb⟩ := exists_entry_of_bitBlk_ne C.sp hne
  set r := (splitW C.sp [xa]).symm (j, (togAt C.μx [xa] 0).symm b')
  set c := (splitW C.sp wi).symm (i, b)
  have e := congrFun (congrFun h r) c
  simp only [iPow_zero, one_smul] at e
  rw [posOp_qOp_mul_apply, posOp_qOp_mul_apply] at e
  have hr : splitW C.sp [xa] r = (j, (togAt C.μx [xa] 0).symm b') := Equiv.apply_symm_apply _ _
  rw [hr, Equiv.apply_symm_apply] at e
  have hq0 : posDiag (qd C sec rS false) [xa] 0 j = 1 := by
    simp [posDiag, qd, hrS]
  have hq1 : posDiag (qd C sec rS true) [xa] 0 j = sgnOf (sec xa j.1) := by
    simp [posDiag, qd, hrS]
  rw [hq0, hq1, one_mul] at e
  by_contra hs
  have h1 : sec xa j.1 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨sec xa j.1, rfl⟩ with h0 | h1
    · exact absurd h0 hs
    · exact h1
  rw [h1] at e
  simp only [sgnOf, one_ne_zero, ↓reduceIte, neg_mul, one_mul] at e
  exact hb (by linear_combination e / 2)

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
