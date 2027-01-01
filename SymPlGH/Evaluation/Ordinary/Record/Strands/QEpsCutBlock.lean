module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutRoot

/-!
# The sectors of the legs of a pair law

See Lemma 17.27.

A generator of type Q at one input position acts on the columns of a matrix by the toggle of the bit there and the
sign of the generator (`mul_posOp_qOp_apply`). When both the left and the right generators commute through a matrix
between an output and an input position (two port laws of a pair, the second without a scalar), every nonzero bit
block satisfies the balance of the signs: the sign of the right generator at the output times the scalar times the
sign of the left generator at the input is the sign of the left generator at the output times the sign of the right
generator at the input (`sign_balance_of_pair_laws`). At letters whose sign is carried by the right generator this is
the equation of the sectors `σ_out = σ_in + u` of a line or collected block.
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

/-- **A generator at one input position acts on the columns by the inverse toggle of the bit there and the sign of
the generator.** -/
theorem mul_posOp_qOp_apply {wo wi : List (Fin n)} (m : ℕ) (P : Bool)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (r : WordIdx K.dim wo) (c : WordIdx K.dim wi) :
    (X * posOp wi (PosFam.single m (qOp C sec rS P))) r c =
      X r ((splitW C.sp wi).symm ((splitW C.sp wi c).1, (togAt C.μx wi m).symm (splitW C.sp wi c).2)) *
        posDiag (qd C sec rS P) wi m (splitW C.sp wi c).1 := by
  rw [posOp_single_qOp, Matrix.mul_apply,
    Finset.sum_eq_single ((splitW C.sp wi).symm ((splitW C.sp wi c).1, (togAt C.μx wi m).symm (splitW C.sp wi c).2))]
  · rw [krW_apply, Equiv.apply_symm_apply, Matrix.diagonal_apply_eq, Matrix.submatrix_apply, id,
      Equiv.apply_symm_apply, Matrix.one_apply_eq, mul_one]
  · intro c' _ hc'
    rw [krW_apply]
    by_cases h1 : (splitW C.sp wi c').1 = (splitW C.sp wi c).1
    · by_cases h2 : togAt C.μx wi m (splitW C.sp wi c').2 = (splitW C.sp wi c).2
      · refine absurd ?_ hc'
        rw [← h1, ← h2, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.symm_apply_apply]
      · rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne h2, mul_zero, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ h1, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The balance of the signs of a pair law**: when the left generators at an output and an input position commute
through a matrix with the scalar `iPow e` and the right generators with no scalar, every nonzero bit block balances
the signs of the generators at the two positions. -/
theorem sign_balance_of_pair_laws {wo wi : List (Fin n)} (m m' : ℕ) (e : Fin 4)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (h₁ : KHolds C sec rS X (.comm false false e false m m')) (h₂ : KHolds C sec rS X (.comm true true 0 false m m'))
    (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi) (hne : bitBlk C.sp X j i ≠ 0) :
    posDiag (qd C sec rS true) wo m j * iPow e * posDiag (qd C sec rS false) wi m' i =
      posDiag (qd C sec rS false) wo m j * posDiag (qd C sec rS true) wi m' i := by
  obtain ⟨b', b, hb⟩ := exists_entry_of_bitBlk_ne C.sp hne
  set r := (splitW C.sp wo).symm (j, b')
  set c := (splitW C.sp wi).symm (i, togAt C.μx wi m' b)
  have hr : splitW C.sp wo r = (j, b') := Equiv.apply_symm_apply _ _
  have hc : splitW C.sp wi c = (i, togAt C.μx wi m' b) := Equiv.apply_symm_apply _ _
  have e₁ := congrFun (congrFun h₁ r) c
  have e₂ := congrFun (congrFun h₂ r) c
  simp only [zPos, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, iPow_zero,
    one_mul] at e₁ e₂
  rw [posOp_qOp_mul_apply, mul_posOp_qOp_apply, hr, hc, Equiv.symm_apply_apply] at e₁ e₂
  set y := X ((splitW C.sp wo).symm (j, togAt C.μx wo m b')) c
  set x := X r ((splitW C.sp wi).symm (i, b))
  have hx : x ≠ 0 := hb
  have key : posDiag (qd C sec rS true) wo m j * (iPow e * (x * posDiag (qd C sec rS false) wi m' i)) =
      posDiag (qd C sec rS false) wo m j * (x * posDiag (qd C sec rS true) wi m' i) := by
    rw [← e₁, ← e₂]
    ring
  apply mul_left_cancel₀ hx
  linear_combination key

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
