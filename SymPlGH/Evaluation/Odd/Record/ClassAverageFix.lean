module

public import SymPlGH.Evaluation.Odd.Record.ClassKoszul
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverage

/-!
# The corner projection fixes a basis tuple constant on the classes

See Section 15.

For a class map refining the letters of a word of pieces and a basis tuple `s` whose indices agree on
each class, every permutation even on every class fixes the tuple, with Koszul sign `+1`
(`koszulExp_classEven`), so its graded place permutation has the column `e_s` at `s`
(`permOp_col_of_constant`), and so has their average (`classAverageOp_col_of_constant`): the corner
projection `ω(D)` fixes `e_s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
open VerificationData (ClassEven)

/-- Casting a spin index along an equality of pieces keeps its value. -/
theorem val_cast_spinFamily {t t' : Fin V.pieces} (e : t = t') (a : V.spinFamily t) :
    (cast (congrArg V.spinFamily e) a).val = a.val := by
  subst e
  rfl

/-- **A permutation even on every class fixes a tuple constant on the classes**: its graded place
permutation has the column `e_s` at `s`. -/
theorem permOp_col_of_constant (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (s : WordIdx V.spin U) (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (σ : Perm (Fin U.length)) (hσ : ClassEven cls σ) (t : WordIdx V.spin U) :
    V.permOp U σ t s = if t = s then 1 else 0 := by
  have hlet := letters_of_classEven (V := V) U cls hcls hσ
  have hfix : permIdx V.spinFamily U.get U.get σ (fun i => (hlet i).symm) (V.wordFun U s) = V.wordFun U s := by
    funext i
    apply Fin.ext
    unfold permIdx
    rw [V.val_cast_spinFamily (hlet i)]
    exact hs _ _ (by simpa using (hσ.1 (σ⁻¹ i)).symm)
  have hk : koszulExp V.spinFamily V.spinDeg U.get σ (V.wordFun U s) = 0 := by
    refine koszulExp_classEven V.spinFamily V.spinDeg cls U.get (V.wordFun U s) ?_ σ hσ
    intro a b hab
    simp only [spinDeg]
    rw [hs a b hab]
    exact congrArg (fun c => V.parity c _) (hcls a b hab)
  unfold permOp
  rw [dite_eq_left_of_eq_true (eq_true hlet), Matrix.submatrix_apply, permMat_apply, hfix, hk]
  by_cases hts : t = s
  · subst hts
    simp [Overlap.sgn]
  · have hne : V.wordFun U t ≠ V.wordFun U s := fun h => hts ((V.wordFun U).injective h)
    simp [hne, hts]

/-- **The corner projection fixes a basis tuple constant on the classes** (Lemma 15.24: `ω(D)` fixes
`e_x`): the column of the class average at `s` is `e_s`. -/
theorem classAverageOp_col_of_constant (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (s : WordIdx V.spin U) (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (t : WordIdx V.spin U) :
    V.classAverageOp U cls t s = if t = s then 1 else 0 := by
  have hcard : ((V.classPerms U cls).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, one_mem_classPerms (V := V) U cls⟩)
  unfold classAverageOp
  rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_congr rfl fun σ hσ =>
    V.permOp_col_of_constant U cls hcls s hs σ ((mem_classPerms (V := V) U cls σ).mp hσ) t]
  rw [Finset.sum_const, smul_eq_mul, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end VerShared

end SymPlGH.Evaluation.Odd.Record
