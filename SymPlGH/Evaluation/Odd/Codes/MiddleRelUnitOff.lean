module

public import SymPlGH.Evaluation.Odd.Codes.PassedRelUnitsSum
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle

/-!
# The middle action vanishes at the relative units off the copied pin (Lemma 15.17)

Lemma 15.17 (`RelLeft`: the left multiplication by the relative unit is the pin indicator),
Lemma 15.17 (the legs act at the copied pin only).

The left multiplication by a column carries the unit to the column read through the projection of the code
(`frobeniusLeftAction_mul_unit`). If the left multiplication by the relative unit `e_p` is, through the isometry `E`,
the indicator of the pin `p` (`E L_(e_p) = D_p E`), then `E e_p` lives on the rows at `p` (`emb_relUnit_offPin`), so
the middle action `Q = Σ_w E_(w ·) Act_w` of coordinates acting at the copied pin `o` only vanishes at `e_u` for
`u ≠ o` (`middleAction_relUnit_off`): the input `hoff` of `refPassedPartition_relUnit_of_unit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

/-- **The left multiplication by a column carries the unit to the column on the code**: `L_w η = P w`. -/
theorem frobeniusLeftAction_mul_unit (K : FrobCode) (w : Matrix K.H Unit ℂ) :
    frobeniusLeftAction K.m w * K.η = K.P * w := by
  have e : insertLeftUnit w * K.η = insertRightUnit K.η * w := by
    ext ⟨x, y⟩ ⟨⟩
    simp only [Matrix.mul_apply, insertLeftUnit, insertRightUnit, Matrix.submatrix_apply, id,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp [mul_comm]
  rw [frobeniusLeftAction, Matrix.mul_assoc, e, ← Matrix.mul_assoc, K.supp.rightUnit]

variable {T V Y₁ Y₂ : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The isometry at a relative unit lives on the rows of its pin**: from `E L_(e_p) = D_p E` and `P e_p = e_p`. -/
theorem emb_relUnit_offPin (K : FrobCode) (E : Matrix (T × V) K.H ℂ) (a : K.H → T → ℂ) (p : T)
    (hrel : E * frobeniusLeftAction K.m (Matrix.of fun h (_ : Unit) => a h p) =
      diagonal (fun x : T × V => if x.1 = p then (1 : ℂ) else 0) * E)
    (hPa : K.P * (Matrix.of fun h (_ : Unit) => a h p) = Matrix.of fun h (_ : Unit) => a h p)
    (x : T × V) (hx : x.1 ≠ p) : ∑ l, E x l * a l p = 0 := by
  have h1 : E * (Matrix.of fun h (_ : Unit) => a h p) =
      diagonal (fun x : T × V => if x.1 = p then (1 : ℂ) else 0) * E * K.η := by
    rw [← hPa, ← frobeniusLeftAction_mul_unit, ← Matrix.mul_assoc, hrel]
  have h2 := congrFun (congrFun h1 x) ()
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, ite_eq_right hx, zero_mul] at h2
  rw [← h2, Matrix.mul_apply]
  rfl

/-- **The middle action vanishes at the relative units off the copied pin** (Lemma 15.17): `Q(e_u) = 0`,
`u ≠ o`, when the coordinates act at the pin `o` only. -/
theorem middleAction_relUnit_off (K : FrobCode) (E : Matrix (T × V) K.H ℂ)
    (Act : T × V → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (o : T) (hAct : ∀ t v, t ≠ o → Act (t, v) = 0)
    (a : K.H → T → ℂ)
    (hrel : ∀ p, E * frobeniusLeftAction K.m (Matrix.of fun h (_ : Unit) => a h p) =
      diagonal (fun x : T × V => if x.1 = p then (1 : ℂ) else 0) * E)
    (hPa : ∀ p, K.P * (Matrix.of fun h (_ : Unit) => a h p) = Matrix.of fun h (_ : Unit) => a h p)
    (u : T) (hu : u ≠ o) : ∑ l, a l u • middleAction E Act l = 0 := by
  have e : ∑ l, a l u • middleAction E Act l = ∑ x, (∑ l, E x l * a l u) • Act x := by
    unfold middleAction
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  rw [e]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.1 = o
  · rw [emb_relUnit_offPin K E a u (hrel u) (hPa u) x (by rw [hx]; exact Ne.symm hu), zero_smul]
  · rw [show x = (x.1, x.2) from rfl, hAct x.1 x.2 hx, smul_zero]

end SymPlGH.Evaluation.Odd.Codes
