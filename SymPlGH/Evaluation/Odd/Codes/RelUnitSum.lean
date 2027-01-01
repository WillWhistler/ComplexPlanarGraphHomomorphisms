module

public import SymPlGH.Evaluation.Odd.Codes.MiddleRelUnitOff

/-!
# The relative units sum to the unit (Lemma 15.17)

Lemma 15.17 (`RelLeft`: the left multiplication by the relative unit is the pin indicator; the
pairs of points sum to the unit of the one-slot algebra).

* `emb_relUnit_col`: from `E L_(e_p) = D_p E` and `P e_p = e_p`, the isometry carries `e_p` to `D_p E η`.
* `relUnit_sum_of_rel`: for an isometry `E`, the pin indicators summing to one give `Σ_p e_p = η`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

section Rel

variable {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]

/-- **The isometry at a relative unit is the pin indicator of the image of the unit**: `E e_p = D_p E η`. -/
theorem emb_relUnit_col (K : FrobCode) (E : Matrix (T × V) K.H ℂ) (a : K.H → T → ℂ) (p : T)
    (hrel : E * frobeniusLeftAction K.m (Matrix.of fun h (_ : Unit) => a h p) =
      diagonal (fun x : T × V => if x.1 = p then (1 : ℂ) else 0) * E)
    (hPa : K.P * (Matrix.of fun h (_ : Unit) => a h p) = Matrix.of fun h (_ : Unit) => a h p) :
    E * (Matrix.of fun h (_ : Unit) => a h p) =
      diagonal (fun x : T × V => if x.1 = p then (1 : ℂ) else 0) * E * K.η := by
  rw [← hPa, ← frobeniusLeftAction_mul_unit, ← Matrix.mul_assoc, hrel]

/-- **The relative units sum to the unit** when an isometry carries their left multiplications to the pin
indicators: `Σ_p e_p = η`. -/
theorem relUnit_sum_of_rel (K : FrobCode) (E : Matrix (T × V) K.H ℂ) (hE : Eᴴ * E = 1) (a : K.H → T → ℂ)
    (hrel : ∀ p, E * frobeniusLeftAction K.m (Matrix.of fun h (_ : Unit) => a h p) =
      diagonal (fun x : T × V => if x.1 = p then (1 : ℂ) else 0) * E)
    (hPa : ∀ p, K.P * (Matrix.of fun h (_ : Unit) => a h p) = Matrix.of fun h (_ : Unit) => a h p) (x : K.H) :
    ∑ p, a x p = K.η x () := by
  have hd : ∑ p, diagonal (fun x : T × V => if x.1 = p then (1 : ℂ) else 0) = 1 := by
    ext y z
    rw [Matrix.sum_apply]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hyz : y = z
    · subst hyz
      simp
    · simp [hyz]
  have e : (Matrix.of fun h (_ : Unit) => ∑ p, a h p) = ∑ p, (Matrix.of fun h (_ : Unit) => a h p) := by
    ext h u
    simp [Matrix.sum_apply]
  have h1 : E * (Matrix.of fun h (_ : Unit) => ∑ p, a h p) = E * K.η := by
    rw [e, Matrix.mul_sum]
    simp only [emb_relUnit_col K E a _ (hrel _) (hPa _)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.sum_mul, hd, Matrix.one_mul]
  have h2 := congrArg (fun M => Eᴴ * M) h1
  simp only [← Matrix.mul_assoc, hE, Matrix.one_mul] at h2
  exact congrFun (congrFun h2 x) ()

end Rel

end SymPlGH.Evaluation.Odd.Codes
