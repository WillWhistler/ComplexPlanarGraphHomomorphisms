module

public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction

/-!
# The pins slide across the action of a code through the range of its opened coordinates (Lemma 15.17)

Lemma 15.17 (the left multiplication by the relative unit of a pin is, in the opened
coordinates, the pin projection beside the identity of the word), Lemma 15.17 (the centre acts on the
head letter through its opened coordinates; the coordinate at a pin ends in the junction block of that pin).

Let a code act through an isometry `E` into opened coordinates `T × W` by `A_h = Σ_w E(w, h) Act_w`, where the
coordinates act through the range of the code (`Σ_w (E Eᴴ)(w, v) Act_w = Act_v`) and the coordinate `(p, v)` ends in
the block `Q_p` of orthogonal idempotents `Q`. The pin cut `L_s = Eᴴ D_s E` (`pinCutCoeff`, `D_s` the indicator of
the pin `s`) is Hermitian (`pinCutCoeff_herm`), it is the left multiplication by the relative unit of `s` on the code,
and it moves the slices: `Q_s A_z = Σ_w L_s(w, z) A_w` (`pin_slide_of_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {K : FrobCode} {T W V : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W] [Fintype V]
  [DecidableEq V]

/-- **The pin cut of a code in opened coordinates**: `L_s = Eᴴ D_s E`, `D_s` the indicator of the pin `s`. -/
def pinCutCoeff (E : Matrix (T × W) K.H ℂ) (s : T) : Matrix K.H K.H ℂ :=
  Matrix.of fun w z => ∑ u : T × W, (if u.1 = s then (1 : ℂ) else 0) * (star (E u w) * E u z)

/-- **The pin cut is Hermitian.** -/
theorem pinCutCoeff_herm (E : Matrix (T × W) K.H ℂ) (s : T) : (pinCutCoeff E s)ᴴ = pinCutCoeff E s := by
  ext w z
  simp only [conjTranspose_apply, pinCutCoeff, of_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp [mul_comm]

/-- **The pins slide across the action through the range** (Lemma 15.17): if the coordinates act through
the range of the code and the coordinate `(p, v)` ends in the block `Q_p` of orthogonal idempotents, then
`Q_s A_z = Σ_w L_s(w, z) A_w` with the Hermitian pin cut `L_s`. -/
theorem pin_slide_of_range (Q : T → Matrix V V ℂ) (horth : ∀ s p, Q s * Q p = if s = p then Q s else 0)
    (Act : T × W → Matrix V V ℂ) (hout : ∀ p v, Q p * Act (p, v) = Act (p, v))
    (E : Matrix (T × W) K.H ℂ) (hrange : ∀ v, ∑ w, (E * Eᴴ) w v • Act w = Act v) (s : T) (z : K.H) :
    Q s * openedVec E Act z = ∑ w, pinCutCoeff E s w z • openedVec E Act w := by
  have hQ : ∀ u : T × W, Q s * Act u = (if u.1 = s then (1 : ℂ) else 0) • Act u := by
    rintro ⟨p, v⟩
    rw [← hout p v, ← Matrix.mul_assoc, horth s p]
    by_cases h : s = p
    · subst h
      simp
    · simp [h, Ne.symm h]
  have hL : Q s * openedVec E Act z = ∑ u, ((if u.1 = s then (1 : ℂ) else 0) * E u z) • Act u := by
    simp only [openedVec, Matrix.mul_sum, Matrix.mul_smul, hQ, smul_smul]
    exact Finset.sum_congr rfl fun u _ => by rw [mul_comm]
  have hR : ∑ u, ((if u.1 = s then (1 : ℂ) else 0) * E u z) • Act u =
      ∑ u, ((if u.1 = s then (1 : ℂ) else 0) * E u z) • ∑ x, (E * Eᴴ) x u • Act x :=
    Finset.sum_congr rfl fun u _ => by rw [hrange u]
  rw [hL, hR]
  simp only [openedVec, pinCutCoeff, of_apply, Matrix.mul_apply, conjTranspose_apply, Finset.smul_sum,
    Finset.sum_smul, smul_smul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  refine congrArg (fun t => t • _) ?_
  ring

end SymPlGH.Evaluation.Odd.Codes
