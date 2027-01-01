module

public import SymPlGH.Problem.PlaneWinding

/-!
# Start the source circle at any marked direction

Varying the source direction of the initial point moves in a
continuous family of normalized image loops. Its winding is the
winding of the original plane homeomorphism.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlaneOrientation

open Set unitInterval

def rotateAbout (x : ℂ) (b : Circle) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.addRight (-x)).trans (Homeomorph.mulLeft₀ (b : ℂ) b.coe_ne_zero)).trans
    (Homeomorph.addLeft x)

private theorem rotateAbout_apply (x : ℂ) (b : Circle) (p : ℂ) :
    rotateAbout x b p = x + (b : ℂ) * (p - x) := by
  change x + (b : ℂ) * (p + -x) = _
  rfl

/-- The normalized image loop based at the chosen source ray. -/
def mappedCircleAtBase (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r)
    (base : Circle) : C(I,Circle) :=
  mappedCircle ((rotateAbout x base).trans f) x r positive

/-- The mapped circle from any base point is a closed loop. -/
theorem mappedCircleAtBase_ends (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r)
    (base : Circle) :
    mappedCircleAtBase f x r positive base 1 = mappedCircleAtBase f x r positive base 0 :=
  mappedCircle_ends _ x r positive

/-- The mapped circle at time `t` is the unit direction from `f x` to the image of the circle point
    at time `t`. -/
theorem mappedCircleAtBase_coe (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r)
    (base : Circle) (t : I) :
    let z := f (x + (r : ℂ) * (base * Circle.exp (2 * Real.pi * (t : ℝ)) : Circle)) - f x
    (mappedCircleAtBase f x r positive base t : ℂ) = z / (‖z‖ : ℂ) := by
  simp only [mappedCircleAtBase,mappedCircle_coe,Homeomorph.trans_apply,rotateAbout_apply,
    add_sub_cancel_left,sub_self,mul_zero,add_zero,Circle.coe_mul]
  rw [mul_left_comm (base : ℂ) (r : ℂ)]

/-- The initial angle does not affect the winding of this circle. -/
theorem windingAt_eq_mappedCircleAtBase (f : ℂ ≃ₜ ℂ) (x : ℂ) (r : ℝ) (positive : 0 < r)
    (base : Circle) :
    windingAt f x r positive =
      circleWinding (mappedCircleAtBase f x r positive base) (mappedCircleAtBase_ends f x r positive base) := by
  let phase (s : I) := Circle.exp ((s : ℝ) * Complex.arg (base : ℂ))
  have first : phase 0 = 1 := by simp [phase]
  have last : phase 1 = base := by simp [phase,Circle.exp_arg]
  let ray (st : I × I) := phase st.1 * Circle.exp (2 * Real.pi * (st.2 : ℝ))
  let z (st : I × I) := f (x + (r : ℂ) * (ray st : ℂ)) - f x
  have zNeZero (st : I × I) : z st ≠ 0 := by
    intro zero
    have eq := f.injective (sub_eq_zero.mp zero)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr positive.ne') (ray st).coe_ne_zero (add_eq_left.mp eq)
  have phaseContinuous : Continuous phase :=
    Circle.exp.continuous.comp (continuous_subtypeVal.mul continuous_const)
  have rayContinuous : Continuous ray :=
    (phaseContinuous.comp continuous_fst).mul
      (Circle.exp.continuous.comp (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))
  have zContinuous : Continuous z :=
    (f.continuous.comp (continuous_const.add (continuous_const.mul
      (continuous_subtypeVal.comp rayContinuous)))).sub continuous_const
  let family : C(I × I,Circle) :=
    ⟨fun st => mappedCircleAtBase f x r positive (phase st.1) st.2,by
      apply continuous_induced_rng.mpr
      change Continuous (fun st : I × I => (mappedCircleAtBase f x r positive (phase st.1) st.2 : ℂ))
      simp only [mappedCircleAtBase_coe]
      exact zContinuous.div (Complex.continuous_ofReal.comp zContinuous.norm)
        (fun st => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (zNeZero st)))⟩
  change circleWinding (mappedCircle f x r positive) (mappedCircle_ends f x r positive) = _
  apply circleWinding_eq_of_family _ _ _ _ family
  · intro t
    change mappedCircleAtBase f x r positive (phase 0) t = _
    rw [first]
    apply Circle.ext
    rw [mappedCircleAtBase_coe,mappedCircle_coe]
    simp only [one_mul]
  · intro t
    change mappedCircleAtBase f x r positive (phase 1) t = _
    rw [last]
  · intro s
    exact mappedCircleAtBase_ends f x r positive (phase s)

end PlanarHom.PlaneOrientation
