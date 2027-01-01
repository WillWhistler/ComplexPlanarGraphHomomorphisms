module

public import SymPlGH.Problem.PlaneOrientation
public import SymPlGH.Problem.SmallCircleMarkedRays

/-!
# Read the plane sign from two local coordinate directions

Where the horizontal coordinate is nonzero its image determines
a half-plane. On the vertical axis the vertical signs suffice.
Straight interpolation with the corresponding signed diagonal
map never vanishes on a small source circle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlaneOrientation

open Set MultiGraph unitInterval

/-- Apply one optional reflection to a scalar coordinate. -/
def signedCoordinate (reflect : Bool) (x : ℝ) : ℝ := if reflect then -x else x

/-- The integer sign contributed by a reflected coordinate. -/
def coordinateSign (reflect : Bool) : ℤ := if reflect then -1 else 1

private def reflectWidth : Plane ≃ₜ Plane := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)

private theorem reflectWidth_sign : planeSign reflectWidth = -1 := by
  let swap := Homeomorph.prodComm ℝ ℝ
  have read : reflectWidth = (swap.trans reflectHeight).trans swap.symm := by
    ext p <;> rfl
  rw [read,planeSign_trans,planeSign_trans,planeSign_reflectHeight,planeSign_symm]
  rcases planeSign_cases swap with positive | negative
  · rw [positive]
    decide
  · rw [negative]
    decide

private def modelSigns (horizontal vertical : Bool) : Plane ≃ₜ Plane :=
  (if horizontal then reflectWidth else Homeomorph.refl Plane).trans
    (if vertical then reflectHeight else Homeomorph.refl Plane)

private theorem modelSigns_apply (horizontal vertical : Bool) (p : Plane) :
    modelSigns horizontal vertical p = (signedCoordinate horizontal p.1,signedCoordinate vertical p.2) := by
  cases horizontal <;> cases vertical <;> rfl

private theorem modelSigns_sign (horizontal vertical : Bool) :
    planeSign (modelSigns horizontal vertical) = coordinateSign horizontal * coordinateSign vertical := by
  unfold modelSigns
  rw [planeSign_trans]
  cases horizontal <;> cases vertical <;> simp [coordinateSign,reflectWidth_sign,planeSign_reflectHeight,planeSign_refl]

/-- A homeomorphism with these two local comparisons has the sign
of the specified coordinate reflections. No smoothness is used. -/
theorem planeSign_of_localSides (F : Plane ≃ₜ Plane) (root : F 0 = 0)
    (horizontal vertical : Bool) {δ : ℝ} (positive : 0 < δ)
    (first : ∀ p : Plane, |p.1| < δ → |p.2| < δ → p.1 ≠ 0 →
      0 < (F p).1 * signedCoordinate horizontal p.1)
    (second : ∀ p : Plane, |p.2| < δ → p.1 = 0 → p.2 ≠ 0 →
      0 < (F p).2 * signedCoordinate vertical p.2) :
    planeSign F = coordinateSign horizontal * coordinateSign vertical := by
  let H := modelSigns horizontal vertical
  have hroot : H 0 = 0 := by
    rw [modelSigns_apply]
    cases horizontal <;> cases vertical <;> simp [signedCoordinate]
  let r := δ / 2
  have rPos : 0 < r := half_pos positive
  have rSmall : r < δ := half_lt_self positive
  let w (t : I) := (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
  let sample (t : I) := complexPlane (w t)
  have wContinuous : Continuous w :=
    continuous_const.mul (continuous_subtypeVal.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)))
  have sampleContinuous : Continuous sample := complexPlane.continuous.comp wContinuous
  have endRead : sample 1 = sample 0 := by
    unfold sample w
    rw [show ((1 : I) : ℝ) = 1 from rfl, show ((0 : I) : ℝ) = 0 from rfl,
      mul_one,mul_zero,Circle.exp_two_pi,Circle.exp_zero]
  have wNorm (t : I) : ‖w t‖ = r := norm_positive_mul_circle r rPos.le _
  have smallX (t : I) : |(sample t).1| < δ :=
    (Complex.abs_re_le_norm (w t)).trans_lt ((wNorm t).trans_lt rSmall)
  have smallY (t : I) : |(sample t).2| < δ :=
    (Complex.abs_im_le_norm (w t)).trans_lt ((wNorm t).trans_lt rSmall)
  have away (t : I) : sample t ≠ 0 := by
    intro zero
    have sourceZero : w t = 0 := complexPlane.injective (zero.trans (map_zero Complex.equivRealProdCLM).symm)
    exact rPos.ne' ((wNorm t).symm.trans (sourceZero ▸ norm_zero))
  let P (st : I × I) : Plane := (1-(st.1 : ℝ)) • F (sample st.2) + (st.1 : ℝ) • H (sample st.2)
  have scalarPositive (l : I) {x y : ℝ} (h : 0 < x*y) : 0 < ((1-(l : ℝ))*x+(l : ℝ)*y)*y := by
    rw [add_mul,mul_assoc,mul_assoc]
    have yLive : y ≠ 0 := fun zero => h.ne' (by rw [zero,mul_zero])
    by_cases last : (l : ℝ) = 1
    · simp only [last,sub_self,zero_mul,one_mul,zero_add]
      exact mul_self_pos.mpr yLive
    · apply add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne l.prop.2 last)) h)
      exact mul_nonneg l.prop.1 (mul_self_nonneg _)
  have outputNear (st : I × I) : P st ≠ 0 := by
    intro zero
    let p := sample st.2
    by_cases h : p.1 = 0
    · have yLive : p.2 ≠ 0 := fun yZero => away st.2 (Prod.ext h yZero)
      have factor := scalarPositive st.1 (second p (smallY st.2) h yLive)
      have z := congrArg Prod.snd zero
      change (1-(st.1 : ℝ)) * (F p).2 + (st.1 : ℝ)*(H p).2 = 0 at z
      rw [modelSigns_apply] at z
      exact factor.ne' (by rw [z,zero_mul])
    · have factor := scalarPositive st.1 (first p (smallX st.2) (smallY st.2) h)
      have z := congrArg Prod.fst zero
      change (1-(st.1 : ℝ)) * (F p).1 + (st.1 : ℝ)*(H p).1 = 0 at z
      rw [modelSigns_apply] at z
      exact factor.ne' (by rw [z,zero_mul])
  have pContinuous : Continuous P := by
    unfold P
    refine (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (F.continuous.comp (sampleContinuous.comp continuous_snd))).add ?_)
    exact (continuous_subtypeVal.comp continuous_fst).smul
      (H.continuous.comp (sampleContinuous.comp continuous_snd))
  let z (st : I × I) := complexPlane.symm (P st)
  have zContinuous : Continuous z := complexPlane.symm.continuous.comp pContinuous
  have zLive (st : I × I) : z st ≠ 0 := by
    intro zero
    exact outputNear st (complexPlane.symm.injective (zero.trans (map_zero Complex.equivRealProdCLM.symm).symm))
  let family : C(I × I,Circle) :=
    ⟨fun st => ⟨z st / (‖z st‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (zLive st))])⟩,
      continuous_induced_rng.mpr (zContinuous.div (Complex.continuous_ofReal.comp zContinuous.norm)
        (fun st => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (zLive st))))⟩
  have equal : windingAt (complexRead F) 0 r rPos = windingAt (complexRead H) 0 r rPos := by
    unfold windingAt
    apply circleWinding_eq_of_family _ _ _ _ family
    · intro t
      apply Circle.ext
      have read : z (0,t) = complexRead F (w t) := by simp [z,P,sample,complexRead]
      have readRoot : complexRead F 0 = 0 := by
        change complexPlane.symm (F (complexPlane 0)) = 0
        rw [show complexPlane 0 = (0 : Plane) from map_zero Complex.equivRealProdCLM,root]
        exact map_zero Complex.equivRealProdCLM.symm
      change z (0,t) / (‖z (0,t)‖ : ℂ) = _
      rw [mappedCircle_coe,zero_add,readRoot,sub_zero,read]
    · intro t
      apply Circle.ext
      have read : z (1,t) = complexRead H (w t) := by simp [z,P,sample,complexRead]
      have readRoot : complexRead H 0 = 0 := by
        change complexPlane.symm (H (complexPlane 0)) = 0
        rw [show complexPlane 0 = (0 : Plane) from map_zero Complex.equivRealProdCLM,hroot]
        exact map_zero Complex.equivRealProdCLM.symm
      change z (1,t) / (‖z (1,t)‖ : ℂ) = _
      rw [mappedCircle_coe,zero_add,readRoot,sub_zero,read]
    · intro s
      apply Circle.ext
      have same : z (s,1) = z (s,0) := by
        dsimp only [z,P]
        rw [endRead]
      change z (s,1) / (‖z (s,1)‖ : ℂ) = z (s,0) / (‖z (s,0)‖ : ℂ)
      rw [same]
  have readF : planeSign F = windingAt (complexRead F) 0 r rPos :=
    windingAt_eq _ _ _ zero_lt_one rPos
  have readH : planeSign H = windingAt (complexRead H) 0 r rPos :=
    windingAt_eq _ _ _ zero_lt_one rPos
  exact readF.trans (equal.trans (readH.symm.trans (modelSigns_sign horizontal vertical)))

end PlanarHom.PlaneOrientation
