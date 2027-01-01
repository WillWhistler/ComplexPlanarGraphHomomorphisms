module

public import SymPlGH.Problem.SmallCircleMarkedRays
public import SymPlGH.Problem.PlaneWindingAtBase
public import SymPlGH.Problem.RoundRimRecut

/-!
# A positive local homeomorphism preserves the cyclic order of rays

Each target mark is met at exactly one source time on a small circle.
Basing the normalized image loop at a marked ray then orders the
other measured times by the positive angular lift.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlaneOrientation

open Set unitInterval MultiGraph CirclePoleChart PlaneDrawing

private def circleTurn (t : I) : Circle := Circle.exp (2 * Real.pi * (t : ℝ))

private theorem circleTurn_zero : circleTurn 0 = 1 := by simp [circleTurn]

private theorem circleTurn_one : circleTurn 1 = 1 := by simp [circleTurn]

private theorem circleTurn_recut (base : Circle) (s t : I) :
    recutRimBase base s * circleTurn (recutRimTime s t) = base * circleTurn t :=
  (roundRimPoint_injective (Homeomorph.refl _))
    (roundRimTraversal_recut (Homeomorph.refl _) base s t)

private theorem circleTurn_inj_before_end {s t : I} (hs : s < 1) (ht : t < 1)
    (same : circleTurn s = circleTurn t) : s = t := by
  apply roundRimTraversal_injOn_before_end (Homeomorph.refl _) (1 : Circle) hs ht
  change roundRimPoint _ ((1 : Circle) * circleTurn s) = roundRimPoint _ ((1 : Circle) * circleTurn t)
  rw [same]

private theorem recut_at_base (s : I) : recutRimTime s s = 0 := by
  have after : s ≤ s := le_rfl
  unfold recutRimTime
  rw [dite_eq_left after]
  exact Subtype.ext (sub_self _)

private theorem cyclic_of_least {a b c : ℝ} (ab : a < b) (ac : a < c) :
    CyclicHeightOrder a b c ↔ b < c := by
  constructor
  · rintro (⟨_,h⟩ | ⟨_,off⟩ | ⟨off,_⟩)
    · exact h
    · exact (ac.not_gt off).elim
    · exact (ac.not_gt off).elim
  · exact fun h => Or.inl ⟨ab,h⟩

private theorem is_positiveRay_image (f : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (positive : 0 < r)
    (base : Circle) (t : I) :
    ∃ a : ℝ, 0 < a ∧
      f (x + (r : ℂ) * (base * circleTurn t : Circle)) - f x =
        (a : ℂ) * (mappedCircleAtBase f x r positive base t : ℂ) := by
  let z := f (x + (r : ℂ) * (base * circleTurn t : Circle)) - f x
  have zNe : z ≠ 0 := by
    intro zero
    have eq := f.injective (sub_eq_zero.mp zero)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr positive.ne') (base * circleTurn t).coe_ne_zero
      (add_eq_left.mp eq)
  refine ⟨‖z‖,norm_pos_iff.mpr zNe,?_⟩
  change z = (‖z‖ : ℂ) * (mappedCircleAtBase f x r positive base t : ℂ)
  have read : (mappedCircleAtBase f x r positive base t : ℂ) = z / (‖z‖ : ℂ) :=
    mappedCircleAtBase_coe f x r positive base t
  rw [read,mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr zNe))]

private theorem mappedCircleAtBase_eq_of_positiveRay (f : ℂ ≃ₜ ℂ) (x : ℂ)
    {r a : ℝ} (positive : 0 < r) (aPos : 0 < a) (base direction : Circle) (t : I)
    (read : f (x + (r : ℂ) * (base * circleTurn t : Circle)) - f x = (a : ℂ) * (direction : ℂ)) :
    mappedCircleAtBase f x r positive base t = direction := by
  apply Circle.ext
  have exactRead := mappedCircleAtBase_coe f x r positive base t
  change (mappedCircleAtBase f x r positive base t : ℂ) =
    (f (x + (r : ℂ) * (base * circleTurn t : Circle)) - f x) /
      (‖f (x + (r : ℂ) * (base * circleTurn t : Circle)) - f x‖ : ℂ) at exactRead
  rw [exactRead,read,norm_positive_mul_circle a aPos.le,mul_comm,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr aPos.ne')]

/-- A positive-winding comparison carrying every marked short
radial arm into its named target ray preserves the exact oriented
triples of the two measured direction rosters. -/
theorem cyclicHeightOrder_of_localRadialArms_windingOne {J : Type*} [Finite J]
    (f : ℂ ≃ₜ ℂ) (x : ℂ) {R : ℝ} (positive : 0 < R)
    (turns : windingAt f x R positive = 1)
    (sourceBase targetBase : Circle) (sourceTime targetTime : J → I)
    (sourceInside : ∀ j, Inside (sourceTime j)) (targetInside : ∀ j, Inside (targetTime j))
    (sourceDistinct : Function.Injective sourceTime) (targetDistinct : Function.Injective targetTime)
    (arms : ∀ (j : J) (s : ℝ), 0 < s → s ≤ R →
      ∃ t : ℝ, 0 < t ∧
        f (x + (s : ℂ) * (sourceBase * Circle.exp (2 * Real.pi * (sourceTime j : ℝ)) : Circle)) - f x =
          (t : ℂ) * (targetBase * Circle.exp (2 * Real.pi * (targetTime j : ℝ)) : Circle)) :
    ∀ a b c : J, CyclicHeightOrder (sourceTime a) (sourceTime b) (sourceTime c) ↔
      CyclicHeightOrder (targetTime a) (targetTime b) (targetTime c) := by
  classical
  let U (j : J) := sourceBase * circleTurn (sourceTime j)
  let V (j : J) := targetBase * circleTurn (targetTime j)
  have uDistinct : Function.Injective U := by
    intro b c same
    exact sourceDistinct (circleTurn_inj_before_end (sourceInside b).2 (sourceInside c).2 (mul_left_cancel same))
  obtain ⟨r,rPos,_,hit,unique⟩ := exists_smallCircle_with_unique_markedRays f x positive U V arms
  intro a b c
  by_cases ab : b = a
  · subst b
    constructor <;> rintro (⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩) <;> linarith
  by_cases ac : c = a
  · subst c
    constructor <;> rintro (⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩) <;> linarith
  by_cases bc : b = c
  · subst c
    constructor <;> rintro (⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩) <;> linarith
  let S (j : J) := recutRimTime (sourceTime a) (sourceTime j)
  let T (j : J) := recutRimTime (targetTime a) (targetTime j)
  have sLive (j : J) (off : j ≠ a) : Inside (S j) :=
    recutRimTime_inside (sourceInside j) (sourceDistinct.ne off)
  have tLive (j : J) (off : j ≠ a) : Inside (T j) :=
    recutRimTime_inside (targetInside j) (targetDistinct.ne off)
  have source_read (j : J) : U a * circleTurn (S j) = U j :=
    circleTurn_recut sourceBase (sourceTime a) (sourceTime j)
  have targetRead (j : J) : V a * circleTurn (T j) = V j :=
    circleTurn_recut targetBase (targetTime a) (targetTime j)
  let p := mappedCircleAtBase f x r rPos (U a)
  have pMarked (j : J) : p (S j) = V j := by
    obtain ⟨radius,pos,read⟩ := hit j
    exact mappedCircleAtBase_eq_of_positiveRay f x rPos pos (U a) (V j) (S j)
      (by rw [source_read]; exact read)
  have pBase : p 0 = V a := by
    have atZero : S a = 0 := recut_at_base _
    rw [← atZero]
    exact pMarked a
  have forcesDirection (j : J) (t : I) (atMark : p t = V j) :
      U a * circleTurn t = U j := by
    obtain ⟨radius,pos,read⟩ := is_positiveRay_image f x rPos (U a) t
    change _ = (radius : ℂ) * (p t : ℂ) at read
    rw [atMark] at read
    exact unique j _ radius pos read
  have offBase (t : I) (interior : t ∈ Ioo (0 : I) 1) : p t ≠ p 0 := by
    intro back
    have fromRay := forcesDirection a t (back.trans pBase)
    have wait : circleTurn t = 1 := mul_left_cancel (fromRay.trans (mul_one (U a)).symm)
    have zero : t = 0 := circleTurn_inj_before_end interior.2 zero_lt_one (wait.trans circleTurn_zero.symm)
    exact interior.1.ne' zero
  have pUnique (j : J) (off : j ≠ a) (t : I) (atMark : p t = p (S j)) : t = S j := by
    have source := forcesDirection j t (atMark.trans (pMarked j))
    have below : t < 1 := by
      apply lt_of_le_of_ne (show t ≤ (1 : I) from le_top)
      intro last
      rw [last,circleTurn_one,mul_one] at source
      exact off (uDistinct source).symm
    exact circleTurn_inj_before_end below (sLive j off).2 (mul_left_cancel (source.trans (source_read j).symm))
  have positiveWinding : circleWinding p (mappedCircleAtBase_ends f x r rPos (U a)) = 1 := by
    rw [← windingAt_eq_mappedCircleAtBase f x r rPos (U a),windingAt_eq f x x rPos positive,turns]
  obtain ⟨angle,_,_,angleRead,angleBounds,angleOrder⟩ :=
    exists_orderedAngles_of_winding_one p (mappedCircleAtBase_ends f x r rPos (U a)) positiveWinding offBase
  have periodPos : 0 < 2 * Real.pi := by positivity
  have angleAt (j : J) (off : j ≠ a) : angle (S j) = 2 * Real.pi * (T j : ℝ) := by
    have targetBounds : 2 * Real.pi * (T j : ℝ) ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg periodPos.le (tLive j off).1.le,by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (tLive j off).2 periodPos⟩
    have aBounds := angleBounds (S j) (sLive j off)
    apply Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨aBounds.1.le,aBounds.2⟩ targetBounds
    rw [angleRead,pMarked,pBase]
    change V j / V a = circleTurn (T j)
    have read := targetRead j
    rw [mul_comm] at read
    rw [← read,mul_div_cancel_right]
  have advance {i j : J} (iOff : i ≠ a) (jOff : j ≠ a) (earlier : S i < S j) : T i < T j := by
    have ordered := angleOrder (S i) (S j) (sLive j jOff) earlier (pUnique j jOff)
    rw [angleAt i iOff,angleAt j jOff] at ordered
    exact (mul_lt_mul_iff_right₀ periodPos).mp ordered
  have sameOrder : S b < S c ↔ T b < T c := by
    refine ⟨advance ab ac,?_⟩
    intro targetLess
    rcases lt_trichotomy (S b) (S c) with earlier | same | later
    · exact earlier
    · have sourceSame := (source_read b).symm.trans ((congrArg (fun u => U a * circleTurn u) same).trans (source_read c))
      exact (bc (uDistinct sourceSame)).elim
    · exact (targetLess.not_gt (advance ac ab later)).elim
  have before₀ : CyclicHeightOrder (sourceTime a) (sourceTime b) (sourceTime c) ↔ S b < S c := by
    rw [← cyclicHeightOrder_recutRimTime (sourceTime a) (sourceInside a) (sourceInside b) (sourceInside c)]
    change CyclicHeightOrder (S a) (S b) (S c) ↔ _
    rw [show S a = 0 from recut_at_base _]
    exact cyclic_of_least (sLive b ab).1 (sLive c ac).1
  have before₁ : CyclicHeightOrder (targetTime a) (targetTime b) (targetTime c) ↔ T b < T c := by
    rw [← cyclicHeightOrder_recutRimTime (targetTime a) (targetInside a) (targetInside b) (targetInside c)]
    change CyclicHeightOrder (T a) (T b) (T c) ↔ _
    rw [show T a = 0 from recut_at_base _]
    exact cyclic_of_least (tLive b ab).1 (tLive c ac).1
  exact before₀.trans (sameOrder.trans before₁.symm)

end PlanarHom.PlaneOrientation
