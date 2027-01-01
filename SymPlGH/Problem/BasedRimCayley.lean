module

public import SymPlGH.Problem.BasedRimChart
public import PlanarHom.CirclePoleChart

/-!
# Use the same based body order in Cayley coordinates

The pole is the existing starting point of the measured contour.
Cayley heights increase strictly on the positive turn away from it.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval CirclePoleChart RadialPottsAssemblyGeometry PlanarityCircleCrossing

private def turnPoint (t : ℝ) : Plane :=
  Complex.equivRealProdCLM (Circle.exp (2 * Real.pi * t))

private theorem turnPoint_read (t : ℝ) :
    turnPoint t = (Real.cos (2*Real.pi*t),Real.sin (2*Real.pi*t)) := by
  let x : ℝ := 2*Real.pi*t
  change Complex.equivRealProdCLM (Circle.exp x) = (Real.cos x,Real.sin x)
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [Complex.equivRealProdCLM_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,add_zero,zero_add,
    sub_zero,mul_one]

private theorem turnPoint_on_circle (t : ℝ) : rayLength (turnPoint t) = 1 := by
  rw [turnPoint_read,rayLength]
  change Real.sqrt (Real.cos (2*Real.pi*t)^2 + Real.sin (2*Real.pi*t)^2) = 1
  rw [add_comm,Real.sin_sq_add_cos_sq,Real.sqrt_one]

private theorem roundRimTraversal_turnPoint (L : Plane ≃ₜ Plane) (t : I) :
    roundRimTraversal L 1 t = roundDiskChart L (turnPoint t) := by
  change roundDiskChart L (Complex.equivRealProdCLM (↑((1 : Circle) *
    Circle.exp (2*Real.pi*(t : ℝ))) : ℂ)) = _
  rw [one_mul]
  rfl

private theorem turnPoint_injectiveOn : InjOn turnPoint (Ico 0 1) := by
  intro s hs t ht same
  let s' : I := ⟨s,⟨hs.1,hs.2.le⟩⟩
  let t' : I := ⟨t,⟨ht.1,ht.2.le⟩⟩
  let L := Homeomorph.refl Plane
  have sValid : s' ∈ {u : I | u < 1} := hs.2
  have tValid : t' ∈ {u : I | u < 1} := ht.2
  have points : roundRimTraversal L 1 s' = roundRimTraversal L 1 t' := by
    rw [roundRimTraversal_turnPoint,roundRimTraversal_turnPoint]
    exact congrArg (roundDiskChart L) same
  exact congrArg Subtype.val (roundRimTraversal_injOn_before_end L 1 sValid tValid points)

private theorem turnPoint_away (t : ℝ) (live : t ∈ Ioo 0 1) : turnPoint t ≠ (1,0) := by
  intro same
  have start : turnPoint 0 = (1,0) := by simp [turnPoint_read]
  exact live.1.ne' (turnPoint_injectiveOn ⟨live.1.le,live.2⟩ (by norm_num) (same.trans start.symm))

private theorem height_turnPoint_increasing : StrictMonoOn (fun t => height (1,0) (turnPoint t)) (Ioo 0 1) := by
  let p : Plane := (1,0)
  have unit : rayLength p = 1 := by norm_num [p,rayLength]
  have c : Continuous (fun t => rotate p (turnPoint t)) := by
    unfold rotate turnPoint
    fun_prop
  have den : Continuous (fun t => inverseDen (rotate p (turnPoint t))) := by
    exact ((continuous_const.sub c.snd).pow 2).add (c.fst.pow 2)
  have cont : ContinuousOn (fun t => height p (turnPoint t)) (Ioo 0 1) :=
    (continuous_const.mul c.fst).continuousOn.div den.continuousOn
      (fun t ht => (inverseDen_pos (rotate_ne_pole unit (turnPoint_away t ht))).ne')
  have inj : InjOn (fun t => height p (turnPoint t)) (Ioo 0 1) := by
    intro s hs t ht same
    have samePoint := height_injective unit (turnPoint_on_circle s) (turnPoint_on_circle t)
      (turnPoint_away s hs) (turnPoint_away t ht) same
    exact turnPoint_injectiveOn ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩ samePoint
  rcases cont.strictMonoOn_of_injOn_Ioo (show (0 : ℝ) < 1 by norm_num) inj with increasing | decreasing
  · exact increasing
  · have first : turnPoint (1/4) = (0,1) := by
      rw [turnPoint_read,show 2*Real.pi*(1/4) = Real.pi/2 by ring]
      simp
    have last : turnPoint (3/4) = (0,-1) := by
      rw [turnPoint_read,show 2*Real.pi*(3/4) = Real.pi + Real.pi/2 by ring]
      simp [Real.cos_add,Real.sin_add]
    have grows : height p (turnPoint (1/4)) < height p (turnPoint (3/4)) := by
      rw [first,last]
      norm_num [p,height,rotate,halfPlaneMap,inverseDen]
    exact (grows.not_gt (decreasing (by norm_num) (by norm_num) (by norm_num))).elim

/-- The Cayley height at the positive reference pole grows during
the positive complex turn from that pole until the return. -/
theorem height_circleTurn_increasing :
    StrictMonoOn (fun t : ℝ => height (1,0) (Complex.equivRealProdCLM
      (Circle.exp (2*Real.pi*t)))) (Ioo 0 1) :=
  height_turnPoint_increasing

variable {A : Type*} {point : A → Plane} {common : Set Plane} {base : Plane} {word : List A}

end PlanarHom.MultiGraph.BasedRimWord
