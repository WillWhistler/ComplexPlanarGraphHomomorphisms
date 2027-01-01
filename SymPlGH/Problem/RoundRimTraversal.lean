module

public import SymPlGH.Problem.RoundDiskChord
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Order.Interval.Set.Infinite

/-!
# The round traversal of the actual working rim

The round-disk chart identifies the literal frontier with the unit circle.
One turn starts at any chosen circle point, visits each other rim point
at a unique interior parameter, and closes at the same basepoint.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RadialPottsAssemblyGeometry

private theorem rayLength_complex (z : ℂ) : rayLength (Complex.equivRealProdCLM z) = ‖z‖ := by
  rw [rayLength, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.equivRealProdCLM_apply, pow_two]

/-- Coordinates of a point on the actual rim in the round chart. -/
def roundRimPoint (H : Plane ≃ₜ Plane) (z : Circle) : Plane :=
  roundDiskChart H (Complex.equivRealProdCLM (z : ℂ))

/-- The rim point map is injective. -/
theorem roundRimPoint_injective (H : Plane ≃ₜ Plane) : Function.Injective (roundRimPoint H) :=
  (roundDiskChart H).injective.comp (Complex.equivRealProdCLM.injective.comp Circle.coe_injective)

/-- The rim point map is continuous. -/
theorem roundRimPoint_continuous (H : Plane ≃ₜ Plane) : Continuous (roundRimPoint H) :=
  (roundDiskChart H).continuous.comp (Complex.equivRealProdCLM.continuous.comp continuous_subtypeVal)

/-- Every rim point lies on the disk frontier. -/
theorem roundRimPoint_frontier (H : Plane ≃ₜ Plane) (z : Circle) :
    roundRimPoint H z ∈ frontier (homeomorphicClosedDisk H) := by
  apply (roundDiskChart_mem_frontier H).mpr
  rw [roundRimPoint, Homeomorph.symm_apply_apply, rayLength_complex, Circle.norm_coe]

/-- Every boundary point of the disk is a rim point. -/
theorem exists_roundRimPoint (H : Plane ≃ₜ Plane) {p : Plane}
    (on : p ∈ frontier (homeomorphicClosedDisk H)) : ∃ z : Circle, roundRimPoint H z = p := by
  let z := Complex.equivRealProdCLM.symm ((roundDiskChart H).symm p)
  have radius : ‖z‖ = 1 := by
    rw [← rayLength_complex, Complex.equivRealProdCLM.apply_symm_apply]
    exact (roundDiskChart_mem_frontier H).mp on
  refine ⟨⟨z,mem_sphere_zero_iff_norm.mpr radius⟩,?_⟩
  simp [roundRimPoint,z]

private theorem unitTurn_injOn :
    InjOn (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (Ico 0 1) := by
  intro s hs t ht same
  have turn : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have window (r : ℝ) (inTurn : r ∈ Ico (0 : ℝ) 1) : 2 * Real.pi * r ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg turn.le inTurn.1,by
      simpa only [mul_one] using mul_lt_mul_of_pos_left inTurn.2 turn⟩
  have sameAngle := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    (window s hs) (window t ht) same
  exact mul_left_cancel₀ turn.ne' sameAngle

private theorem exists_unitTurn (z : Circle) :
    ∃ t : I, t < 1 ∧ Circle.exp (2 * Real.pi * (t : ℝ)) = z := by
  have angle : ∃ a : ℝ, 0 ≤ a ∧ a < 2*Real.pi ∧ Circle.exp a = z := by
    let a : ℝ := Complex.arg (z : ℂ)
    have below : a ≤ Real.pi := Complex.arg_le_pi _
    have above : -Real.pi < a := Complex.neg_pi_lt_arg _
    by_cases positive : 0 ≤ a
    · exact ⟨a,positive,by linarith [Real.pi_pos],Circle.exp_arg z⟩
    · exact ⟨a+2*Real.pi,by linarith [Real.pi_pos],by linarith,
        (Circle.exp_add_two_pi a).trans (Circle.exp_arg z)⟩
  obtain ⟨a,positive,short,read⟩ := angle
  have turn : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let t : I := ⟨a/(2*Real.pi),div_nonneg positive turn.le,(div_le_one turn).mpr short.le⟩
  refine ⟨t,(div_lt_one turn).mpr short,?_⟩
  have scale : 2 * Real.pi * (t : ℝ) = a := by
    dsimp only [t]
    field_simp
  rw [scale,read]

/-- One positive turn of the literal rim, based at the chosen point. -/
def roundRimTraversal (H : Plane ≃ₜ Plane) (base : Circle) : C(I,Plane) :=
  ⟨fun t => roundRimPoint H (base * Circle.exp (2 * Real.pi * (t : ℝ))),
    (roundRimPoint_continuous H).comp
      (continuous_const.mul (Circle.exp.continuous.comp ((continuous_const.mul continuous_subtypeVal))))⟩

/-- The rim traversal starts at the base point. -/
@[simp] theorem roundRimTraversal_zero (H : Plane ≃ₜ Plane) (base : Circle) :
    roundRimTraversal H base 0 = roundRimPoint H base := by simp [roundRimTraversal]

/-- The rim traversal ends at the base point. -/
@[simp] theorem roundRimTraversal_one (H : Plane ≃ₜ Plane) (base : Circle) :
    roundRimTraversal H base 1 = roundRimPoint H base := by simp [roundRimTraversal]

/-- The rim traversal is injective before time one. -/
theorem roundRimTraversal_injOn_before_end (H : Plane ≃ₜ Plane) (base : Circle) :
    InjOn (roundRimTraversal H base) {t : I | t < 1} := by
  intro s hs t ht same
  have image : base * Circle.exp (2*Real.pi*(s : ℝ)) = base * Circle.exp (2*Real.pi*(t : ℝ)) :=
    roundRimPoint_injective H same
  apply Subtype.ext
  exact unitTurn_injOn ⟨s.prop.1,hs⟩ ⟨t.prop.1,ht⟩ (mul_left_cancel image)

/-- The rim traversal is injective on the open interval. -/
theorem roundRimTraversal_simple (H : Plane ≃ₜ Plane) (base : Circle) :
    InjOn (roundRimTraversal H base) {t : I | Inside t} :=
  (roundRimTraversal_injOn_before_end H base).mono (fun _ h => by exact h.2)

/-- Inside times avoid the base point. -/
theorem roundRimTraversal_off_base (H : Plane ≃ₜ Plane) (base : Circle) {t : I} (inside : Inside t) :
    roundRimTraversal H base t ≠ roundRimTraversal H base 0 := by
  intro same
  have time := roundRimTraversal_injOn_before_end H base inside.2 (zero_lt_one : (0 : I) < 1) same
  exact (show (0 : I) < t from inside.1).ne' time

/-- The rim traversal stays on the disk frontier. -/
theorem roundRimTraversal_on_frontier (H : Plane ≃ₜ Plane) (base : Circle) (t : I) :
    roundRimTraversal H base t ∈ frontier (homeomorphicClosedDisk H) :=
  roundRimPoint_frontier H _

/-- The half-open traversal reaches every point of the working rim. -/
theorem exists_roundRimTraversal_before_end (H : Plane ≃ₜ Plane) (base : Circle) {p : Plane}
    (on : p ∈ frontier (homeomorphicClosedDisk H)) : ∃ t : I, t < 1 ∧ roundRimTraversal H base t = p := by
  obtain ⟨z,read⟩ := exists_roundRimPoint H on
  obtain ⟨t,before,angle⟩ := exists_unitTurn (base⁻¹ * z)
  refine ⟨t,before,?_⟩
  change roundRimPoint H (base * Circle.exp (2*Real.pi*(t : ℝ))) = p
  rw [angle,← mul_assoc,mul_inv_cancel,one_mul,read]

/-- The underlying drawn set is precisely the actual frontier. -/
theorem roundRimTraversal_range (H : Plane ≃ₜ Plane) (base : Circle) :
    range (roundRimTraversal H base) = frontier (homeomorphicClosedDisk H) := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact roundRimTraversal_on_frontier H base t
  · intro p on
    obtain ⟨t,_,read⟩ := exists_roundRimTraversal_before_end H base on
    exact ⟨t,read⟩

/-- A rim point different from the chosen basepoint is read at an
interior parameter. -/
theorem exists_roundRimTraversal_inside (H : Plane ≃ₜ Plane) (base : Circle) {p : Plane}
    (on : p ∈ frontier (homeomorphicClosedDisk H)) (fresh : p ≠ roundRimPoint H base) :
    ∃ t : I, Inside t ∧ roundRimTraversal H base t = p := by
  obtain ⟨t,before,read⟩ := exists_roundRimTraversal_before_end H base on
  have live : t ≠ 0 := by
    intro eq
    rw [eq,roundRimTraversal_zero] at read
    exact fresh read.symm
  exact ⟨t,⟨(show (0 : I) < t from lt_of_le_of_ne bot_le live.symm),before⟩,read⟩

end PlanarHom.MultiGraph
