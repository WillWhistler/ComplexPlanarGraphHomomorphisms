module

public import SymPlGH.Problem.ChannelRectangle
public import Mathlib.Tactic

/-!
# Mapping an ordered boundary into a square

The horizontal axis follows the square boundary in the four-port
order. The two tails lie in disjoint intervals of the left side.
Positive height moves each boundary point towards the centre along
its own ray. The distance from the centre in the maximum norm
recovers the height.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.MultiGraph

variable (ports : Fin 4 → ℝ)

def ramp (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x-a)/(b-a)))

private theorem ramp_low {a b x : ℝ} (ab : a < b) (h : x ≤ a) : ramp a b x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (sub_nonneg.mpr ab.le)))

private theorem ramp_high {a b x : ℝ} (ab : a < b) (h : b ≤ x) : ramp a b x = 1 := by
  have one : 1 ≤ (x-a)/(b-a) := by
    apply (le_div_iff₀ (sub_pos.mpr ab)).mpr
    linarith
  simp only [ramp, min_eq_left one, max_eq_right zero_le_one]

private theorem ramp_middle {a b x : ℝ} (ab : a < b) (lo : a ≤ x) (hi : x < b) :
    ramp a b x = (x-a)/(b-a) ∧ 0 ≤ (x-a)/(b-a) ∧ (x-a)/(b-a) < 1 := by
  have left : 0 ≤ (x-a)/(b-a) := div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ab.le)
  have right : (x-a)/(b-a) < 1 := by
    apply (div_lt_iff₀ (sub_pos.mpr ab)).mpr
    linarith
  exact ⟨by simp only [ramp, min_eq_right right.le, max_eq_right left],left,right⟩

def tailHeight (s : ℝ) : ℝ := max 0 s / (1 + max 0 s) / 4

private theorem tailHeight_zero {s : ℝ} (h : s ≤ 0) : tailHeight s = 0 := by
  simp [tailHeight, max_eq_left h]

private theorem tailHeight_lt (s : ℝ) : tailHeight s < 1/4 := by
  have m : 0 ≤ max 0 s := le_max_left _ _
  have inner : max 0 s / (1 + max 0 s) < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 + max 0 s)).mpr
    linarith
  unfold tailHeight
  linarith

private theorem tailHeight_nonneg (s : ℝ) : 0 ≤ tailHeight s := by
  have m : 0 ≤ max 0 s := le_max_left _ _
  exact div_nonneg (div_nonneg m (by linarith)) (by norm_num)

private theorem tailHeight_pos {s : ℝ} (h : 0 < s) : 0 < tailHeight s := by
  unfold tailHeight
  rw [max_eq_right h.le]
  positivity

private theorem tailHeight_inverse {s : ℝ} (hs : 0 ≤ s) :
    4 * tailHeight s / (1 - 4 * tailHeight s) = s := by
  have h : 0 < 1+s := by linarith
  have eq : 4 * tailHeight s = s / (1+s) := by
    simp only [tailHeight,max_eq_right hs]
    ring
  rw [eq]
  have denom : 1 - s / (1+s) = (1+s)⁻¹ := by
    field_simp
    ring
  rw [denom, div_inv_eq_mul, div_mul_cancel₀ _ h.ne']

def boundaryWalk (x : ℝ) : Plane :=
  (ramp (ports 0) (ports 1) x - ramp (ports 2) (ports 3) x,
    tailHeight (ports 0-x) + ramp (ports 1) (ports 2) x - tailHeight (x-ports 3))

variable {ports}

private theorem walk_pieces (ordered : StrictMono ports) (x : ℝ) :
    (x < ports 0 ∧ boundaryWalk ports x = (0, tailHeight (ports 0-x))) ∨
    (ports 0 ≤ x ∧ x < ports 1 ∧
      boundaryWalk ports x = ((x-ports 0)/(ports 1-ports 0),0)) ∨
    (ports 1 ≤ x ∧ x < ports 2 ∧
      boundaryWalk ports x = (1,(x-ports 1)/(ports 2-ports 1))) ∨
    (ports 2 ≤ x ∧ x < ports 3 ∧
      boundaryWalk ports x = (1-(x-ports 2)/(ports 3-ports 2),1)) ∨
    (ports 3 ≤ x ∧ boundaryWalk ports x = (0,1-tailHeight (x-ports 3))) := by
  have p01 : ports 0 < ports 1 := ordered (by decide)
  have p12 : ports 1 < ports 2 := ordered (by decide)
  have p23 : ports 2 < ports 3 := ordered (by decide)
  rcases lt_or_ge x (ports 0) with h0 | h0
  · left
    refine ⟨h0,?_⟩
    simp only [boundaryWalk, ramp_low p01 h0.le, ramp_low p12 (by linarith : x ≤ ports 1),
      ramp_low p23 (by linarith : x ≤ ports 2), tailHeight_zero (by linarith : x-ports 3 ≤ 0),
      sub_self, add_zero, sub_zero]
  · right
    rcases lt_or_ge x (ports 1) with h1 | h1
    · left
      refine ⟨h0,h1,?_⟩
      simp only [boundaryWalk, (ramp_middle p01 h0 h1).1, ramp_low p12 h1.le,
        ramp_low p23 (by linarith : x ≤ ports 2), tailHeight_zero (sub_nonpos.mpr h0),
        tailHeight_zero (by linarith : x-ports 3 ≤ 0), sub_zero, add_zero]
    · right
      rcases lt_or_ge x (ports 2) with h2 | h2
      · left
        refine ⟨h1,h2,?_⟩
        simp only [boundaryWalk, ramp_high p01 h1, (ramp_middle p12 h1 h2).1,
          ramp_low p23 h2.le, tailHeight_zero (sub_nonpos.mpr h0),
          tailHeight_zero (by linarith : x-ports 3 ≤ 0), sub_zero, zero_add]
      · right
        rcases lt_or_ge x (ports 3) with h3 | h3
        · left
          refine ⟨h2,h3,?_⟩
          simp only [boundaryWalk, ramp_high p01 h1, ramp_high p12 h2,
            (ramp_middle p23 h2 h3).1, tailHeight_zero (sub_nonpos.mpr h0),
            tailHeight_zero (sub_nonpos.mpr h3.le), sub_zero, zero_add]
        · right
          exact ⟨h3,by simp only [boundaryWalk,ramp_high p01 h1,ramp_high p12 h2,
            ramp_high p23 h3,tailHeight_zero (sub_nonpos.mpr h0),sub_self,zero_add]⟩

private def readAxis (p : Plane) : ℝ :=
  if p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 1/4 then ports 0 - 4*p.2/(1-4*p.2)
  else if p.2 = 0 ∧ p.1 < 1 then ports 0 + (ports 1-ports 0)*p.1
  else if p.1 = 1 ∧ p.2 < 1 then ports 1 + (ports 2-ports 1)*p.2
  else if p.2 = 1 ∧ 0 < p.1 then ports 2 + (ports 3-ports 2)*(1-p.1)
  else ports 3 + 4*(1-p.2)/(1-4*(1-p.2))

private theorem readAxis_walk (ordered : StrictMono ports) (x : ℝ) :
    readAxis (ports := ports) (boundaryWalk ports x) = x := by
  have p01 : ports 0 < ports 1 := ordered (by decide)
  have p12 : ports 1 < ports 2 := ordered (by decide)
  have p23 : ports 2 < ports 3 := ordered (by decide)
  rcases walk_pieces ordered x with ⟨h0,walk⟩ | ⟨h0,h1,walk⟩ |
      ⟨h1,h2,walk⟩ | ⟨h2,h3,walk⟩ | ⟨h3,walk⟩
  · rw [walk]
    have pos := tailHeight_pos (sub_pos.mpr h0)
    have lt := tailHeight_lt (ports 0-x)
    simp only [readAxis, and_self, pos, lt, ite_true]
    rw [tailHeight_inverse (sub_nonneg.mpr h0.le)]
    ring
  · rw [walk]
    have lt := (ramp_middle p01 h0 h1).2.2
    simp only [readAxis, lt_irrefl, false_and, and_false, ite_false, lt, and_self, ite_true]
    field_simp
    ring
  · rw [walk]
    have lt := (ramp_middle p12 h1 h2).2.2
    norm_num only [readAxis, one_ne_zero, false_and, and_false, true_and, lt_irrefl, lt,
      ite_false, ite_true]
    field_simp
    ring
  · rw [walk]
    have pos := sub_pos.mpr (ramp_middle p23 h2 h3).2.2
    simp only [readAxis, lt_irrefl, and_false, ite_false, pos, and_self, ite_true]
    norm_num
    field_simp
    ring
  · rw [walk]
    have high : 3/4 < 1-tailHeight (x-ports 3) := by linarith [tailHeight_lt (x-ports 3)]
    have notSmall : ¬ 1-tailHeight (x-ports 3) < 1/4 := by linarith
    have notZero : 1-tailHeight (x-ports 3) ≠ 0 := by linarith
    simp only [readAxis, notSmall, and_false, false_and, notZero, zero_ne_one, lt_irrefl,
      ite_false, sub_sub_cancel]
    rw [tailHeight_inverse (sub_nonneg.mpr h3)]
    ring

private theorem walk_maximumDistance (ordered : StrictMono ports) (x : ℝ) :
    max |(boundaryWalk ports x).1-1/2| |(boundaryWalk ports x).2-1/2| = 1/2 := by
  have absBound {s : ℝ} (h : 0 ≤ s ∧ s ≤ 1) : |s - 1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have d0 : |(0 : ℝ) - 1/2| = 1/2 := by norm_num
  have d1 : |(1 : ℝ) - 1/2| = 1/2 := by norm_num
  rcases walk_pieces ordered x with ⟨_,walk⟩ | ⟨h0,h1,walk⟩ |
      ⟨h1,h2,walk⟩ | ⟨h2,h3,walk⟩ | ⟨_,walk⟩
  · rw [walk]
    change max |(0 : ℝ)-1/2| |tailHeight (ports 0-x)-1/2| = 1/2
    rw [d0, max_eq_left (absBound ⟨tailHeight_nonneg _,by linarith [tailHeight_lt (ports 0-x)]⟩)]
  · rw [walk]
    have h := (ramp_middle (ordered (by decide : (0 : Fin 4) < 1)) h0 h1).2
    change max |(x-ports 0)/(ports 1-ports 0)-1/2| |(0 : ℝ)-1/2| = 1/2
    rw [d0]
    exact max_eq_right (absBound ⟨h.1,h.2.le⟩)
  · rw [walk]
    have h := (ramp_middle (ordered (by decide : (1 : Fin 4) < 2)) h1 h2).2
    change max |(1 : ℝ)-1/2| |(x-ports 1)/(ports 2-ports 1)-1/2| = 1/2
    rw [d1,max_eq_left (absBound ⟨h.1,h.2.le⟩)]
  · rw [walk]
    have h := (ramp_middle (ordered (by decide : (2 : Fin 4) < 3)) h2 h3).2
    change max |1-(x-ports 2)/(ports 3-ports 2)-1/2| |(1 : ℝ)-1/2| = 1/2
    rw [d1,max_eq_right (absBound ⟨sub_nonneg.mpr h.2.le, sub_le_self _ h.1⟩)]
  · rw [walk]
    change max |(0 : ℝ)-1/2| |1-tailHeight (x-ports 3)-1/2| = 1/2
    rw [d0,max_eq_left (absBound ⟨by linarith [tailHeight_lt (x-ports 3)],
      sub_le_self _ (tailHeight_nonneg _)⟩)]

private theorem walk_corners (ordered : StrictMono ports) (i : Fin 4) :
    boundaryWalk ports (ports i) = channelCorner i := by
  have p01 : ports 0 < ports 1 := ordered (by decide)
  have p12 : ports 1 < ports 2 := ordered (by decide)
  have p23 : ports 2 < ports 3 := ordered (by decide)
  have p02 := p01.trans p12
  have p03 := p02.trans p23
  have p13 := p12.trans p23
  fin_cases i
  · change boundaryWalk ports (ports 0) = (0,0)
    simp [boundaryWalk, ramp_low p01 le_rfl, ramp_low p12 p01.le, ramp_low p23 p02.le,
      tailHeight_zero (sub_nonpos.mpr p03.le), tailHeight_zero (le_refl 0)]
  · change boundaryWalk ports (ports 1) = (1,0)
    simp [boundaryWalk, ramp_high p01 le_rfl, ramp_low p12 le_rfl, ramp_low p23 p12.le,
      tailHeight_zero (sub_nonpos.mpr p01.le), tailHeight_zero (sub_nonpos.mpr p13.le)]
  · change boundaryWalk ports (ports 2) = (1,1)
    simp [boundaryWalk, ramp_high p01 p12.le, ramp_high p12 le_rfl, ramp_low p23 le_rfl,
      tailHeight_zero (sub_nonpos.mpr p02.le), tailHeight_zero (sub_nonpos.mpr p23.le)]
  · change boundaryWalk ports (ports 3) = (0,1)
    simp [boundaryWalk, ramp_high p01 p13.le, ramp_high p12 p23.le, ramp_high p23 le_rfl,
      tailHeight_zero (sub_nonpos.mpr p03.le), tailHeight_zero (le_refl 0)]

def radiusWeight (y : ℝ) : ℝ := (1 + |y|)⁻¹

private theorem radiusWeight_pos (y : ℝ) : 0 < radiusWeight y :=
  inv_pos.mpr (by linarith [abs_nonneg y])

/-- Continuous even outside the upper half-plane. On that
half-plane it is injective and sends positive heights to the
interior of the square. -/
def axisToSquare (ports : Fin 4 → ℝ) : C(Plane,Plane) where
  toFun p := let b := boundaryWalk ports p.1
             (1/2 + radiusWeight p.2 * (b.1-1/2), 1/2 + radiusWeight p.2 * (b.2-1/2))
  continuous_toFun := by
    have continuousWeight : Continuous radiusWeight := by
      unfold radiusWeight
      apply (continuous_const.add continuous_abs).inv₀
      intro y
      change 1 + |y| ≠ 0
      linarith [abs_nonneg y]
    have continuousRamp (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop
    have continuousTail : Continuous tailHeight := by
      unfold tailHeight
      have c : Continuous (fun s : ℝ => max 0 s) := continuous_const.max continuous_id
      have nonzero (s : ℝ) : 1 + max 0 s ≠ 0 := by linarith [le_max_left 0 s]
      exact (c.div (continuous_const.add c) nonzero).div_const _
    have continuousWalk : Continuous (boundaryWalk ports) := by
      unfold boundaryWalk
      exact ((continuousRamp _ _).sub (continuousRamp _ _)).prodMk
        (((continuousTail.comp (continuous_const.sub continuous_id)).add (continuousRamp _ _)).sub
          (continuousTail.comp (continuous_id.sub continuous_const)))
    have r : Continuous (fun p : Plane => radiusWeight p.2) := continuousWeight.comp continuous_snd
    have x : Continuous (fun p : Plane => (boundaryWalk ports p.1).1) :=
      continuous_fst.comp (continuousWalk.comp continuous_fst)
    have y : Continuous (fun p : Plane => (boundaryWalk ports p.1).2) :=
      continuous_snd.comp (continuousWalk.comp continuous_fst)
    exact (continuous_const.add (r.mul (x.sub continuous_const))).prodMk
      (continuous_const.add (r.mul (y.sub continuous_const)))

/-- For ordered ports, the axis-to-square map sends the axis point of port `i` to channel corner
    `i`. -/
theorem axisToSquare_corner (ordered : StrictMono ports) (i : Fin 4) :
    axisToSquare ports (ports i,0) = channelCorner i := by
  simp only [axisToSquare, ContinuousMap.coe_mk, walk_corners ordered, radiusWeight, abs_zero,
    add_zero, inv_one, one_mul]
  ext <;> ring

/-- The axis-to-square map sends the interior inside. -/
theorem axisToSquare_inside (ordered : StrictMono ports) {p : Plane} (h : 0 < p.2) :
    (axisToSquare ports p).1 ∈ Set.Ioo (0:ℝ) 1 ∧
      (axisToSquare ports p).2 ∈ Set.Ioo (0:ℝ) 1 := by
  have weight := radiusWeight_pos p.2
  have small : radiusWeight p.2 < 1 := by
    apply inv_lt_one_of_one_lt₀
    linarith [abs_pos.mpr h.ne']
  have each : |(boundaryWalk ports p.1).1-1/2| ≤ 1/2 ∧
      |(boundaryWalk ports p.1).2-1/2| ≤ 1/2 := by
    rw [← max_le_iff, walk_maximumDistance ordered]
  have step (x : ℝ) (hx : |x-1/2| ≤ 1/2) : (1/2 + radiusWeight p.2*(x-1/2)) ∈ Set.Ioo (0:ℝ) 1 := by
    obtain ⟨a,b⟩ := abs_le.mp hx
    have low := mul_le_mul_of_nonneg_left a weight.le
    have high := mul_le_mul_of_nonneg_left b weight.le
    exact ⟨by linarith,by linarith⟩
  exact ⟨step _ each.1,step _ each.2⟩

/-- For ordered ports, the axis-to-square map is injective on the closed upper half-plane. -/
theorem axisToSquare_injOn (ordered : StrictMono ports) :
    Set.InjOn (axisToSquare ports) {p | 0 ≤ p.2} := by
  intro p pp q qp h
  have coord (z : Plane) : max |(axisToSquare ports z).1-1/2|
        |(axisToSquare ports z).2-1/2| = radiusWeight z.2 * (1/2) := by
    change max |(1/2 + radiusWeight z.2 * ((boundaryWalk ports z.1).1-1/2))-1/2|
      |(1/2 + radiusWeight z.2 * ((boundaryWalk ports z.1).2-1/2))-1/2| = _
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos (radiusWeight_pos z.2),
      ← mul_max_of_nonneg _ _ (radiusWeight_pos z.2).le,
      walk_maximumDistance ordered]
  have radii : radiusWeight p.2 * (1/2) = radiusWeight q.2 * (1/2) := by
    rw [← coord p, ← coord q, h]
  have same : radiusWeight p.2 = radiusWeight q.2 := mul_right_cancel₀ (by norm_num) radii
  have hpq : p.2 = q.2 := by
    unfold radiusWeight at same
    rw [abs_of_nonneg pp, abs_of_nonneg qp, inv_inj, add_right_inj] at same
    exact same
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  change 1/2 + radiusWeight p.2 * ((boundaryWalk ports p.1).1-1/2) =
      1/2 + radiusWeight q.2 * ((boundaryWalk ports q.1).1-1/2) at x
  change 1/2 + radiusWeight p.2 * ((boundaryWalk ports p.1).2-1/2) =
      1/2 + radiusWeight q.2 * ((boundaryWalk ports q.1).2-1/2) at y
  rw [← same] at x y
  have walk : boundaryWalk ports p.1 = boundaryWalk ports q.1 := by
    exact Prod.ext (sub_left_inj.mp (mul_left_cancel₀ (radiusWeight_pos p.2).ne' (add_left_cancel x)))
      (sub_left_inj.mp (mul_left_cancel₀ (radiusWeight_pos p.2).ne' (add_left_cancel y)))
  have axes := congrArg (readAxis (ports := ports)) walk
  rw [readAxis_walk ordered, readAxis_walk ordered] at axes
  exact Prod.ext axes hpq

end SymPlGH
