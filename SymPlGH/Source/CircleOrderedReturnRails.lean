module

public import PlanarHom.OccurrenceKasteleynCircleCorners
public import PlanarHom.FiniteCirclePointGap
public import Mathlib.Topology.Path

/-!
# Return paths between two measured endpoint circles

Four disjoint rails to two circles allow two nonintersecting joins on
the right circle. Alternating endpoints of the resulting return paths
on the left circle are impossible.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph RadialPottsAssemblyGeometry PlanarityCircleCrossing Set unitInterval

/-- The actual point at a Cayley height in a translated, scaled circle chart. -/
def measuredCirclePoint (center : Plane) (radius : ℝ) (pole : Plane) (height : ℝ) : Plane :=
  center + radius • unrotate pole (diskMap (0,height))

/-- The measured circle point map is injective. -/
theorem measuredCirclePoint_injective (c : Plane) {r : ℝ} (positive : 0 < r)
    {pole : Plane} (unit : rayLength pole = 1) : Function.Injective (measuredCirclePoint c r pole) := by
  intro a b same
  have scaled : r • unrotate pole (diskMap (0,a)) = r • unrotate pole (diskMap (0,b)) :=
    add_left_cancel same
  have equal := congrArg (rotate pole) (smul_right_injective _ positive.ne' scaled)
  rw [rotate_unrotate unit,rotate_unrotate unit] at equal
  exact congrArg Prod.snd (diskMap_injOn (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl) equal)

/-- Measured circle points lie at distance `r` from the centre. -/
theorem measuredCirclePoint_radius (c : Plane) {r : ℝ} (positive : 0 < r)
    {pole : Plane} (unit : rayLength pole = 1) (h : ℝ) :
    rayLength (measuredCirclePoint c r pole h - c) = r := by
  rw [measuredCirclePoint,add_sub_cancel_left,rayLength_smul,abs_of_pos positive,
    unrotate_rayLength unit,diskMap_boundary_rayLength,mul_one]

private def returnChart (c : Plane) (r : ℝ) (pole : Plane) : C(Plane,Plane) where
  toFun p := c + r • unrotate pole p
  continuous_toFun := by unfold unrotate; fun_prop

private def returnArc (c : Plane) (r : ℝ) (pole : Plane) {a b : Plane} {h k : ℝ}
    (start : a = measuredCirclePoint c r pole h) (finish : b = measuredCirclePoint c r pole k) : Path a b :=
  ((CircleBoundaryArcs.finiteArc h k).map (returnChart c r pole).continuous).cast start finish

private theorem returnArc_range (c : Plane) (r : ℝ) (pole : Plane) {a b : Plane} {h k : ℝ}
    (start : a = measuredCirclePoint c r pole h) (finish : b = measuredCirclePoint c r pole k) :
    range (returnArc c r pole start finish) ⊆ measuredCirclePoint c r pole '' Icc (min h k) (max h k) := by
  change range (measuredCirclePoint c r pole ∘ Path.segment h k) ⊆ _
  rw [Set.range_comp,Path.range_segment,segment_eq_uIcc]
  rfl

private def leftChart (c : Plane) (r : ℝ) (pole : Plane) : C(Plane,Plane) where
  toFun p := r⁻¹ • rotate pole (p-c)
  continuous_toFun := by unfold rotate; fun_prop

private theorem rotate_smul (pole : Plane) (r : ℝ) (p : Plane) :
    rotate pole (r • p) = r • rotate pole p := by
  apply Prod.ext <;> simp [rotate,smul_eq_mul] <;> ring

private theorem leftChart_at_port (c : Plane) {r : ℝ} (positive : 0 < r)
    {pole : Plane} (unit : rayLength pole = 1) (h : ℝ) :
    leftChart c r pole (measuredCirclePoint c r pole h) = diskMap (0,h) := by
  change r⁻¹ • rotate pole (c+r • unrotate pole (diskMap (0,h))-c) = _
  rw [add_sub_cancel_left,rotate_smul,rotate_unrotate unit,smul_smul,inv_mul_cancel₀ positive.ne',one_smul]

private theorem leftChart_rayLength (c : Plane) {r : ℝ} (positive : 0 < r)
    {pole : Plane} (unit : rayLength pole = 1) (p : Plane) :
    rayLength (leftChart c r pole p) = r⁻¹ * rayLength (p-c) := by
  change rayLength (r⁻¹ • rotate pole (p-c)) = _
  rw [rayLength_smul,abs_of_pos (inv_pos.mpr positive),← unrotate_rayLength unit (rotate pole (p-c)),
    unrotate_rotate unit]

private theorem leftChart_injective (c : Plane) {r : ℝ} (positive : 0 < r)
    {pole : Plane} (unit : rayLength pole = 1) : Function.Injective (leftChart c r pole) := by
  intro a b same
  apply sub_left_inj.mp
  exact rotate_injective unit (smul_right_injective _ (inv_ne_zero positive.ne') same)

/-- In the measured orders (0,1,2,3) and (3,1,2,0), respectively,
four separate rails between two disjoint endpoint circles would
give alternating disjoint returns on the first circle. The same
physical chart heights are used at the starts of the rails. -/
theorem not_four_rails_in_measured_orders
    (rail : Fin 4 → C(I,Plane)) (x y : Plane) {r s : ℝ}
    (positive : 0 < r) (positiveRight : 0 < s) {xPole yPole : Plane}
    (unitLeft : rayLength xPole = 1) (unitRight : rayLength yPole = 1)
    (xs ys : Fin 4 → ℝ)
    (atLeft : ∀ i, rail i 0 = measuredCirclePoint x r xPole (xs i))
    (atRight : ∀ i, rail i 1 = measuredCirclePoint y s yPole (ys i))
    (clearLeft : ∀ i t, t ≠ 0 → r < rayLength (rail i t-x))
    (clearRight : ∀ i t, t ≠ 1 → s < rayLength (rail i t-y))
    (circleClear : ∀ p, rayLength (p-y) = s → r < rayLength (p-x))
    (distinct : Pairwise fun i j => Disjoint (range (rail i)) (range (rail j)))
    (a : xs 0 < xs 1) (b : xs 1 < xs 2) (c : xs 2 < xs 3)
    (d : ys 3 < ys 1) (e : ys 1 < ys 2) (f : ys 2 < ys 0) : False := by
  let R (i : Fin 4) : Path (rail i 0) (rail i 1) := ⟨rail i,rfl,rfl⟩
  let B (i j : Fin 4) := returnArc y s yPole (atRight i) (atRight j)
  let joined (i j : Fin 4) := ((R i).trans (B i j)).trans (R j).symm
  let arc (i j : Fin 4) := measuredCirclePoint y s yPole '' Icc (min (ys i) (ys j)) (max (ys i) (ys j))
  let carrier (i j : Fin 4) := range (rail i) ∪ range (rail j) ∪ arc i j
  have contains (i j : Fin 4) : range (joined i j) ⊆ carrier i j := by
    unfold joined carrier
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    exact union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((returnArc_range y s yPole (atRight i) (atRight j)).trans subset_union_right))
      (subset_union_right.trans subset_union_left)
  have arcIsRight (i j : Fin 4) : ∀ p ∈ arc i j, rayLength (p-y) = s := by
    rintro _ ⟨h,_,rfl⟩
    exact measuredCirclePoint_radius y positiveRight unitRight _
  have railMissesArc (i j k : Fin 4) (notBetween : ys k ∉ Icc (min (ys i) (ys j)) (max (ys i) (ys j))) :
      Disjoint (range (rail k)) (arc i j) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨t,rfl⟩ onArc
    have ends : t = 1 := by
      by_contra somewhere
      exact (clearRight k t somewhere).ne' (arcIsRight i j _ onArc)
    rw [ends,atRight] at onArc
    obtain ⟨h,inInterval,matched⟩ := onArc
    exact notBetween ((measuredCirclePoint_injective y positiveRight unitRight matched) ▸ inInterval)
  have arcsApart : Disjoint (arc 0 2) (arc 1 3) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨h,first,rfl⟩ ⟨k,second,equal⟩
    have same : k = h := measuredCirclePoint_injective y positiveRight unitRight equal
    subst k
    rw [mem_Icc,min_eq_right f.le,max_eq_left f.le] at first
    rw [mem_Icc,min_eq_right d.le,max_eq_left d.le] at second
    exact (not_lt_of_ge (first.1.trans second.2)) e
  have firstMisses (k : Fin 4) (low : ys k < ys 2) : Disjoint (range (rail k)) (arc 0 2) :=
    railMissesArc 0 2 k (by rw [mem_Icc,min_eq_right f.le,max_eq_left f.le]; exact fun h => low.not_ge h.1)
  have secondMisses (k : Fin 4) (high : ys 1 < ys k) : Disjoint (range (rail k)) (arc 1 3) :=
    railMissesArc 1 3 k (by rw [mem_Icc,min_eq_right d.le,max_eq_left d.le]; exact fun h => high.not_ge h.2)
  have carriersApart : Disjoint (carrier 0 2) (carrier 1 3) := by
    apply Set.disjoint_left.mpr
    intro p first second
    rcases first with (first | first) | first <;> rcases second with (second | second) | second
    · exact Set.disjoint_left.mp (distinct (show (0 : Fin 4) ≠ 1 by decide)) first second
    · exact Set.disjoint_left.mp (distinct (show (0 : Fin 4) ≠ 3 by decide)) first second
    · exact Set.disjoint_left.mp (secondMisses 0 (e.trans f)) first second
    · exact Set.disjoint_left.mp (distinct (show (2 : Fin 4) ≠ 1 by decide)) first second
    · exact Set.disjoint_left.mp (distinct (show (2 : Fin 4) ≠ 3 by decide)) first second
    · exact Set.disjoint_left.mp (secondMisses 2 e) first second
    · exact Set.disjoint_left.mp (firstMisses 1 e) second first
    · exact Set.disjoint_left.mp (firstMisses 3 (d.trans e)) second first
    · exact Set.disjoint_left.mp arcsApart first second
  let A (i j : Fin 4) : C(I,Plane) := (leftChart x r xPole).comp (joined i j).toContinuousMap
  have pointConditions (i j : Fin 4) (t : I) :
      1 ≤ (A i j t).1^2 + (A i j t).2^2 ∧ A i j t ≠ (0,1) := by
    let p := joined i j t
    change 1 ≤ (leftChart x r xPole p).1^2 + (leftChart x r xPole p).2^2 ∧ _
    have seen : p ∈ carrier i j := contains i j ⟨t,rfl⟩
    have far (strict : r < rayLength (p-x)) :
        1 ≤ (leftChart x r xPole p).1^2 + (leftChart x r xPole p).2^2 ∧ leftChart x r xPole p ≠ (0,1) := by
      have more : 1 < rayLength (leftChart x r xPole p) := by
        rw [leftChart_rayLength x positive unitLeft, inv_mul_eq_div]
        exact (lt_div_iff₀ positive).mpr (by simpa using strict)
      constructor
      · rw [← rayLength_sq]
        nlinarith
      · intro hit
        rw [hit] at more
        have atPole : rayLength ((0,1) : Plane) = 1 := by simp [rayLength]
        exact (lt_irrefl _ (atPole ▸ more))
    have railRead (k : Fin 4) (saw : p ∈ range (rail k)) :
        1 ≤ (leftChart x r xPole p).1^2 + (leftChart x r xPole p).2^2 ∧ leftChart x r xPole p ≠ (0,1) := by
      obtain ⟨z,matchPoint⟩ := saw
      by_cases hzero : z = 0
      · rw [hzero,atLeft] at matchPoint
        rw [← matchPoint,leftChart_at_port x positive unitLeft]
        exact ⟨(diskMap_boundary (xs k)).ge,diskMap_boundary_ne_pole _⟩
      · exact far (matchPoint ▸ clearLeft k z hzero)
    rcases seen with (first | second) | onRight
    · exact railRead i first
    · exact railRead j second
    · exact far (circleClear p (arcIsRight i j p onRight))
  have start (i j : Fin 4) : A i j 0 = diskMap (0,xs i) := by
    change leftChart x r xPole (joined i j 0) = _
    rw [Path.source,atLeft,leftChart_at_port x positive unitLeft]
  have finish (i j : Fin 4) : A i j 1 = diskMap (0,xs j) := by
    change leftChart x r xPole (joined i j 1) = _
    rw [Path.target,atLeft,leftChart_at_port x positive unitLeft]
  obtain ⟨u,v,crosses⟩ := alternating_circle_paths_intersect (A 0 2) (A 1 3) a b c
    (start 0 2) (finish 0 2) (start 1 3) (finish 1 3)
    (fun t => (pointConditions 0 2 t).1) (fun t => (pointConditions 1 3 t).1)
    (fun t => (pointConditions 0 2 t).2) (fun t => (pointConditions 1 3 t).2)
  have physically : joined 0 2 u = joined 1 3 v :=
    leftChart_injective x positive unitLeft crosses
  exact Set.disjoint_left.mp carriersApart (contains 0 2 ⟨u,rfl⟩) (physically ▸ contains 1 3 ⟨v,rfl⟩)

end PlanarHom.CirclePoleChart
