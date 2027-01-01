module

public import SymPlGH.Source.CircleOrderedReturnRails
public import SymPlGH.Problem.CircleReorderChart

/-!
# Opposite cyclic orders for the measured ends of a theta

Use one parallel lane of the first rail. Its central and parallel
ends have opposite local order on the two circles. Recutting the
same measured ports turns agreement of the three central orders
into an alternating pair of return paths.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph RadialPottsAssemblyGeometry Set unitInterval
open SymPlGH.Source.Permutation

/-- Three distinct heights have this cyclic order, allowing the
omitted pole in any of the three gaps. -/
def CyclicHeightOrder (a b c : ℝ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- Swapping two arguments of the cyclic height order negates it. -/
theorem cyclicHeightOrder_swap_iff_not (a b c : ℝ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    CyclicHeightOrder a c b ↔ ¬ CyclicHeightOrder a b c := by
  constructor
  · rintro (⟨first,second⟩ | ⟨first,second⟩ | ⟨first,second⟩)
      (⟨third,fourth⟩ | ⟨third,fourth⟩ | ⟨third,fourth⟩) <;> linarith
  · intro negative
    rcases lt_or_gt_of_ne ab with aBefore | bBefore
    · rcases lt_or_gt_of_ne bc with cLast | bLast
      · exact (negative (Or.inl ⟨aBefore,cLast⟩)).elim
      · rcases lt_or_gt_of_ne ac with aFirst | cFirst
        · exact Or.inl ⟨aFirst,bLast⟩
        · exact (negative (Or.inr (Or.inr ⟨cFirst,aBefore⟩))).elim
    · rcases lt_or_gt_of_ne ac with cLast | aLast
      · exact Or.inr (Or.inr ⟨bBefore,cLast⟩)
      · rcases lt_or_gt_of_ne bc with bFirst | cFirst
        · exact (negative (Or.inr (Or.inl ⟨bFirst,aLast⟩))).elim
        · exact Or.inr (Or.inl ⟨cFirst,bBefore⟩)

private theorem mono_four {f : Fin 4 → ℝ} (a : f 0 < f 1) (b : f 1 < f 2) (c : f 2 < f 3) :
    StrictMono f := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c

/-- Insert an adjacent port immediately before the first of three
cyclically measured ports. The listed word is cyclically sorted. -/
private theorem rotatedOrder_of_precedingLane (h : Fin 4 → ℝ)
    (cyclic : CyclicHeightOrder (h 0) (h 1) (h 2))
    (lane : h 3 < h 0)
    (others : (h 1 < h 3 ∨ h 0 < h 1) ∧ (h 2 < h 3 ∨ h 0 < h 2)) :
    ∃ k : Fin 4, StrictMono (fun i => h ((finRotate 4 ^ k.val) i)) := by
  rcases cyclic with ⟨a,b⟩ | ⟨b,c⟩ | ⟨c,a⟩
  · exact ⟨3,mono_four lane a b⟩
  · exact ⟨1,mono_four b (others.2.resolve_right c.not_gt) lane⟩
  · exact ⟨2,mono_four (others.2.resolve_right c.not_gt) lane a⟩

private theorem cyclicOrder_followingLane (h : Fin 4 → ℝ)
    (cyclic : CyclicHeightOrder (h 0) (h 1) (h 2)) (lane : h 0 < h 3)
    (others : (h 1 < h 0 ∨ h 3 < h 1) ∧ (h 2 < h 0 ∨ h 3 < h 2)) :
    CyclicHeightOrder (h 3) (h 1) (h 2) := by
  rcases cyclic with ⟨a,b⟩ | ⟨b,c⟩ | ⟨c,a⟩
  · exact Or.inl ⟨others.1.resolve_left a.not_gt,b⟩
  · exact Or.inr (Or.inl ⟨b,c.trans lane⟩)
  · exact Or.inr (Or.inr ⟨c.trans lane,others.1.resolve_left a.not_gt⟩)

private theorem recut_measured_four (center : Plane) (radius : ℝ) (pole : Plane)
    (unit : rayLength pole = 1) (h : Fin 4 → ℝ)
    (ordered : ∃ k : Fin 4, StrictMono (fun i => h ((finRotate 4 ^ k.val) i))) :
    ∃ newPole : Plane, rayLength newPole = 1 ∧ ∃ newHeights : Fin 4 → ℝ,
      StrictMono newHeights ∧ ∀ i,
        measuredCirclePoint center radius newPole (newHeights i) = measuredCirclePoint center radius pole (h i) := by
  obtain ⟨k,sorted⟩ := ordered
  let dir (i : Fin 4) := unrotate pole (diskMap (0,h i))
  have onCircle (i : Fin 4) : rayLength (dir i) = 1 := by
    rw [show dir i = _ from rfl,unrotate_rayLength unit,diskMap_boundary_rayLength]
  have away (i : Fin 4) : dir i ≠ pole := by
    intro impossible
    have equal := congrArg (rotate pole) impossible
    change rotate pole (unrotate pole (diskMap (0,h i))) = rotate pole pole at equal
    rw [rotate_unrotate unit,rotate_pole unit] at equal
    exact PlanarityCircleCrossing.diskMap_boundary_ne_pole _ equal
  have view (i : Fin 4) : height pole (dir i) = h i := by
    unfold height dir
    rw [rotate_unrotate unit,halfPlaneMap_diskMap _ (show (0 : ℝ) ≤ 0 from le_rfl)]
  let shift := finRotate 4 ^ k.val
  have commutes : Function.Semiconj (id ∘ shift) (finRotate 4) (finRotate 4) := by
    intro i
    exact DFunLike.congr_fun ((Commute.refl (finRotate 4)).pow_left k.val).eq i
  have exactOrder : StrictMono (fun i => height pole (dir (shift i))) := fun i j less => by
    change height pole (dir (shift i)) < height pole (dir (shift j))
    rw [view,view]
    exact sorted less
  obtain ⟨newPole,newUnit,newAway,newOrder⟩ := exists_chart_for_order (n := 4) (by decide) dir id
    Function.injective_id shift (Equiv.refl _) (finRotate 4) unit onCircle away exactOrder commutes (fun _ => rfl)
  refine ⟨newPole,newUnit,fun i => height newPole (dir i),newOrder,fun i => ?_⟩
  rw [measuredCirclePoint,height_realizes newUnit (onCircle i) (newAway i),unrotate_rotate newUnit]
  rfl

section Rails

variable (rail : Fin 4 → C(I,Plane)) (x y : Plane) {r s : ℝ}
variable (positive : 0 < r) (positiveRight : 0 < s) {xPole yPole : Plane}
variable (unitLeft : rayLength xPole = 1) (unitRight : rayLength yPole = 1)
variable (xs ys : Fin 4 → ℝ)
variable (atLeft : ∀ i, rail i 0 = measuredCirclePoint x r xPole (xs i))
variable (atRight : ∀ i, rail i 1 = measuredCirclePoint y s yPole (ys i))
variable (clearLeft : ∀ i t, t ≠ 0 → r < rayLength (rail i t-x))
variable (clearRight : ∀ i t, t ≠ 1 → s < rayLength (rail i t-y))
variable (circleClear : ∀ p, rayLength (p-y) = s → r < rayLength (p-x))
variable (distinct : Pairwise fun i j => Disjoint (range (rail i)) (range (rail j)))
variable (leftLane : xs 3 < xs 0) (rightLane : ys 0 < ys 3)
variable (leftAway : (xs 1 < xs 3 ∨ xs 0 < xs 1) ∧ (xs 2 < xs 3 ∨ xs 0 < xs 2))
variable (rightAway : (ys 1 < ys 0 ∨ ys 3 < ys 1) ∧ (ys 2 < ys 0 ∨ ys 3 < ys 2))

include positive positiveRight unitLeft unitRight atLeft atRight clearLeft clearRight circleClear distinct
  leftLane rightLane leftAway rightAway in
private theorem no_agreement
    (left : CyclicHeightOrder (xs 0) (xs 1) (xs 2)) (right : CyclicHeightOrder (ys 0) (ys 1) (ys 2)) :
    False := by
  obtain ⟨p,pUnit,h,orderedX,exactX⟩ := recut_measured_four x r xPole unitLeft xs
    (rotatedOrder_of_precedingLane xs left leftLane leftAway)
  let swap := Equiv.swap (0 : Fin 4) 3
  let swapped := ys ∘ swap
  have moved : CyclicHeightOrder (swapped 0) (swapped 1) (swapped 2) :=
    cyclicOrder_followingLane ys right rightLane rightAway
  obtain ⟨q,qUnit,k,orderedY,exactY⟩ := recut_measured_four y s yPole unitRight swapped
    (rotatedOrder_of_precedingLane swapped moved rightLane rightAway)
  let newY := k ∘ swap
  have rightRead (i : Fin 4) : rail i 1 = measuredCirclePoint y s q (newY i) := by
    rw [atRight,show newY i = k (swap i) from rfl,exactY]
    change measuredCirclePoint y s yPole (ys i) = measuredCirclePoint y s yPole (ys (swap (swap i)))
    rw [show swap (swap i) = i from Equiv.swap_apply_self (0 : Fin 4) 3 i]
  exact not_four_rails_in_measured_orders rail x y positive positiveRight pUnit qUnit h newY
    (fun i => (atLeft i).trans (exactX i).symm) rightRead clearLeft clearRight circleClear distinct
    (orderedX (by decide)) (orderedX (by decide)) (orderedX (by decide))
    (orderedY (show (0 : Fin 4) < 1 by decide)) (orderedY (show (1 : Fin 4) < 2 by decide))
    (orderedY (show (2 : Fin 4) < 3 by decide))

include positive positiveRight unitLeft unitRight atLeft atRight clearLeft clearRight circleClear distinct
  leftLane rightLane leftAway rightAway in
/-- Three actual measured rails have opposite cyclic orders when
one parallel lane diverges on opposite sides of its centre rail.
The lane lies in the gap immediately next to the first rail on
each end. This does not choose an orientation for the common
plane: exchanging the second and third rails exchanges both signs. -/
theorem opposite_measuredThetaCyclicOrder :
    CyclicHeightOrder (xs 0) (xs 1) (xs 2) ↔ CyclicHeightOrder (ys 0) (ys 2) (ys 1) := by
  have leftDistinct {i j : Fin 4} (ne : i ≠ j) : xs i ≠ xs j := by
    intro same
    have equal : rail i 0 = rail j 0 := by rw [atLeft,atLeft,same]
    exact Set.disjoint_left.mp (distinct ne) (mem_range_self 0) ⟨0,equal.symm⟩
  have rightDistinct {i j : Fin 4} (ne : i ≠ j) : ys i ≠ ys j := by
    intro same
    have equal : rail i 1 = rail j 1 := by rw [atRight,atRight,same]
    exact Set.disjoint_left.mp (distinct ne) (mem_range_self 1) ⟨1,equal.symm⟩
  rw [cyclicHeightOrder_swap_iff_not _ _ _ (rightDistinct (by decide)) (rightDistinct (by decide)) (rightDistinct (by decide))]
  constructor
  · exact no_agreement rail x y positive positiveRight unitLeft unitRight xs ys atLeft atRight clearLeft clearRight
      circleClear distinct leftLane rightLane leftAway rightAway
  · intro negative
    by_contra onLeft
    let flip := Equiv.swap (1 : Fin 4) 2
    have leftSwapped := (cyclicHeightOrder_swap_iff_not _ _ _
      (leftDistinct (show (0 : Fin 4) ≠ 1 by decide)) (leftDistinct (show (0 : Fin 4) ≠ 2 by decide))
      (leftDistinct (show (1 : Fin 4) ≠ 2 by decide))).mpr onLeft
    have rightSwapped := (cyclicHeightOrder_swap_iff_not _ _ _
      (rightDistinct (show (0 : Fin 4) ≠ 1 by decide)) (rightDistinct (show (0 : Fin 4) ≠ 2 by decide))
      (rightDistinct (show (1 : Fin 4) ≠ 2 by decide))).mpr negative
    exact no_agreement (rail ∘ flip) x y positive positiveRight unitLeft unitRight (xs ∘ flip) (ys ∘ flip)
      (fun i => atLeft (flip i)) (fun i => atRight (flip i)) (fun i => clearLeft (flip i))
      (fun i => clearRight (flip i)) circleClear (fun _ _ ne => distinct (flip.injective.ne ne))
      leftLane rightLane leftAway.symm rightAway.symm leftSwapped rightSwapped

end Rails
end PlanarHom.CirclePoleChart
