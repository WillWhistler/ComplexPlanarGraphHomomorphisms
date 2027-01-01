module

public import SymPlGH.Problem.RadialSectors
public import PlanarHom.CircleBoundaryArcRanges
public import SymPlGH.Source.FinRotateFirstReturn

/-!
# Circular gaps between a disjoint ordered family of marked port intervals

Each gap follows the original cyclic successor. An ordinary gap uses a
closed finite height interval. The unique wrapping gap goes through the
same pole, including when the row has a single port interval.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph PlanarityCircleCrossing RadialPottsAssemblyGeometry
open CircleBoundaryArcs Set unitInterval Topology
open SymPlGH.Source.Permutation

variable {n : ℕ}

private theorem nextGapIndex_of_step (i : Fin n) (step : i.val+1 < n) :
    (finRotate n i).val = i.val+1 := by
  let _ := i.neZero
  rw [finRotate_apply,Fin.val_add_one_of_lt' step]

private theorem nextGapIndex_of_wrap (i : Fin n) (last : ¬ i.val+1 < n) :
    (finRotate n i).val = 0 := by
  have atEnd : i.val+1 = n := by have := i.isLt; omega
  rw [← pow_one (finRotate n),finRotate_pow_value,atEnd,Nat.mod_self]

/-- Closed gap in the original chart between the upper end at rank i and
the lower end at the next rank. -/
def faceGapHeights (lower upper : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  if i.val+1 < n then Icc (upper i) (lower (finRotate n i))
  else Ici (upper i) ∪ Iic (lower (finRotate n i))

/-- A finite port in the intervals falls on a gap only at its printed
upper starting end or its printed lower finishing end. -/
theorem mem_faceGapHeights_of_port {lower upper : Fin n → ℝ}
    (width : ∀ i, lower i < upper i)
    (order : ∀ {i j}, i < j → upper i < lower j)
    {i j : Fin n} {h : ℝ} (inPort : h ∈ Icc (lower j) (upper j))
    (inGap : h ∈ faceGapHeights lower upper i) :
    (j = i ∧ h = upper j) ∨ (j = finRotate n i ∧ h = lower j) := by
  have lowMono : StrictMono lower := fun a b ab => (width a).trans (order ab)
  have highMono : StrictMono upper := fun a b ab => (order ab).trans (width b)
  have before (le : j ≤ i) (start : upper i ≤ h) : j = i ∧ h = upper j := by
    have eq : j = i := eq_of_le_of_not_lt le
      (fun lt => ((highMono lt).trans_le start).not_ge inPort.2)
    exact ⟨eq,le_antisymm inPort.2 (eq.symm ▸ start)⟩
  have after (le : finRotate n i ≤ j) (finish : h ≤ lower (finRotate n i)) :
      j = finRotate n i ∧ h = lower j := by
    have eq : finRotate n i = j := eq_of_le_of_not_lt le
      (fun lt => (finish.trans_lt (lowMono lt)).not_ge inPort.1)
    exact ⟨eq.symm,le_antisymm (eq ▸ finish) inPort.1⟩
  by_cases step : i.val+1 < n
  · rw [faceGapHeights,ite_eq_left step] at inGap
    rcases le_or_gt j i with left | right
    · exact Or.inl (before left inGap.1)
    · exact Or.inr (after (show (finRotate n i).val ≤ j.val by rw [nextGapIndex_of_step i step]; exact right) inGap.2)
  · rw [faceGapHeights,ite_eq_right step] at inGap
    rcases inGap with start | finish
    · apply Or.inl
      exact before (show j.val ≤ i.val by have := j.isLt; omega) start
    · apply Or.inr
      exact after (show (finRotate n i).val ≤ j.val by rw [nextGapIndex_of_wrap i step]; exact Nat.zero_le _) finish

/-- Separate named corners have disjoint closed height sets. -/
theorem faceGapHeights_disjoint {lower upper : Fin n → ℝ}
    (width : ∀ i, lower i < upper i)
    (order : ∀ {i j}, i < j → upper i < lower j) :
    Pairwise (fun i j => Disjoint (faceGapHeights lower upper i) (faceGapHeights lower upper j)) := by
  have loMono : StrictMono lower := fun a b ab => (width a).trans (order ab)
  have hiMono : StrictMono upper := fun a b ab => (order ab).trans (width b)
  have direct {i j : Fin n} (lt : i < j) :
      Disjoint (faceGapHeights lower upper i) (faceGapHeights lower upper j) := by
    have stepi : i.val+1 < n := lt_of_le_of_lt lt j.isLt
    have before : finRotate n i ≤ j := by
      change (finRotate n i).val ≤ j.val
      rw [nextGapIndex_of_step i stepi]
      exact lt
    apply Set.disjoint_left.mpr
    intro h hi hj
    rw [faceGapHeights,ite_eq_left stepi] at hi
    have beforeJ : h < upper j := (hi.2.trans (loMono.monotone before)).trans_lt (width j)
    by_cases stepj : j.val+1 < n
    · rw [faceGapHeights,ite_eq_left stepj] at hj
      exact beforeJ.not_ge hj.1
    · rw [faceGapHeights,ite_eq_right stepj] at hj
      rcases hj with start | finish
      · exact beforeJ.not_ge start
      · have early : finRotate n j ≤ i := by
          change (finRotate n j).val ≤ i.val
          rw [nextGapIndex_of_wrap j stepj]
          exact Nat.zero_le _
        exact ((loMono.monotone early).trans_lt (width i)).not_ge (hi.1.trans finish)
  intro i j different
  rcases lt_or_gt_of_ne different with left | right
  · exact direct left
  · exact (direct right).symm

private def circularFaceGap (lower upper : Fin n → ℝ) (i : Fin n) : C(I,Plane) :=
  if i.val+1 < n then (finiteArc (upper i) (lower (finRotate n i))).toContinuousMap
  else (wrappingArc (upper i) (lower (finRotate n i))).toContinuousMap

private theorem circularFaceGap_range {lower upper : Fin n → ℝ}
    (order : ∀ {i j}, i < j → upper i < lower j) (i : Fin n) :
    range (circularFaceGap lower upper i) =
      (fun h : ℝ => diskMap (0,h)) '' faceGapHeights lower upper i ∪
        (if i.val+1 < n then ∅ else {(0,1)}) := by
  by_cases step : i.val+1 < n
  · have next : i < finRotate n i := by
      change i.val < (finRotate n i).val
      rw [nextGapIndex_of_step i step]
      exact Nat.lt_succ_self _
    simp only [circularFaceGap,faceGapHeights,ite_eq_left step,union_empty]
    exact finiteArc_range (order next).le
  · simp only [circularFaceGap,faceGapHeights,ite_eq_right step]
    exact (wrappingArc_range _ _).trans (union_comm _ _)

/-- Put all gaps on a single actual vertex circle. They have the literal
endpoint ranks, disjoint images and exact angular membership, including
the wrap pole. -/
theorem exists_measuredFaceCircleGaps (centre : Plane) {radius : ℝ} (positive : 0 < radius)
    {pole : Plane} (unit : rayLength pole = 1)
    (lower upper : Fin n → ℝ) (width : ∀ i, lower i < upper i)
    (order : ∀ {i j}, i < j → upper i < lower j) :
    ∃ arc : Fin n → C(I,Plane),
      (∀ i, arc i 0 = measuredCirclePoint centre radius pole (upper i)) ∧
      (∀ i, arc i 1 = measuredCirclePoint centre radius pole (lower (finRotate n i))) ∧
      (∀ i, Function.Injective (arc i)) ∧
      Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j))) ∧
      ∀ i, range (arc i) =
        measuredCirclePoint centre radius pole '' faceGapHeights lower upper i ∪
          (if i.val+1 < n then ∅ else {centre + radius • pole}) := by
  let scale : C(Plane,Plane) :=
    ⟨fun p => centre+radius • unrotate pole p,by unfold unrotate; fun_prop⟩
  let arc (i : Fin n) := scale.comp (circularFaceGap lower upper i)
  have injectiveScale : Function.Injective scale := by
    intro p q same
    exact unrotate_injective unit (smul_right_injective _ positive.ne' (add_left_cancel same))
  have fromPole : scale (0,1) = centre+radius • pole := by
    change centre+radius • unrotate pole (0,1) = _
    rw [← rotate_pole unit,unrotate_rotate unit]
  have rangeIn (i : Fin n) : range (arc i) = scale '' range (circularFaceGap lower upper i) := by
    simp only [arc,ContinuousMap.coe_comp,range_comp]
  refine ⟨arc,?_,?_,?_,?_,?_⟩
  · intro i
    change scale (circularFaceGap lower upper i 0) = _
    by_cases step : i.val+1 < n
    · rw [circularFaceGap,ite_eq_left step]
      exact congrArg scale (finiteArc (upper i) (lower (finRotate n i))).source
    · rw [circularFaceGap,ite_eq_right step]
      exact congrArg scale (wrappingArc (upper i) (lower (finRotate n i))).source
  · intro i
    change scale (circularFaceGap lower upper i 1) = _
    by_cases step : i.val+1 < n
    · rw [circularFaceGap,ite_eq_left step]
      exact congrArg scale (finiteArc (upper i) (lower (finRotate n i))).target
    · rw [circularFaceGap,ite_eq_right step]
      exact congrArg scale (wrappingArc (upper i) (lower (finRotate n i))).target
  · intro i
    refine injectiveScale.comp ?_
    by_cases step : i.val+1 < n
    · unfold circularFaceGap
      rw [ite_eq_left step]
      have next : i < finRotate n i := by
        change i.val < (finRotate n i).val
        rw [nextGapIndex_of_step i step]
        exact Nat.lt_succ_self _
      exact finiteArc_injective (order next).ne
    · unfold circularFaceGap
      rw [ite_eq_right step]
      have next : finRotate n i ≤ i := by
        change (finRotate n i).val ≤ i.val
        rw [nextGapIndex_of_wrap i step]
        exact Nat.zero_le _
      have lowMono : StrictMono lower := fun a b ab => (width a).trans (order ab)
      exact wrappingArc_injective ((lowMono.monotone next).trans_lt (width i))
  · intro i j different
    rw [rangeIn,rangeIn]
    apply Set.disjoint_image_of_injective injectiveScale
    rw [circularFaceGap_range order,circularFaceGap_range order]
    apply Set.disjoint_left.mpr
    intro p hp hq
    rcases hp with ⟨x,xi,rfl⟩ | xp <;> rcases hq with ⟨y,yj,equal⟩ | yp
    · have atSame : y = x := diskMap_boundary_injective equal
      exact Set.disjoint_left.mp (faceGapHeights_disjoint width order different) xi (atSame ▸ yj)
    · by_cases step : j.val+1 < n
      · simp only [ite_eq_left step,Set.mem_empty_iff_false] at yp
      · rw [ite_eq_right step] at yp
        exact diskMap_boundary_ne_pole x yp
    · by_cases step : i.val+1 < n
      · simp only [ite_eq_left step,Set.mem_empty_iff_false] at xp
      · rw [ite_eq_right step,← equal] at xp
        exact diskMap_boundary_ne_pole y xp
    · by_cases step : i.val+1 < n
      · simp only [ite_eq_left step,Set.mem_empty_iff_false] at xp
      · have next : j.val+1 < n := by
          have lt : j.val < i.val := lt_of_le_of_ne (by have := j.isLt; omega)
            (fun same => different (Fin.ext same.symm))
          exact lt_of_le_of_lt lt i.isLt
        simp only [ite_eq_left next,Set.mem_empty_iff_false] at yp
  · intro i
    rw [rangeIn,circularFaceGap_range order,image_union,image_image]
    change measuredCirclePoint centre radius pole '' faceGapHeights lower upper i ∪ _ = _
    by_cases step : i.val+1 < n
    · simp only [ite_eq_left step,image_empty]
    · rw [ite_eq_right step,ite_eq_right step,image_singleton,fromPole]

end PlanarHom.CirclePoleChart
