module

public import SymPlGH.Problem.Numbered.NumberedRimCapMeasurements

/-!
# Select the common first cap of two measured circles

A cut in the gap immediately before the source's first label
makes that label first in the target. The common oriented
centre triples then order the entire target cap row.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Kasteleyn CirclePoleChart PlaneDrawing RibbonDrawing

variable {J : Type*} {H₀ H₁ : Plane ≃ₜ Plane} {cap₀ cap₁ : J → C(I,Plane)}

namespace NumberedRimCapMeasure

private theorem first_lt_last {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
    (row : NumberedRimCapMeasure H cap) (i : Fin (Nat.card J)) : row.first i < row.last i :=
  (row.centreBetween i).1.trans (row.centreBetween i).2

private theorem exists_preceding_cut {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
    (row : NumberedRimCapMeasure H cap) (k : Fin (Nat.card J)) :
    ∃ s : I, (∀ i < k, row.last i < s) ∧ (∀ i, k ≤ i → s < row.first i) := by
  by_cases atZero : k.val = 0
  · refine ⟨0,?_,fun i _ => (row.firstInside i).1⟩
    intro i before
    change i.val < k.val at before
    omega
  let prev : Fin (Nat.card J) := ⟨k.val-1,by have := k.isLt; omega⟩
  have prevLt : prev < k := by
    change k.val - 1 < k.val
    omega
  have separated := row.separated prevLt
  let s := middleParameter (row.last prev) (row.first k) separated.le PlaneDrawing.half
  have clock := middleParameter_strictMono (row.last prev) (row.first k) separated
  have lower := clock (show (0 : I) < PlaneDrawing.half from half_inside.1)
  have upper := clock (show PlaneDrawing.half < (1 : I) from half_inside.2)
  rw [middleParameter_zero] at lower
  rw [middleParameter_one] at upper
  refine ⟨s,?_,?_⟩
  · intro i before
    have close : i ≤ prev := by
      change i.val ≤ k.val-1
      have earlier : i.val < k.val := before
      omega
    rcases lt_or_eq_of_le close with earlier | same
    · exact (row.separated earlier).trans ((row.first_lt_last prev).trans lower)
    · exact same ▸ lower
  · intro i after
    rcases lt_or_eq_of_le after with later | same
    · exact upper.trans ((row.first_lt_last k).trans (row.separated later))
    · exact same ▸ upper

/-- Read the centre at its original cap label. -/
def labelCentre {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
    (row : NumberedRimCapMeasure H cap) (j : J) : I :=
  row.centre (row.label.symm j)

/-- The label centre of each measured cap lies inside the disk. -/
theorem labelCentre_inside {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
    (row : NumberedRimCapMeasure H cap) (j : J) : Inside (row.labelCentre j) :=
  row.centre_inside (row.label.symm j)

/-- The midpoint of each cap is its label centre on the round rim traversal. -/
theorem labelCentre_read {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
    (row : NumberedRimCapMeasure H cap) (j : J) :
    cap j PlaneDrawing.half = roundRimTraversal H row.base (row.labelCentre j) := by
  simpa only [labelCentre,Equiv.apply_symm_apply] using row.centreRead (row.label.symm j)

end NumberedRimCapMeasure

/-- Recut before the given first label while retaining every
actual cap and its direction. A single ordered set of measured
centre times determines the requested row. -/
theorem exists_reorderedRimCapMeasure [Finite J]
    (target : NumberedRimCapMeasure H₁ cap₁) (labels : Fin (Nat.card J) ≃ J)
    (centre : Fin (Nat.card J) → I) (ordered : StrictMono centre)
    (same : ∀ a b c : J,
      CyclicHeightOrder (centre (labels.symm a)) (centre (labels.symm b)) (centre (labels.symm c)) ↔
      CyclicHeightOrder (target.labelCentre a) (target.labelCentre b) (target.labelCentre c)) :
    ∃ aligned : NumberedRimCapMeasure H₁ cap₁,
      aligned.label = labels ∧ aligned.reverseCap = target.reverseCap := by
  classical
  by_cases live : Nonempty J
  · let n := Nat.card J
    let first : Fin n := ⟨0,Nat.card_pos⟩
    let index := target.label.symm ∘ labels
    let pivot := index first
    obtain ⟨s,before,after⟩ := target.exists_preceding_cut pivot
    have valid (i : Fin n) {t : I} (range : t ∈ Icc (target.first i) (target.last i)) :
        Inside t := by
      change (0 : I) < t ∧ t < (1 : I)
      exact ⟨(show (0 : I) < target.first i from (target.firstInside i).1).trans_le range.1,
        range.2.trans_lt (show target.last i < (1 : I) from (target.lastInside i).2)⟩
    have side (i : Fin n) {t : I} (range : t ∈ Icc (target.first i) (target.last i)) :
        (s ≤ t ↔ pivot ≤ i) ∧ t ≠ s := by
      by_cases earlier : i < pivot
      · have tBefore := range.2.trans_lt (before i earlier)
        exact ⟨iff_of_false tBefore.not_ge earlier.not_ge,tBefore.ne⟩
      · have later := le_of_not_gt earlier
        have tAfter := (after i later).trans_le range.1
        exact ⟨iff_of_true tAfter.le later,tAfter.ne'⟩
    have compare {i j : Fin n} {t u : I}
        (tRange : t ∈ Icc (target.first i) (target.last i))
        (uRange : u ∈ Icc (target.first j) (target.last j)) :
        recutRimTime s t < recutRimTime s u ↔
          (pivot ≤ i ∧ j < pivot) ∨ ((pivot ≤ i ↔ pivot ≤ j) ∧ t < u) := by
      rw [recutRimTime_lt_iff s (valid i tRange) (valid j uRange),
        (side i tRange).1,(side j uRange).1,not_le]
    have firstIn (i : Fin n) : target.first i ∈ Icc (target.first i) (target.last i) :=
      ⟨le_rfl,(target.first_lt_last i).le⟩
    have lastIn (i : Fin n) : target.last i ∈ Icc (target.first i) (target.last i) :=
      ⟨(target.first_lt_last i).le,le_rfl⟩
    have centreIn (i : Fin n) : target.centre i ∈ Icc (target.first i) (target.last i) :=
      ⟨(target.centreBetween i).1.le,(target.centreBetween i).2.le⟩
    have indexInj : Function.Injective index := target.label.symm.injective.comp labels.injective
    have anchorLeast (i : Fin n) (different : i ≠ first) :
        recutRimTime s (target.centre pivot) < recutRimTime s (target.centre (index i)) := by
      apply (compare (centreIn pivot) (centreIn (index i))).mpr
      rcases lt_or_gt_of_ne (indexInj.ne different) with earlier | later
      · exact Or.inl ⟨le_rfl,earlier⟩
      · exact Or.inr ⟨iff_of_true le_rfl later.le,target.centres_ordered later⟩
    have shifted (i j : Fin n) (before : i < j) :
        recutRimTime s (target.centre (index i)) < recutRimTime s (target.centre (index j)) := by
      by_cases atAnchor : i = first
      · subst i
        exact anchorLeast j before.ne'
      have firstI : first < i := by
        apply lt_of_le_of_ne
        · exact Nat.zero_le _
        · exact Ne.symm atAnchor
      have firstJ : first < j := firstI.trans before
      have cyclic := (same (labels first) (labels i) (labels j)).mp
        (by simpa only [Equiv.symm_apply_apply] using
          (show CyclicHeightOrder (centre first) (centre i) (centre j) from
            Or.inl ⟨ordered firstI,ordered before⟩))
      have oldTriple :
          CyclicHeightOrder (target.centre pivot) (target.centre (index i)) (target.centre (index j)) := cyclic
      have ordered := (cyclicHeightOrder_recutRimTime s (target.centre_inside pivot)
        (target.centre_inside (index i)) (target.centre_inside (index j))).mpr oldTriple
      rcases ordered with h | h | h
      · exact h.2
      · exact ((anchorLeast j firstJ.ne').not_gt h.2).elim
      · exact ((anchorLeast j firstJ.ne').not_gt h.1).elim
    have splitOrder (i j : Fin n) (earlier : i < j) :
        (pivot ≤ index i ∧ index j < pivot) ∨
          ((pivot ≤ index i ↔ pivot ≤ index j) ∧ index i < index j) := by
      rcases (compare (centreIn (index i)) (centreIn (index j))).mp (shifted i j earlier) with across | ⟨shared,old⟩
      · exact Or.inl across
      · exact Or.inr ⟨shared,target.centres_ordered.lt_iff_lt.mp old⟩
    let first' (i : Fin n) := recutRimTime s (target.first (index i))
    let last' (i : Fin n) := recutRimTime s (target.last (index i))
    let centre' (i : Fin n) := recutRimTime s (target.centre (index i))
    let base := recutRimBase target.base s
    have capName (i : Fin n) : target.label (index i) = labels i :=
      target.label.apply_symm_apply _
    refine ⟨⟨base,labels,target.reverseCap,first',last',centre',
      fun i => recutRimTime_inside (target.firstInside _) (side _ (firstIn _)).2,
      fun i => recutRimTime_inside (target.lastInside _) (side _ (lastIn _)).2,
      ?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
    · intro i j earlier
      apply (compare (lastIn (index i)) (firstIn (index j))).mpr
      rcases splitOrder i j earlier with across | ⟨shared,old⟩
      · exact Or.inl across
      · exact Or.inr ⟨shared,target.separated old⟩
    · intro i
      exact ⟨(compare (firstIn _) (centreIn _)).mpr (Or.inr ⟨Iff.rfl,(target.centreBetween _).1⟩),
        (compare (centreIn _) (lastIn _)).mpr (Or.inr ⟨Iff.rfl,(target.centreBetween _).2⟩)⟩
    · intro i
      rw [show roundRimTraversal H₁ base (first' i) = roundRimTraversal H₁ target.base (target.first (index i)) from
        roundRimTraversal_recut H₁ target.base s _]
      exact capName i ▸ target.firstRead (index i)
    · intro i
      rw [show roundRimTraversal H₁ base (last' i) = roundRimTraversal H₁ target.base (target.last (index i)) from
        roundRimTraversal_recut H₁ target.base s _]
      exact capName i ▸ target.lastRead (index i)
    · intro i
      rw [show roundRimTraversal H₁ base (centre' i) = roundRimTraversal H₁ target.base (target.centre (index i)) from
        roundRimTraversal_recut H₁ target.base s _]
      exact capName i ▸ target.centreRead (index i)
    · intro i x here
      have old : x ∈ range (cap₁ (target.label (index i))) := (capName i).symm ▸ here
      obtain ⟨t,inside,read⟩ := target.rangeRead (index i) old
      have lower : first' i ≤ recutRimTime s t := by
        rcases lt_or_eq_of_le inside.1 with before | same
        · exact ((compare (firstIn (index i)) inside).mpr (Or.inr ⟨Iff.rfl,before⟩)).le
        · exact (congrArg (recutRimTime s) same).le
      have upper : recutRimTime s t ≤ last' i := by
        rcases lt_or_eq_of_le inside.2 with before | same
        · exact ((compare inside (lastIn (index i))).mpr (Or.inr ⟨Iff.rfl,before⟩)).le
        · exact (congrArg (recutRimTime s) same).le
      exact ⟨recutRimTime s t,⟨lower,upper⟩,(roundRimTraversal_recut H₁ target.base s t).trans read⟩
  · exact ⟨target,Equiv.ext (fun i => (live ⟨target.label i⟩).elim),rfl⟩

/-- The target admits a fresh gap cut with exactly the source's
numbering. The original direction of every target cap is retained. -/
theorem exists_alignedRimCapMeasure [Finite J]
    (source : NumberedRimCapMeasure H₀ cap₀) (target : NumberedRimCapMeasure H₁ cap₁)
    (same : ∀ a b c : J,
      CyclicHeightOrder (source.labelCentre a) (source.labelCentre b) (source.labelCentre c) ↔
      CyclicHeightOrder (target.labelCentre a) (target.labelCentre b) (target.labelCentre c)) :
    ∃ aligned : NumberedRimCapMeasure H₁ cap₁,
      aligned.label = source.label ∧ aligned.reverseCap = target.reverseCap :=
  exists_reorderedRimCapMeasure target source.label source.centre source.centres_ordered same

end PlanarHom.MultiGraph
