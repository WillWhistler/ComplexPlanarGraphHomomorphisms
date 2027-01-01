module

public import SymPlGH.Problem.Qrim.QrimContourGapPaths

/-!
# The gaps meet the original cap intervals at their two tips

The same clock row excludes every other cap and separates the
entire family of measured gap paths.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimContourCapIntervals

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {A : ExactRibbonAtlas D} {returns : Finset E} {c : G.Components returns}
  {row : QrimComponentContour A returns c} {base : Plane}
  {W : BasedRimWord (originalDartCutPoint (fun v => (A.vertex v).rayAligned)) D.support
    (frontier (homeomorphicClosedDisk row.chart)) base row.word}
  (caps : QrimContourCapIntervals row W)

private theorem before_last {i j : Fin row.word.length} (before : i ≤ j) :
    caps.first i < caps.last j :=
  ((caps.middle i).1.trans_le (W.order.monotone before)).trans (caps.middle j).2

private theorem next_value {n : ℕ} {i : Fin n} (ordinary : i.val+1 < n) :
    (qrimNextCap i).val = i.val+1 := by simp [qrimNextCap,ordinary]

private theorem next_value_closing {n : ℕ} {i : Fin n} (closing : ¬ i.val+1 < n) :
    (qrimNextCap i).val = 0 := by simp [qrimNextCap,closing]

private theorem capClock_meets_gapClock (i j : Fin row.word.length) (t : I)
    (onCap : t ∈ Icc (caps.first j) (caps.last j)) (onGap : t ∈ caps.gapTimes i) :
    (j = i ∧ t = caps.last i) ∨ (j = qrimNextCap i ∧ t = caps.first (qrimNextCap i)) := by
  have leftPart (atOrBefore : j ≤ i) (beyond : caps.last i ≤ t) : j = i ∧ t = caps.last i := by
    have same : j = i := by
      by_contra distinct
      have earlier : j < i := lt_of_le_of_ne atOrBefore distinct
      have overlap := beyond.trans onCap.2
      exact ((caps.separated earlier).trans (caps.before_last le_rfl)).not_ge overlap
    subst j
    exact ⟨rfl,le_antisymm onCap.2 beyond⟩
  have rightPart (atOrAfter : qrimNextCap i ≤ j) (beforeTip : t ≤ caps.first (qrimNextCap i)) :
      j = qrimNextCap i ∧ t = caps.first (qrimNextCap i) := by
    have same : j = qrimNextCap i := by
      by_contra distinct
      have later : qrimNextCap i < j := lt_of_le_of_ne atOrAfter (fun same => distinct same.symm)
      have overlap := onCap.1.trans beforeTip
      exact ((caps.before_last le_rfl).trans (caps.separated later)).not_ge overlap
    subst j
    exact ⟨rfl,le_antisymm beforeTip onCap.1⟩
  by_cases ordinary : i.val+1 < row.word.length
  · rw [gapTimes,ite_eq_left ordinary] at onGap
    rcases le_or_gt j i with earlier | later
    · exact Or.inl (leftPart earlier onGap.1)
    · have next : qrimNextCap i ≤ j := by
        change (qrimNextCap i).val ≤ j.val
        rw [next_value ordinary]
        exact later
      exact Or.inr (rightPart next onGap.2)
  · rw [gapTimes,ite_eq_right ordinary] at onGap
    rcases onGap with late | early
    · have leLast : j ≤ i := by
        have within := j.isLt
        change j.val ≤ i.val
        omega
      exact Or.inl (leftPart leLast late.1)
    · have next : qrimNextCap i ≤ j := by
        change (qrimNextCap i).val ≤ j.val
        rw [next_value_closing ordinary]
        exact Nat.zero_le _
      exact Or.inr (rightPart next early.2)

/-- A point at both a gap and an original cap is the outgoing tip
of the former cap or incoming tip of the next cap. The same
statement permits both tips when the marked row has one cap. -/
theorem gap_at_cap (i j : Fin row.word.length) (p : Plane)
    (atGap : p ∈ range (caps.gap i))
    (atCap : p ∈ range ((A.strip (row.word.get j).1).capArc (row.word.get j).2)) :
    (j = i ∧ p = (caps.gap i) 0) ∨ (j = qrimNextCap i ∧ p = (caps.gap i) 1) := by
  rw [caps.gap_range] at atGap
  rw [caps.capRange j] at atCap
  obtain ⟨t,tAt,rfl⟩ := atGap
  obtain ⟨s,sAt,same⟩ := atCap
  have equal : s = t := by
    rcases W.time_eq_or_endpoints same with equal | ⟨first,_⟩ | ⟨last,_⟩
    · exact equal
    · exact ((caps.firstInside j).trans_le sAt.1).ne' first |>.elim
    · exact (sAt.2.trans_lt (caps.lastInside j)).ne last |>.elim
  rw [equal] at sAt
  rcases caps.capClock_meets_gapClock i j t sAt tAt with ⟨sameCap,time⟩ | ⟨sameCap,time⟩
  · exact Or.inl ⟨sameCap,(congrArg W.path time).trans
      ((caps.lastTip i).trans (caps.gap i).source.symm)⟩
  · exact Or.inr ⟨sameCap,(congrArg W.path time).trans
      ((caps.firstTip _).trans (caps.gap i).target.symm)⟩

private theorem separated_gapTimes {i j : Fin row.word.length} (before : i < j) (t : I)
    (atI : t ∈ caps.gapTimes i) (atJ : t ∈ caps.gapTimes j) : False := by
  have jAt := j.isLt
  have ij : i.val+1 ≤ j.val := before
  have ordinary : i.val+1 < row.word.length := ij.trans_lt jAt
  have beyond : qrimNextCap i ≤ j := by
    change (qrimNextCap i).val ≤ j.val
    rwa [next_value ordinary]
  rw [gapTimes,ite_eq_left ordinary] at atI
  by_cases jOrdinary : j.val+1 < row.word.length
  · rw [gapTimes,ite_eq_left jOrdinary] at atJ
    exact (caps.before_last beyond).not_ge (atJ.1.trans atI.2)
  · rw [gapTimes,ite_eq_right jOrdinary] at atJ
    rcases atJ with late | early
    · exact (caps.before_last beyond).not_ge (late.1.trans atI.2)
    · have earlier : qrimNextCap j ≤ i := by
        change (qrimNextCap j).val ≤ i.val
        rw [next_value_closing jOrdinary]
        exact Nat.zero_le _
      exact (caps.before_last earlier).not_ge (atI.1.trans early.2)

/-- Distinct numbered gaps draw pairwise disjoint arcs, including
the closing arc through the actual original root gap. -/
theorem gaps_disjoint : Pairwise (fun i j : Fin row.word.length =>
    Disjoint (range (caps.gap i)) (range (caps.gap j))) := by
  have forward (i j : Fin row.word.length) (before : i < j) :
      Disjoint (range (caps.gap i)) (range (caps.gap j)) := by
    rw [caps.gap_range,caps.gap_range]
    refine disjoint_left.mpr ?_
    rintro p ⟨s,sAt,rfl⟩ ⟨t,tAt,same⟩
    have ordinary : i.val+1 < row.word.length := (show i.val+1 ≤ j.val from before).trans_lt j.isLt
    have sProper : Inside s := by
      have separated := sAt
      rw [gapTimes,ite_eq_left ordinary] at separated
      exact ⟨((caps.firstInside i).trans (caps.before_last (i := i) le_rfl)).trans_le separated.1,
        separated.2.trans_lt ((caps.before_last (i := qrimNextCap i) le_rfl).trans (caps.lastInside _))⟩
    rcases W.time_eq_or_endpoints same.symm with equal | ⟨first,_⟩ | ⟨last,_⟩
    · exact caps.separated_gapTimes before s sAt (equal.symm ▸ tAt)
    · exact (show (0 : I) < s from sProper.1).ne' first
    · exact (show s < (1 : I) from sProper.2).ne last
  intro i j different
  rcases lt_or_gt_of_ne different with before | after
  · exact forward i j before
  · exact (forward j i after).symm

end SymPlGH.TwoSorted.QrimContourCapIntervals
