module

public import SymPlGH.Problem.Qrim.QrimContourCapIntervals
public import PlanarHom.PolygonalSegmentIncidence

/-!
# Draw the numbered gaps of the same original Q-rim contour

The ordinary gaps are subpaths of the retained based contour.
The last gap makes the two proper subpaths through the old base
into one simple arc to the first physical cap tip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {A : ExactRibbonAtlas D} {returns : Finset E} {c : G.Components returns}
  {row : QrimComponentContour A returns c} {base : Plane}

/-- The next cap index, cyclically. -/
def qrimNextCap {n : ℕ} (i : Fin n) : Fin n :=
  if next : i.val+1 < n then ⟨i.val+1,next⟩ else ⟨0,Nat.zero_lt_of_lt i.isLt⟩

/-- Read the numbered gap at an actual contour index. The last
printed gap returns to the exact first cap tip. -/
theorem numberedQrimGapsProgram_at (site : V ↪ ℕ) (number : E ↪ ℕ) (column : V → Bool)
    (word : List (Dart E)) (i : Fin word.length) :
    (numberedQrimGapsProgram.run (word.map (realQrimContact (G := G) site number column)))[i.val]? =
      some ((bodyPortNumber number (word.get i),(word.get i).2),
        (bodyPortNumber number (word.get (qrimNextCap i)),!(word.get (qrimNextCap i)).2)) := by
  rw [numberedQrimGapsProgram_reads]
  have length : (word.drop 1 ++ word.take 1).length = word.length := by cases word <;> simp
  have existsNext : i.val < (word.drop 1 ++ word.take 1).length := length.symm ▸ i.isLt
  have neighbour : (word.drop 1 ++ word.take 1)[i.val] = word.get (qrimNextCap i) := by
    unfold qrimNextCap
    by_cases ordinary : i.val+1 < word.length
    · rw [dite_eq_left ordinary,List.getElem_append_left (by simpa using (show i.val < word.length-1 by omega)),
        List.getElem_drop]
      exact congrArg (word.get) (Fin.ext (Nat.add_comm _ _))
    · have bound := i.isLt
      have endRow : i.val = (word.drop 1).length := by rw [List.length_drop]; omega
      have offset : i.val - (word.drop 1).length = 0 := by rw [endRow]; exact Nat.sub_self _
      rw [dite_eq_right ordinary,List.getElem_append_right endRow.symm.le,List.getElem_take]
      exact congrArg (word.get) (Fin.ext offset)
  have inZip : i.val < (word.zip (word.drop 1 ++ word.take 1)).length := by
    rw [List.length_zip,length,min_self]
    exact i.isLt
  rw [List.getElem?_eq_getElem (by simpa using inZip),List.getElem_map,List.getElem_zip,neighbour]
  rfl

namespace QrimContourCapIntervals

variable {W : BasedRimWord (originalDartCutPoint (fun v => (A.vertex v).rayAligned)) D.support
    (frontier (homeomorphicClosedDisk row.chart)) base row.word}
  (caps : QrimContourCapIntervals row W)

private theorem first_lt_last (i : Fin row.word.length) : caps.first i < caps.last i :=
  (caps.middle i).1.trans (caps.middle i).2

private theorem next_gt {n : ℕ} {i : Fin n} (ordinary : i.val+1 < n) : i < qrimNextCap i := by
  unfold qrimNextCap
  rw [dite_eq_left ordinary]
  exact Nat.lt_succ_self _

private theorem next_le {n : ℕ} {i : Fin n} (closing : ¬ i.val+1 < n) : qrimNextCap i ≤ i := by
  unfold qrimNextCap
  rw [dite_eq_right closing]
  exact Nat.zero_le _

private theorem closing_first_lt_last {i : Fin row.word.length} (closing : ¬ i.val+1 < row.word.length) :
    caps.first (qrimNextCap i) < caps.last i :=
  ((caps.middle _).1.trans_le (W.order.monotone (next_le closing))).trans (caps.middle i).2

/-- The original contour times covered by one gap. -/
def gapTimes (i : Fin row.word.length) : Set I :=
  if i.val+1 < row.word.length then Icc (caps.last i) (caps.first (qrimNextCap i))
  else Icc (caps.last i) 1 ∪ Icc 0 (caps.first (qrimNextCap i))

def tailAtBase (i : Fin row.word.length) :
    Path (W.path 1) (W.path (caps.first (qrimNextCap i))) :=
  (W.path.subpath 0 (caps.first (qrimNextCap i))).cast (W.path.target.trans W.path.source.symm) rfl

def alongGap (i : Fin row.word.length) :
    Path (W.path (caps.last i)) (W.path (caps.first (qrimNextCap i))) :=
  if i.val+1 < row.word.length then W.path.subpath (caps.last i) (caps.first (qrimNextCap i))
  else (W.path.subpath (caps.last i) 1).trans (caps.tailAtBase i)

/-- The gap runs from the outgoing tip of its old cap to the
incoming tip of the next old cap in the exact numbered cycle. -/
def gap (i : Fin row.word.length) :
    Path ((A.strip (row.word.get i).1).stripTip (row.word.get i).2 (row.word.get i).2)
      ((A.strip (row.word.get (qrimNextCap i)).1).stripTip (row.word.get (qrimNextCap i)).2
        (!(row.word.get (qrimNextCap i)).2)) :=
  (caps.alongGap i).cast (caps.lastTip i).symm (caps.firstTip (qrimNextCap i)).symm

/-- Each contour gap path traces the contour path over its gap times. -/
theorem gap_range (i : Fin row.word.length) : range (caps.gap i) = W.path '' caps.gapTimes i := by
  change range (caps.alongGap i) = _
  unfold alongGap gapTimes
  by_cases ordinary : i.val+1 < row.word.length
  · rw [ite_eq_left ordinary,ite_eq_left ordinary]
    exact W.path.range_subpath_of_le _ _ (caps.separated (next_gt ordinary)).le
  · rw [ite_eq_right ordinary,ite_eq_right ordinary,Path.trans_range]
    change range (W.path.subpath (caps.last i) 1) ∪ range (W.path.subpath 0 (caps.first (qrimNextCap i))) = _
    rw [W.path.range_subpath_of_le _ _ (caps.lastInside i).le,
      W.path.range_subpath_of_le _ _ (caps.firstInside (qrimNextCap i)).le,image_union]

/-- Each contour gap path is injective. -/
theorem gap_simple (i : Fin row.word.length) : Function.Injective (caps.gap i) := by
  change Function.Injective (caps.alongGap i)
  unfold alongGap
  by_cases ordinary : i.val+1 < row.word.length
  · rw [ite_eq_left ordinary]
    exact W.subpath_injective (caps.separated (next_gt ordinary))
      (Or.inr ((caps.firstInside i).trans (caps.first_lt_last i)))
  · rw [ite_eq_right ordinary]
    apply Polygonal.path_trans_injective
    · exact W.subpath_injective (caps.lastInside i) (Or.inr
        ((caps.firstInside i).trans (caps.first_lt_last i)))
    · change Function.Injective (W.path.subpath 0 (caps.first (qrimNextCap i)))
      exact W.subpath_injective (caps.firstInside (qrimNextCap i)) (Or.inl
        ((caps.first_lt_last _).trans (caps.lastInside _)))
    · intro p onPre onPost
      change p ∈ range (W.path.subpath 0 (caps.first (qrimNextCap i))) at onPost
      rw [W.path.range_subpath_of_le _ _ (caps.lastInside i).le] at onPre
      rw [W.path.range_subpath_of_le _ _ (caps.firstInside (qrimNextCap i)).le] at onPost
      obtain ⟨s,sAt,rfl⟩ := onPre
      obtain ⟨t,tAt,same⟩ := onPost
      have apart : t < s := tAt.2.trans_lt ((caps.closing_first_lt_last ordinary).trans_le sAt.1)
      rcases W.time_eq_or_endpoints same.symm with eq | ⟨low,_⟩ | ⟨high,_⟩
      · exact (apart.ne eq.symm).elim
      · exact (((caps.firstInside i).trans (caps.first_lt_last i)).not_ge (low ▸ sAt.1)).elim
      · exact congrArg W.path high

/-- Each contour gap path lies on the boundary of the row disk. -/
theorem gap_on_rim (i : Fin row.word.length) :
    range (caps.gap i) ⊆ frontier (homeomorphicClosedDisk row.chart) := by
  rw [caps.gap_range]
  exact (image_subset_range _ _).trans W.boundary.subset

private theorem next_index {n : ℕ} {i : Fin n} (ordinary : i.val+1 < n) :
    (qrimNextCap i).val = i.val+1 := by simp [qrimNextCap,ordinary]

/-- The gap visits no original support, because every original
contact time lies strictly inside its own excluded cap interval. -/
theorem gap_off_oldSupport (i : Fin row.word.length) :
    Disjoint (range (caps.gap i)) D.support := by
  apply disjoint_left.mpr
  intro p atGap onOld
  have atRim := caps.gap_on_rim i atGap
  obtain ⟨dart,present,whereDart⟩ := W.exactPorts.subset ⟨atRim,onOld⟩
  obtain ⟨j,name⟩ := List.mem_iff_get.mp present
  rw [caps.gap_range] at atGap
  obtain ⟨t,times,rfl⟩ := atGap
  have same : t = W.time j := W.eq_time_of_port j (whereDart.symm.trans
    (congrArg (originalDartCutPoint (fun v => (A.vertex v).rayAligned)) name.symm))
  rw [same] at times
  by_cases ordinary : i.val+1 < row.word.length
  · rw [gapTimes,ite_eq_left ordinary] at times
    rcases le_or_gt j i with before | later
    · exact ((W.order.monotone before).trans_lt (caps.middle i).2).not_ge times.1
    · have ahead : qrimNextCap i ≤ j := by
        change (qrimNextCap i).val ≤ j.val
        rw [next_index ordinary]
        exact later
      exact (((caps.middle _).1.trans_le (W.order.monotone ahead))).not_ge times.2
  · rw [gapTimes,ite_eq_right ordinary] at times
    have before : j ≤ i := by
      have earlier := j.isLt
      change j.val ≤ i.val
      omega
    have ahead : qrimNextCap i ≤ j := by
      unfold qrimNextCap
      rw [dite_eq_right ordinary]
      exact Nat.zero_le _
    rcases times with late | early
    · exact ((W.order.monotone before).trans_lt (caps.middle i).2).not_ge late.1
    · exact (((caps.middle _).1.trans_le (W.order.monotone ahead))).not_ge early.2

end QrimContourCapIntervals
end SymPlGH.TwoSorted
