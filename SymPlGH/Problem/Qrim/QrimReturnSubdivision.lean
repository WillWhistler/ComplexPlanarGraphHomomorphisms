module

public import SymPlGH.Problem.Qrim.QrimReturnFlanks
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsFromRows

/-!
# The old return cut at the four paid row ports

Subdivide only the old non-tree returns. The four inserted
vertices are the row ports of the two measured crossings,
in original source-to-target order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open Set unitInterval RibbonDrawing
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

def coreClock (A : ExactRibbonAtlas D) (e : E) : Fin 4 → ℝ :=
  ![qrimReturnClock true-qrimReturnRadius A e,qrimReturnClock true+qrimReturnRadius A e,
    qrimReturnClock false-qrimReturnRadius A e,qrimReturnClock false+qrimReturnRadius A e]

theorem coreClock_inside (A : ExactRibbonAtlas D) (e : E) (i : Fin 4) :
    coreClock A e i ∈ Ioo 0 1 := by
  have bound : qrimReturnRadius A e ≤ 1/8 := min_le_left _ _
  have lower := (qrimReturnRadius_pos A e).le
  fin_cases i <;> norm_num [coreClock,qrimReturnClock] <;> constructor <;> linarith

private theorem coreClock_order (A : ExactRibbonAtlas D) (e : E) :
    StrictMono (coreClock A e) := by
  intro i j prior
  have bound : qrimReturnRadius A e ≤ 1/8 := min_le_left _ _
  have positive := qrimReturnRadius_pos A e
  fin_cases i <;> fin_cases j <;> norm_num [coreClock,qrimReturnClock] at * <;> linarith

def coreTime (A : ExactRibbonAtlas D) (e : E) (i : Fin 4) : I :=
  ⟨coreClock A e i,⟨(coreClock_inside A e i).1.le,(coreClock_inside A e i).2.le⟩⟩

def QrimReturnSubdivision.originalTime (A : ExactRibbonAtlas D) (e : E) (i : Fin 4) : I :=
  let Dv := fun v => (A.vertex v).rayAligned
  middleParameter (edgeCoreSourceTime Dv e) (edgeCoreTargetTime Dv e) (edgeCoreTime_lt Dv e).le (coreTime A e i)
open QrimReturnSubdivision

private theorem originalTime_inside (A : ExactRibbonAtlas D) (e : E) (i : Fin 4) :
    Inside (originalTime A e i) :=
  inside_edgeCoreTime (fun v => (A.vertex v).rayAligned) (middleParameter_bounds _ _ _ _)

private theorem originalTime_order (A : ExactRibbonAtlas D) (e : E) : StrictMono (originalTime A e) :=
  (middleParameter_strictMono _ _ (edgeCoreTime_lt (fun v => (A.vertex v).rayAligned) e)).comp (coreClock_order A e)

private theorem originalTime_ports (A : ExactRibbonAtlas D) (e : E) (i : Fin 4) :
    D.curve e (originalTime A e i) =
      ![qrimReturnPort A (e,true) 3,qrimReturnPort A (e,true) 1,
        qrimReturnPort A (e,false) 3,qrimReturnPort A (e,false) 1] i := by
  have coordinate := ((A.strip e).axis (coreTime A e i)).symm
  change D.curve e (originalTime A e i) = (A.strip e).chart (coreClock A e i,0) at coordinate
  rw [coordinate]
  fin_cases i <;> simp [coreClock,qrimReturnPort_rowLeft,qrimReturnPort_rowRight]

def qrimReturnCutCount (active : Finset E) (e : E) : ℕ :=
  if e ∈ active then 4 else 0

def qrimReturnCutTimes (A : ExactRibbonAtlas D) (active : Finset E)
    (e : E) (i : Fin (qrimReturnCutCount active e)) : I :=
  if live : e ∈ active then originalTime A e (i.cast (by simp [qrimReturnCutCount,live]))
  else Fin.elim0 (i.cast (by simp [qrimReturnCutCount,live]))

theorem qrimReturnCutTimes_order (A : ExactRibbonAtlas D) (active : Finset E) (e : E) :
    StrictMono (qrimReturnCutTimes A active e) := by
  intro i j before
  by_cases live : e ∈ active
  · simp only [qrimReturnCutTimes,dite_eq_left live]
    exact originalTime_order A e before
  · exact Fin.elim0 (i.cast (by simp [qrimReturnCutCount,live]))

theorem qrimReturnCutTimes_inside (A : ExactRibbonAtlas D) (active : Finset E)
    (e : E) (i : Fin (qrimReturnCutCount active e)) : Inside (qrimReturnCutTimes A active e i) := by
  by_cases live : e ∈ active
  · simp only [qrimReturnCutTimes,dite_eq_left live]
    exact originalTime_inside A e _
  · exact Fin.elim0 (i.cast (by simp [qrimReturnCutCount,live]))

/-- The old drawing is cut only at the four literal row ports
of each exposed return. Other original edges have zero cuts. -/
def qrimReturnCuts (A : ExactRibbonAtlas D) (active : Finset E) : OrderedEdgeCuts E :=
  OrderedEdgeCuts.ofSortedTimes (qrimReturnCutCount active) (qrimReturnCutTimes A active)
    (qrimReturnCutTimes_order A active) (qrimReturnCutTimes_inside A active)

/-- Each active return edge is cut four times, and other edges are not cut. -/
@[simp] theorem qrimReturnCuts_count (A : ExactRibbonAtlas D) (active : Finset E) (e : E) :
    (qrimReturnCuts A active).count e = if e ∈ active then 4 else 0 := rfl

/-- The cut of the subdivided return edge at the `i`-th paid row port. -/
def qrimReturnCutAddress (A : ExactRibbonAtlas D) (active : Finset E) {e : E} (live : e ∈ active) (i : Fin 4) :
    (qrimReturnCuts A active).Cut :=
  ⟨e,i.cast (by simp [live])⟩

/-- The actual subdivided original drawing is incident with the
placed crossings at their four row ports, with the exact original
edge and cut addresses. -/
theorem qrimReturnCuts_point (A : ExactRibbonAtlas D) (active : Finset E)
    {e : E} (live : e ∈ active) (i : Fin 4) :
    ((qrimReturnCuts A active).drawing D).point (.inr (qrimReturnCutAddress A active live i)) =
      ![qrimReturnPort A (e,true) 3,qrimReturnPort A (e,true) 1,
        qrimReturnPort A (e,false) 3,qrimReturnPort A (e,false) 1] i := by
  let j : Fin (qrimReturnCutCount active e) := i.cast (by simp [qrimReturnCutCount,live])
  change ((OrderedEdgeCuts.ofSortedTimes (qrimReturnCutCount active) (qrimReturnCutTimes A active)
    (qrimReturnCutTimes_order A active) (qrimReturnCutTimes_inside A active)).drawing D).point (.inr ⟨e,j⟩) = _
  rw [OrderedEdgeCuts.ofSortedTimes_drawing_cutVertex]
  simp only [qrimReturnCutTimes,dite_eq_left live]
  exact originalTime_ports A e i

end SymPlGH.TwoSorted
