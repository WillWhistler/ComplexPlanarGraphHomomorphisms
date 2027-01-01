module

public import SymPlGH.Bridge.SingleRightDynamicSelectedStep
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Marker-bounded dynamic short-row substitution

A marker consumes one foreign fixed-width right row while one exists. This gives a
literal bounded fold of the one-step insertion operation. The final
physical code can be recovered as a base-palette planar query after
exactly the initial foreign-row count of markers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} {width : ℕ} (P : Presentation d)
  (short : Statement.Signature P.K d)
  (hwidth : short.arity = width)
  (gadget : AdjoinedGadgetRealization P [] [short] width
    (true, P.palette.right.length))

/-- A zero-foreign state is unchanged; otherwise run one checked
insertion of the supplied actual right-boundary gadget. -/
noncomputable def singleRightDynamicGuardedStep
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    ClosedPalettePlaneCode (P.palette.extend [] [short]) :=
  if hpositive : 0 < foreignVertexCount P.palette host.code then
    singleRightOneStepOutput P short hwidth host gadget hpositive
  else host

/-- A guarded step removes one foreign vertex. -/
theorem singleRightDynamicGuardedStep_count
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    foreignVertexCount P.palette
      (singleRightDynamicGuardedStep P short hwidth gadget host).code =
      foreignVertexCount P.palette host.code - 1 := by
  classical
  by_cases hpositive : 0 < foreignVertexCount P.palette host.code
  · have hcount := singleRightOneStepOutput_count_add_one
      P short hwidth host gadget hpositive
    simp only [singleRightDynamicGuardedStep, dite_eq_left hpositive]
    omega
  · have hzero : foreignVertexCount P.palette host.code = 0 := by omega
    simp [singleRightDynamicGuardedStep, hzero]

/-- A guarded step multiplies the value by the gadget scalar. -/
theorem singleRightDynamicGuardedStep_value
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    (singleRightDynamicGuardedStep P short hwidth gadget host).diagramValue =
      gadget.scalar * host.diagramValue := by
  simp only [singleRightDynamicGuardedStep, dite_eq_left hpositive]
  exact singleRightOneStepOutput_diagramValue
    P short hwidth host gadget hpositive

/-- A guarded step adds the circles of the gadget. -/
theorem singleRightDynamicGuardedStep_circles
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    (singleRightDynamicGuardedStep P short hwidth gadget host).code.shape.circles =
      host.code.shape.circles + gadget.gadget.shape.circles := by
  simp only [singleRightDynamicGuardedStep, dite_eq_left hpositive]
  exact singleRightOneStepOutput_circles
    P short hwidth host gadget hpositive

/-- The semantic state after the given marker list. -/
noncomputable def singleRightStateAfter
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (markers : List Unit) :
    ClosedPalettePlaneCode (P.palette.extend [] [short]) :=
  stateAfter
    (fun pair : ClosedPalettePlaneCode
        (P.palette.extend [] [short]) × Unit =>
      singleRightDynamicGuardedStep P short hwidth gadget pair.1)
    host markers

/-- The fold removes one foreign vertex per marker. -/
theorem singleRightStateAfter_count
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (markers : List Unit) :
    foreignVertexCount P.palette
      (singleRightStateAfter P short hwidth gadget host markers).code =
      foreignVertexCount P.palette host.code - markers.length := by
  induction markers generalizing host with
  | nil => simp [singleRightStateAfter, stateAfter]
  | cons marker rest ih =>
      change foreignVertexCount P.palette
        (singleRightStateAfter P short hwidth gadget
          (singleRightDynamicGuardedStep P short hwidth gadget host)
          rest).code = _
      rw [ih, singleRightDynamicGuardedStep_count]
      simp only [List.length_cons]
      omega

/-- While the markers are within the foreign-row count, each one
multiplies the physical closed-diagram value by the same exact scalar. -/
theorem singleRightStateAfter_value
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (markers : List Unit)
    (hbound : markers.length ≤
      foreignVertexCount P.palette host.code) :
    (singleRightStateAfter P short hwidth gadget host markers).diagramValue =
      gadget.scalar ^ markers.length * host.diagramValue := by
  induction markers generalizing host with
  | nil => simp [singleRightStateAfter, stateAfter]
  | cons marker rest ih =>
      have hpositive : 0 < foreignVertexCount P.palette host.code := by
        simp only [List.length_cons] at hbound
        omega
      let next := singleRightDynamicGuardedStep
        P short hwidth gadget host
      have hnextBound : rest.length ≤
          foreignVertexCount P.palette next.code := by
        rw [singleRightDynamicGuardedStep_count]
        simp only [List.length_cons] at hbound
        omega
      change (singleRightStateAfter P short hwidth gadget
        next rest).diagramValue = _
      rw [ih next hnextBound,
        singleRightDynamicGuardedStep_value
          P short hwidth gadget host hpositive]
      simp only [List.length_cons, pow_succ]
      ring

/-- The same bounded fold adds exactly the pre-existing circles of
each physical replacement gadget. -/
theorem singleRightStateAfter_circles
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (markers : List Unit)
    (hbound : markers.length ≤
      foreignVertexCount P.palette host.code) :
    (singleRightStateAfter P short hwidth gadget host markers).code.shape.circles =
      host.code.shape.circles +
        markers.length * gadget.gadget.shape.circles := by
  induction markers generalizing host with
  | nil => simp [singleRightStateAfter, stateAfter]
  | cons marker rest ih =>
      have hpositive : 0 < foreignVertexCount P.palette host.code := by
        simp only [List.length_cons] at hbound
        omega
      let next := singleRightDynamicGuardedStep
        P short hwidth gadget host
      have hnextBound : rest.length ≤
          foreignVertexCount P.palette next.code := by
        rw [singleRightDynamicGuardedStep_count]
        simp only [List.length_cons] at hbound
        omega
      change (singleRightStateAfter P short hwidth gadget
        next rest).code.shape.circles = _
      rw [ih next hnextBound,
        singleRightDynamicGuardedStep_circles
          P short hwidth gadget host hpositive]
      simp only [List.length_cons, Nat.succ_mul]
      omega

noncomputable def allMarkers
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    List Unit :=
  List.replicate (foreignVertexCount P.palette host.code) ()

/-- Folding over all foreign markers removes all foreign vertices. -/
theorem singleRightStateAfter_allForeign
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    foreignVertexCount P.palette
      (singleRightStateAfter P short hwidth gadget host
        (allMarkers P short host)).code = 0 := by
  rw [singleRightStateAfter_count]
  simp [allMarkers]

/-- Reinterpret the marker fold's final physical code over the source
palette once its foreign count is zero. -/
noncomputable def singleRightMarkerFinal
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    ClosedPalettePlaneCode P.palette :=
  let output := singleRightStateAfter P short hwidth gadget host
    (allMarkers P short host)
  output.baseOfZeroForeign P [] [short]
    (singleRightStateAfter_allForeign P short hwidth gadget host)

/-- This final source query is the actual code emitted by the bounded
marker fold, with no graph rewrite during palette reinterpretation. -/
theorem singleRightMarkerFinal_code
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    (singleRightMarkerFinal P short hwidth gadget host).code =
      (singleRightStateAfter P short hwidth gadget host
        (allMarkers P short host)).code := rfl

/-- Exact scalar law for the bounded marker fold. -/
theorem singleRightMarkerFinal_value
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    (singleRightMarkerFinal P short hwidth gadget host).diagramValue =
      gadget.scalar ^ (foreignVertexCount P.palette host.code) *
        host.diagramValue := by
  let output := singleRightStateAfter P short hwidth gadget host
    (allMarkers P short host)
  have hbase := output.baseOfZeroForeign_diagramValue P [] [short]
    (singleRightStateAfter_allForeign P short hwidth gadget host)
  have hfold := singleRightStateAfter_value P short hwidth
    gadget host (allMarkers P short host)
    (by simp [allMarkers])
  change output.diagramValue =
    gadget.scalar ^ (allMarkers P short host).length *
      host.diagramValue at hfold
  change (singleRightMarkerFinal P short hwidth gadget host).diagramValue =
    output.diagramValue at hbase
  exact hbase.trans (by simpa [allMarkers] using hfold)

/-- Exact circle law for the bounded marker fold. -/
theorem singleRightMarkerFinal_circles
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    (singleRightMarkerFinal P short hwidth gadget host).code.shape.circles =
      host.code.shape.circles +
        foreignVertexCount P.palette host.code *
          gadget.gadget.shape.circles := by
  rw [singleRightMarkerFinal_code]
  have hfold := singleRightStateAfter_circles P short hwidth
    gadget host (allMarkers P short host)
    (by simp [allMarkers])
  simpa [allMarkers] using hfold

/-- The marker fold's final physical code is an official source-palette
query. This equation retains the accumulated scalar and both free-circle
powers; the exact final circle count is the preceding theorem. -/
theorem singleRightMarkerFinal_officialValue
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short])) :
    let final := singleRightMarkerFinal P short hwidth gadget host
    (d : P.K) ^ final.code.shape.circles *
      planarHolantTarget P (final.recoveredInput P) =
        gadget.scalar ^ (foreignVertexCount P.palette host.code) *
          ((d : P.K) ^ host.code.shape.circles *
            holant (P.palette.extend [] [short])
              (host.recoveredInput (P.extend [] [short])).val) := by
  let final := singleRightMarkerFinal P short hwidth gadget host
  have hfinal := final.diagramValue_eq_recoveredInput P
  have hhost := host.diagramValue_eq_recoveredInput
    (P.extend [] [short])
  have hvalue := singleRightMarkerFinal_value
    P short hwidth gadget host
  change host.diagramValue =
    (d : P.K) ^ host.code.shape.circles *
      holant (P.palette.extend [] [short])
        (host.recoveredInput (P.extend [] [short])).val at hhost
  exact hfinal.symm.trans
    (hvalue.trans
      (congrArg
        (gadget.scalar ^ (foreignVertexCount P.palette host.code) * ·)
        hhost))

end SymPlGH.Bridge
