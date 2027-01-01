module

public import SymPlGH.Problem.Native.NativeIntervalRosterMarks

/-!
# Read the placed interval join in the exact roster numbering

At each numbered site, the fielded graph retains the concatenated
original words of the two pieces. Its legality, tensor and port
currents transport by this literal marked incidence equivalence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamRosterNames

open PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeSeamGraph SymPlGH.TwoSorted.NativeRailPlacement
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H)
    {Wire : Type} {Port : Bool → Type}
    {seam : ∀ k, Port k → Wire} {side : Wire → Bool}
    {pieces : ∀ k, NativeOrderedRailPiece R (Port k) (side ∘ seam k)}
    (D : NativeSeamRosterNames seam side pieces)

abbrev A_nativeIntervalRosterFielded := directRailSeam G H matched
abbrev E_nativeIntervalRosterFielded := directRailSeamJoinNumbering G H matched law
abbrev J_nativeIntervalRosterFielded := G.joinMarkedSeam H matched law

variable (chart : IncidenceEquiv (A_nativeIntervalRosterFielded G H matched).graph (NativeSeamGraph.ofOrderedPieces seam side pieces).graph)
    (piece : ∀ k, FieldedIncidenceEquiv ((A_nativeIntervalRosterFielded G H matched).input k) ((NativeSeamGraph.ofOrderedPieces seam side pieces).input k))
    (atVertex : ∀ k p, chart.vertex ((A_nativeIntervalRosterFielded G H matched).vertex k p) = (NativeSeamGraph.ofOrderedPieces seam side pieces).vertex k ((piece k).incidence.vertex p))
    (tag : ∀ x, (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide (chart.vertex x) = shoreSide ((E_nativeIntervalRosterFielded G H matched law).vertex x))
    (order : List.ofFn D.rowCoupon = [false,true])

theorem roster_shore (p : (NativeSeamGraph.ofOrderedPieces seam side pieces).Vertex) :
    shoreSide (D.layoutIncidence.vertex p) = (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide p := by
  cases s : (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide p
  · exact congrArg shoreSide (D.vertexNumber_left ⟨p,s⟩)
  · exact congrArg shoreSide (D.vertexNumber_right ⟨p,s⟩)

theorem roster_plane (chart : IncidenceEquiv (A_nativeIntervalRosterFielded G H matched).graph (NativeSeamGraph.ofOrderedPieces seam side pieces).graph) : (NativeSeamGraph.ofOrderedPieces seam side pieces).graph.Planar :=
  chart.planar_iff.mp ⟨(directRailSeamOrderedDrawing G H matched).drawing⟩

abbrev placedInput := fielded P (D.layoutFielded (roster_plane G H matched chart))

include atVertex tag order in
/-- The actual joined gadget and the executed roster carry the same
graph and literal original mark lists at their corresponding vertices. -/
def intervalRosterFieldedIncidence :
    FieldedIncidenceEquiv (J_nativeIntervalRosterFielded G H matched law).input (placedInput G H matched D chart) where
  incidence := (E_nativeIntervalRosterFielded G H matched law).symm.trans (chart.trans D.layoutIncidence)
  shore p := by
    obtain ⟨x,rfl⟩ := (E_nativeIntervalRosterFielded G H matched law).vertex.surjective p
    change shoreSide (D.layoutIncidence.vertex (chart.vertex
      ((E_nativeIntervalRosterFielded G H matched law).vertex.symm ((E_nativeIntervalRosterFielded G H matched law).vertex x)))) = _
    rw [Equiv.symm_apply_apply,roster_shore,tag]
  leftWord p := by
    obtain ⟨x,rfl⟩ := (E_nativeIntervalRosterFielded G H matched law).vertex.surjective p
    change Sum.elim (J_nativeIntervalRosterFielded G H matched law).input.leftMarks (fun _ => [])
        ((E_nativeIntervalRosterFielded G H matched law).vertex x) =
      Sum.elim (placedInput G H matched D chart).leftMarks (fun _ => [])
        (D.layoutIncidence.vertex (chart.vertex ((E_nativeIntervalRosterFielded G H matched law).vertex.symm ((E_nativeIntervalRosterFielded G H matched law).vertex x))))
    rw [Equiv.symm_apply_apply]
    rcases source : (E_nativeIntervalRosterFielded G H matched law).vertex x with i | i
    · have left : (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide (chart.vertex x) = false := (tag x).trans (congrArg shoreSide source)
      let point : {z : (NativeSeamGraph.ofOrderedPieces seam side pieces).Vertex // (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide z = false} := ⟨chart.vertex x,left⟩
      have read : D.layoutIncidence.vertex (chart.vertex x) = .inl (D.leftNumber point) := D.vertexNumber_left point
      rw [read]
      change (J_nativeIntervalRosterFielded G H matched law).input.leftMarks i =
        (placedInput G H matched D chart).leftMarks (D.leftNumber point)
      exact (directRailSeam_joinNumbering_leftWord G H matched law x source).trans
        ((D.interval_left_mark_word G H matched chart piece atVertex x order).symm.trans
          (D.layoutFielded_leftMarkWord (roster_plane G H matched chart) point).symm)
    · have right : (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide (chart.vertex x) = true := (tag x).trans (congrArg shoreSide source)
      have read := D.vertexNumber_right ⟨chart.vertex x,right⟩
      change D.layoutIncidence.vertex (chart.vertex x) = _ at read
      rw [read]
      rfl
  rightWord p := by
    obtain ⟨x,rfl⟩ := (E_nativeIntervalRosterFielded G H matched law).vertex.surjective p
    change Sum.elim (fun _ => []) (J_nativeIntervalRosterFielded G H matched law).input.rightMarks
        ((E_nativeIntervalRosterFielded G H matched law).vertex x) =
      Sum.elim (fun _ => []) (placedInput G H matched D chart).rightMarks
        (D.layoutIncidence.vertex (chart.vertex ((E_nativeIntervalRosterFielded G H matched law).vertex.symm ((E_nativeIntervalRosterFielded G H matched law).vertex x))))
    rw [Equiv.symm_apply_apply]
    rcases source : (E_nativeIntervalRosterFielded G H matched law).vertex x with i | i
    · have left : (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide (chart.vertex x) = false := (tag x).trans (congrArg shoreSide source)
      have read := D.vertexNumber_left ⟨chart.vertex x,left⟩
      change D.layoutIncidence.vertex (chart.vertex x) = _ at read
      rw [read]
      rfl
    · have right : (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide (chart.vertex x) = true := (tag x).trans (congrArg shoreSide source)
      let point : {z : (NativeSeamGraph.ofOrderedPieces seam side pieces).Vertex // (NativeSeamGraph.ofOrderedPieces seam side pieces).vertexSide z = true} := ⟨chart.vertex x,right⟩
      have read : D.layoutIncidence.vertex (chart.vertex x) = .inr (D.rightNumber point) := D.vertexNumber_right point
      rw [read]
      change (J_nativeIntervalRosterFielded G H matched law).input.rightMarks i =
        (placedInput G H matched D chart).rightMarks (D.rightNumber point)
      exact (directRailSeam_joinNumbering_rightWord G H matched law x source).trans
        ((D.interval_right_mark_word G H matched chart piece atVertex x order).symm.trans
          (D.layoutFielded_rightMarkWord (roster_plane G H matched chart) point).symm)

end SymPlGH.TwoSorted.NativeSeamRosterNames
