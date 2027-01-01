module

public import SymPlGH.Problem.Marked.MarkedPlacedJoinChart
public import SymPlGH.Problem.Native.NativeRectangularSeams

/-!
# Read an addressed physical series composition

The two matching current words pay the glued interval. The
chart uses that exact native join and its unchanged exterior.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.NativeRailPiece

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)

abbrev MarkedSeriesOccurrenceChart.head := G.gadget
open MarkedSeriesOccurrenceChart
abbrev MarkedSeriesOccurrenceChart.tail := H.gadget.turnOperatorCut

theorem MarkedSeriesOccurrenceChart.matchShore (j : Fin b) :
    operatorContour u v (Fin.natAdd a j) = operatorContour w v (Fin.natAdd c j) := by
  simp only [operatorContour,Fin.append_right]

theorem seam_law : (head G).MarkedSeamLaw (tail H) :=
  G.gadget.markedSeamLaw_of_portCurrents (tail H) (by
    intro j
    have tag : operatorContour u v (Fin.natAdd a j) = v j := Fin.append_right _ _ _
    rw [tag,H.gadget.turnOperatorCut_exitCurrent]
    have balanced := R.currentNeutral_add (v j) (G.exit j) (H.entry j)
    convert balanced using 1
    abel)

private abbrev originalJoin :=
  (head G).joinMarkedSeam (tail H) (matchShore (u := u) (w := w)) (seam_law G H)

variable {V E : Type} (N : PlanarHom.MultiGraph V E)
    (D : BoundarySeamPlacement a b c (head G).PrivateVertex (tail H).PrivateVertex V)
    (edges : (head G).MarkedSeamEdge (tail H) ≃ E)
    (src : ∀ e, N.src (edges e) = e.elim (D.left ∘ (head G).seamPiece.src) (D.right ∘ (tail H).seamPiece.src))
    (dst : ∀ e, N.dst (edges e) = e.elim (D.left ∘ (head G).seamPiece.dst) (D.right ∘ (tail H).seamPiece.dst))
    (side : V → Bool) (tagLeft : ∀ x, side (D.left x) = (head G).seamPieceSide x)
    (tagRight : ∀ x, side (D.right x) = (tail H).seamPieceSide x)
    (leftWord : V → List (Fin P.leftFields.length)) (rightWord : V → List (Fin P.rightFields.length))
    (marksLeft : ∀ x, leftWord x =
      (D.leftOrigin x).elim [] (head G).seamPieceLeftRows ++ (D.rightOrigin x).elim [] (tail H).seamPieceLeftRows)
    (marksRight : ∀ x, rightWord x =
      (D.leftOrigin x).elim [] (head G).seamPieceRightRows ++ (D.rightOrigin x).elim [] (tail H).seamPieceRightRows)

abbrev chartBeforeCast :=
  D.placedJoinChart (head G) (tail H) (matchShore (u := u) (w := w)) (seam_law G H)
    N edges src dst side tagLeft tagRight leftWord rightWord marksLeft marksRight

/-- The occurrence chart of a series composition. -/
def seriesOccurrenceChart :
    FieldedOccurrenceChart (G.series H).gadget.input N side leftWord rightWord :=
  (chartBeforeCast G H N D edges src dst side tagLeft tagRight leftWord rightWord marksLeft marksRight).castInput
    (G.seriesMarkedJoin_input H)

/-- The series occurrence chart sends port `i` of the series gadget to the drawn vertex of the
    `i`-th port. -/
theorem seriesOccurrenceChart_port (i : Fin (a+c)) :
    (G.seriesOccurrenceChart H N D edges src dst side tagLeft tagRight leftWord rightWord marksLeft marksRight).incidence.vertex
      ((G.series H).gadget.ports i) = D.vertices (.inl i) := by
  let chart := chartBeforeCast G H N D edges src dst side tagLeft tagRight leftWord rightWord marksLeft marksRight
  have moved : (chart.castInput (G.seriesMarkedJoin_input H)).incidence.vertex ((G.series H).gadget.ports i) =
      chart.incidence.vertex ((originalJoin G H).ports i) :=
    chart.castInput_vertex (G.seriesMarkedJoin_input H) _ _ (G.seriesMarkedJoin_portNumber H i)
  exact moved.trans (D.placedJoinChart_port (head G) (tail H) (matchShore (u := u) (w := w))
    (seam_law G H) N edges src dst side tagLeft tagRight leftWord rightWord marksLeft marksRight i)

end SymPlGH.TwoSorted.MarkedRectangularOperator
