module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerValue
public import SymPlGH.Paper.Witnesses.OrdinaryEulerRowsVisits
public import SymPlGH.Paper.Witnesses.OrdinaryEulerGeometry

/-!
# The pinned ordinary value through the Eulerian replacement

Pinned one-face evaluation of ordinary sheets with all odd moments zero, for the one-face theorem of
Section 48. On a pinned plane input with all
degrees even and an edge, colour the faces with the prescribed face white (`centralBlack`) and
replace the black faces. The pinned value, times the counted scalars, is the class-level value of
the printed sorted query with the block `Λ` and the class weights of the pins at the old vertices
(`pinnedValue_eq_paidQuery`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing SymPlGH.Record SymPlGH.Source
open scoped BigOperators Matrix Classical

variable {q : ℕ} (P : Presentation q) {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1)
    (h2 : 2 ≤ L.order)
  (frt : (EdgeProblem.ordinary P).FRT)
  (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (tri : TriangleLaw L.core G)
  (period : ℕ) (payment : ℂ) (live : payment ≠ 0)
  (bundle : ∀ i j, star (Λ i j) = payment * Λ i j ^ (period - 1))
  (J : PinnedFaceInput q)
  (even : ∀ v, Even ((codeGraph J.graph J.valid).selectedDegree Finset.univ v))

include even in
/-- The checkerboard of an even pinned plane input succeeds. -/
theorem checkerboard_succeeds_of_even :
    (numberedCheckerboardProgram.run (numericCheckerboardTables (rowsMap J.rotation))).1 = true :=
  codeRowsMap_checkerboard_succeeds J.rotation even J.connected J.genusZero

/-- No edge is reversed in the replacement. -/
def noSigns {m : ℕ} (e : Fin m) : Bool := ((List.nil : List Bool)[e.val]?).getD false

include hdiag h2 frt hΛ hGu tri live bundle in
/-- **The value of the replacement on a pinned input** (Section 48 and Section 16): with the prescribed face white,
for any placement of the printed query. -/
theorem pinnedValue_eq_paidQuery (hc : J.Consistent)
    (D : PlaneDrawing (reversePaidFaceGraph
      (letI := centralDisplacedBlackRoots J.rotation (checkerboard_succeeds_of_even J even) J.face
       reverseBlackFaceSign J.rotation (centralBlack J.rotation J.face)
        (centralBlack_face J.rotation (checkerboard_succeeds_of_even J even) J.face) noSigns)
      (letI := centralDisplacedBlackRoots J.rotation (checkerboard_succeeds_of_even J even) J.face
       reverseBlackFaceArrival (R := J.rotation) (centralBlack J.rotation J.face)
        (centralBlack_face J.rotation (checkerboard_succeeds_of_even J even) J.face))).graph) :
    letI := centralDisplacedBlackRoots J.rotation (checkerboard_succeeds_of_even J even) J.face
    let stable := centralBlack_face J.rotation (checkerboard_succeeds_of_even J even) J.face
    let orbit := centralDisplacedBlackOrbit J.rotation (checkerboard_succeeds_of_even J even) J.face
    let visit := centralVisitEdgeEquiv J.rotation (checkerboard_succeeds_of_even J even) J.face
    let read := paidRead J.rotation (centralBlack J.rotation J.face) stable orbit visit noSigns
    let ledger := (paidOut J.rotation (centralBlack J.rotation J.face) stable orbit visit
        noSigns).2.2
    let query := (read.flagged D).replicateEdges 1 (period - 1)
    ((L.order : ℂ) / payment) ^ ledger.1 * P.field.complexEmbedding (pinnedValue P J) =
      L.scale ^ J.graph.edges.length * (((Real.sqrt L.order : ℂ))⁻¹ ^ ledger.2.1 * payment ^
          ledger.2.2) *
        weightedEdgeTableValue query.val (Classical.choose query.property) (fun _ => Λ)
          (read.weights (classPinWeight P L J)) (fun _ _ => 1) := by
  let _ := centralDisplacedBlackRoots J.rotation (checkerboard_succeeds_of_even J even) J.face
  intro stable orbit visit read ledger query
  let H := projectingHalfOfLift L hdiag h2 frt
  have hH : H.H = L.core := rfl
  have hs : H.scale • G = Λ := by rw [hΛ]; rfl
  have triH : TriangleLaw H.H G := tri
  have bundleH : ∀ i j, star ((H.scale • G) i j) = payment * ((H.scale • G) i j) ^
      (period - 1) := by
    rw [hs]; exact bundle
  have key := paidQuery_value J.rotation (centralBlack J.rotation J.face) stable
    (centralBlack_reverse J.rotation (checkerboard_succeeds_of_even J even) J.face) orbit visit
        noSigns H G
    triH hGu period payment live bundleH D (classPinWeight P L J)
  rw [hs] at key
  rw [pinnedValue_classSum P L J hc]
  have hsign : ∀ e : Fin J.graph.edges.length, ∀ z : ℂ, faceEdgeSign (noSigns e) z = z := by
    intro e z; simp [noSigns, faceEdgeSign]
  simp only [hsign, hH] at key
  rw [show ((L.order : ℂ) / payment) ^ ledger.1 *
      (L.scale ^ J.graph.edges.length * ∑ c : Fin J.graph.vertices → Fin L.order,
        (∏ e, L.core (c ((codeGraph J.graph J.valid).src e))
            (c ((codeGraph J.graph J.valid).dst e))) *
          ∏ v, classPinWeight P L J v (c v)) =
      L.scale ^ J.graph.edges.length * (((L.order : ℂ) / payment) ^ ledger.1 *
        ∑ c : Fin J.graph.vertices → Fin L.order,
        (∏ e, L.core (c ((codeGraph J.graph J.valid).src e))
            (c ((codeGraph J.graph J.valid).dst e))) *
          ∏ v, classPinWeight P L J v (c v)) by ring]
  rw [key]
  have hsc : H.scale = (Real.sqrt L.order : ℂ) := rfl
  rw [hsc]
  simp only [ledger, query, read]
  ring

end SymPlGH.Paper.Witnesses
