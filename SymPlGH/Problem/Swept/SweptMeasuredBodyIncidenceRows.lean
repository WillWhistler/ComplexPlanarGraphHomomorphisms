module

public import SymPlGH.Problem.Swept.SweptClosedComponentCensus

/-!
# Measured original half-edge rows of a swept body

Original sites, inserted cut sites, and consecutive-piece midpoints
have separate consecutive ranges. Each directed half-edge row reads
both endpoints and whether they belong to the selected interior.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

/-- A marked body incidence: a count and the marked half-edge rows. -/
abbrev MarkedBodyIncidence := ℕ × List (Bool × (ℕ × ℕ))
abbrev N_sweptMeasuredBodyIncidenceRows := BitEncoding.nat
abbrev SweptMeasuredBodyIncidenceRows.Ends := N_sweptMeasuredBodyIncidenceRows.prod N_sweptMeasuredBodyIncidenceRows
open SweptMeasuredBodyIncidenceRows
abbrev SweptMeasuredBodyIncidenceRows.Mark := BitEncoding.bool.prod Ends
abbrev Edit_sweptMeasuredBodyIncidenceRows := N_sweptMeasuredBodyIncidenceRows.prod (N_sweptMeasuredBodyIncidenceRows.prod N_sweptMeasuredBodyIncidenceRows.list)
/-- The bit encoding of `MarkedBodyIncidence`. -/
def markedBodyIncidenceCode : Complexity.BitEncoding MarkedBodyIncidence := BitEncoding.unaryNat.prod Mark.list

/-- Keep the written endpoints of every selected half-edge. -/
def selectMarkedBodyIncidence (input : MarkedBodyIncidence) : BodyIncidence :=
  (input.1,(input.2.filter Prod.fst).map Prod.snd)

/-- Selecting the marked body incidence is in polynomial time. -/
theorem fp_selectMarkedBodyIncidence :
    FP markedBodyIncidenceCode bodyIncidenceCode selectMarkedBodyIncidence := by
  let count := fp_fst BitEncoding.unaryNat Mark.list
  let rows := fp_snd BitEncoding.unaryNat Mark.list
  let mark := fp_fst BitEncoding.bool Ends
  let ends := fp_snd BitEncoding.bool Ends
  exact count.pair ((rows.comp (ListFilterMachines.fp_filter Mark Prod.fst mark)).comp
    (ListMapMachines.fp_map Mark Ends Prod.snd ends))

/-- Run the component schedule directly on the measured half-edge
row census and the written inward flag/tail row. -/
def numberedMarkedBodySchedule (input : MarkedBodyIncidence × List (ℕ × ℕ)) : List BodyEdit :=
  numberedBodyIncidenceSchedule (selectMarkedBodyIncidence input.1,input.2)

/-- Computing the numbered marked body schedule is in polynomial time. -/
theorem fp_numberedMarkedBodySchedule :
    FP (markedBodyIncidenceCode.prod Ends.list) Edit_sweptMeasuredBodyIncidenceRows.list numberedMarkedBodySchedule :=
  (((fp_fst markedBodyIncidenceCode Ends.list).comp fp_selectMarkedBodyIncidence).pair
    (fp_snd markedBodyIncidenceCode Ends.list)).comp fp_numberedBodyIncidenceSchedule

end SymPlGH

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open scoped BigOperators

variable {E : Type} [Fintype E] (C : OrderedEdgeCuts E)
  (edges : Fin (Fintype.card E) ≃ E)

/-- Consecutive open pieces in the same original edge order as the
issued contact rows, including an untouched edge's sole piece. -/
def pieceOrdinal : C.Piece ≃ Fin (Nat.card C.Piece) :=
  (edges.sigmaCongrLeft (β := fun e => Fin (C.count e+1))).symm.trans
    (finSigmaFinEquiv.trans (finCongr (by
      rw [Nat.card_sigma]
      simp only [Nat.card_fin]
      exact Fintype.sum_equiv edges _ _ (fun _ => rfl))))

end PlanarHom.MultiGraph.OrderedEdgeCuts

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Set Kasteleyn
open SymPlGH.Source SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)

local notation "cutDrawing" => M.cuts.drawing D
local notation "cutGraph" => M.cuts.graph G
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W

/-- Preserve the original site prefix and append the measured cut
sites and their consecutive-piece midpoint sites. -/
def oldBodySiteNumber :
    ((V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) ≃ Fin (n+Nat.card M.cuts.Cut+Nat.card M.cuts.Piece) :=
  (Equiv.sumCongr ((Equiv.sumCongr site (M.cuts.contactOrdinal edges)).trans finSumFinEquiv)
    (M.cuts.pieceOrdinal edges)).trans finSumFinEquiv

/-- The site number of an original vertex is its original number. -/
@[simp] theorem oldBodySiteNumber_original (v : V) :
    (M.oldBodySiteNumber site edges (.inl (.inl v))).val = (site v).val := rfl

/-- A contact site is numbered after the `n` old sites by its contact ordinal. -/
@[simp] theorem oldBodySiteNumber_contact (a : M.cuts.Cut) :
    (M.oldBodySiteNumber site edges (.inl (.inr a))).val = n+(M.cuts.contactOrdinal edges a).val := by
  simp [oldBodySiteNumber,Fin.val_natAdd]

/-- A midpoint site is numbered after the old sites and the contacts by its piece ordinal. -/
@[simp] theorem oldBodySiteNumber_midpoint (e : M.cuts.Piece) :
    (M.oldBodySiteNumber site edges (.inr e)).val =
      n+Nat.card M.cuts.Cut+(M.cuts.pieceOrdinal edges e).val := by
  simp [oldBodySiteNumber,Fin.val_natAdd]

def pieceHalfOrder : M.cuts.Piece × Bool ≃ Fin (Nat.card M.cuts.Piece*2) :=
  ((M.cuts.pieceOrdinal edges).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- The complete written census of the two halves of each original piece. -/
def originalHalfEdgeRow : List (M.cuts.Piece × Bool) :=
  List.ofFn (M.pieceHalfOrder edges).symm

/-- Every half edge occurs in the original half-edge row. -/
theorem mem_originalHalfEdgeRow (e : M.cuts.Piece × Bool) : e ∈ M.originalHalfEdgeRow edges :=
  List.mem_ofFn.mpr ⟨M.pieceHalfOrder edges e,(M.pieceHalfOrder edges).symm_apply_apply e⟩

/-- The original row index of the actual named half-edge. -/
def originalHalfEdgeNumber : (M.cuts.Piece × Bool) ↪ ℕ :=
  (M.pieceHalfOrder edges).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

/-- The number of each half edge is its position in the row. -/
@[simp] theorem originalHalfEdgeNumber_get (i : Fin (M.originalHalfEdgeRow edges).length) :
    M.originalHalfEdgeNumber edges ((M.originalHalfEdgeRow edges).get i) = i.val := by
  change Fin (List.ofFn (M.pieceHalfOrder edges).symm).length at i
  change ((M.pieceHalfOrder edges) ((List.ofFn (M.pieceHalfOrder edges).symm).get i)).val = i.val
  simp only [List.get_ofFn,Equiv.apply_symm_apply,Fin.val_cast]

/-- Write each measured subdivided occurrence once. The flag tests
both actual interior endpoints. -/
def measuredOldBodyIncidence : MarkedBodyIncidence := by
  classical
  let G := (cutGraph).subdivide
  let name := M.oldBodySiteNumber site edges
  exact (n+Nat.card M.cuts.Cut+Nat.card M.cuts.Piece,(M.originalHalfEdgeRow edges).map
    (fun e => (decide (e ∈ (oldBody).edges),((name (G.src e)).val,(name (G.dst e)).val))))

def selectedMeasuredHalves : List (M.cuts.Piece × Bool) := by
  classical
  exact (M.originalHalfEdgeRow edges).filter (fun e => decide (e ∈ (oldBody).edges))

theorem mem_selectedMeasuredHalves (e : M.cuts.Piece × Bool) :
    e ∈ M.selectedMeasuredHalves edges ↔ e ∈ (oldBody).edges := by
  classical
  simp only [selectedMeasuredHalves,List.mem_filter,M.mem_originalHalfEdgeRow edges,decide_eq_true_eq,true_and]

variable {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)

variable [Finite V] [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]

/-- The component key is computed from the selected edges of the
same measured half-edge row. -/
def measuredBodyComponentNumber : (cutDrawing).SweptRegionLabel W ↪ ℕ :=
  M.oldBodyComponentNumber (M.oldBodySiteNumber site edges) (M.selectedMeasuredHalves edges)
    (M.mem_selectedMeasuredHalves edges)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
