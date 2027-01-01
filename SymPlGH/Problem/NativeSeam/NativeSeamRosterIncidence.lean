module

public import SymPlGH.Problem.NativeSeam.NativeSeamRosterNames
public import SymPlGH.Encoding.FiniteSigmaEnumeration

/-!
# Transport the native drawing to the deterministic roster

The vertex numbering follows the actual shared and private names.
The edge numbering walks the marked templates in order, keeping
each original edge occurrence even when its endpoints repeat.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamRosterNames

open PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeRailPiece
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.Encoding
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {C Wire : Type} {Port : C → Type}
    {seam : ∀ c, Port c → Wire} {side : Wire → Bool}
    {pieces : ∀ c, NativeOrderedRailPiece R (Port c) (side ∘ seam c)}
    (D : NativeSeamRosterNames seam side pieces)

local notation "A" => NativeSeamGraph.ofOrderedPieces seam side pieces

/-- The left vertices of the seam graph are the left vertices of the layout. -/
def leftNumber : {v : (A).Vertex // (A).vertexSide v = false} ≃ Fin D.layout.graph.leftVertices :=
  (D.shoreNumber false).trans (finCongr (congrArg Prod.fst D.layout_header).symm)

/-- The right vertices of the seam graph are the right vertices of the layout. -/
def rightNumber : {v : (A).Vertex // (A).vertexSide v = true} ≃ Fin D.layout.graph.rightVertices :=
  (D.shoreNumber true).trans (finCongr (congrArg Prod.snd D.layout_header).symm)

def NativeSeamRosterIncidence.rightComplement : {v : (A).Vertex // ¬ (A).vertexSide v = false} ≃
    {v : (A).Vertex // (A).vertexSide v = true} :=
  Equiv.subtypeEquivRight (fun v => by cases (A).vertexSide v <;> simp)
open NativeSeamRosterIncidence

/-- The exact original-vertex to written-vertex chart. -/
def vertexNumber : (A).Vertex ≃ ShoreVertices D.layout.graph :=
  (Equiv.sumCompl (fun v : (A).Vertex => (A).vertexSide v = false)).symm.trans
    (D.leftNumber.sumCongr ((rightComplement (pieces := pieces)).trans D.rightNumber))

/-- A left vertex of the seam graph has as vertex number its left number. -/
@[simp] theorem vertexNumber_left (v : {v : (A).Vertex // (A).vertexSide v = false}) :
    D.vertexNumber v.val = .inl (D.leftNumber v) := by
  apply D.vertexNumber.symm.injective
  rw [Equiv.symm_apply_apply]
  change v.val = (D.leftNumber.symm (D.leftNumber v)).val
  rw [Equiv.symm_apply_apply]

/-- A right vertex of the seam graph has as vertex number its right number. -/
@[simp] theorem vertexNumber_right (v : {v : (A).Vertex // (A).vertexSide v = true}) :
    D.vertexNumber v.val = .inr (D.rightNumber v) := by
  apply D.vertexNumber.symm.injective
  rw [Equiv.symm_apply_apply]
  change v.val = ((rightComplement (pieces := pieces)).symm (D.rightNumber.symm (D.rightNumber v))).val
  rw [Equiv.symm_apply_apply]
  rfl

def ends (e : (A).Edge) : ℕ × ℕ :=
  (D.localAddress e.1 (((A).localGraph e.1).src e.2),D.localAddress e.1 (((A).localGraph e.1).dst e.2))

/-- The edge rows of the numbered piece of a coupon are the roster ends of its local edges. -/
theorem numberedPiece_edges (c : C) :
    (D.numberedPiece c).edgeRows = List.ofFn (fun e : (A).LocalEdge c => D.ends ⟨c,e⟩) :=
  edgeRows_ofFielded P ((A).input c) (D.localAddress c ∘ Sum.inl) (D.localAddress c ∘ Sum.inr)

abbrev width (i : Fin D.rows.length) := ((A).input (D.rowCoupon i)).graph.val.edges.length

def edgeName : ((i : Fin D.rows.length) × Fin (D.width i)) ≃ (A).Edge :=
  Equiv.sigmaCongr D.rowCoupon (fun _ => Equiv.refl _)

def edgeList : List (A).Edge :=
  (sigmaPortList D.rows.length D.width).map D.edgeName

theorem layout_edges_eq : D.layout.graph.edges = D.edgeList.map D.ends := by
  unfold edgeList
  rw [List.map_map,map_sigmaPortList_eq_flatten]
  change (D.layout.2.flatMap NativeRailPiece.edgeRows) = _
  rw [D.layout_numberedPieces]
  simp only [List.flatMap,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact D.numberedPiece_edges (D.rowCoupon i)

def edgeEnumeration : Fin D.edgeList.length ≃ (A).Edge := by
  refine List.Nodup.getEquivOfForallMemList D.edgeList ?_ ?_
  · exact (sigmaPortList_nodup _ _).map D.edgeName.injective
  · intro e
    exact List.mem_map.mpr ⟨D.edgeName.symm e,mem_sigmaPortList _ _ _,D.edgeName.apply_symm_apply e⟩

/-- Literal edge occurrence number, independent of repeated incidences. -/
def edgeNumber : (A).Edge ≃ Fin D.layout.graph.edges.length :=
  D.edgeEnumeration.symm.trans
    (finCongr (((congrArg List.length D.layout_edges_eq).trans (List.length_map D.ends)).symm))

private theorem readEdgeList (rows : List (ℕ × ℕ)) (read : rows = D.edgeList.map D.ends) (e : (A).Edge) :
    rows.get (finCongr (((congrArg List.length read).trans (List.length_map D.ends)).symm)
      (D.edgeEnumeration.symm e)) = D.ends e := by
  subst rows
  simp only [List.get_eq_getElem,List.getElem_map]
  change D.ends (D.edgeEnumeration (D.edgeEnumeration.symm e)) = D.ends e
  rw [Equiv.apply_symm_apply]

/-- Each numbered edge has the prescribed ends. -/
theorem edgeNumber_ends (e : (A).Edge) :
    D.layout.graph.edges.get (D.edgeNumber e) = D.ends e := D.readEdgeList _ D.layout_edges_eq e

/-- The roster layout of a seam assembly has a valid graph. -/
theorem layout_valid : D.layout.graph.Valid := by
  intro e
  obtain ⟨original,rfl⟩ := D.edgeNumber.surjective e
  rw [D.edgeNumber_ends]
  let left := D.leftNumber ⟨(A).graph.src original,(A).occurrence.sourceLeft original⟩
  let right := D.rightNumber ⟨(A).graph.dst original,(A).occurrence.targetRight original⟩
  exact ⟨left.isLt,right.isLt⟩

/-- The deterministically written incidence graph is the original
placed graph with exactly the declared vertex and edge numbers. -/
def layoutIncidence : IncidenceEquiv (A).graph (toPlanarHomGraph (D.layout.graph.toGraph D.layout_valid)) where
  vertex := D.vertexNumber
  edge := D.edgeNumber
  src_eq e := by
    rw [D.vertexNumber_left ⟨(A).graph.src e,(A).occurrence.sourceLeft e⟩]
    apply congrArg Sum.inl
    apply Fin.ext
    exact congrArg Prod.fst (D.edgeNumber_ends e)
  dst_eq e := by
    rw [D.vertexNumber_right ⟨(A).graph.dst e,(A).occurrence.targetRight e⟩]
    apply congrArg Sum.inr
    apply Fin.ext
    exact congrArg Prod.snd (D.edgeNumber_ends e)

/-- If the assembly graph is planar, the roster layout graph is plane. -/
theorem layout_isPlane (plane : (A).graph.Planar) : (D.layout.graph.toGraph D.layout_valid).IsPlane :=
  PlanarCounting.Statement.fromPlanarHomGraph_isPlane (D.layoutIncidence.planar_iff.mp plane)

end SymPlGH.TwoSorted.NativeSeamRosterNames
