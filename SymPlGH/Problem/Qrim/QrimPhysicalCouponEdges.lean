module

public import SymPlGH.Problem.Qrim.QrimPhysicalVertexChart
public import SymPlGH.Problem.Qrim.QrimCrossingTemplate

/-!
# The paid template attaches at the original four physical ports

The template edge order is the same finite numbering used by its
constructor. Its two row pins are the actual clipped left/right
interval endpoints, and its two Q pins are in the common rim chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical


attribute [local irreducible] numberedQrimContactRowsProgram numberedQrimVerticesProgram

abbrev GraphEdgeType {V E : Type} (_ : MultiGraph V E) := E
abbrev QrimCrossingEdge (h : ℕ) := GraphEdgeType (qrimCrossingGraph h)
abbrev QrimCrossingVertex := Fin 4 ⊕ (Fin 4 ⊕ Empty)

abbrev templateSites := (Equiv.refl (Fin 4)).sumCongr (Equiv.sumEmpty (Fin 4) Empty)

/-- Number one vertex as the fixed template's original boundary
port or its private offset. -/
def qrimTemplateVertexNumber (v : QrimCrossingVertex) : Fin (4+4) :=
  finSumFinEquiv (templateSites v)

/-- Every genuine local edge occurrence receives its actual encoded
template index. This includes repeated parallel factors. -/
def qrimTemplateEdgeNumber {b : ℕ} (cross P Q : Fin b) (tag : Fin 2) (h domains : ℕ) :
    QrimCrossingEdge h ≃ Fin (qrimCrossingTemplate cross P Q tag h domains).edges.length :=
  let rank := Fintype.equivFin (QrimCrossingEdge h)
  rank.trans (finCongr (by unfold qrimCrossingTemplate; simp))

theorem qrimTemplateEdgeNumber_at {b : ℕ} (cross P Q : Fin b) (tag : Fin 2) (h domains : ℕ)
    (e : QrimCrossingEdge h) :
    (qrimCrossingTemplate cross P Q tag h domains).edges[
        (qrimTemplateEdgeNumber cross P Q tag h domains e).val] =
      ((qrimTemplateVertexNumber ((qrimCrossingGraph h).src e)).val,
        (qrimTemplateVertexNumber ((qrimCrossingGraph h).dst e)).val,
        (qrimCrossingLabels cross P Q h e).val) := by
  simp only [qrimCrossingTemplate,ofTypedColoredFinGraph,List.getElem_ofFn]
  let graph := qrimCrossingGraph h
  let rank := Fintype.equivFin (QrimCrossingEdge h)
  change ((qrimTemplateVertexNumber (graph.src (rank.symm (rank e)))).val,
    (qrimTemplateVertexNumber (graph.dst (rank.symm (rank e)))).val,
    (qrimCrossingLabels cross P Q h (rank.symm (rank e))).val) = _
  rw [Equiv.symm_apply_apply]

namespace QrimPlacedRows

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

/-- Place the vertex inside the named paid crossing, using the two
actual P cut points as the shared boundary. -/
def crossingVertex (d : QrimReturnDart C.activeReturns) (v : QrimCrossingVertex) :
    C.BodySite ⊕ C.Tip :=
  .inl (attachCopySite (qrimReturnCouponPins A C.activeReturns) d (qrimReturnSites v))

variable {n : ℕ} (site : V ≃ Fin n) (number : E ↪ ℕ) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := G) (site.toEmbedding.trans Fin.valEmbedding) number column)))

abbrev QrimPhysicalCouponEdges.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimPhysicalCouponEdges

/-- Both P/row pins and both Q pins use exactly the port list emitted
by the compiler on the directed original return key. -/
theorem numberedQrimVertexEquiv_crossingPort (d : QrimReturnDart C.activeReturns) (i : Fin 4) :
    (C.numberedQrimVertexEquiv site number input component read (C.crossingVertex d (.inl i))).val =
      (qrimNumberedCrossingPortsProgram.run
        (qrimCouponLayout n (issued input),bodyPortNumber number d.val)).getD i.val 0 := by
  rw [qrimNumberedCrossingPortsProgram_run]
  have edge : bodyPortNumber number d.val / 2 = number d.val.1 :=
    bodyDartNumber_edge (number d.val.1) d.val.2
  have direction : bodyPortNumber number d.val % 2 = 1 ↔ d.val.2 = true := by
    rcases d with ⟨⟨e,b⟩,live⟩
    cases b <;> simp [bodyPortNumber,bodyDartNumber,Nat.add_mod]
  fin_cases i
  · exact C.numberedQrimVertexEquiv_atLaneSite site number input component read
      _ (.inr (true,bodyPortNumber number d.val,false)) rfl
  · change _ = qrimNumberedRowCut (qrimCouponLayout n (issued input)).2 (bodyPortNumber number d.val / 2)
       (if bodyPortNumber number d.val % 2 = 1 then 1 else 3)
    simp only [edge,direction]
    rcases d with ⟨⟨e,b⟩,live⟩
    cases b
    · exact C.numberedQrimVertexEquiv_cut site number input component read ⟨e,live⟩ 3
    · exact C.numberedQrimVertexEquiv_cut site number input component read ⟨e,live⟩ 1
  · exact C.numberedQrimVertexEquiv_atLaneSite site number input component read
      _ (.inr (true,bodyPortNumber number d.val,true)) rfl
  · change _ = qrimNumberedRowCut (qrimCouponLayout n (issued input)).2 (bodyPortNumber number d.val / 2)
       (if bodyPortNumber number d.val % 2 = 1 then 0 else 2)
    simp only [edge,direction]
    rcases d with ⟨⟨e,b⟩,live⟩
    cases b
    · exact C.numberedQrimVertexEquiv_cut site number input component read ⟨e,live⟩ 2
    · exact C.numberedQrimVertexEquiv_cut site number input component read ⟨e,live⟩ 0

private theorem numberedQrimVertexEquiv_insideCrossing (d : QrimReturnDart C.activeReturns) (i : Fin 4) :
    (C.numberedQrimVertexEquiv site number input component read
      (C.crossingVertex d (.inr (.inl i)))).val =
      n + (issued input).2.length + 4 * (issued input).1.2.length +
        4 * (issued input).1.1.idxOf (bodyPortNumber number d.val) + i.val :=
  C.numberedQrimVertexEquiv_interior site number input component read d i

/-- The compiler remaps the fixed template's vertices to precisely
the same physical endpoints as the paid clipping construction. -/
theorem numberedQrimVertexEquiv_remapCrossing {b : ℕ} (cross P Q : Fin b) (tag : Fin 2) (h domains : ℕ)
    (d : QrimReturnDart C.activeReturns) (v : QrimCrossingVertex) :
    let offset := n + (issued input).2.length + 4 * (issued input).1.2.length +
      4 * (issued input).1.1.idxOf (bodyPortNumber number d.val)
    let ports := qrimNumberedCrossingPortsProgram.run (qrimCouponLayout n (issued input),bodyPortNumber number d.val)
    remapVertex (qrimCrossingTemplate cross P Q tag h domains) offset ports (qrimTemplateVertexNumber v).val =
      (C.numberedQrimVertexEquiv site number input component read (C.crossingVertex d v)).val := by
  intro offset ports
  rcases v with i | (i | none)
  · have port : (qrimTemplateVertexNumber (.inl i)).val <
      (qrimCrossingTemplate cross P Q tag h domains).boundary := i.isLt
    rw [remapVertex,ite_eq_left port]
    exact (C.numberedQrimVertexEquiv_crossingPort site number input component read d i).symm
  · have inside : ¬(qrimTemplateVertexNumber (.inr (.inl i))).val <
      (qrimCrossingTemplate cross P Q tag h domains).boundary := by
      change ¬4 + i.val < 4
      omega
    rw [remapVertex,ite_eq_right inside,C.numberedQrimVertexEquiv_insideCrossing]
    change offset + (4 + i.val - 4) = offset + i.val
    omega
  · exact none.elim

end QrimPlacedRows

end SymPlGH.TwoSorted
