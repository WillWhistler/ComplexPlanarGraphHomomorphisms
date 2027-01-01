module

public import SymPlGH.Problem.Placed.PlacedQrimFourCycle
public import PlanarHom.FixedGadgetNetworkMachines
public import PlanarHom.TypedGadgetAppendColoredTyping

/-!
# The four original rim ports in a typed template

Number the actual crossing and its four private sites. The ports keep
their order and only the private sites receive intrinsic domain marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.TypedGadgetAppend
open scoped Classical BigOperators Matrix

def QrimCrossingTemplate.privateNumber : Fin 4 ⊕ Empty ≃ Fin 4 := Equiv.sumEmpty _ _
open QrimCrossingTemplate

abbrev QrimCrossingTemplate.vertices := (Equiv.refl (Fin 4)).sumCongr privateNumber

def QrimCrossingTemplate.numberEdges {V E : Type} [Fintype E] (_ : MultiGraph V E) :
    E ≃ Fin (Fintype.card E) := Fintype.equivFin E

/-- A single ordinary template on the original binary labels, with the
reserved sort indicators in the same order as the four private sites. -/
def qrimCrossingTemplate {b : ℕ} (cross row column : Fin b) (tag : Fin 2) (h ut : ℕ) : Template :=
  let graph := qrimCrossingGraph h
  let edges := numberEdges graph
  ofTypedColoredFinGraph (graph.reindex vertices edges) (qrimCrossingLabels cross row column h ∘ edges.symm)
    (fun j => qrimCrossingSort tag (.inr (privateNumber.symm j))) ut

@[simp] theorem qrimCrossingTemplate_boundary {b : ℕ} (cross row column : Fin b) (tag : Fin 2) (h ut : ℕ) :
    (qrimCrossingTemplate cross row column tag h ut).boundary = 4 := rfl

@[simp] theorem qrimCrossingTemplate_privateCount {b : ℕ}
    (cross row column : Fin b) (tag : Fin 2) (h ut : ℕ) :
    (qrimCrossingTemplate cross row column tag h ut).privateCount = 4 := rfl

/-- Read the sort at each numbered vertex of the typed template. -/
def qrimTemplateSort (tag : Fin 2) (u : ℕ) : Fin 2 :=
  if hu : u < 4 + 4 then qrimCrossingSort tag (vertices.symm (finSumFinEquiv.symm ⟨u,hu⟩)) else tag

@[simp] theorem qrimTemplateSort_numbered (tag : Fin 2) (v : Fin 4 ⊕ (Fin 4 ⊕ Empty)) :
    qrimTemplateSort tag (finSumFinEquiv (vertices v)).val = qrimCrossingSort tag v := by
  simp [qrimTemplateSort]

theorem qrimTemplateSort_atPort (tag : Fin 2) (i : Fin 4) :
    qrimTemplateSort tag i.val = qrimCrossingSort tag (.inl i) :=
  qrimTemplateSort_numbered tag (.inl i)

theorem qrimCrossingTemplate_typed {b : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop)
    (cross row column : Fin b) (tag : Fin 2) (h ut : ℕ)
    (crossAt : B cross tag (1-tag)) (rowAt : B row tag tag) (colAt : B column (1-tag) (1-tag)) :
    TemplateTyping (ut := ut) B (qrimCrossingTemplate cross row column tag h ut) (qrimTemplateSort tag) := by
  let graph := qrimCrossingGraph h
  let edges := numberEdges graph
  let H := graph.reindex vertices edges
  let labels := qrimCrossingLabels cross row column h ∘ edges.symm
  let marks (j : Fin 4) := qrimCrossingSort tag (.inr (privateNumber.symm j))
  change TemplateTyping (ut := ut) B (ofTypedColoredFinGraph H labels marks ut) (qrimTemplateSort tag)
  refine ⟨ofTypedColoredFinGraph_valid H labels marks ut, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [ofTypedColoredFinGraph]
    · intro i hi hj
      have within : i < 4 := by simpa [ofTypedColoredFinGraph] using hi
      simp only [ofTypedColoredFinGraph,List.getElem_ofFn,List.getElem_map,List.getElem_range]
      exact congrArg (fun s : Fin 2 => (4+i,ut+s.val))
        (qrimTemplateSort_numbered tag (.inr (privateNumber.symm ⟨i,within⟩))).symm
  · intro a ha
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    change B (qrimCrossingLabels cross row column h (edges.symm e))
      (qrimTemplateSort tag (finSumFinEquiv (vertices (graph.src (edges.symm e)))).val)
      (qrimTemplateSort tag (finSumFinEquiv (vertices (graph.dst (edges.symm e)))).val)
    simp only [qrimTemplateSort_numbered]
    exact qrimCrossingLabels_placed B cross row column tag h crossAt rowAt colAt _

/-- Transport the original ordered drawing to the exact numbered graph. -/
theorem qrimCrossingTemplate_planar {b : ℕ} (B : Fin b → Fin 2 → Fin 2 → Prop)
    (cross row column : Fin b) (tag : Fin 2) (h ut : ℕ)
    (crossAt : B cross tag (1-tag)) (rowAt : B row tag tag) (colAt : B column (1-tag) (1-tag)) :
    (qrimCrossingTemplate cross row column tag h ut).code.PlanarValid b (ut+2) := by
  let graph := qrimCrossingGraph h
  let edges := numberEdges graph
  let H := graph.reindex vertices edges
  let labels := qrimCrossingLabels cross row column h ∘ edges.symm
  let marks (j : Fin 4) := qrimCrossingSort tag (.inr (privateNumber.symm j))
  let T := ofTypedColoredFinGraph H labels marks ut
  have typing := qrimCrossingTemplate_typed B cross row column tag h ut crossAt rowAt colAt
  obtain ⟨drawing⟩ := exists_qrimCrossingDrawing h
  change T.code.PlanarValid b (ut+2)
  exact (planarValid_iff _ typing.valid).mpr
    ⟨drawing.drawing.transport ((graph.reindexEquiv vertices edges).trans
      (ofTypedColoredFinGraphIncidenceEquiv H labels marks ut))⟩

theorem qrimCrossingTemplate_value {C K : Type} [Fintype C] [CommSemiring K] {b ut : ℕ}
    (M : Fin b → Matrix C C K) (U : Fin (ut+2) → C → K) (colour : C → Fin 2)
    (domain : ∀ t c, U (Fin.natAdd ut t) c = if colour c = t then 1 else 0)
    (cross row column : Fin b) (tag : Fin 2) (h : ℕ)
    (x : Fin 4 → C) (fits : ∀ i, colour (x i) = qrimCrossingSort tag (.inl i)) :
    templateSignature (qrimCrossingTemplate cross row column tag h ut) M U x =
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross row column h)
        colour (qrimCrossingSort tag) x := by
  let graph := qrimCrossingGraph h
  let edges := numberEdges graph
  let H := graph.reindex vertices edges
  let labels := qrimCrossingLabels cross row column h ∘ edges.symm
  let marks (j : Fin 4) := qrimCrossingSort tag (.inr (privateNumber.symm j))
  change (∑ y : Fin 4 → C, factor (ofTypedColoredFinGraph H labels marks ut).code M U (mergeColor x y)) = _
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
  have choices :
      @Pi.instFintype (Fin 4 ⊕ Empty) (fun _ => C) (fun a b => Classical.propDecidable (a = b)) _ _ =
        @Pi.instFintype (Fin 4 ⊕ Empty) (fun _ => C) instDecidableEqSum _ _ :=
    Subsingleton.elim _ _
  rw [choices]
  apply Fintype.sum_equiv (privateNumber.symm.arrowCongr (Equiv.refl C))
  intro y
  rw [ofTypedColoredFinGraph_factor]
  congr 1
  · apply Fintype.prod_equiv privateNumber.symm
    intro j
    rw [domain]
    have assign : (privateNumber.symm.arrowCongr (Equiv.refl C)) y (privateNumber.symm j) = y j := by
      change y (privateNumber (privateNumber.symm j)) = y j
      rw [Equiv.apply_symm_apply]
    rw [assign]
    have mark : qrimCrossingSort tag (Sum.inr (privateNumber.symm j)) = marks j := rfl
    rw [mark]
    by_cases side : colour (y j) = marks j <;> simp [side]
  · apply Fintype.prod_equiv edges.symm
    intro e
    have read (v : Fin 4 ⊕ (Fin 4 ⊕ Empty)) :
        Sum.elim x y (vertices v) = Sum.elim x ((privateNumber.symm.arrowCongr (Equiv.refl C)) y) v := by
      cases v <;> rfl
    change M (qrimCrossingLabels cross row column h (edges.symm e))
      (Sum.elim x y (vertices (graph.src (edges.symm e))))
      (Sum.elim x y (vertices (graph.dst (edges.symm e)))) = _
    rw [read,read]
    rfl

/-- Use the ordinary costed table appender at the four printed ports. -/
theorem fp_attachQrimCrossingTemplate {b : ℕ} (cross row column : Fin b) (tag : Fin 2) (h ut : ℕ) :
    FP (MixedCode.encoding.prod BitEncoding.nat.list) MixedCode.encoding
      (fun p => attachTemplate (qrimCrossingTemplate cross row column tag h ut) p.1 p.2) :=
  fp_attachTemplate _

end SymPlGH.TwoSorted
