module

public import SymPlGH.Problem.Masked.MaskedAnnulusPlacement
public import SymPlGH.Problem.Masked.MaskedAnnulusLayerValue
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering
public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicBundle
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# The literal numbered annulus on a marked host

All old marks stay at their original vertices. The new radial sites
carry the mask and the sector sites have empty words. A conjugate edge
is emitted by replicating its one numbered occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (H : ResidueBoundaryGadget R (fun _ : Fin 4 => false))

/-- The vertices of the host. -/
abbrev OldSite := ShoreVertices H.input.graph.val
/-- The vertices of the host and of the annulus. -/
abbrev Site := OldSite H ⊕ NewSite
/-- The edges of the host and of the annulus. -/
abbrev Occurrence := Fin H.input.graph.val.edges.length ⊕ Edge

/-- The original host graph. -/
abbrev original := toPlanarHomGraph
  (H.input.graph.val.toGraph (Classical.choose H.input.graph.property))

/-- The shore of a site. -/
def side : Site H → Bool
  | .inl v => shoreSide v
  | .inr (.outer _) => false
  | .inr (.radial _) => true
  | .inr (.sector _) => true

/-- The occurrence graph of the host with the annulus. -/
def occurrenceGraph : ShoreOccurrenceGraph (Site H) (Occurrence H) where
  graph := augment H.ports (original H)
  side := side H
  sourceLeft := by
    rintro (e | e)
    · rfl
    · cases e with
      | radial i b => cases b <;> simp [augment,graph,attachSite,side,H.typed]
      | sector i k => fin_cases k <;> simp [augment,graph,attachSite,side,H.typed]
  targetRight := by
    rintro (e | e)
    · rfl
    · cases e <;> rfl

/-- The ordered drawing of the annulus layer. -/
def orderedLayer : OrderedPortDrawing (occurrenceGraph H).graph (outerPorts (OldSite H)) :=
  let drawing := Classical.choose H.ordered
  let proof := Classical.choose_spec H.ordered
  Classical.choice (exists_augment_ordered H.ports (G := original H)
    ⟨drawing,proof.1,proof.2.1,proof.2.2.1,proof.2.2.2⟩)

/-- The left marks of a site. -/
def leftWord : Site H → List (Fin P.leftFields.length)
  | .inl (.inl i) => H.input.leftMarks i
  | _ => []

/-- The right marks of a site under the mask. -/
def rightWord (mask : Fin P.rightFields.length) : Site H → List (Fin P.rightFields.length)
  | .inl (.inr i) => H.input.rightMarks i
  | .inr (.radial _) => [mask]
  | _ => []

/-- The one-occurrence layer, before substituting the conjugate edges. -/
def layerInput (mask : Fin P.rightFields.length) : FieldedInput P where
  graph := (occurrenceGraph H).planeInput (orderedLayer H).drawing
  leftMarks i := leftWord H ((occurrenceGraph H).vertexNumber.symm (.inl i))
  rightMarks i := rightWord H mask ((occurrenceGraph H).vertexNumber.symm (.inr i))

/-- The bundle multiplicity of an edge. -/
def bundleCount (period : ℕ) : Occurrence H → ℕ :=
  Sum.elim (fun _ => 1) (copies period)

/-- The bundle multiplicity of a numbered edge. -/
def numberedBundleCount (period : ℕ) : Fin (occurrenceGraph H).code.edges.length → ℕ :=
  bundleCount H period ∘ (occurrenceGraph H).edgeNumber.symm

/-- The bundled fielded input. -/
def bundledInput (period : ℕ) (mask : Fin P.rightFields.length) : FieldedInput P :=
  (layerInput H mask).replicateEdgeOccurrences (numberedBundleCount H period)

/-- The four ports of the bundled input. -/
def bundledPorts : Fin 4 ↪ ShoreVertices (occurrenceGraph H).code :=
  (occurrenceGraph H).portNumber (outerPorts (OldSite H))

/-- All four bundled terminals lie on the left shore. -/
theorem bundledPorts_left (i : Fin 4) : shoreSide (bundledPorts H i) = false :=
  (occurrenceGraph H).vertexNumber_side ((outerPorts (OldSite H)) i)

/-- The bundled annulus input has ordered boundary with respect to the bundled terminals. -/
theorem bundledInput_ordered (period : ℕ) (mask : Fin P.rightFields.length) :
    (bundledInput H period mask).graph.HasOrderedBoundary (bundledPorts H) :=
  PlaneInput.HasOrderedBoundary.replicateEdgeOccurrences _ ((occurrenceGraph H).planeInput_ordered
    (orderedLayer H)) (numberedBundleCount H period)

end SymPlGH.TwoSorted.MaskedAnnulusLayer
