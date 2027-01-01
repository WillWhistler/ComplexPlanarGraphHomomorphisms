module

public import SymPlGH.Structure.Primary.SheetRays
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceValues
public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeBoundaryMoments
public import SymPlGH.FiniteType.ClosedComponents
public import PlanarHom.FisherTrianglePermutation
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# A sorted two-mark gadget as an official bare gadget

Lemma 11.2 (at each inner vertex the sum runs over physical twins), the first step of the
factorization read on the sheet: a plane graph with two ordered marks on the row shore whose
sorts alternate along every edge is numbered by its shores, with the edges from the column shore
reversed. This is an official gadget of the bare palette of the phased block with the same ports.

* `markedOccurrence`: the occurrence graph of the reversed graph, sides read from the sorts.
* `markedPortDrawing`: the ordered drawing, with the reversed curves.
* `markedBareGadget`: the official gadget with no marks.
* `markedBareGadget_tensor`: its tensor at row colours is the typed value of the native table.
* `GraphPortsConnected`, `PortsConnected`, `markedBareGadget_connected`: a connected graph gives a
  gadget whose two ports lie in one component reaching every vertex.
* `markedBareGadget_degree`: the ports keep their degrees.
* `weightedPinnedGraphValue_reverseWhere`, `eqvGen_reverseWhere`, `degree_reverseWhere`: edge
  reversal keeps the symmetric weighted sum, connectivity and degrees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph PlanarCounting.Statement
open SymPlGH.FiniteType
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
  (sort : V → Fin 2)

/-- The sort of every vertex; the two marks lie on the row shore. -/
def markedSort : Fin 2 ⊕ V → Fin 2 := Sum.elim (fun _ => 0) sort

/-- The shore of a vertex, `true` on the column shore. -/
def markedSide (u : Fin 2 ⊕ V) : Bool := decide (markedSort sort u = 1)

omit [Fintype V] [Fintype E] in
/-- The shore tag of the marked side of a vertex is its marked sort. -/
theorem boolShoreTag_markedSide (u : Fin 2 ⊕ V) :
    boolShoreTag (markedSide sort u) = markedSort sort u := by
  unfold markedSide boolShoreTag
  rcases Fin.exists_fin_two.mp ⟨markedSort sort u, rfl⟩ with h | h <;> simp [h]

/-- Reverse the edges that start on the column shore. -/
def markedFlip (e : E) : Bool := markedSide sort (G.src e)

variable (proper : ∀ e, markedSort sort (G.src e) ≠ markedSort sort (G.dst e))

omit [Fintype V] [Fintype E] in
include proper in
/-- The two ends of every edge lie on different sides. -/
theorem markedSide_ne (e : E) : markedSide sort (G.src e) ≠ markedSide sort (G.dst e) := by
  intro h
  apply proper e
  rw [← boolShoreTag_markedSide, h, boolShoreTag_markedSide]

omit [Fintype V] [Fintype E] in
/-- The occurrence graph: the reversed graph with its sides. -/
def markedOccurrence : ShoreOccurrenceGraph (Fin 2 ⊕ V) E where
  graph := G.reverseWhere (markedFlip G sort)
  side := markedSide sort
  sourceLeft e := by
    have cross := markedSide_ne G sort proper e
    cases src : markedSide sort (G.src e) <;> cases dst : markedSide sort (G.dst e) <;>
      simp_all [markedFlip, MultiGraph.reverseWhere]
  targetRight e := by
    have cross := markedSide_ne G sort proper e
    cases src : markedSide sort (G.src e) <;> cases dst : markedSide sort (G.dst e) <;>
      simp_all [markedFlip, MultiGraph.reverseWhere]

/-- The two marks as ports. -/
def markedPorts : Fin 2 ↪ Fin 2 ⊕ V := ⟨Sum.inl, Sum.inl_injective⟩

/-- The ordered drawing of the reversed graph. -/
def markedPortDrawing (D : OrderedBoundaryDrawing G) :
    OrderedPortDrawing (markedOccurrence G sort proper).graph (markedPorts (V := V)) :=
  ⟨D.drawing.reorient (markedFlip G sort) (fun _ => rfl) (fun _ => rfl),
    fun u => by
      rcases u with i | v
      · exact (D.boundaryAxis i).ge
      · exact (D.privateVertices v).le,
    fun e time interior => D.privateCurves e _ (PlaneDrawing.orientedTime_inside _ time interior),
    D.boundaryAxis, D.boundaryOrder⟩

variable {F : ExactFieldPresentation} {l r c d : ℕ} (TD : TwinPhaseCompletionData F l r c d)

/-- **The official bare gadget** of a sorted two-mark graph: the numbered reversed graph with
no marks, its two marks as ordered row ports. -/
def markedBareGadget (D : OrderedBoundaryDrawing G) :
    ResidueBoundaryGadget TD.bareBoundaryPalette (fun _ : Fin 2 => false) :=
  ⟨noFieldsInput TD.originalPresentation
      ((markedOccurrence G sort proper).planeInput (markedPortDrawing G sort proper D).drawing),
    (markedOccurrence G sort proper).portNumber markedPorts,
    fun i => (markedOccurrence G sort proper).vertexNumber_side (markedPorts i),
    (markedOccurrence G sort proper).planeInput_ordered (markedPortDrawing G sort proper D),
    ⟨fun _ _ => by simp [TwinPhaseCompletionData.bareBoundaryPalette, Nat.mod_one],
     fun _ _ => by simp [TwinPhaseCompletionData.bareBoundaryPalette, Nat.mod_one]⟩⟩

omit [Fintype V] in
/-- Reversing edges does not change a weighted pinned sum with a symmetric kernel. -/
theorem weightedPinnedGraphValue_reverseWhere {C K Port : Type} [Fintype C] [CommSemiring K]
    [Fintype (Fin 2 ⊕ V)] (H : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (flip : E → Bool)
    (kernel : C → C → K) (symm : ∀ a b, kernel a b = kernel b a) (field : Fin 2 ⊕ V → C → K)
    (ports : Port → Fin 2 ⊕ V) (pins : Port → C) [Fintype Port] :
    weightedPinnedGraphValue (H.reverseWhere flip) kernel field ports pins =
      weightedPinnedGraphValue H kernel field ports pins := by
  unfold weightedPinnedGraphValue
  refine Finset.sum_congr rfl fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  cases h : flip e <;> simp [MultiGraph.reverseWhere, h, symm]

set_option backward.isDefEq.respectTransparency false in
/-- **The tensor of the bare gadget** at row colours is the typed value of the native table. -/
theorem markedBareGadget_tensor (D : OrderedBoundaryDrawing G) (x y : Fin l) :
    (markedBareGadget G sort proper TD D).tensor ![Sum.inl x, Sum.inl y] =
      typedBoundaryGraphValue G (fun _ => Matrix.of TD.nativeTable) nativeColourTag
        (markedSort sort) ![finSumFinEquiv (Sum.inl x), finSumFinEquiv (Sum.inl y)] := by
  let Occ := markedOccurrence G sort proper
  let H := markedBareGadget G sort proper TD D
  let pins : Fin 2 → Fin l ⊕ Fin r := ![Sum.inl x, Sum.inl y]
  let W (u : Fin 2 ⊕ V) : Fin (l + r) → F.K := sideSupportedWeight (Occ.side u) (fun _ => 1)
  have read := Occ.weightedPinnedGraphValue_eq_numbered Occ.numbering Occ.vertexNumber_side
    TD.originalPresentation.block (fun _ _ => 1) markedPorts (fun _ : Fin 2 => false) (fun _ => rfl)
    pins
  have numbered : H.tensor pins = weightedPinnedGraphValue Occ.graph
      (symmetricBlock TD.originalPresentation.block) W markedPorts (finSumFinEquiv ∘ pins) := by
    rw [H.tensor_eq_weightedRead, read]
    rfl
  change H.tensor pins = _
  rw [numbered]
  change weightedPinnedGraphValue (G.reverseWhere (markedFlip G sort)) _ W Sum.inl _ = _
  rw [weightedPinnedGraphValue_reverseWhere G _ _ (symmetricBlock_symmetric _), weightedPinnedGraphValue_inl]
  have fits : ∀ i, nativeColourTag (![finSumFinEquiv (Sum.inl x), finSumFinEquiv (Sum.inl y)] i :
      Fin (l + r)) = markedSort sort (Sum.inl i) := by
    intro i
    fin_cases i <;> simp [markedSort]
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
  refine Finset.sum_congr rfl fun f _ => ?_
  have pinsEq : (finSumFinEquiv ∘ pins) = ![finSumFinEquiv (Sum.inl x), finSumFinEquiv (Sum.inl y)] := by
    funext i
    fin_cases i <;> rfl
  change (∏ u : Fin 2 ⊕ V, (W u (Sum.elim (finSumFinEquiv ∘ pins) f u) : F.K)) *
      ∏ e, (TD.nativeTable (Sum.elim (finSumFinEquiv ∘ pins) f (G.src e))
        (Sum.elim (finSumFinEquiv ∘ pins) f (G.dst e)) : F.K) = _
  rw [Fintype.prod_sum_type, pinsEq]
  have ports : ∀ i : Fin 2, W (Sum.inl i) ((finSumFinEquiv ∘ pins) i) = 1 := by
    intro i
    fin_cases i <;> simp [W, sideSupportedWeight, Occ, markedOccurrence, markedSide, markedSort,
      pins, boolShoreTag]
  have privates : ∀ v : V, W (Sum.inr v) (f v) =
      if nativeColourTag (f v) = markedSort sort (Sum.inr v) then 1 else 0 := by
    intro v
    simp only [W, sideSupportedWeight]
    rw [show Occ.side (Sum.inr v) = markedSide sort (Sum.inr v) from rfl, boolShoreTag_markedSide]
  simp only [Sum.elim_inl, Sum.elim_inr, privates]
  rw [Finset.prod_eq_one (fun i _ => (pinsEq ▸ ports i)), one_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.prod_congr rfl fun v _ => by split_ifs <;> rfl

omit [Fintype V] [Fintype E] in
/-- Reversing edges keeps connectivity. -/
theorem eqvGen_reverseWhere {W : Type} (H : PlanarHom.MultiGraph W E) (flip : E → Bool) {u v : W}
    (h : Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep H.src H.dst) u v) :
    Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep (H.reverseWhere flip).src
      (H.reverseWhere flip).dst) u v := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, rfl, rfl⟩ := hab
    cases hf : flip e
    · exact Relation.EqvGen.rel _ _ ⟨e, by simp [MultiGraph.reverseWhere, hf],
        by simp [MultiGraph.reverseWhere, hf]⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, by simp [MultiGraph.reverseWhere, hf],
        by simp [MultiGraph.reverseWhere, hf]⟩)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Two ports in one component of a plane input, every vertex reaching a port. -/
def GraphPortsConnected (g : PlaneInput) (ports : Fin 2 ↪ Fin g.val.leftVertices ⊕ Fin g.val.rightVertices) :
    Prop :=
  g.ReachesBoundary ports ∧
    Relation.EqvGen
      (SymPlGH.Algorithm.Pfaffian.EndpointStep (g.val.toGraph (Classical.choose g.property)).src
        (g.val.toGraph (Classical.choose g.property)).dst)
      (ports 0) (ports 1)

/-- The two ports of a gadget are connected. -/
def PortsConnected {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget R word) : Prop :=
  GraphPortsConnected H.input.graph H.ports

set_option backward.isDefEq.respectTransparency false in
/-- **A connected sorted graph gives a connected bare gadget.** -/
theorem markedBareGadget_connected (D : OrderedBoundaryDrawing G) (conn : GraphConnected G) :
    PortsConnected (markedBareGadget G sort proper TD D) := by
  let Occ := markedOccurrence G sort proper
  have step (u v : Fin 2 ⊕ V) : Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep
      (toPlanarHomGraph (Occ.code.toGraph Occ.code_valid)).src
      (toPlanarHomGraph (Occ.code.toGraph Occ.code_valid)).dst)
      (Occ.numbering.vertex u) (Occ.numbering.vertex v) :=
    eqvGen_map Occ.graph _ Occ.numbering.vertex Occ.numbering.edge Occ.numbering.src_eq
      Occ.numbering.dst_eq (eqvGen_reverseWhere G (markedFlip G sort) (conn u v))
  constructor
  · intro w
    refine ⟨_, ⟨0, rfl⟩, ?_⟩
    have := step (Occ.numbering.vertex.symm w) (Sum.inl 0)
    rw [Equiv.apply_symm_apply] at this
    exact this
  · exact step (Sum.inl 0) (Sum.inl 1)

omit [Fintype V] in
/-- Reversing edges keeps the degree of every vertex. -/
theorem degree_reverseWhere {W : Type} (H : PlanarHom.MultiGraph W E) (flip : E → Bool)
    (v : W) : (H.reverseWhere flip).degree v = H.degree v := by
  simp only [PlanarHom.MultiGraph.degree, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h : flip e <;> by_cases src : H.src e = v <;> by_cases dst : H.dst e = v <;>
    simp [MultiGraph.reverseWhere, h, src, dst]

/-- The ports of the bare gadget keep their degrees. -/
theorem markedBareGadget_degree (D : OrderedBoundaryDrawing G) (i : Fin 2) :
    TwinPhaseCompletionData.boundaryVertexDegree (markedBareGadget G sort proper TD D).input.graph.val
      ((markedBareGadget G sort proper TD D).ports i) = G.degree (Sum.inl i) :=
  ((markedOccurrence G sort proper).vertexDegree_numbered (Sum.inl i)).trans
    (degree_reverseWhere G (markedFlip G sort) (Sum.inl i))

end SymPlGH.Decision.Primary
