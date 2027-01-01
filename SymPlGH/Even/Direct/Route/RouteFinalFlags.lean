module

public import SymPlGH.Even.Direct.Cut.CutStartRouteAt

/-!
# The compiled state of the route at its typing flags and at its reset flags

For Lemma 14.34: at multiple starts and bends one start is chosen on a strand and its slot transported, and every
further start equals the transported slot.

The members of the runs of a row depend on the read flags only at its entering runs (`enterFrames_congr_entering`), and
the instrumented nodes of a state depend on the members of the runs only at its vertices (`nodesFrom_congr_ports`,
`stateNodesW_congr_ports`). On the entering runs of every node of the route the typing flags are the reset flags, so
the members of the runs of its nodes are the same at both (`nodePortsDeco_routeFlags_reset`): a read of a label some
node starts is a bend, and its run carries the frame bound to the member transported along its strand. Hence the
compiled state of the respelled state with its starts is, forgetting the starts, the instrumented compiled expression
of the decorated replay of the route (`routeDecoFinal_fst_decoFinalW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
/-- **The members of the runs of a row depend on the read flags only at the entering runs.** -/
theorem enterFrames_congr_entering (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))
    (rd rd' : ℕ × Bool → List Bool) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      (∀ q ∈ row, ∀ i < (segsQ q).length, ((segsQ q).getD i (0, false, false, 0)).2.2.1 = false →
        (rd q).getD i false = (rd' q).getD i false) →
      enterFrames segsQ rd base row mss = enterFrames segsQ rd' base row mss
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | base, q :: row, ms :: mss, h => by
      simp only [enterFrames]
      congr 1
      · apply List.ext_getElem (by simp)
        intro i h1 _
        have hi : i < (segsQ q).length := by
          simp only [List.length_mapIdx, List.length_zip] at h1
          omega
        simp only [List.getElem_mapIdx, List.getElem_zip]
        by_cases hl : ((segsQ q)[i]).2.2.1 = true
        · simp [hl]
        · have hr := h q (by simp) i hi (by rw [List.getD_eq_getElem _ _ hi]; simpa using hl)
          rw [hr]
      · exact enterFrames_congr_entering segsQ rd rd' _ row mss fun q' hq' => h q' (by simp [hq'])

section Nodes

variable {L : ExactFieldPresentation} {n : ℕ} {S : CouponSignature n} {R₀ : RecordDatum L} {K : Type} [Field K]
  [StarRing K] (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
  (nodePorts nodePorts' : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- **The instrumented nodes of a list of vertices depend on the members of the runs only at those vertices.** -/
theorem nodesFrom_congr_ports (p : MacroState) :
    ∀ (base : ℕ) (vs : List MacroVertex), (∀ v ∈ vs, nodePorts p v = nodePorts' p v) →
      nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs =
        nodesFrom X NT T progOf addrOf raOf capOf nodePorts' nodeTurns nodeCarried p base vs
  | _, [], _ => rfl
  | base, v :: vs, h => by
      simp only [nodesFrom]
      rw [h v (by simp), nodesFrom_congr_ports p _ vs fun w hw => h w (by simp [hw])]

/-- **The instrumented nodes of a state depend on the members of the runs only at its vertices.** -/
theorem stateNodesW_congr_ports (p : MacroState) (h : ∀ v ∈ p.1.2.2, nodePorts p v = nodePorts' p v) :
    stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p =
      stateNodesW X NT T progOf addrOf raOf capOf nodePorts' nodeTurns nodeCarried p :=
  nodesFrom_congr_ports X NT T progOf addrOf raOf capOf nodePorts nodePorts' nodeTurns nodeCarried p 0 _ h

end Nodes

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The members of the runs of the nodes of the route are the same at the typing flags and at the reset flags**
(Lemma 14.34): the flags agree on the entering runs, and the other runs keep their members. -/
theorem nodePortsDeco_routeFlags_reset {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) :
    nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
        (respellState p) v =
      nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf
        ((routeDeco X p).resetFlags (routeTableSide X).NT) (respellState p) v := by
  unfold nodePortsDeco
  refine enterFrames_congr_entering _ _ _ 0 v.2 _ fun q hq i hi hl => ?_
  have hi' : i < ((routeDeco X p).portSegs (respellState p) q).length := hi
  have hent : ((routeDeco X p).entOf (respellState p) q).getD i false = true := by
    unfold ReplayDeco.entOf
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi')]
    rw [List.getD_eq_getElem _ _ hi] at hl
    simp only [List.getElem_map, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact hl
  exact route_typingFlags_reset X hT hprobes typed hlabels hLC hv q hq i hi' hent

/-- **The compiled state of the route with its starts is the instrumented compiled expression of its decorated
replay** (Lemma 14.34): at the respelled state of a terminal state of the route, the elimination of its nodes
at the typing flags closes, forgetting the starts, to that of its nodes at the reset flags, where every bend carries
the frame bound to the member transported along its strand. -/
theorem routeDecoFinal_fst_decoFinalW {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    (routeDecoFinal X hpos p).1 =
      decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p) := by
  unfold routeDecoFinal decoNodesFinal decoFinalW finalW
  rw [closeNodesM_fst, eliminateM_map]
  erw [decoNodesM_map]
  rw [
    stateNodesW_congr_ports (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf
        ((routeDeco X p).resetFlags (routeTableSide X).NT)) _ _ (respellState p)
      fun v hv => nodePortsDeco_routeFlags_reset X hT hprobes typed hlabels hLC hv]
  rfl

end Route

end SymPlGH.Record.Direct
