module

public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompatEntries
public import SymPlGH.Even.Direct.Route.RouteElimNodes

/-!
# The segments of the ports of the route are typed

Lemma 14.34, read at the typed datum (Lemma 14.24).

Every vertex of the respelled terminal state of the route has a node in the decorated replay with its row and one run
per segment of each port (`exists_mem_nodesFromM`, `lens_nodePortsDecoF`). Every run of such a node is typed at the
lifts of the elimination (`portsTypedL_routeNodes`), so the node of every segment of every port of the state is typed by
some twist, at the start readers `routeStart` of the compiled state (`routePorts_typed`): the premise `hPT` of
`compatZ_routeE`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Lists

/-- **Related lists are related at every index below their length.** -/
theorem forall₂_getD_lt {α β : Type} {r : α → β → Prop} (a : α) (b : β) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ k < l₁.length, r (l₁.getD k a) (l₂.getD k b)
  | _, _, .nil, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _, .cons h _, 0, _ => h
  | _, _, .cons _ t, k + 1, hk => forall₂_getD_lt a b t k (by simpa using hk)

/-- Mapping every list of a list of lists keeps the length of each. -/
theorem length_getD_map_map {α β : Type} (f : α → β) (L : List (List α)) (k : ℕ) :
    ((L.map (List.map f)).getD k []).length = (L.getD k []).length := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[k]? <;> simp

end Lists

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)

/-- **Every vertex has an instrumented node with its row**, its runs those of the vertex with shifted frames. -/
theorem exists_mem_nodesFromM (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex), ∀ v ∈ vs,
    ∃ n ∈ nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs,
      n.1 = v.2 ∧ ∃ b, n.2.1.2.1 = (nodePorts p v).map (List.map (AccTerm.shiftFrame b))
  | _, [], v, hv => absurd hv List.not_mem_nil
  | base, w :: vs, v, hv => by
      simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons, List.mem_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨_, Or.inl rfl, rfl, base, rfl⟩
      · obtain ⟨n, hn, h⟩ := exists_mem_nodesFromM p _ vs v hv
        exact ⟨n, Or.inr hn, h⟩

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

/-- **The nodes of the segments of the ports of the respelled state of the route are typed**
(Lemmas 14.34 and 14.37; the
premise `hPT` of `compatZ_routeE`): under the premises of `portsTypedL_routeNodes`, at the
start readers of the compiled state, every run of every node is typed at the lifts of its row, so the node of every
segment of every port is typed by some twist. -/
theorem routePorts_typed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (wp : CExpr (routeRd X).signature → List ℕ) (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hslots : ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      SlotsAt TL (routeEx X) (routeDecoWords X p) wp (portAt ((routeDeco X p).addrOf (respellState p)) q))
    (hlab : ((routeTypingMarks X p
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
      (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
      (nodeCarriedOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT))).1.map
        Prod.fst).Nodup)
    (hown : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv TL (routeEx X) (routeDecoWords X p) wp
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw
        (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        ((routeDeco X p).rrOf (respellState p))
        (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v), routeDecoNodeMarks X p (respellState p) v))) :
    ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      ∀ s ∈ portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q,
        ∃ u, TypesNode TL (routeEx X).letterOf
          (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
          tw ((routeDeco X p).prog (respellState p)) s.1 u := by
  obtain ⟨hPL, -⟩ := portsTypedL_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL wp tw a₀ hmate hdual hslots
    hlab hown
  intro v hv q hq s hs
  obtain ⟨n, hn, hn1, b, hn2⟩ : ∃ n ∈ routeDecoNodes X hpos p, n.1 = v.2 ∧ ∃ b, n.2.1.2.1 =
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
        (respellState p) v).map (List.map (AccTerm.shiftFrame b)) :=
    exists_mem_nodesFromM _ _ _ _ _ _ _ _ _ _ _ _ 0 _ v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have hF0 : List.Forall₂ (fun q ms => ms.length = ((routeDeco X p).segsOf (respellState p) q.1).length) v.2
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
        (respellState p) v) :=
    lens_nodePortsDecoF (routeDeco X p) (routeDecoFlags X p) (respellState p) v
  have hF := forall₂_getD_lt (0, false) [] hF0 k hk
  rw [List.getD_eq_getElem _ _ hk] at hF
  have hseg : ((routeDeco X p).segsOf (respellState p) v.2[k].1).length =
      (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k]).length := by
    simp [ReplayDeco.segsOf, segPairs, length_portSegsAt]
  have hlen : i < (n.2.1.2.1.getD k []).length := by
    rw [hn2, length_getD_map_map, hF, hseg]
    exact hi
  have hrun := hPL n hn k i ⟨by rw [hn1]; exact hk, hlen⟩
  have h2 : TypesPort TL (routeEx X).letterOf
      (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw
      ((routeDeco X p).prog (respellState p))
      ((portSegsW ((routeDeco X p).segsOf (respellState p)) (n.1.getD k (0, false))).getD i (0, false)) _ := hrun
  have e : portSegsW ((routeDeco X p).segsOf (respellState p)) v.2[k] =
      segPairs (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k]) :=
    portSegsW_segPairs _ _ _
  rw [hn1, List.getD_eq_getElem _ _ hk, e, segPairs, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map] at h2
  exact (exists_typesPort_iff TL (routeEx X).letterOf _ tw _ _ _).mp ⟨_, h2⟩

end Route

end SymPlGH.Record.Direct
