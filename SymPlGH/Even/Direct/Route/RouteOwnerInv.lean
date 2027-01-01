module

public import SymPlGH.Even.Direct.Elim.ElimOwnerDeco
public import SymPlGH.Even.Direct.Elim.ElimOwnerUntw
public import SymPlGH.Even.Direct.Elim.ElimOwnerAnchorRuns
public import SymPlGH.Even.Direct.Elim.ElimOwnerSidesTerminal
public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerRoute
public import SymPlGH.Even.Direct.Route.RouteOwnerShape
public import SymPlGH.Even.Direct.Route.RouteOwnerVars
public import SymPlGH.Even.Direct.Route.RouteOwnerTIn
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.OwnStartsRoute

/-!
# The owner nodes of the route in order for the typing at the twists of the frames

Lemma 12.1 and Section 14, at the typed datum (Lemma 14.37).

At the respelled terminal state of the route every owner node of the decorated replay of the route is in order for the
typing at the twists of the frames (`elimInv_routeOwner`, the premise `hown` of `portsTypedL_routeNodes`): its compiled
recipe composes its letters with untwisted leaves and writes the word of its row (`ownerWalkShape_route`), the values of
its ends are carried along its cut strands by the factors of the steps (`eval_ownerVal_step`), every end off the rails
lies on a cut strand anchored at the target end of an entering run or at an inner start (`ownerAnchors_terminal`, the
free ends being starts by `anchorEnd_of_freeEnd_route`), the inner starts are typed at the start readers
(`endTyped_ownerInner`), its tables reference segments of one letter (`oneLetterRefs_routeTabVOf`), its read cups and
caps read at the lifts before their letters (`routeDeco_slotsAt`) and its members read only its variables
(`varsBelow_routeDeco_owner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The compiled recipe of an owner of the respelled state with the reads of its strand starts. -/
abbrev routeOwnerExpr (p : MacroState) (v : MacroVertex) (r : Recipe) : CExpr (routeRd X).signature :=
  withReads (readLetterOf (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
    (readEnd (routeDecoProg X p)) ((routeDeco X p).progOf (respellState p)).length
    ((routeDeco X p).addrOf (respellState p)) v.2 (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf
      (respellState p))
    (recipeC (routeTableSide X).NT (routeDecoWords X p) ((routeDeco X p).raOf (respellState p))
      ((routeDeco X p).cutsAt (respellState p)) r)

/-- The oracle values of an owner of the respelled state. -/
abbrev routeOwnerTurns (hpos : ∀ a, 0 < (routeRd X).readerCount a) (p : MacroState) (v : MacroVertex) (r : Recipe) :
    List (ℕ × DecoSel (routeRd X) AccTerm) :=
  passTurns (routeTableSide X).NT (routeDecoWords X p) ((routeDeco X p).raOf (respellState p))
    ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
    (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
    (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
    (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (stripLetterVal (routeDeco X p).segsAt) (respellState p) v) (routeRail X) r 0 0 []

/-- The instrumented node of an owner of the respelled state, before the shift of its frames. -/
abbrev routeOwnerNode (hpos : ∀ a, 0 < (routeRd X).readerCount a) (p : MacroState) (v : MacroVertex) (r : Recipe) :
    NodeW (routeRd X) :=
  (routeOwnerExpr X p v r,
    nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
      (respellState p) v,
    routeOwnerTurns X hpos p v r,
    nodeCarriedOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      ((routeDeco X p).resetFlags (routeTableSide X).NT)
      (respellState p) v)

/-- The values of the ends of an owner of the respelled state, carried from its anchor values. -/
abbrev routeOwnerVal (p : MacroState) (v : MacroVertex) (r : Recipe) : (ℕ × ℕ) × Bool → AccTerm :=
  ownerVal (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (routeRail X) (routeTableSide X).NT (routeDecoWords X p)
    ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
    ((routeDeco X p).segsAt (respellState p)) (respellState p)
    (anchorValue (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (routeRail X) (routeTableSide X).NT
      (respellState p) v r)
    v r

/-- **An owner node of the route is in order for the typing at the twists of the frames** (Lemma 12.1 and Sections 13
and 14), its frames placed after any base `b`, at the coordinates `routeTurnCoords` of the turn slots and any lifted
letters whose dual letters permute by the inverse and keep their sorts, when its tables read their joined ends off the
rails together (`htab`) and are untwisted (`htabU`), its members are the values of the target ends of their runs
(`hmem`), its read runs are typed (`hread`), the entering runs with a frame anchoring a leaving run have the smaller
rank (`hrank`) and its oracle values satisfy their conditions (`hturns`). -/
theorem elimInv_routeOwner {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (st : ℕ × ℕ → H × Fin (routeRd X).letters) (tw : ℕ → H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    (htab : ∀ c ∈ recipeTriples r, ∀ e e', Expr.joinPartner (respellState p).1.1 (routeTableSide X).NT.listOne
      (CutGraph.routeTsrc X) (.coupon c.1 c.2.1 c.2.2) e = some e' →
        routeRail X (((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) e.1.1)).getD e.1.2
          (0, false)) = false →
        TabJoined TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) (routeDecoProg X p) ((routeDeco X p).segsAt (respellState p))
          c e e')
    (htabU : ∀ c ∈ recipeTriples r, (routeTableSide X).NT.listOne c.1 = true →
      wordPerm TL.σ (((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) c.2.2)).map
        (routeEx X).letterOf) =
      wordPerm TL.σ (((routeDecoWords X p).word ((routeDeco X p).raOf (respellState p) c.2.1)).map
        (routeEx X).letterOf))
    (hmem : ∀ k i (hk : k < v.2.length),
      i < (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k]).length → ∀ leaf fr : ℕ → H,
      (((nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
        (respellState p) v).getD k []).getD i .one).eval leaf fr =
        (routeOwnerVal X p v r (runEnd ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).segsAt (respellState p)) (respellState p).1.1 r v.2 k i)).eval leaf fr)
    (hread : ∀ (ρ : H) (leaf fr : ℕ → H),
      LeafAt TL (routeEx X) (routeDecoWords X p) (routeOwnerExpr X p v r) ρ leaf →
      ReadsAt TL (routeEx X) (routeDecoWords X p) st (routeDecoNodeMarks X p (respellState p) v)
        (routeOwnerExpr X p v r) ρ →
      ∀ k i, RunIdx v.2 (routeOwnerNode X hpos p v r) k i →
        RunEnt ((routeDeco X p).entOf (respellState p)) v.2 k i → ¬ RunFrame (routeOwnerNode X hpos p v r) k i →
        StRun TL (routeEx X) (routeDecoWords X p) st tw (routeDecoProg X p)
          (fun e => segPairs ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) e)))
          ((routeDeco X p).addrOf (respellState p)) v.2 (routeOwnerNode X hpos p v r) ρ leaf fr k i)
    (hrank : ∀ k i k' i' (hk : k < v.2.length),
      i < (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k]).length → ∀ (hk' : k' < v.2.length),
      i' < (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
        v.2[k']).length →
      ¬ RunEnt ((routeDeco X p).entOf (respellState p)) v.2 k i →
      RunEnt ((routeDeco X p).entOf (respellState p)) v.2 k' i' → RunFrame (routeOwnerNode X hpos p v r) k' i' →
      ownerAnchor (respellState p).1.1 (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (routeRail X)
          (ownerLab (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (respellState p) v) r
          (runEnd ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
            (respellState p).1.1 r v.2 k i) =
        runEnd ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
          (respellState p).1.1 r v.2 k' i' →
      runRank ((routeDeco X p).rrOf (respellState p)) v.2 k' i' <
        runRank ((routeDeco X p).rrOf (respellState p)) v.2 k i)
    (hturns : ∀ (ρ : H) (leaf fr : ℕ → H),
      LeafAt TL (routeEx X) (routeDecoWords X p) (routeOwnerExpr X p v r) ρ leaf →
      TurnVals TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt) (respellState p) v) (routeRail X) (routeTurnCoords X p) st tw
        (routeDecoProg X p) (respellState p).1.1 (fun e => (routeOwnerVal X p v r e).eval leaf fr) leaf fr ρ r 0 0 [])
    (b : ℕ) :
    ElimInv TL (routeEx X) (routeDecoWords X p) (routeTurnCoords X p) st tw (routeDecoProg X p)
      ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).addrOf (respellState p))
      ((routeDeco X p).entOf (respellState p)) ((routeDeco X p).rrOf (respellState p))
      (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v),
        routeDecoNodeMarks X p (respellState p) v)) := by
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hws : ∀ a, ((routeDecoProg X p).word a).map Prod.fst = (routeDecoWords X p).word a :=
    fun a => word_eraseDecorated _ a
  have hOnce := hB.once v hv r hr
  -- the facts of the starts of the owner
  have F := (ownerLiveFacts_route X hT hprobes typed hlabels hLC hshp (routeLetterCup X) (fun _ _ _ _ _ _ => none)
    (fun _ => rfl) (fun v' _ r' _ => recipeCapsRead_datumExpansionAt _ _ _ _ _ _ _ r')
    (routeOccTarget_offRail X hT hprobes typed hlabels hshp)
    (routeDeco_inputUnit X hT hprobes typed hlabels hLC) v hv r hr).start
  -- the shape of the owner
  have hS := ownerWalkShape_route X hT hprobes typed hlabels hLC hshp TL hv hr htab
    (leavesUntwisted_recipeC TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) hmate r htabU)
  -- the source of the recipe is empty
  have hsrc : Expr.srcPos (respellState p).1.1 r = [] := by
    have h := F.srcEnds
    unfold Expr.srcEnds at h
    simpa using h
  have hstarts : ∀ s ∈ labelStarts (respellState p), (routeDeco X p).addrOf (respellState p) s.1 <
      ((routeDeco X p).progOf (respellState p)).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1
  refine elimInv_decoOwner (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoFlags X p) TL (routeLetterCup X) st tw (routeDecoNodeMarks X p) (respellState p) v hr b ?_
    (varsBelow_routeDeco_owner X p v hr)
  refine stOK_owner hmate (routeLetterCup X) (routeLetterCap X) (fun _ => rfl) (fun w hw => ?_)
    (fun w => readSlots_wordCap_of (readSlots_letterCapOf _ _) w) hS hsrc
    (readLetterOf (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
    (readEnd (routeDecoProg X p)) ((routeDeco X p).progOf (respellState p)).length
    (portWordAt_empty (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p) hstarts)
    (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
    (fun s hs _ => routeDeco_readCuts X hT hprobes s hs) _ _ _ _ _
    (forall₂_enterFrames _ _ 0 v.2 _ (forall₂_runsDeco _ _ _ v.2))
    ((routeDeco X p).entOf (respellState p)) ((routeDeco X p).rrOf (respellState p))
    (routeDecoNodeMarks X p (respellState p) v) (routeOwnerVal X p v r)
    (fun u x y h leaf fr => eval_ownerVal_step hB.segs hv hr hOnce _ _ _ _ _ leaf fr u x y h) hmem ?_
    (ownerAnchor (respellState p).1.1 (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (routeRail X)
      (ownerLab (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (respellState p) v) r)
    (OwnerInner (respellState p).1.1 (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (ownerLab (routeTableSide X).NT.listOne (CutGraph.routeTsrc X)
        (respellState p) v) r)
    (ownerAnchors_terminal hB.segs (routeEx X) _ hB.coupons hv hr hOnce (routeRail_dualLetter X)
      (routeTable X (routeTyping X)).transportLabel
      (fun s hs hoff => anchorEnd_of_freeEnd_route X hT typed hv hr F
        (hshp.occEmpty_respell hT.wellFormed.recipes v hv r hr) hs hoff))
    ?_ hread hrank hturns (routeDeco_slotsAt X hT hprobes TL v hv) ?_ b
  · -- the read caps
    show some (wordCapAt _ (routeLetterCap X) (routeRail X) w) = _
    rw [wordCapAt_of_not_railWord hw]
  · -- the target ends of the runs are off the rails
    intro k i hk hi
    have hlt : ((v.2.take k).flatMap (portSegsAt ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).addrOf (respellState p)))).length + i < (Expr.tgtPos (respellState p).1.1 r).length := by
      have h1 := length_outLettersC_recipeC (respellState p).1.1 r hS.len hS.words
      rw [hS.out, ← length_flatMap_portSegs (routeEx X) (routeDecoWords X p) (routeDecoProg X p)
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p)) v.2 hS.spell hS.one] at h1
      have hsplit : v.2.flatMap (portSegsAt ((routeDeco X p).segsAt (respellState p))
          ((routeDeco X p).addrOf (respellState p))) =
          (v.2.take k).flatMap (portSegsAt ((routeDeco X p).segsAt (respellState p))
            ((routeDeco X p).addrOf (respellState p))) ++
          (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) v.2[k] ++
            (v.2.drop (k + 1)).flatMap (portSegsAt ((routeDeco X p).segsAt (respellState p))
              ((routeDeco X p).addrOf (respellState p)))) := by
        conv_lhs => rw [← List.take_append_drop k v.2, List.drop_eq_getElem_cons hk, List.flatMap_append,
          List.flatMap_cons]
      rw [← h1, hsplit]
      simp only [List.length_append]
      omega
    obtain ⟨⟨x, bx⟩, hxb⟩ : ∃ xb, (Expr.tgtPos (respellState p).1.1 r)[((v.2.take k).flatMap
        (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)))).length +
          i]? = some xb := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hrail := routeRail_tgt X hT hprobes hB.segs.words hv hr hxb
    have hend : runEnd ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).segsAt (respellState p))
        (respellState p).1.1 r v.2 k i = (x, !bx) := by
      unfold runEnd Expr.tgtEnds
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hxb]
      rfl
    have hxa : x.1 ∈ r.addresses := by
      have hx := Expr.tgtPos_mem _ r (x, bx) (List.mem_of_getElem? hxb)
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
      exact ((Expr.mem_posWord _).mp hxa).1 ▸ ha
    rw [hend]
    simp only
    rw [routeDeco_word X hv hr hxa]
    exact hrail
  · -- the inner starts
    intro ρ leaf fr _ hrd a ha
    refine endTyped_ownerInner hdual hws (fun _ => rfl) F
      (segs_letterNode_route X hT hprobes typed hlabels hLC hv hr) (circleCut_mem_cutsAt_route X hv hr) ?_ _ _ _ _ _
      _ ρ leaf fr hrd a ha
    have hsub := startMarks_sub_ownerMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v r
    refine ownStarts_typingMarks hws F _ (le_of_eq ?_) (mk := nodeMarksOfF (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v) ?_
    · simp [nodeReadsBaseF, hr]
      rfl
    · simp only [nodeMarksOfF, hr, cwDecoOf, cvDecoOf] at hsub ⊢
      exact hsub
  · -- the table values reference segments of one letter
    refine oneLetterRefs_passTurns (routeDecoProg X p) _ _ _ _ _ _ _ _ _ r 0 0 []
      (fun a ha s hs => le_of_eq (hS.oneR a ha s hs)) fun c hc hl msIn msOut V hV => ?_
    obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
    refine oneLetterRefs_routeTabVOf (routeDecoProg X p) hpos (routeEx X) _ _ _ _ _ (respellState p) v c.1 _ _
      msIn msOut V (fun s' hs' => le_of_eq (hS.oneR c.2.2 ht s' hs')) (fun htl => ?_) hV
    obtain ⟨Xs, μ, ν, -, h2⟩ := hL.transports v hv r hr c hc htl
    rw [h2]
    exact List.cons_ne_nil _ _

end Route

end SymPlGH.Record.Direct
