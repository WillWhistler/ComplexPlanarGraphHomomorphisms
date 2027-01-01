module

public import SymPlGH.Even.Direct.Cut.CutStartRouteAt
public import SymPlGH.Even.Direct.Elim.ElimNodesMem
public import SymPlGH.Even.Direct.Route.RouteOwnerWrap
public import SymPlGH.Even.Direct.Cut.Notation

/-!
# The starting ends of the owners of the route are entering targets or inner starts

Lemma 14.34 (every strand of the expansion has a chosen start,
at an end or at a cut of a circle, with a variable `x_τ`), Lemma 14.23, at the typed datum (Lemma 14.37).

A starting end of an owner of the route off the rails is the anchor of its own cut strand. Every end off the rails is
anchored at the target end of an entering run or at an inner start of the recipe (`ownerAnchors_terminal`), so the
starting end is one of the two. An inner start reads its start variable: when the start variables of the node of the
owner read the start readers of their labels at the lift of the node in the elimination (`readsAt_routeNodes`), the
inner start is typed in its recipe by its anchor value, the unit (`endTyped_ownerInner`, `ownerVal_anchor_eq_one`).
This is the hypothesis `hanc` of `hown_route` (`hanc_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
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

open scoped Notation.RD

/-- **Every starting end of an owner of the route off the rails is the target end of an entering run or is typed in
its recipe by the unit** (Lemmas 14.23 and 14.34; the hypothesis `hanc` of `hown_route`): it is the anchor of its cut
strand, so the target end of an entering run or an inner start (`ownerAnchors_terminal`); an inner start is typed by
its anchor value, the unit, when the start variables of the nodes of the elimination read the start readers of their
labels at the lifts of the elimination (`readsAt_routeNodes`). -/
theorem hanc_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] {TL : LiftedLetters RT (routeRd X).letters H}
    {st : ℕ × ℕ → H × Fin (routeRd X).letters} {tw : ℕ → H}
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hRA : ∀ s ∈ routeDecoNodes X hpos p,
      ReadsAt TL (routeEx X) (routeDecoWords X p) st s.2.2 s.2.1.1 (routeDecoLift X TL hpos p s.1)) :
    ∀ x b v r, CutGraph.ownerOf (respellState p) x.1 = some (v, r) → x ∈ Expr.positions (respellState p).1.1 r →
      routeRail X (CutGraph.endLetter RD (respellState p) (.own x b)).1 = false →
      CutGraph.CutStart (routeTableSide X).NT RD (routeRail X) (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (respellState p) (.own x b) →
      (∃ k i, ∃ _ : k < (CutGraph.vertexAt (respellState p) v).2.length,
        i < (portSegsAt ((RD).segsAt (respellState p)) ((RD).addrOf (respellState p))
          (CutGraph.vertexAt (respellState p) v).2[k]).length ∧
        RunEnt ((RD).entOf (respellState p)) (CutGraph.vertexAt (respellState p) v).2 k i ∧
        (x, b) = runEnd ((RD).addrOf (respellState p)) ((RD).segsAt (respellState p)) (respellState p).1.1 r
          (CutGraph.vertexAt (respellState p) v).2 k i) ∨
      EndTyped TL (routeEx X) ((RD).words (respellState p)) (routeTableSide X).NT ((RD).raOf (respellState p))
        ((RD).cutsAt (respellState p)) st tw ((RD).prog (respellState p)) ((RD).segsAt (respellState p)) r
        (CutGraph.vertexLift (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) RD hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p) TL v) 1 (x, b) := by
  intro x b v r hown hx hrl hs
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  obtain ⟨hv, hr, -⟩ := CutGraph.ownerOf_spec hown
  have hvm : CutGraph.vertexAt (respellState p) v ∈ (respellState p).1.2.2 := CutGraph.vertexAt_mem _ hv
  have hOnce := hB.once _ hvm r hr
  have hws : ∀ a, ((routeDecoProg X p).word a).map Prod.fst = (routeDecoWords X p).word a :=
    fun a => word_eraseDecorated _ a
  -- the facts of the starts of the owner
  have F := (ownerLiveFacts_route X hT hprobes typed hlabels hLC hshp (routeLetterCup X) (fun _ _ _ _ _ _ => none)
    (fun _ => rfl) (fun v' _ r' _ => recipeCapsRead_datumExpansionAt _ _ _ _ _ _ _ r')
    (routeOccTarget_offRail X hT hprobes typed hlabels hshp)
    (routeDeco_inputUnit X hT hprobes typed hlabels hLC) _ hvm r hr).start
  -- the end is off the rails
  have hoff : routeRail X ((((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).raOf (respellState p) x.1)).getD x.2 (0, false)) = false := by
    obtain ⟨l, o, hE, -, -, -, hxw, hwx⟩ := CutGraph.ownerPiece_start hB hown hx b
    erw [hE] at hrl
    erw [List.getD_eq_getElem _ _ hxw, hwx]
    exact hrl
  -- the end is the anchor of its cut strand
  have hA := ownerAnchors_terminal hB.segs (routeEx X) _ hB.coupons hvm hr hOnce (routeRail_dualLetter X)
    (routeTable X (routeTyping X)).transportLabel
    (fun s hs hoff => anchorEnd_of_freeEnd_route X hT typed hvm hr F
      (hshp.occEmpty_respell hT.wellFormed.recipes _ hvm r hr) hs hoff) (x, b) hx hoff
  have hanc0 : ownerAnchor (respellState p).1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (ownerLab (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)
        (CutGraph.vertexAt (respellState p) v)) r (x, b) = (x, b) := by
    simp only [CutGraph.CutStart, hown] at hs
    exact hs.1
  rcases hA.2.2.2 with ⟨k, i, hk, hi, hent, heq⟩ | hin
  · exact Or.inl ⟨k, i, hk, hi, hent, hanc0.symm.trans heq⟩
  · right
    rw [hanc0] at hin
    -- the start variables of the node of the owner read their start readers at its lift
    obtain ⟨bb, hmemS⟩ := mem_nodesFromM_of_mem (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p))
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
        ((routeDeco X p).resetFlags (routeTableSide X).NT))
      (routeDecoNodeMarks X p) (respellState p) 0 (respellState p).1.2.2 _ hvm
    have hRs := hRA _ hmemS
    have hexpr : (substW (AccTerm.shiftFrame bb) (routeDecoNodeW X hpos p (CutGraph.vertexAt (respellState p) v))).1 =
        routeOwnerExpr X p (CutGraph.vertexAt (respellState p) v) r := by
      erw [substW_nodeW_owner (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (routeDecoFlags X p) (respellState p) _ hr bb]
      rfl
    have hRs' : ReadsAt TL (routeEx X) (routeDecoWords X p) st
        (routeDecoNodeMarks X p (respellState p) (CutGraph.vertexAt (respellState p) v))
        (routeOwnerExpr X p (CutGraph.vertexAt (respellState p) v) r)
        (CutGraph.vertexLift (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) RD hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p) TL v) := by
      erw [CutGraph.vertexLift_eq_decoLift (nodeMarks := routeDecoNodeMarks X p) (rdF := routeDecoFlags X p), ← hexpr]
      exact hRs
    have hin2 := hin
    obtain ⟨⟨e, hae, hlink⟩, hnot, -⟩ := hin2
    have key := fun hmk => endTyped_ownerInner (tw := tw) hdual hws (fun _ => rfl) F
      (segs_letterNode_route X hT hprobes typed hlabels hLC hvm hr) (circleCut_mem_cutsAt_route X hvm hr) hmk
      _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 1) hRs' (x, b) hin
    erw [ownerVal_anchor_eq_one (NT := (routeTableSide X).NT) (ws := routeDecoWords X p)
      (ra := (routeDeco X p).raOf (respellState p)) (cutsAt := (routeDeco X p).cutsAt (respellState p))
      (segs := (routeDeco X p).segsAt (respellState p)) hae hlink hnot] at key
    apply key
    · have hsub := startMarks_sub_ownerMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
        (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p)
        (CutGraph.vertexAt (respellState p) v) r
      refine ownStarts_typingMarks hws F _ (le_of_eq ?_) (mk := nodeMarksOfF (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p)
        (CutGraph.vertexAt (respellState p) v)) ?_
      · simp [nodeReadsBaseF, hr]
        rfl
      · simp only [nodeMarksOfF, hr, cwDecoOf, cvDecoOf] at hsub ⊢
        exact hsub

end Route

end SymPlGH.Record.Direct
