module

public import SymPlGH.Even.Direct.LabelsCoveredKeys
public import SymPlGH.Even.Direct.OwnerStartFacts
public import SymPlGH.Even.Direct.TerminalRespell
public import SymPlGH.Even.Direct.CompletedOwnerSegs

/-!
# The labels read at the respelled terminal states of the route are covered by starts

Lemma 14.34: every strand τ of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable x_τ. Its position at a piece is x_τ carried along the strand
(Lemma 14.34).

At a terminal state of the route the decorated replay of the route at the respelled state holds its statements
(`routeDeco_laws`): its program extends that of the ribbons, the segments of every ribbon spell its word and every
owner recipe is typed by segments. The labels read at its coupon nodes and read layers are labels of the drawing, read
at nodes. At an owner with the facts of its starts (`RouteOwnerStarts`), a label read at a start variable is the label
of a start of the owner; any other carried position reads the node of the key of its strand
(`letterKey_fst_of_linked`), which is the node of a port segment, whose label is read at a node
(`portKey_label_read`), or the node of a letter read by a start variable of the owner (`carried_label_covered`). So
every label read at a node of the respelled state is the label of a start of some node (`labelsCovered_routeAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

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

/-- **The owners of a respelled terminal state of the route have the facts of their starts** (Lemma 14.34):
every owner of the respelled state has, in the decorated replay of the route and at its labelling `ownerLab`, the facts
of its starts (`OwnerStartFacts`), for some letter cups, table origins and links, table values and table rule. -/
def RouteOwnerStarts (p : MacroState) : Prop :=
  ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
    ∃ (letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature []
        [((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table).letterOf a,
          ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table).letterOf (dualLetter a)])
      (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
      (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
      (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
        Option (DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)) AccTerm))
      (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
        Option (DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop),
      OwnerStartFacts (routeTableSide X).NT ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
        ((routeDeco X p).segsAt (respellState p))
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        ((routeDeco X p).prog (respellState p))
        ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) letterCup
        ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K))
        tabOrig tabSteps tabV (routeRail X) TableOK (respellState p).1.1 (routeTableSide X).NT.listOne
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeChartL (routeTable X (routeTyping X)))
        (ownerLab (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) v)
        r

/-- **The labels read at a respelled terminal state of the route are covered by starts** (Section 12):
at a terminal state of the route, typed, its probes within its program, with its owner labels and label components,
whose owners at the respelled state have the facts of their starts, the nodes of the respelled state, with the members
and the carried positions of the decorated replay of the route, have every label they read covered by the starts of
`nodeMarksOfF`. -/
theorem labelsCovered_routeAt {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hstarts : RouteOwnerStarts X p) :
    LabelsCovered ((routeDeco X p).prog (respellState p))
      (nodeCarriedOf ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT))
      (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (routeDeco X p).memOf)
      (respellState p) := by
  have hlaws := routeDeco_laws X hT hprobes typed hlabels hLC
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hS := segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
      (routeCoreNodup X (routeTyping X)))
  refine labelsCovered_of_owners ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
    (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).raOf (routeDeco X p).cutsAt
    (routeDeco X p).segsAt
    (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
    (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
    ((routeDeco X p).resetFlags (routeTableSide X).NT) (routeDeco X p).memOf (fun p' => derivedProg_eq _ p')
        hT'.history hT'.opposite
    hT'.wellFormed.ports hlaws.ribbons ?_
  intro v hv recipe hrec e he t' ht
  obtain ⟨letterCup, tabOrig, tabSteps, tabV, TableOK, F⟩ := hstarts v hv recipe hrec
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  -- the segment of a letter has the node of its key
  have hseg : ∀ x ∈ Expr.positions (respellState p).1.1 recipe,
      segRef ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).raOf (respellState p)) x =
        ((letterKey (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
            (respellState p) v recipe x).1, 0,
          (letterKey (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
            (respellState p) v recipe x).2.1) :=
    fun x hx => segRef_terminal hS (routeRail X) (routeTableSide X).NT hv hrec hx
  rcases carried_label_covered (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p))
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
      ((routeDeco X p).prog (respellState p))
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) letterCup
      ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))
      tabOrig tabSteps tabV (routeRail X) TableOK (respellState p).1.1 (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) (routeTableSide X).NT.listOne
      (ownerLab (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) v)
      hws (fun ℓ => ∃ v' ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v').1, s.1 = ℓ)
      F.nodup F.occEmpty F.words F.atoms F.src F.readers F.fresh F.inFlags F.listOneEq F.dir
      (fun _ he' hpos hoff hout => Expr.outEnd_reader F.nodup F.freeOut he' hpos hoff hout)
      (fun e' he' => (Expr.argEnd_iff_transportArg F.tlOne e').mpr he')
      (fun e' he' => (Expr.argEnd_iff_transportArg F.tlOne e').mp he')
      F.starts F.srcEnds F.once F.cont F.typed F.labTyped F.railDual
      (fun x y hx hxy => by
        rw [hseg x hx, hseg y (Expr.positions_of_linked _ _ _ hxy hx)]
        exact letterKey_fst_of_linked hS hv hrec hxy)
      (fun K x b' hK o t'' ht'' => by
        have hx : x ∈ Expr.positions (respellState p).1.1 recipe :=
          Expr.tgtPos_mem _ recipe (x, b') (List.mem_of_getElem? hK)
        rw [hseg x hx] at ht''
        obtain ⟨v', hv', m, hm, hml⟩ := portKey_label_read hS hT'.opposite (fun _ => routeRecipeDatum X p)
          (readEnd ((routeDeco X p).prog (respellState p))) (fun _ => 0) hv hrec hK o ht''
        obtain ⟨s, hs, hsl⟩ := readsMarks_label_mem (routeTableSide X).NT (routeTable X (routeTyping X))
          (routeDeco X p).progOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
          (routeDeco X p).memOf (respellState p) v' 0 hm
        exact ⟨v', hv', s, hs, hsl.trans hml⟩)
      he ht with ⟨s, hs, hsl⟩ | hcov
  · exact ⟨v, hv, s, mem_nodeMarksOfF_of_startMarks (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
      (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v recipe hrec hs, hsl⟩
  · exact hcov

end Route

end SymPlGH.Record.Direct
