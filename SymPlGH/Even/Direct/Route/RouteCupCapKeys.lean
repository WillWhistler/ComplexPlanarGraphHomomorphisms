module

public import SymPlGH.Even.Direct.CupCapFollowsKeys
public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.Route.RouteTypedLinks

/-!
# The read cups and read caps of the compiled state of the route follow the running lifts

Lemmas 14.23 and 14.37, at the typed datum (Lemma 14.24). At the respelled
terminal state of the route the caps at the ports of the nodes read their words (`capsRead_route`), so the oracle
values of the instrumented elimination of the decorated replay carry the letters read by the word nodes of the compiled
expression (`lettersW_decoFinalW_route`) and have no repeated reference (`noDupRef_decoFinalW`). With the members
relabelled (as in the coded table) the read cups and read caps of the compiled expression have, at every key, their
letters at the running lifts of their turn coordinates (`routeCupCapFollows`): the premise `hcc` of
`compatZ_routeCZ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every port of the respelled terminal state of the route reads its cap** in the expansion of the route, with the
letter cups of the route (`capsRead_route`; the premise `capN` of `compatZ_routeCZ`). -/
theorem routeCapsRead_ports {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    CapsRead (routeEx X) ((routeDeco X p).words (respellState p)) (routeLetterCup X)
      ((routeDeco X p).addrOf (respellState p)) ((respellState p).1.2.2.flatMap (·.2)) :=
  CutGraph.capsRead_route X hT hprobes
    ((routeDatumAt X (routeTyping X)).datum_laws (routeDatum_rangeSection X (routeTyping X))
      (routeLetters X).conj_emb) _

/-- **The read cups and read caps of the compiled state of the route have, at every key, their letters at the running
lifts of their turn coordinates** (Lemmas 14.23, 14.24 and 14.37), in the oracle table of the instrumented
elimination of the decorated replay with its members relabelled by `f`, read from the root lift `1`, at any lifted
letters and the permutations of the output words of the words of the replay. -/
theorem routeCupCapFollows {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (f : AccTerm → ℕ) :
    ∀ k < nWord (routeDecoExpr X p),
      CupCapFollows Tl (routeEx X).letterOf ((routeDeco X p).prog (respellState p)) (routeEx X)
        ((routeDeco X p).words (respellState p)) (routeTurnCoords X p)
        (EvenProg.outPC Tl (routeEx X) ((routeDeco X p).words (respellState p)))
        (keyNodeL (EvenProg.outPC Tl (routeEx X) ((routeDeco X p).words (respellState p))) 1 (routeDecoExpr X p) k).1
        (keyNodeL (EvenProg.outPC Tl (routeEx X) ((routeDeco X p).words (respellState p))) 1 (routeDecoExpr X p) k).2
        ((((decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).2.2.1.map fun t => (t.1, t.2.map f)).lookup k).getD (.lit [])) := by
  have hW0 := lettersW_decoFinalW_route X hT hprobes typed hlabels hLC hpos (routeCapsRead_ports X hT hprobes)
  have hW := lettersReadAt_mapTable (routeEx X) ((routeDeco X p).words (respellState p))
    ((routeDeco X p).prog (respellState p)) f
    (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).2.2.1 _ 0 hW0
  rw [decoFinalW_fst_route X p hpos] at hW
  exact cupCapFollows_keys Tl (routeEx X) ((routeDeco X p).words (respellState p))
    ((routeDeco X p).prog (respellState p)) _ (routeLetterCup X)
    (letterCapOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
      ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)))
    (routeRail X) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (readSlots_letterCupOf _ _) (readSlots_letterCapOf _ _)
    _ (routeDecoExpr X p) hW
    (noDupRef_mapTable f _ fun _ _ h => CutGraph.noDupRef_decoFinalW (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) h)

end Route

end SymPlGH.Record.Direct
