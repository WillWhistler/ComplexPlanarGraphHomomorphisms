module

public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.NodeDecoMembers
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The owners of the route are typed by segments with their atoms in order

See Lemmas 14.34 and 14.37. The owners of the route's decorated replay are typed by segments from the empty word
to the segments of their ports (`routeDeco_laws`, clause `owners`), and their atoms hold at the decorations
(`atomsOK_deco`): the creators are read off the decorations, the members threaded to the consumers are the
decorations (clause `threadIn`), a strand passing a read cap keeps its member (clause `dual`), and the tables read at
the trivial relation (`tablesDeco_true`). This is the premise `howner` of the compatibility of the
route (`routeOwners_ok`), at the trivial table relation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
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
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))

/-- **The owners of the route are typed by segments with their atoms in order**
(Lemmas 14.34 and 14.37), at the trivial table
relation: the premise `howner` of the compatibility of the route. -/
theorem routeOwners_ok {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
          ((routeDeco X p).prog (respellState p)) (routeEx X)
          ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K)) recipe ∧
        AtomsOK (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
          (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
          (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
          (tabVOf (respellState p) v) (routeRail X) (fun _ _ _ _ _ _ => True) recipe 0 0 [] ∧
        recipe.segSrc ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).raOf (respellState p)) = [] ∧
        (recipe.segTgt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).raOf (respellState p))).map segKey =
          (v.2.flatMap (portSegsAt ((routeDeco X p).segsAt (respellState p))
            ((routeDeco X p).addrOf (respellState p)))).map segKey := by
  intro v hv recipe hrc
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hW, hsrc, htgt⟩ := hL.owners v hv recipe hrc
  refine ⟨hW, ?_, hsrc, htgt⟩
  have hcw : cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v =
      cwAt (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).memOf (respellState p) v) recipe 0 := by
    simp only [cwDecoOf, hrc]
  have hcv : cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v =
      cvAt (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).memOf (respellState p) v) recipe 0 := by
    simp only [cvDecoOf, hrc]
  have hthr := hL.threadIn v hv recipe hrc
  erw [hcw, hcv] at hthr ⊢
  exact atomsOK_deco _ _ _ _ _ _ _ _ _ _ _ _ _ _ recipe 0 0 [] hW (creatorsAt_self _ _ _ _ _ _ recipe) hthr
    (tablesDeco_true _ _ _ _ _ recipe) (hL.dual v hv recipe hrc)

end Route

end SymPlGH.Record.Direct
