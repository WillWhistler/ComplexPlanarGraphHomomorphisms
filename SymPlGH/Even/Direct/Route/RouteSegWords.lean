module

public import SymPlGH.Even.Direct.DerivedSegWords
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The segments at every address of the route's decorated replay spell its word

See Lemma 14.34. The owners of the route's decorated replay are typed by segments (the clause `owners` of
`routeDeco_laws`), so the segments at every address spell its word (`routeSegWords`) and the runs of every port read
the letters of its word through a decorated reading reading the letters of the expansion (`routeRunLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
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

/-- **The segments at every address of the route's decorated replay spell its word** (Lemma 14.34). -/
theorem routeSegWords {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) (a : ℕ) :
    segDecoWord ((routeDeco X p).prog (respellState p)) ((routeDeco X p).segsAt (respellState p) a) =
      ((routeDeco X p).prog (respellState p)).word a :=
  segDecoWord_derivedSegs (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
    (routeDeco_laws X hT hprobes typed hlabels hLC).owners a

/-- **The runs of every port of the route's decorated replay read the letters of its word** (Lemma 14.34), through a
decorated reading reading the letters of the expansion. -/
theorem routeRunLetters {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {D₀ : DecoReading (routeRd X)} (hD : D₀.lo = (routeEx X).letterOf) :
    RunLetters (routeEx X) ((routeDeco X p).words (respellState p)) ((routeDeco X p).prog (respellState p)) D₀
      ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).addrOf (respellState p)) :=
  runLetters_of_segWords (fun a => word_eraseDecorated _ a) hD (routeSegWords X hT hprobes typed hlabels hLC)

end Route

end SymPlGH.Record.Direct
