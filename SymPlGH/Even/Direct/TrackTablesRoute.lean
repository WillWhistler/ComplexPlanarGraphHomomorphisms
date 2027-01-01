module

public import SymPlGH.Even.Direct.TrackTablesProgram
public import SymPlGH.Even.Direct.TrackCarriedRoute
public import SymPlGH.Even.Direct.Cut.CutPositionsRouteW

/-!
# The tables of the tracked nodes of the route as one program

Lemmas 14.34, 14.36 and 14.37. At the respelled terminal state of the route the
program of the tables of the tracked nodes (`trackTablesProgram`), with the carried positions and their members computed by
`trackCarriedProgram` and `trackReadsProgram`, computes tables agreeing with the decorated replay of the route
(`trackTablesP_route_full`): the keys by the facts of the tables at the leaves of the owners
(`keySegFacts_derived_route`), the carried positions and their members by `trackCarriedP_route` and
`trackReadsP_route`, on the tables of the expressions computed by `tbExprProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB sSB NodeTablePrograms)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables NodeWindowPrograms)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The tables of the tracked nodes of the route as one program** (Lemmas 14.34, 14.36 and 14.37): at a terminal
state of the
route under the hypotheses of `routeDeco_laws` and the shapes of its tables (`keySegFacts_derived_route`), with a bound
covering the cuts of the circles of the respelled state, the programs of the rails, of the labels of list `1` and of
the
kinds of the cores of the route, a program of the strand starts and a program of the letter keys of the recipe letters,
the program of the tables of the tracked nodes, its carried positions and their members computed by `trackCarriedProgram` and
`trackReadsProgram`, agrees with the decorated replay of the route at the respelled state. -/
theorem trackTablesP_route_full {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hs : routeShapes X p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : NodeWindowPrograms (routeTableSide X).NT b)
    (hcases : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ∈ routeCoreListOne (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
        (routeTable X (routeTyping X)).islandLabel →
      c.1 = (routeTable X (routeTyping X)).transportLabel ∨ (c.1 = (routeTable X (routeTyping X)).L.copy ∧
        (respellState p).1.1.word c.2.1 = [] ∧
        OnOneStrand (routeTable X (routeTyping X)) (routeTyping X).rail ((respellState p).1.1.word c.2.2)) ∨
      ∃ k, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel c.1 = some k ∧
        coreShapeAt (routeTable X (routeTyping X)) (routeTypes (routeTable X (routeTyping X))
          (routeKeyData X (routeTyping X)).couponType (routeKeyData X (routeTyping X)).extraTypes)
          (routeTable X (routeTyping X)).islandLabel k
          ((respellState p).1.1.word c.2.1, (respellState p).1.1.word c.2.2))
    (hnocopy : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ≠ (routeTable X (routeTyping X)).L.copy)
    {I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)}
    (O : OrbitIdPrograms I)
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hRP : ∀ a, railP.run a = routeRail X a)
    (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = (routeTableSide X).NT.listOne l)
    (kdP : Program ℕ ℕ NB NB)
    (hkd : ∀ l, kdP.run l = coreKindCode (routeCoreOf (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel l))
    (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB))
      KeyB)
    (hlk : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      ∀ x ∈ r.addresses.flatMap (Expr.posWord (respellState p).1.1),
        lkP.run (respellState p, x) = letterKey (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState p) v r x)
    (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB)) (B : List Unit)
    (hB : (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
        (respellState p)).length ≤ B.length)
    (hS : stsP.run (B, respellState p) = labelStarts (respellState p)) :
    ((trackTablesProgram O b P Q railP listOneP kdP (routeTable X (routeTyping X)).transportLabel (routeTableXt X hpos)
        (routeTableBw X) (routeLeafBound X)
        (trackCarriedProgram O P Q lkP (routeHeadLabels (routeTable X (routeTyping X))
            (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (routeTable X (routeTyping X)).transportLabel (couponBound X) stsP (tbExprProgram O b))
        (trackReadsProgram O P (routeHeadLabels (routeTable X (routeTyping X))
            (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (routeTable X (routeTyping X)).transportLabel (couponBound X) stsP (tbExprProgram O b))).run
        (B, respellState p)).Of
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) b
      (respellState p) := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have het : (tbExprProgram O b).run (B, respellState p) =
      TrackW.derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p) :=
    tbExprProgram_run O b (routeRail_dual X) hB0.segs.history (circleTyped_of_segFacts hB0.segs hB0.once) hB
      (fun _ => routeRecipeDatum X p) rfl
  exact trackTablesP_route X hT hprobes typed hlabels hLC hpos P Q O railP hRP listOneP hL kdP hkd
    (routeTableXt X hpos) (routeTableBw X) (routeLeafBound X) _ _ B hB
    (keySegFacts_derived_route X hT hprobes typed hlabels hLC hs hpos P hb hcases hnocopy)
    (trackCarriedP_route X hT hprobes typed hlabels hLC lkP hlk O P hb Q stsP (tbExprProgram O b) B hB hS het)
    (trackReadsP_route X hT hprobes typed hlabels hLC O P hb stsP (tbExprProgram O b) B hB hS het)

end Route

end CutGraph

end SymPlGH.Record.Direct
