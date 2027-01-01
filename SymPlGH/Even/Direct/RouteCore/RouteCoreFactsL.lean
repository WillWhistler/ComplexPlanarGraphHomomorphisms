module

public import SymPlGH.Even.Direct.Route.RouteCoresC
public import SymPlGH.Even.Direct.CoresCTransport
public import SymPlGH.Even.Direct.Route.RouteClosureInput
public import SymPlGH.Even.Direct.Route.RouteIslandRepL

/-!
# The facts of the island cores of the expression of the route with its ports moved

Lemma 14.37 (the island cores, and the enlarged disk at the root of the tree), Lemmas 14.34 and 14.37, at the
expression of an entry of the route: the compiled expression of the decorated replay at the respelled terminal
state, its ports moved to ports of a second program carrying their words.

Every composite passing the island test in the moved expression has the facts of an island core
(`routeMoved_coreFactsL`): it expands with one input letter (`expandVars_input_island`, `routeTable_close_input`), it
is an island core with independent leg addresses and its word subdivisions have their outer words
(`routeDeco_coreWords`, `coreWords_mapAddr`). The moved expression has its island cores reading their decoder legs on
summed letters (`routeMoved_coresC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **Every island core of the expression of the route with its ports moved has the facts of an island core**
(Lemma 14.37): at the respelled terminal state of a typed state with the shapes of the route, with the
ports of the compiled expression of the decorated replay moved to ports of a program carrying their words, every
composite passing the island test expands with one input letter, is an island core with independent leg addresses,
and its word subdivisions have their outer words in the program. -/
theorem routeMoved_coreFactsL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p)
    {ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool} (hf : ∀ q : ℕ × Bool, (f q).2 = q.2)
    (hm : (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)).PortsMoved
      (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)) ws' f) :
    ∀ J, COccurs J ((compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)).mapAddr f) →
      CoreFactsL (routeEx X) ws' (isIslandC (coreCloseL (routeIslandKinds X))) (coreCloseL (routeIslandKinds X))
        (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) J :=
  fun J hJ hi => ⟨fun hE => expandVars_input_island (fun _ _ _ _ hl he => routeTable_close_input X hl he) hi hE,
    coreWords_mapAddr hf (fun l h => coreStrip_disj _ l h) (routeDeco_coreWords X hT typed hs) hm J hJ hi⟩

/-- **The expression of the route with its ports moved has its island cores with independent leg addresses reading
their decoder legs on summed letters** (Lemma 14.37). -/
theorem routeMoved_coresC {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p)
    {ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool} (hf : ∀ q : ℕ × Bool, (f q).2 = q.2)
    (hm : (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)).PortsMoved
      (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)) ws' f) :
    CExpr.CoresC (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X))
      (coreLeafL (routeIslandKinds X)) (RouteCoupons.routeSm (routeKeyData X (routeTyping X)))
      (routeDatumAt X (routeTyping X)).lo ws'
      ((compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)).mapAddr f) :=
  (routeDeco_coresC hT typed hs).mapAddr hf hm

end Route

end SymPlGH.Record.Direct
