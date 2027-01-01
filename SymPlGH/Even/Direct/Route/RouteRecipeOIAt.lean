module

public import SymPlGH.Even.Direct.Route.RouteCoresC
public import SymPlGH.Even.Direct.Route.RouteOccReadIslands
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteShapesClosed
public import SymPlGH.Even.Direct.Route.RouteFinalLeaves

/-!
# The owner recipes of the route are read outside their island cores

Lemma 14.37, at the respelled final states of the replay of the design of the
route.

At a typed terminal state with the shapes of the route, every respelled owner recipe has the island-aware condition of
the occurrences at its translation with the compiled caps of the cuts (`routeRecipeOI`): its islands are respelled
island cores translating to island cores (`routeDeco_islandsAt`, `routeDeco_islandCores`), the compiled caps at the
cap words without cuts are the plain caps (`routeDeco_capPlain`) and no cut falls on a cap word inside an island
(`routeDeco_capsUncut`), its coupons outside its islands are at labels of no decoder (`routeDeco_decOutR`), and the
compiled caps of the cuts hold no occurrence (`occReadOI_cutCap`); so `recipeOI_of_islandsAt` applies. At the final
states of the replay of the design of the route this holds at every input (`routeFinal_recipeOI`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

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
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The respelled owner recipes of the route have the island-aware condition of the occurrences** (Lemma 14.37): at
a typed terminal state with the shapes of the route, at the translation with the compiled caps of the cuts of the
decorated replay (`recipeOI_of_islandsAt`). -/
theorem routeRecipeOI {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeOI (routeCarry X) (isIslandC (coreCloseL (routeIslandKinds X))) ((routeDeco X p).raOf (respellState p))
        (couponExpr (routeTableSide X).NT (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf
          (respellState p))) (decoCapOf (routeTableSide X).NT (routeDeco X p) (respellState p)) r :=
  fun v hv r hr => recipeOI_of_islandsAt (routeCarry X) (coreCloseL (routeIslandKinds X))
    (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X))
    (routeTableSide X).NT (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
    ((routeDeco X p).raOf (respellState p)) (decoCapOf (routeTableSide X).NT (routeDeco X p) (respellState p))
    (fun e he _ => (routeDeco_islandCores p e he).1) (routeDeco_capPlain X p)
    (fun w => by
      show CExpr.OccReadOI _ _ (cutCap _ _ _)
      exact occReadOI_cutCap _ _ _ _ _)
    r (routeDeco_islandsAt hT typed hs v hv r hr) (routeDeco_capsUncut hT hs v hv r hr)
    (routeDeco_decOutR hT hs v hv r hr)

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The respelled owner recipes of the final states of the replay of the route have the island-aware condition of
the occurrences** at every input (the ledger premise `hrecOIL` of the entries of the route). -/
theorem routeFinal_recipeOI (x : Input D) :
    ∀ v ∈ (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.2.2, ∀ r, v.1 = .inr r →
      RecipeOI (routeCarry X) (isIslandC (coreCloseL (routeIslandKinds X)))
        ((routeDeco X ((routeDesignAt X d Cp finite).replay.run x).1).raOf
          (respellState ((routeDesignAt X d Cp finite).replay.run x).1))
        (couponExpr (routeTableSide X).NT
          (compressWords (routeDeco X ((routeDesignAt X d Cp finite).replay.run x).1).progOf
          (routeDeco X ((routeDesignAt X d Cp finite).replay.run x).1).addrOf
          (respellState ((routeDesignAt X d Cp finite).replay.run x).1)))
        (decoCapOf (routeTableSide X).NT (routeDeco X ((routeDesignAt X d Cp finite).replay.run x).1)
          (respellState ((routeDesignAt X d Cp finite).replay.run x).1)) r :=
  routeRecipeOI X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
    (route_shapes_at X d Cp finite x)

end Route

end SymPlGH.Record.Direct
