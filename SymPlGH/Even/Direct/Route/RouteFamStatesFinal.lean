module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Even.Direct.Route.RouteFinalLabels
public import SymPlGH.Even.Direct.Route.RouteCupsOff

/-!
# The facts of the final states of the walks of the route

Lemmas 14.23, 14.34 and 14.37. The final state of the replay of the design of the
route is terminal, route-typed, with the shapes of the owners of the route, its probes within its program and the
label invariants; at its respelled state the program of the keys from a program of the nodes of an owner is a key
program; its caps are pure and its cups are off the rails. With a starts list and a read list it has the facts of the
final state of a walk (`routeFamStates_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg SymPlGH.Record.Direct.KeyRuns
open scoped NumberField BigOperators

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false in
set_option hygiene false in
/-- The first letters of the lists of the node tables of the route. -/
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
set_option hygiene false in
/-- The letter sources of the tables of the route. -/
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The final state of the replay of the route has the facts of the final state of a walk**
(Lemmas 14.23, 14.34 and 14.37), at the program of the keys from a program `oP` of the nodes of an
owner and a unary bound `B`
covering the circles cut with no rail, at a starts list `ss` and a read list `rd`; its caps are pure by its shapes
and its cups are off the rails. -/
theorem routeFamStates_final (x : Input D)
    (oP : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) KeySLP
      OrbitKeys.StateProg.OwnInB keySLPBits) (TP : TablePieces LO TS) (I : OrbitIds LO TS OrbitKeys.noRail)
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (E : List Unit),
      OrbitKeys.AddrsIn (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1 r →
      r.CircleTyped (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1 LO TS →
      I.count (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1 r ≤ E.length →
      oP.run ((((respellState ((routeDesignAt X d Cp finite).replay.run x).1, r), pb), (n, R)), E) =
        OrbitKeys.ownerNodesD n R LO TS TP (respellState ((routeDesignAt X d Cp finite).replay.run x).1) pb r)
    {B : List Unit} (hB : (circleCuts LO TS OrbitKeys.noRail
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤ B.length)
    (ss : List CEnd) (hss : StartsList (routeTableSide X).NT
      (routeDeco X ((routeDesignAt X d Cp finite).replay.run x).1) (routeRail X) LO TS
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1) ss)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (hrd : ReadsList (routeTableSide X).NT
      (routeDeco X ((routeDesignAt X d Cp finite).replay.run x).1)
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1) rd) :
    RouteFamStates X ((routeDesignAt X d Cp finite).replay.run x).1
      ((OrbitKeys.keyWordBP oP).run (B, respellState ((routeDesignAt X d Cp finite).replay.run x).1)) ss rd :=
  { hT := routeFinal_terminal X d Cp finite x
    hprobes := routeFinal_probes X d Cp finite x
    typed := routeFinal_typed X d Cp finite x
    hlabels := routeFinal_ownerLabels X d Cp finite x
    hLC := routeFinal_labelComponents X d Cp finite x
    hshp := route_shapes_at X d Cp finite x
    hcaps := RouteOwnerShapes.pure_caps (route_shapes_at X d Cp finite x)
    hcups := routeCupsOffAt X d Cp finite x
    hS := routeFinal_keyWordBP_ok X d Cp finite x oP TP I hO hB
    hss := hss
    hrd := hrd }

end Route

end SymPlGH.Record.Direct
