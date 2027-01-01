module

public import SymPlGH.Even.Direct.Route.RouteFinalLeaves
public import SymPlGH.Even.Direct.Route.RouteKeyLabels

/-!
# The probes, the labels and the keys at the final states of the route

Lemmas 14.23 and 14.34.

The final state of the replay of the design of the route writes the empty live map with the state predicate of Section
14
(`routeFinal_denotes`), so its island probes read addresses of its word program (`routeFinal_probes`). The anchor of the
invariant of the replay carries the label invariants (`RouteAnchor.labels`): the owner recipes are typed by the labels
of their ports (`routeFinal_ownerLabels`) and the labels are passage components (`routeFinal_labelComponents`). At the
respelled final state the program of the keys from a program of the nodes of an owner gives the keys of its recipe
words (`routeFinal_keyWordBP_ok`).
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

/-- **The island probes of the final state of the replay of the route read addresses of its word program**
(Section 14). -/
theorem routeFinal_probes (x : Input D) :
    ∀ r ∈ ((routeDesignAt X d Cp finite).replay.run x).1.probes,
      r.Within ((routeDesignAt X d Cp finite).replay.run x).1.1.1.length :=
  probesWithin_of_denotes (routeFinal_denotes X d Cp finite x)

/-- **The owner recipes of the final state of the replay of the route are typed by the labels of their ports**
(Lemma 14.34): the anchor of the invariant of the route carries the owner labels from the seed through every move. -/
theorem routeFinal_ownerLabels (x : Input D) :
    OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      ((routeDesignAt X d Cp finite).replay.run x).1 :=
  (routeFinal_good X d Cp finite x).anchored.labels.1

/-- **The labels of the final state of the replay of the route are passage components** (Lemmas 14.23 and 14.34): the
anchor of the invariant of the route carries them from the seed through every move. -/
theorem routeFinal_labelComponents (x : Input D) :
    LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      ((routeDesignAt X d Cp finite).replay.run x).1 :=
  (routeFinal_good X d Cp finite x).anchored.labels.2.1

/-- **The program of the keys gives the keys of the recipe words of the respelled final state of the replay of the
route** (Lemma 14.34; `routeKeyWordBP_ok`): from a program `oP` of the nodes of an owner and a unary bound `B` covering
the circles cut with no rail. -/
theorem routeFinal_keyWordBP_ok (x : Input D)
    (oP : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) KeySLP
      OrbitKeys.StateProg.OwnInB keySLPBits) (TP : TablePieces LO TS) (I : OrbitIds LO TS OrbitKeys.noRail)
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (E : List Unit),
      OrbitKeys.AddrsIn (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1 r →
      r.CircleTyped (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1 LO TS →
      I.count (respellState ((routeDesignAt X d Cp finite).replay.run x).1).1.1 r ≤ E.length →
      oP.run ((((respellState ((routeDesignAt X d Cp finite).replay.run x).1, r), pb), (n, R)), E) =
        OrbitKeys.ownerNodesD n R LO TS TP (respellState ((routeDesignAt X d Cp finite).replay.run x).1) pb r)
    {B : List Unit} (hB : (circleCuts LO TS OrbitKeys.noRail
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤ B.length) :
    KeySLPOK (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
      (termKey LO TS (respellState ((routeDesignAt X d Cp finite).replay.run x).1))
      ((OrbitKeys.keyWordBP oP).run (B, respellState ((routeDesignAt X d Cp finite).replay.run x).1)) :=
  OrbitKeys.routeKeyWordBP_ok X oP (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x) TP I hO hB

end Route

end SymPlGH.Record.Direct
