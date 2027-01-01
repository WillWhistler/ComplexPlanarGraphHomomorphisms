module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomAt
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFactsL
public import SymPlGH.Even.Direct.Route.RouteFlowParts
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld
public import SymPlGH.Even.Direct.Route.RouteEnvPorts
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# The island cores and the variables of the expression of the walk of the route

See Lemmas 14.34, 14.36 and 14.37, at the expression of an entry of the walk of the route at an
input: the compiled expression of the decorated replay at the respelled final state with its ports moved to the
compressed program of the walk (`routeExpr_decoFinalW`, `routeEnv_hc`).

* `routeEntry_hcf`: every node reached by the walk is, when it passes the island test, an island core with its facts
  (`routeMoved_coreFactsL`, the reached nodes occurring in the expression, `RouteWalkNode.c_occurs`);
* `routeEntry_hdisj`: a strip label of the island data of the route is neither a closure nor a local label;
* `routeEntry_hy`: a tuple of labels of the text has at most one label per variable of the expression of the walk, the
  two having one expansion (`routeEnv_hexp`, `CExpr.length_varKinds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Record.Direct.CutGraph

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

set_option quotPrecheck false
set_option hygiene false

attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn Program.restrictInput
  fieldedCheckerboardReplayProgram

/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)
/-- The final states of the replay of the design of the route. -/
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
/-- The word programs of the final states of the replay with the readers at the cuts. -/
local notation "WSOF" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X)
  (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The compressed expressions of the final states of the replay with the readers at the cuts. -/
local notation "COF" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The island data of the route at the final states of the replay. -/
local notation "𝐃ᵢ" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
    (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
    x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
/-- The island test of the route. -/
local notation "ISL" => isIslandC (coreCloseL (routeIslandKinds X))

/-- **Every node reached by the walk of the route that passes the island test has the facts of an island core**
(Lemma 14.37): the reached nodes occur in the expression of the walk (`RouteWalkNode.c_occurs`), the
compiled expression of the respelled final state with its ports moved to the compressed program of the walk
(`routeExpr_decoFinalW`, `routeEnv_hc`), whose island cores have their facts (`routeMoved_coreFactsL`). The field `hcf`
of the premises of an entry at a tuple. -/
theorem routeEntry_hcf (x : Input D) :
    ∀ c', RouteWalkNode (routeCarry X) (ISL) (𝐜𝐟 x) c' → IsEvalLeaf (routeCarry X) (ISL) c' →
      CoreFactsL (XX) (eraseDecorated (𝐏𝐟 x)) (ISL) (coreCloseL (routeIslandKinds X))
        (coreLocalL (routeIslandKinds X)) (𝐃ᵢ).stripL (coreLeafL (routeIslandKinds X)) c' := by
  intro c' hw _
  have hJ := hw.c_occurs
  have he : 𝐜𝐟 x = (routeDecoExpr X (((routeDesignAt X d Cp finite).replay.run x).1)).mapAddr
      (fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
        finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
        (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnvS X d Cp finite x))
        (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2)) := by
    unfold routeFamCf
    exact routeExpr_decoFinalW X ((routeDesignAt X d Cp finite).replay.run x).1 𝐡𝐩 _
  rw [he] at hJ
  have hc0 := routeMoved_coreFactsL (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
    (route_shapes_at X d Cp finite x) (ws' := eraseDecorated (𝐏𝐟 x))
    (f := fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
        finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
        (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnvS X d Cp finite x))
        (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2)) (fun _ => rfl)
  have hm := routeEnv_hc X d Cp finite x
  have hc1 := hc0 (by kernel_exact hm)
  exact hc1 c' (by kernel_exact hJ)

/-- **A strip label of the island data of the route is neither a closure nor a local label** (the field `hdisj` of
the premises of an entry at a tuple). -/
theorem routeEntry_hdisj : ∀ l, (𝐃ᵢ).stripL l = true →
    coreCloseL (routeIslandKinds X) l = false ∧ coreLocalL (routeIslandKinds X) l = false :=
  fun l h => coreStrip_disj (routeIslandKinds X) l h

/-- **A tuple of labels of the text of the route has at most one label per variable of the expression of the walk**
(Lemma 14.36): the text and the expression of the walk have one expansion (`routeEnv_hexp`), whose variables are the
variables of either (`CExpr.length_varKinds`). The field `hy` of the premises of an entry at a tuple. -/
theorem routeEntry_hy (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (XX) ((WSOF) x) ((COF) x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin dX) :
    (List.ofFn z).length ≤ nVars (𝐜𝐟 x) := by
  rw [List.length_ofFn]
  exact (CExpr.length_varKinds (XX) _ _ ((routeEnv_hexp X d Cp finite x).symm.trans hE)).ge

end Route

end SymPlGH.Record.Direct
