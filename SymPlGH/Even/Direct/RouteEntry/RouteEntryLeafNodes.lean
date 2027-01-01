module

public import SymPlGH.Even.Direct.Route.RouteShapeIslands
public import SymPlGH.Even.Direct.Route.RouteTablesKeptOld
public import SymPlGH.Even.Direct.Route.RouteEnvPorts
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld
public import SymPlGH.Even.Direct.Route.RouteLiftTables

/-!
# The leaf coupons of the expression of the walk of the route read the words of the leaves

Lemma 14.37 (the enlarged leaf after the decoder step at the end of a chain; the tables are fixed), at the expression
of an entry of the walk of the route at an input over its compressed program.

Every table node of the compiled expression of the respelled final state is a kept entry off COPY whose leaf nodes read
words of the leaves on old letters (`routeTables_keptOffCopyOld`). The expression of the walk is that expression with
its ports moved to the compressed program, which carries the words of the ports (`routeExpr_decoFinalW`,
`routeEnv_hc`), so its leaf coupons read the same words (`tablesAll_mapAddr_words`, `routeEntry_leafNodes`).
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

/-- **The leaf coupons of the expression of the walk of the route read the words of the leaves of the island data**
(Lemma 14.37): every table node of a leaf label of the expression of the walk at an input has its output
word, in the compressed program of the walk, among the words of the leaves on old letters. The premise of the kept
table of the walk (`expandVars_keptTable`). -/
theorem routeEntry_leafNodes (x : Input D) :
    LeafNodesAt (𝐃ᵢ).leafL (𝐃ᵢ).Zs (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) := by
  have h := routeTables_keptOffCopyOld X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
    (route_shapes_at X d Cp finite x)
  have he : 𝐜𝐟 x = (routeDecoExpr X (((routeDesignAt X d Cp finite).replay.run x).1)).mapAddr
      (fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
        finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
        (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnvS X d Cp finite x))
        (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2)) := by
    unfold routeFamCf
    exact routeExpr_decoFinalW X ((routeDesignAt X d Cp finite).replay.run x).1 𝐡𝐩 _
  rw [he]
  refine (leafNodesAt_iff_tablesAll _ _ _ _).mpr ?_
  exact tablesAll_mapAddr_words (P := fun l _ v => coreLeafL (routeIslandKinds X) l = true → v ∈ routeOldLeafWords X)
    _ _ (routeEnv_hc X d Cp finite x) (tablesAll_imp (fun _ _ _ h => h.1) _ h)

end Route

end SymPlGH.Record.Direct
