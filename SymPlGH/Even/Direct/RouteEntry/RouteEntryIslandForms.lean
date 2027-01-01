module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleAt
public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm

/-!
# The island cores of the expression of the walk of the route are in probe form

Lemma 14.37: every composite of the expression of the walk at an input that passes the
island test is an island core of the compiled expression of the respelled final state with its ports moved
(`routeExpr_decoFinalW`, `routeEnv_hc`, `routeMoved_coreFactsL`), hence in the probe evaluator's form
(`probeForm_of_islandCoreC`): the hypothesis `hpf` of the island equation of the walk (`routeEntry_hpf`).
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

attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn CExpr.PortsMoved Program.restrictInput
  fieldedCheckerboardReplayProgram

/-- **Every composite of the expression of the walk of the route that passes the island test is in the probe
evaluator's form** (Lemma 14.37): it occurs in the expression (`cOccurs_of_subAt`), the compiled expression of the
respelled final state with its ports moved, whose island cores are island cores (`routeMoved_coreFactsL`,
`EvenProg.islandCoreC_of_islandCoreCK`), the strip labels being neither closure nor local labels. The hypothesis `hpf`
of `routeIslPL_walk_routeCRW`. -/
theorem routeEntry_hpf (x : Input D) :
    ∀ f g q v, EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f g) q v → (ISL) (.comp f g) = true →
      ProbeForm (isLocalC (𝐃ᵢ).closeL (𝐃ᵢ).localL) (isStripC (𝐃ᵢ).stripL) (isLeafC (𝐃ᵢ).leafL) (.comp f g) := by
  intro f g q v hs hi
  have hJ := cOccurs_of_subAt hs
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
  have hc := hc1 (.comp f g) (by kernel_exact hJ) hi
  exact probeForm_of_islandCoreC (𝐃ᵢ).strip_disj (EvenProg.islandCoreC_of_islandCoreCK hc.2.1)

end Route

end SymPlGH.Record.Direct
