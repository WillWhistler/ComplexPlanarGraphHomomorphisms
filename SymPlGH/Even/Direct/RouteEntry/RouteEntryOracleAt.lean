module

public import SymPlGH.Even.Direct.Route.RouteCupsOff
public import SymPlGH.Even.Direct.Route.RouteEnvOrigins
public import SymPlGH.Even.Direct.Route.RouteFamKinds
public import SymPlGH.Even.Direct.Route.RouteBaseOracles

/-!
# The oracle table of the base of an entry of the route at the walk of the input

Lemma 14.37: the typed
oracle table of the base of the environment of an entry of the route at an input holds the oracle of the base of the
walk (`routeBaseOr`) at every offset (`routeEntry_hor`).

The table is the typed table of the turn slots (`routeEnvIn_tables`), computed at the merged table of the walk split by
the kinds of its word nodes (`routeOTabProgram_run`, the pieces at the origins of the keys being pure, `routeFam_hpure`),
with the parts of the environment computed at the input (`routeEnv_expr`, `routeEnv_pc`, `routeEnv_positions`,
`routeEnv_origT`). Over the expansion of the table of the route it holds the oracle of the base
(`otAt_routeOracleExt`): the entries of the table read their runs from the left lifts of their outputs, an enlarged
leaf the lifts of a leaf (`routeTable_lifts`); the letters of the split values fit the turn coordinates
(`wordNodesFit_letterFit_normTurns` at `routeWalk_letterFit_route` and `routeSplit_route`); the values at the leaves
have references of at most one letter (`wordNodesFit_leafRefs_normTurns` at `routeLeafRefs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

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

attribute [local irreducible] routeFamPf routeFamCf
  CExpr.AddrsIn Program.restrictInput fieldedCheckerboardReplayProgram respellState Program.comp Program.fanout
  Program.transport projectFirst projectSecond

/-- The typed datum of the route. -/
local notation "RT" => routeTDatum X
/-- The rows of list `1` of the table side of the route. -/
local notation "LO" => (routeTableSide X).NT.listOne
/-- The letters of the transport at the core of the route. -/
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
/-- The transport label of the route. -/
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
/-- The cores of the route. -/
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
/-- The leaf labels of the cores of the route. -/
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
/-- The final state of the replay of the design at an input. -/
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The final states of the replay of the design. -/
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "HP" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO
/-- The compressed program of the walk at an input. -/
local notation "PFX" x:max => routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite) x
/-- The expression of the walk at an input. -/
local notation "CFX" x:max => routeFamCf X PFf HP (routeEnvS X d Cp finite) x
/-- The merged table of the walk at an input, split by the kinds of its word nodes. -/
local notation "TMX" x:max => routeFamTm X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite) x
/-- The group words of the merged table of the walk at an input. -/
local notation "WOX" x:max => routeFamWo X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite) x

open SymPlGH.Evaluation.Odd.Record.EvenProg in
/-- **The typed oracle table of the base of an entry of the route at an input holds the oracle of the base of the
walk** (Lemma 14.37): at every offset, when the leaf flags of the tables of the entry are the leaf labels of the
cores and the expression of the walk expands. The field `hor` of `routeEntry_hT`. -/
theorem routeEntry_hor (ET : RouteEnvTables X) (hleafF : ∀ l, ET.leafFlagP.run l = LeafR l) (x : Input D)
    (y : List (Fin (textLabelCount RT))) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated (PFX x)) (CFX x) = some (E, ps)) (off : ℕ) :
    otAt ((routeEnvIn X d Cp finite ET).run (x, y)).2.2.2.1 off =
      (routeBaseOr X (PFX x) (CFX x) (TMX x) (WOX x) (fun l => ET.leafFlagP.run l) y off).tokens := by
  letI := ET.instΛ
  have hT := routeFinal_terminal X d Cp finite x
  have hprobes := routeFinal_probes X d Cp finite x
  have typed := routeFinal_typed X d Cp finite x
  have hlabels := routeFinal_ownerLabels X d Cp finite x
  have hLC := routeFinal_labelComponents X d Cp finite x
  have hcaps : PureCapsAt (routeRail X) (PF x) := (route_shapes_at X d Cp finite x).pure_caps
  have hcups := routeCupsOffAt X d Cp finite x
  have hS := routeEnvS_ok X d Cp finite x hT hprobes typed hlabels
  have hss := routeEnvSs_starts X d Cp finite x
  have hrd := routeEnvRd_reads X d Cp finite x
  have hq := routeFam_hpure X hT hprobes typed hlabels hLC hcaps hcups HP hS TPr (routeEnvSs X d Cp finite x)
    (routeEnvRd X d Cp finite x)
  have hletM := routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups HP hS TPr hss hrd (routeTL X) 1
  have hsplit := routeSplit_route X hT hprobes typed hlabels hLC hcaps hcups HP hS TPr hss hrd (routeTL X) 1 hq hletM
  have hlet := wordNodesFit_letterFit_normTurns (routeTL X) (routeEx X) (eraseDecorated (PFX x))
    (routeFamMerged X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite) x).1 (PFX x) (routeStripL X) TL (routeLetterCup X) (routeLetterCap X)
    (routeRail X) (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a)
    (fun a => readSlots_letterCapOf _ _ a)
    (fun a => (routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K) a) (CFX x) 1 (by kernel_exact hletM)
    (by kernel_exact hsplit)
  have honeL := wordNodesFit_leafRefs_normTurns (routeTL X) (routeEx X) (eraseDecorated (PFX x))
    (routeFamMerged X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite) x).1 (PFX x) LeafR (routeStripL X) TL (routeLeaf_stripL X) (CFX x) 1
    (by kernel_exact (routeLeafRefs X hT hprobes typed hlabels hLC HP (S := routeEnvS X d Cp finite x) TPr
      (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x) (routeTL X) 1))
  have hone : WordNodesFit (routeTL X) (routeEx X) (eraseDecorated (PFX x)) (fun _ J o => ∀ l s t,
      J = .table l s t → (fun l => !LeafR l) l = false →
        RefsOneLetter (PFX x) (((TMX x).lookup o).getD (.lit []))) 1 (CFX x) 0 := by
    refine WordNodesFit.mono ?_ 1 (CFX x) 0 honeL
    intro _ J o h l s t hJ hl
    subst hJ
    have hf : leafFlagOf LeafR (.table l s t : CExpr (routeRd X).signature) = true := by
      simpa [leafFlagOf] using hl
    kernel_exact h hf
  have hor := otAt_routeOracleExt (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table (routeTL X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (eraseDecorated (PFX x)) (PFX x) (TMX x)
    (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (WOX x) (liftLeaf (routeTL X)
      (textLabelCode RT) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (PFX x))) (CFX x) y) m).left)
    LeafR (CFX x) (fun l => !LeafR l) (fun l h => by simp [h]) (routeTL_mate X)
    (fun _ _ _ _ he => routeTable_lifts X he) hE hlet hone off
  have hrail : (routeRailP X).run = routeRail X := funext (routeRailProgram_run X)
  have hstrip : (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel).run =
      routeStripL X :=
    (funext (routeStripLP_run (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)).trans
      (coreStripL_routeCoreOf X)
  have hflag : (fun l => ET.leafFlagP.run l) = LeafR := funext hleafF
  unfold routeEnvIn routeEnvFP
  erw [routeEnvIn_tables, routeOTabProgram_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LeafR hleafF _ ?hq]
  case hq =>
    simp only [Program.comp_run, projectFirst_run]
    erw [(routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2, routeEnv_positions X d Cp finite x,
      routeEnv_origT X d Cp finite x, hrail]
    exact hq
  simp only [Program.comp_run, projectFirst_run]
  erw [(routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2, routeEnv_positions X d Cp finite x,
    routeEnv_expr X d Cp finite x, routeEnv_origT X d Cp finite x, hrail, hstrip]
  unfold routeBaseOr
  rw [hflag]
  simp only [← routeWordVals_getD (code := textLabelCode RT) (T := routeTL X) (X := routeEx X)
    (hact := (routeSlotTwistR X).act) (hmul := (routeSlotTwistR X).mul)] at hor
  convert hor using 4
  case e'_3 =>
    rename_i k
    kernel_exact (routeWordVals_getD (code := textLabelCode RT) (T := routeTL X) (X := routeEx X)
      (act := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (hact := (routeSlotTwistR X).act) (hmul := (routeSlotTwistR X).mul) (ws := eraseDecorated (PFX x))
      (c := CFX x) (y := y) (words := WOX x) (h := k)).symm
  all_goals kernel_refl

end Route

end SymPlGH.Record.Direct
