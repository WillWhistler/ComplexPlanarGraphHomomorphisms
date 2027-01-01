module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOracleAt
public import SymPlGH.Even.Direct.Route.RouteFamInputs
public import SymPlGH.Even.Direct.Route.RouteFamIr

/-!
# The input oracle table of the base of an entry of the route at the walk of the input

Lemma 14.37: the typed input table of the base of the environment of an entry of the route at an input holds the
input oracle of the base of the walk (`routeBaseIr`) at every offset (`routeEntry_hir`).

The program of the input pieces computes the table of the input pieces of the route at the final state of the replay
(`routeEnv_origI`, `inputOriginsReadsProgram_route`); moved to the compressed program its pieces are pure
(`routeFam_hpureI`, from `routeMovedInputs_pieces_pure`). So the typed input table is the typed table of the merged
input values (`routeEnvIn_tables`, `routeITabProgram_run`), which holds their typed terms at every offset
(`otAt_tdOTabMix_mixSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains phiOf KeySLPOK termKey)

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

/-- The cut graph of the walk at an input. -/
local notation "CRX" x:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (PF x)) HP TL CO (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x)
  (routeEnvRd X d Cp finite x)
/-- The unary bound of the route at an input. -/
local notation "BD" x:max => routeEnvBd X d Cp finite x

/-- **The program of the input pieces computes the table of the input pieces of the route** at the final state of the
replay of every input (Lemma 14.37; `inputOriginsReadsProgram_route`). -/
theorem routeEnv_origI (x : Input D) :
    (routeOrigIFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X)
        (routeEnvRsProgram X) (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X)
        (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeNTPrograms X).listOne TL (routeTableBw X)
        (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x =
      routeInputOriginTable X (PF x) HP := by
  have hB := (routeEnvBd_spec X d Cp finite x).1
  have h0 := routeOrigIFP_run (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X)
    (routeEnvRsProgram X) (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X)
    (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeNTPrograms X).listOne TL (routeTableBw X)
    (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2 x
  rw [h0, routeEnvStProgram_run]
  have h1 := inputOriginsReadsProgram_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) HP (routeNTPrograms X) (routeEnvb_pos X) (routeEnvQ X) _
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvCutsRP X) (routeEnvLegsRP X)
    (routeEnvNsProgram X) (routeEnvRsProgram X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeRailProgram_run X)
    (routeEnvPiecesProgram X) _ _
    (routeTableXt X HP) (routeTableBw X) (routeLeafBound X) TPr (routeEnvPiecesProgram_run X)
    (routeNTPrograms X).listOne_run (routeNTPrograms X).listOne_run (BD x)
    (tracksP_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
      (routeFinal_labelComponents X d Cp finite x) (routeEnvO X) (routeEnvStsProgram X) (BD x) hB
      (routeEnv_sts X d Cp finite x))
    (routeEnv_tb X d Cp finite x)
    (keySegFacts0_route X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
      (route_shapes_at X d Cp finite x) HP
      (routeEnv_hcases X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x))
      (routeEnv_hnocopy X d Cp finite x (routeFinal_terminal X d Cp finite x)))
  kernel_exact h1

/-- **The input pieces of the route moved to the compressed program are pure**
(Lemmas 14.34 and 14.37): at every key of the
table of the input pieces moved by the address map with the pieces (`routeMovedInputs_pieces_pure`). -/
theorem routeFam_hpureI {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hlabels : OwnerLabels LO TS p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    ∀ o ∈ moveOrigins (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
        (routeRecipeDatum X p).cuts) (routeInputOriginTable X p hpos), ∀ q ∈ o.2,
      PiecePure (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
        (routeRecipeDatum X p).cuts)) (routeRail X) q := by
  intro o ho q hq
  unfold moveOrigins at ho
  obtain ⟨⟨k, ps⟩, hk, rfl⟩ := List.mem_map.mp ho
  obtain ⟨t, -, ht⟩ := List.mem_map.mp hk
  cases ht
  exact routeMovedInputs_pieces_pure X hT hprobes typed hlabels hLC hcaps hcups hpos hS Sh t.1 q hq

open SymPlGH.Evaluation.Odd.Record.EvenProg in
/-- **The typed input table of the base of an entry of the route at an input holds the input oracle of the base of
the walk** (Lemma 14.37): at every offset, the typed term of the merged input turns at
the left lifts of the inputs of the word nodes. The field `hir` of `routeEntry_hT`. -/
theorem routeEntry_hir (ET : RouteEnvTables X) (x : Input D) (y : List (Fin (textLabelCount RT))) (off : ℕ) :
    otAt ((routeEnvIn X d Cp finite ET).run (x, y)).2.2.2.2 off =
      (routeBaseIr X (PFX x) (CFX x) (routeFamInputMerged X (PF x) HP
        (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
          (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x))
        (routeEnvS X d Cp finite x)) y off).tokens := by
  letI := ET.instΛ
  have hT := routeFinal_terminal X d Cp finite x
  have hprobes := routeFinal_probes X d Cp finite x
  have typed := routeFinal_typed X d Cp finite x
  have hlabels := routeFinal_ownerLabels X d Cp finite x
  have hLC := routeFinal_labelComponents X d Cp finite x
  have hcaps : PureCapsAt (routeRail X) (PF x) := (route_shapes_at X d Cp finite x).pure_caps
  have hcups := routeCupsOffAt X d Cp finite x
  have hS := routeEnvS_ok X d Cp finite x hT hprobes typed hlabels
  have hq := routeFam_hpureI X hT hprobes typed hlabels hLC hcaps hcups HP hS
    (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
      (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x)).build
  have hrail : (routeRailP X).run = routeRail X := funext (routeRailProgram_run X)
  unfold routeEnvIn routeEnvFP
  erw [routeEnvIn_tables, routeITabProgram_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?hq]
  case hq =>
    simp only [Program.comp_run, projectFirst_run]
    erw [(routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2, routeEnv_positions X d Cp finite x,
      routeEnv_origI X d Cp finite x, hrail]
    exact hq
  simp only [Program.comp_run, projectFirst_run]
  erw [(routeEnv_pc X d Cp finite x).1, (routeEnv_pc X d Cp finite x).2, routeEnv_positions X d Cp finite x,
    routeEnv_expr X d Cp finite x, routeEnv_origI X d Cp finite x, hrail]
  unfold routeBaseIr
  have hor := otAt_tdOTabMix_mixSel (T := routeTL X) (lo := (routeEx X).letterOf)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (PFX x)
    ((routeFamInputMerged X (PF x) HP (CRX x) (routeEnvS X d Cp finite x)).1.map fun p => (p.1, p.2.map fun m =>
      (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
        (routeFamInputMerged X (PF x) HP (CRX x) (routeEnvS X d Cp finite x)).2
        (liftLeaf (routeTL X) (textLabelCode RT) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (PFX x)))
          (CFX x) y) m).left))
    (wordInOffsets (routeTL X) (routeEx X) (eraseDecorated (PFX x)) (CFX x)) [] off
  convert hor using 4
  case e'_2 =>
    funext p
    kernel_exact congrArg (fun f => (p.1, DecoSel.map f p.2)) (funext fun m =>
      routeWordVals_getD (code := textLabelCode RT) (T := routeTL X) (X := routeEx X)
        (act := copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (hact := (routeSlotTwistR X).act) (hmul := (routeSlotTwistR X).mul) (ws := eraseDecorated (PFX x))
        (c := CFX x) (y := y) (words := (routeFamInputMerged X (PF x) HP (CRX x) (routeEnvS X d Cp finite x)).2)
        (h := m))
  all_goals kernel_refl

end Route

end SymPlGH.Record.Direct
