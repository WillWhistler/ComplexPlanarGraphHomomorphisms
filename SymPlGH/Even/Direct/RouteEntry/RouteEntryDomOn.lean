module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomAt

/-!
# The tuples of the domain of the walk of an entry of the route pass its domain program

Lemmas 14.36 and 14.37, read in the labelled frame of Section 14.

The program of the domain of an entry of the route (`routeDomPAt`) accepts every tuple in the domain of the entry at
the expression of the walk (`routeDomPAt_run_of_dom`): the program tests the domain at the text of the route
(`routeEntryDomProgram_run`), whose expansion is the closed expansion of the expression of the walk (`routeEnv_hexp`,
`routeEnv_closed`), so the two domains agree (`routeDom_congr_expand`). This is the converse of `routeDomPAt_dom`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open scoped BigOperators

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

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

attribute [local irreducible] routeFamPf routeFamCf routeFamMerged routeFamTm routeFamWo routeFamWs routeFamWp
  CExpr.AddrsIn Program.restrictInput

/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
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

/-- **A tuple in the domain of the entry at the expression of the walk passes the domain program of the entry**
(Lemmas 14.36 and 14.37; the converse of `routeDomPAt_dom`): the expression of the walk and the text of the route
have one closed expansion (`routeEnv_hexp`, `routeEnv_closed`), so the domain at the walk is the domain at the text
(`routeDom_congr_expand`), which the program tests (`routeEntryDomProgram_run`). -/
theorem routeDomPAt_run_of_dom (x : Input D) (Y : List (Fin dX))
    (hY : RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (RouteNatural X)
      (EvenProg.outPC (TX) (XX) (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y) :
    (routeDomPAt X d Cp finite).run (x, Y) = true := by
  obtain ⟨e, ps, h'⟩ := routeEnv_closed X d Cp finite x
  have h := (routeEnv_hexp X d Cp finite x).trans h'
  refine (routeEntryDomProgram_run (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
    (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
    (routeReaders X) (textLabelCode (routeTDatum X)) (RouteNatural X) (InputBits D)
    (replayFinalProgram (routeDesignAt X d Cp finite)) (routeCutsP X d Cp finite)
    (replayFinalProgram_run (routeDesignAt X d Cp finite)) (routeCutsP_run X d Cp finite) (routeNTPrograms X)
    (le_max_left _ _) x Y).mpr ?_
  refine routeDom_congr_expand (XX) (TX).σ ?_ ?_ h' h _ _ _ hY
  · intro g _ _ hg
    exact outPC_eq_wordPerm (TX) (XX) _ g hg
  · intro g _ _ hg
    exact (congrArg (wordPerm (TX).σ) (outLettersC_spec _ _ g hg)).symm

end Route

end SymPlGH.Record.Direct
