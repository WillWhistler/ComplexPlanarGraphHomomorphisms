module

public import SymPlGH.Even.Direct.Route.RouteDomCongr
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomP
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.Route.RouteEnvExpand

/-!
# The domain program of an entry of the route at its final states, and the block of the reading

Lemmas 14.34, 14.36 and 14.37 (membership in `Z_*` is checked, and the entry is zero outside it), read in the
labelled frame of Section 14.

The program of the domain of an entry of the route at the respelled final states of the replay of its design and the
cuts of their circles (`routeDomPAt`) tests the domain of the entry at the text of the route; off it the lifted
record of the text sums to zero over the labellings agreeing with the tuple (`routeDomPAt_off`), and on it the tuple
lies in the domain of the entry at the expression of the walk (`routeDomPAt_dom`), the text and the expression of the
walk having one closed expansion (`routeEnv_hexp`, `routeEnv_closed`, `routeDom_congr_expand`). The reading of the
typed datum of the route vanishes at the unit of every block other than its reading block (`routeML_readOf_ne`).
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

/-- **The program of the domain of an entry of the route at its final states** (Lemmas 14.36 and 14.37): the domain
program of the route at the readers of its letters, the respelled final states of the replay of its design and the
cuts of their circles. -/
abbrev routeDomPAt :
    Program (Input D × List (Fin dX)) Bool (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding dX))) BB :=
  routeDomP X (routeReaders X) (replayFinalProgram (routeDesignAt X d Cp finite)) (routeCutsP X d Cp finite)

attribute [local irreducible] routeFamPf routeFamCf

/-- The labellings of an expression of the untyped datum at the readers of the route are finite. -/
noncomputable local instance routeLabelsFintype {E : OExpr (R₀X).signature [] []} :
    Fintype (Expr.Labels (routeTDatum X).Perms (routeReaders X) E) :=
  Expr.labelsFintype (routeReaders X) E

open Classical in
/-- **Off the domain the lifted record of the text of the route sums to zero over the labellings agreeing with the
tuple** (Lemmas 14.34 and 14.37): the field `off` of the premises of the entry at `routeDomPAt` (`routeDomP_off`). -/
theorem routeDomPAt_off (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (XX) ((WSOF) x) ((COF) x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin dX)
    (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = false) :
    ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then
      routeLiftRecord (routeTD X (routeTyping X)) (routePerm X) (routeTD_laws X (routeTyping X))
        (routeDatumAt X (routeTyping X)) (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X)))
        (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 1 E ℓ else 0) = 0 :=
  routeDomP_off X (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1)
    (replayFinalProgram (routeDesignAt X d Cp finite)) (routeCutsP X d Cp finite)
    (replayFinalProgram_run (routeDesignAt X d Cp finite)) (routeCutsP_run X d Cp finite) (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeReaders_le_textLabelCount X) x hE z hd

/-- **On the domain the tuple lies in the domain of the entry at the expression of the walk**
(Lemmas 14.36 and 14.37): the program tests the domain of the entry at the text of the route
(`routeEntryDomProgram_run`),
whose expansion is the closed expansion of the expression of the walk (`routeEnv_hexp`, `routeEnv_closed`), so the
domains agree (`routeDom_congr_expand`). The field `hdom` of the premises of the entry at `routeDomPAt`. -/
theorem routeDomPAt_dom (x : Input D) (Y : List (Fin dX)) (hd : (routeDomPAt X d Cp finite).run (x, Y) = true) :
    RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (RouteNatural X)
      (EvenProg.outPC (TX) (XX) (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y := by
  obtain ⟨e, ps, h'⟩ := routeEnv_closed X d Cp finite x
  have h := (routeEnv_hexp X d Cp finite x).trans h'
  have hR := (routeEntryDomProgram_run (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
    (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
    (routeReaders X) (textLabelCode (routeTDatum X)) (RouteNatural X) (InputBits D)
    (replayFinalProgram (routeDesignAt X d Cp finite)) (routeCutsP X d Cp finite)
    (replayFinalProgram_run (routeDesignAt X d Cp finite)) (routeCutsP_run X d Cp finite) (routeNTPrograms X)
    (le_max_left _ _) x Y).mp (by kernel_exact hd)
  refine routeDom_congr_expand (XX) (TX).σ ?_ ?_ h h' _ _ _ hR
  · intro g _ _ hg
    exact (congrArg (wordPerm (TX).σ) (outLettersC_spec _ _ g hg)).symm
  · intro g _ _ hg
    exact outPC_eq_wordPerm (TX) (XX) _ g hg

end Route

end SymPlGH.Record.Direct
