module

public import SymPlGH.Even.Direct.Route.RouteEnvWalks
public import SymPlGH.Even.Direct.Route.RouteZstarGate
public import SymPlGH.Even.Direct.Route.RouteEnvRouteP
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomainFrame
public import SymPlGH.Even.Direct.TypingMarksProgram
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.DerivedAddrsProgram
public import SymPlGH.Even.Direct.Cut.CutVirtProgram
public import SymPlGH.Even.Direct.Replay.ReplayRespellProgram
public import SymPlGH.Even.Direct.TypingMarksTables
public import SymPlGH.Even.Direct.CompactProgP

/-!
# The gate of the carried positions of an entry of the route

See Lemmas 14.34, 14.36 and 14.37.

At the route the data of the gate of the carried positions (`routeZstarGateP`) are read off the input of the family of
final states: the tokens of the expression of the environment of the entry and its word program
(`routeEntryCtP`, by `envTokensWordsProgram` at `routeEnvIn`), the positions with sharing, the compact decorated program and
the typing starts (`routeEntrySdP`: `positionsFamilyProgram`, the compact program of `routePcFP`, `routeTypingMarksFamilyProgram`)
and the table of the labels of the nodes of the respelled state (`routeEntryLabP`: its replay of the starts, the length
of its ribbon program and its fresh ribbon), at the programs of the environment of the route.
The gate on them is the program of the carried positions of an entry of the route (`routeEntryZstarP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)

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

/-- **The tokens of the expression of an entry of the route and its word program on the input** (Lemma 14.34):
`envTokensWordsProgram` at the environment of the entry `routeEnvIn` on the tables `ET`. -/
def routeEntryCtP (ET : RouteEnvTables X) :
    Program (Input D) (List CToken × WordProgram) (InputBits D) tokensWordsBits :=
  letI := ET.instΛ
  envTokensWordsProgram (routeEnvIn X d Cp finite ET)

/-- **The positions with sharing of an entry of the route on the input** (Lemma 14.34): `positionsFamilyProgram` at the
programs of the environment of the route. -/
def routeEntryShP : Program (Input D) (SharedPositions (routeRd X)) (InputBits D) (sharedPositionsBits (routeRd X)) :=
  positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
    (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X))
    (routeTable X (routeTyping X)).transportLabel (routeTableXt X (routeReaders_pos X (routeML X))) (routeTableBw X)
    (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2

/-- **The positions with sharing, the compact decorated program with the pieces and the typing starts of an entry of
the route on the input** (Lemmas 14.34 and 14.36): `routeEntryShP`, the compact program of
`routePcFP` with the standalone
nodes of the positions (`compactProgP`) and `routeTypingMarksFamilyProgram` at the programs of the environment of the
route. -/
def routeEntrySdP :
    Program (Input D) (SharedPositions (routeRd X) × (DecoProgram × List ((ℕ × ℕ) × ℕ))) (InputBits D)
      (sharedDataBits (routeRd X)) :=
  (routeEntryShP X d Cp finite).fanout
    ((compactProgP (routePcFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite)
        (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2) (routeEntryShP X d Cp finite)).fanout
      (routeTypingMarksFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
        (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X) (routeEnvNslProgram X)
        (routeEnvTtProgram X) (routeEnvTbProgram X) (routeNTPrograms X).listOne (InputBits D) (routeEnvStProgram X d Cp finite)
        (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2))

/-- **The table of the labels of the nodes of an entry of the route on the input** (Lemma 14.34): the replay of the
starts of the respelled state of the input, the length of its ribbon program and its fresh ribbon. -/
def routeEntryLabP : Program (Input D) (DecoProgram × (ℕ × ℕ)) (InputBits D)
    (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)) :=
  let rs : Program (Input D) MacroState (InputBits D) macroStateBits :=
    respellStateProgram.comp (routeEnvStProgram X d Cp finite)
  ((projectFirst decoProgramBits CompileProg.tableB).comp (DerivedProg.labelTableProgram.comp rs)).fanout
    ((DerivedProg.ribbonLenProgram.comp rs).fanout (CutGraph.freshRibbonProgram.comp rs))

/-- Running the entry label program returns the labelled table and the ribbon program of the
respelled state. -/
theorem routeEntryLabProgram_run (x : Input D) :
    (routeEntryLabP X d Cp finite).run x =
      ((labelTable (respellState ((routeEnvStProgram X d Cp finite).run x))).1,
        ((ribbonProgram (respellState ((routeEnvStProgram X d Cp finite).run x))).length,
          freshRibbon (respellState ((routeEnvStProgram X d Cp finite).run x)))) := by
  simp only [routeEntryLabP, Program.comp_run, Program.fanout_run, projectFirst_run, respellStateProgram_run,
    DerivedProg.labelTableProgram_run, DerivedProg.ribbonLenProgram_run, CutGraph.freshRibbonProgram_run]

/-- **The program of the carried positions of an entry of the route** (Section 12): the gate
`routeZstarGateP` at the lifted letters of the route, its slot twist, the expansion of the route, the codes of the
labels of the text and the twists of the slots, on the data `routeEntryCtP`, `routeEntrySdP`, `routeEntryLabP`. -/
def routeEntryZstarP (ET : RouteEnvTables X) :
    Program (Input D × List (Fin (textLabelCount (routeTDatum X)))) Bool
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X))))) BB :=
  routeZstarGateP (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
    (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (routeEx X) (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
    (textLabelCode (routeTDatum X))
    (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (routeEntryCtP X d Cp finite ET) (routeEntrySdP X d Cp finite) (routeEntryLabP X d Cp finite)

end Route

end SymPlGH.Record.Direct
