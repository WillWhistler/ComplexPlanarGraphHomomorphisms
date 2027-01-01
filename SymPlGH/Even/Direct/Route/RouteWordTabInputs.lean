module

public import SymPlGH.Even.Direct.Route.RouteEnvWalks

/-!
# The programs of the walk data read by the word tables at the route

Theorem 14.1 and Lemmas 14.36 and 14.37.

At every input, the environment of an entry of the route at the empty tuple returns the compressed program of the walk
(`routeTextPP`, `routeTextPP_run`), and the program of the positions with sharing of the cut graph returns the shared
positions of the walk, whose group words are the group words of the walk (`routeTextSP_run`, `routeTextWP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains)
open SymPlGH.Record.Direct.TrackW (derivedExprTables)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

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

set_option quotPrecheck false

local notation "RT" => routeTDatum X
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "HV" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO

/-- **The compressed program of the walk as a program of the input**: the decorated program returned by the
environment of an entry at the empty tuple. -/
def routeTextPP (ET : RouteEnvTables X) : Program (Input D) DecoProgram (InputBits D) decoProgramBits :=
  ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))).comp
    ((routeEnvIn X d Cp finite ET).comp ((Program.identity (InputBits D)).fanout
      (constant (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))) [])))

/-- Running the program `routeTextPP X d Cp finite ET` on `x` returns the value of `routeFamPf`
given in the statement. -/
theorem routeTextPP_run (ET : RouteEnvTables X) (x : Input D) :
    (routeTextPP X d Cp finite ET).run x =
      routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
        (routeEnvS X d Cp finite) x := by
  simp only [routeTextPP, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, projectFirst_run,
    projectSecond_run, routeEnvIn_fst X d Cp finite ET x []]

/-- **The positions with sharing of the walk as a program of the input** (`positionsFamilyProgram` at the programs of the
environment). -/
abbrev routeTextSP : Program (Input D) (SharedPositions (routeRd X)) (InputBits D) (sharedPositionsBits (routeRd X)) :=
  positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
    (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X HP)
    (routeTableBw X) (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2

/-- The shared positions of the walk at an input. -/
abbrev routeTextS (x : Input D) : SharedPositions (routeRd X) :=
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (PF x)) HP TL CO
    (routeRail X) LO TS (respellState (PF x)) TPr (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x)).build

/-- Running the program `routeTextSP X d Cp finite` on `x` returns `routeTextS X d Cp finite x`. -/
theorem routeTextSP_run (x : Input D) : (routeTextSP X d Cp finite).run x = routeTextS X d Cp finite x := by
  kernel_exact routeEnv_positions X d Cp finite x

/-- **The group words of the walk as a program of the input.** -/
def routeTextWP : Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits) :=
  ((projectFirst _ _).comp (projectSecond _ _)).comp (routeTextSP X d Cp finite)

/-- Running the program `routeTextWP X d Cp finite` on `x` returns `(routeTextS X d Cp finite
x).words`. -/
theorem routeTextWP_run (x : Input D) : (routeTextWP X d Cp finite).run x = (routeTextS X d Cp finite x).words := by
  simp only [routeTextWP, Program.comp_run, projectFirst_run, projectSecond_run, routeTextSP_run]

end Route

end SymPlGH.Record.Direct
