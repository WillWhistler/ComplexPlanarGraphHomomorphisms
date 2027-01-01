module

public import SymPlGH.Even.Direct.Route.RouteEnvRouteAt
public import SymPlGH.Even.Direct.Route.RouteKindsCut
public import SymPlGH.Even.Direct.Route.RouteCutsAt
public import SymPlGH.Even.Direct.Cut.CutPositionsRouteW
public import SymPlGH.Even.Direct.TrackTablesRoute
public import SymPlGH.Even.Direct.TrackNodesRoute
public import SymPlGH.Even.Direct.StrandKeyRoute
public import SymPlGH.Even.Direct.LegsRoute
public import SymPlGH.Even.Direct.StartsRoute
public import SymPlGH.Even.Direct.Route.RouteNodeStarted
public import SymPlGH.Even.Direct.OrbitKeysStateKeys
public import SymPlGH.Even.Direct.EnclosedRouteBounds
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.TD.TDStripProg
public import SymPlGH.Even.Direct.LabelStartsProgram
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Statement.ScalarLedgerPrograms

/-!
# The programs of the environment of the walks of the route

Lemmas 14.34 and 14.37 (Lemma 14.24): the programs from which
the environment of an entry of the route is computed on the input of a family of states, at the final states of the
replay of the design of the route.

* the final state of the input: the replay of the design followed by its first part (`routeEnvStProgram`);
* the node tables and the windows of the table side (`routeNTPrograms`, `routeEnvQ`), the kinds of the cores
  (`routeEnvTagProgram`), the pieces of the letter sources (`routeEnvPiecesProgram`), the orbit identifiers at the rails and without
  a rail (`routeEnvO`, `routeEnvONo`);
* the cuts of the circles with their representatives, the free legs, the strand starts, the starts of the nodes on the
  input of the starts program, the reset positions of the ports, the keys of the letters, the tables of the tracked
  nodes and the tracks (`routeEnvCutsRP`, `routeEnvLegsRP`, `routeEnvStsProgram`, `routeEnvLsProgram`, `routeEnvNslProgram`,
  `routeEnvNsProgram`, `routeEnvRsProgram`, `routeEnvLkProgram`, `routeEnvTbProgram`, `routeEnvTtProgram`): the tracks and the expression read the
  representative starts whose labels no node starts, the carried positions of the tracked tables all of them;
* the program of the keys of the owners and the straight-line program of the keys (`routeEnvOP`, `routeEnvKeyProgram`);
* a unary bound of the input covering the circle cuts at the rails and without a rail and the letters keyed by their
  own copies of the respelled final states (`routeEnv_budget`, `routeEnvBd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables NodeWindowPrograms trackNodeTablesBits)
open SymPlGH.Algorithm.Bands (Piece)
open SymPlGH.UnitEquation (scalarLedgerBits)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits)
open SymPlGH.Record.Direct.JoinProg (PieceB)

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

local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-! ## The tables, the cores and the orbit identifiers -/

/-- The bound of the coupon nodes of the node tables of the route. -/
abbrev routeEnvb : ℕ :=
  max 1 (routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X))).occBound

/-- The environment bound is positive. -/
theorem routeEnvb_pos : 1 ≤ routeEnvb X := le_max_left _ _

/-- **The windows of the node tables of the table side of the route as programs.** -/
abbrev routeEnvQ : NodeWindowPrograms (routeTableSide X).NT (routeEnvb X) :=
  (routeCouponsAt X (routeTyping X)).routeCoreNodeWindowPrograms (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) TL (routeTable X (routeTyping X)).islandLabel (routeEnvb X)

/-- **The kinds of the cores of the route as a program.** -/
abbrev routeEnvTagProgram : Program ℕ ℕ NB NB :=
  coreTagProgram (coreList (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- Running the program `routeEnvTagProgram X` on `l` returns `JoinProg.coreTag (CO l)`. -/
theorem routeEnvTagProgram_run (l : ℕ) : (routeEnvTagProgram X).run l = JoinProg.coreTag (CO l) :=
  coreTagProgram_run _ l

/-- **The pieces of the letter sources of the tables of the route as a program.** -/
abbrev routeEnvPiecesProgram : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding PieceB) :=
  JoinProg.letterSrcPiecesProgram TL (routeEnvTagProgram X)

/-- Running the program `routeEnvPiecesProgram X` on `(l, (n, m))` returns `(letterSrcTablePieces
(transportLabel`. -/
theorem routeEnvPiecesProgram_run (l n m : ℕ) :
    (routeEnvPiecesProgram X).run (l, (n, m)) =
      (letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO).pieces l n m :=
  JoinProg.letterSrcPiecesProgram_run TL (routeEnvTagProgram X) (routeEnvTagProgram_run X) l n m

/-- **The orbit identifier programs of the route at its rails.** -/
abbrev routeEnvO : OrbitIdPrograms (routeOrbitIds TL CO LO (routeRail X)) :=
  routeRailIdPrograms X (routeNTPrograms X) (routeEnvTagProgram X) (routeEnvTagProgram_run X)

/-- **The orbit identifier programs of the route without a rail**, for the keys of the owners. -/
def routeEnvONo : OrbitIdPrograms (routeOrbitIds TL CO LO OrbitKeys.noRail) := by
  have h : (OrbitKeys.noRailP).run = OrbitKeys.noRail := funext fun _ => rfl
  exact h ▸ JoinProg.routeIdPrograms TL (routeEnvTagProgram X) CO OrbitKeys.noRailP (routeNTPrograms X).listOne
    (routeNTPrograms X).listOne_run (routeEnvTagProgram_run X)

/-! ## The starts, the legs and the tracks -/

/-- **The cuts of the circles of the route with the representatives of their strands** as a program. -/
abbrev routeEnvCutsRP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × StartRep)) circleInB
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)) :=
  cutsRP (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeEnvO X)

/-- **The free legs of the route with the representatives of their strands** as a program. -/
abbrev routeEnvLegsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB :=
  legsRP (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeArgProgram X (routeNTPrograms X).listOne) (routeRailP X)
    (legWindow X) TL

/-- **The strand starts of the route** as a program, input `(bound, state)`. -/
abbrev routeEnvStsProgram : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding CompileProg.sSB) :=
  stsRouteP X (routeNTPrograms X) (routeEnvLegsRP X)

/-- **The representative starts of the route** as a program, input `(bound, state)`: those of the state, read by the
carried positions and the member reads of the tracked tables. -/
abbrev routeEnvLsProgram : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding CompileProg.sSB) :=
  CompileProg.labelStartsProgram.comp (projectSecond _ _)

/-- Running the program `routeEnvLsProgram` on `(B, p)` returns `labelStarts p`. -/
theorem routeEnvLsProgram_run (B : List Unit) (p : MacroState) : routeEnvLsProgram.run (B, p) = labelStarts p := by
  simp only [Program.comp_run, projectSecond_run, CompileProg.labelStartsProgram_run]

/-- **The labels the nodes of the route start, on the input of the starts program.** -/
abbrev routeEnvNsProgram : Program StIn (List StrandStart) stInB (listBitEncoding CompileProg.sSB) :=
  nsRouteProgram X (routeNTPrograms X)

/-- **The reset positions of the ports of the route** as a program. -/
abbrev routeEnvRsProgram : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))) :=
  rsRouteP X (routeNTPrograms X) (routeEnvLegsRP X)

/-- **The labels the nodes of the route start** as a program. -/
abbrev routeEnvNslProgram : Program (MacroState × List (CEnd × StartRep)) (List StrandStart)
    (prodBitEncoding macroStateBits cERLB) (listBitEncoding CompileProg.sSB) :=
  nodeStartedRouteProgram X (routeNTPrograms X)

/-- **The keys of the letters of the owner recipes of the route** as a program. -/
abbrev routeEnvLkProgram :=
  letterKeyProgram (routeNTPrograms X).listOne (routeEnvPiecesProgram X) (routeArgProgram X (routeNTPrograms X).listOne)

/-- **The tables of the tracked nodes of the route** as a program, at the finite table of the other tables of list `1`
and the bounds of the route. -/
abbrev routeEnvTbProgram : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits :=
  trackTablesProgram (routeEnvO X) (routeEnvb X) (routeNTPrograms X) (routeEnvQ X) (routeRailP X) (routeNTPrograms X).listOne
    (kdOfTagProgram (routeEnvTagProgram X)) TL (routeTableXt X (routeReaders_pos X (routeML X))) (routeTableBw X)
    (routeLeafBound X)
    (trackCarriedProgram (routeEnvO X) (routeNTPrograms X) (routeEnvQ X) (routeEnvLkProgram X) (routeHeadLabels TT TL CO) TL
      (couponBound X) routeEnvLsProgram (tbExprProgram (routeEnvO X) (routeEnvb X)))
    (trackReadsProgram (routeEnvO X) (routeNTPrograms X) (routeHeadLabels TT TL CO) TL (couponBound X) routeEnvLsProgram
      (tbExprProgram (routeEnvO X) (routeEnvb X)))

/-- **The tracks of the decorated replay of the route** as a program. -/
abbrev routeEnvTtProgram : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits :=
  tracksProgram (routeEnvO X) (routeEnvStsProgram X)

/-! ## The keys -/

/-- **The nodes of an owner of the route** as a program, over the orbit identifiers without a rail. -/
abbrev routeEnvOP :=
  OrbitKeys.ownerKeysProgram (routeEnvPiecesProgram X) (routeNTPrograms X).listOne (routeEnvONo X)

/-- **The straight-line program of the keys of the route** as a program, input `(bound, state)`. -/
abbrev routeEnvKeyProgram : Program (List Unit × MacroState) KeySLP circleInB keySLPBits :=
  OrbitKeys.keyWordBP (routeEnvOP X)

/-! ## The final states and the bound -/

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The final state of the input** as a program: the replay of the design of the route, its first part. -/
abbrev routeEnvStProgram : Program (Input D) MacroState (InputBits D) macroStateBits :=
  (projectFirst macroStateBits (scalarLedgerBits (routeReplayLedger X d).G (routeReplayLedger X d).k)).comp
    (routeDesignAt X d Cp finite).replay

/-- Running the program `routeEnvStProgram X d Cp finite` on `x` returns `((routeDesignAt X d Cp
finite).replay.run x).1`. -/
theorem routeEnvStProgram_run (x : Input D) :
    (routeEnvStProgram X d Cp finite).run x = ((routeDesignAt X d Cp finite).replay.run x).1 := by
  simp only [Program.comp_run, projectFirst_run]

/-- **A unary bound of the input covers the circle cuts at the rails of the route and without a rail, and the letters
keyed by their own copies, of the respelled final states** (Lemmas 14.23, 14.34 and 14.36). -/
theorem routeEnv_budget : ∃ c e : ℕ, ∀ x : Input D,
    (circleCuts LO TS (routeRail X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
        ((budgetProgram (InputBits D) c e).run x).length ∧
      ((circleCuts LO TS OrbitKeys.noRail (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
          ((budgetProgram (InputBits D) c e).run x).length ∧
        (KeyRuns.repLetters LO TS (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
          ((budgetProgram (InputBits D) c e).run x).length) := by
  have h₁ := circleCuts_le_budgetProgram (routeRail X) (InputBits D)
    (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1)
    (routeCircleCutsAtRail X d Cp finite (routeRail X))
  obtain ⟨c₂, e₂, h₂⟩ := OrbitKeys.exists_budgetProgram_both (InputBits D) _ _
    (routeNoRailCutsBudgetAt X d Cp finite) (routeRepLettersBudgetAt X d Cp finite)
  obtain ⟨c, e, h⟩ := OrbitKeys.exists_budgetProgram_both (InputBits D) _
    (fun x => max
      (circleCuts LO TS OrbitKeys.noRail (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length
      (KeyRuns.repLetters LO TS (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length) h₁
    ⟨c₂, e₂, fun x => max_le (h₂ x).1 (h₂ x).2⟩
  exact ⟨c, e, fun x => ⟨(h x).1, (le_max_left _ _).trans (h x).2, (le_max_right _ _).trans (h x).2⟩⟩

/-- The constants of the unary bound of the route. -/
def routeEnvCE : ℕ × ℕ :=
  ((routeEnv_budget X d Cp finite).choose, (routeEnv_budget X d Cp finite).choose_spec.choose)

/-- The circle cuts of the respelled state are bounded by the budget. -/
theorem routeEnvCE_spec (x : Input D) :
    (circleCuts LO TS (routeRail X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
        ((budgetProgram (InputBits D) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x).length ∧
      ((circleCuts LO TS OrbitKeys.noRail (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
          ((budgetProgram (InputBits D) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x).length ∧
        (KeyRuns.repLetters LO TS (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
          ((budgetProgram (InputBits D) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x).length) :=
  (routeEnv_budget X d Cp finite).choose_spec.choose_spec x

/-- **The unary bound of an input** of the route. -/
abbrev routeEnvBd (x : Input D) : List Unit :=
  List.replicate ((routeEnvCE X d Cp finite).1 * ((InputBits D).size x + 1) ^ (routeEnvCE X d Cp finite).2) ()

end Route

end SymPlGH.Record.Direct
