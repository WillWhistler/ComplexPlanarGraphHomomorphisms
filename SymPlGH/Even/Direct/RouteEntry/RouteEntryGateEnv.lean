module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryGateRoute
public import SymPlGH.Even.Direct.Route.RouteFamZstar
public import SymPlGH.Even.Direct.Route.RouteDeadClosed
public import SymPlGH.Even.Direct.Route.RouteFamPremises
public import SymPlGH.Even.Direct.Route.RouteFamStatesEnv
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryEnvBase
public import SymPlGH.Even.Direct.Route.RouteFamOwnersOpenRoute

/-!
# The two readings of the gate of the carried positions at the entries of the route

Lemmas 14.34, 14.36 and 14.37.

On the input of the family of final states of the replay of the design of the route, the data programs of the gate of
the carried positions of an entry compute the data of the walk: the tokens and the words of its expression
(`routeEntryCtP_run`, by `routeEnvIn_fst`), the build of the reads of its cut graph, its compact program and its typing
starts (`routeEntrySdP_run`, by `routeEnv_positions`, `routeEnv_pc`, `routeEnv_marks`) and the table of the labels of
the nodes of the respelled state (`routeEntryLabProgram_env`). So on every covering ledger, where the gate passes the carried
positions of the compiled state of the decorated replay hold (`routeEntry_gate_carried`, by `routeFam_gate_carried` at
the facts of the final states `routeFamStates_env`; `routeEntryGateCarried_route`), and, when the carried entries are
at their sorts (`RouteFamCarriedSorts`), it passes every tuple of the domain read by a labelling consistent at the
lifts, agreeing with the tuple and with a nonzero lifted record (`routeEntryGateLive_route`, by `routeFam_gate`, with
the dead ends of the final states fed, `routeDeadAt`, and the flows of the owners of the replay,
`routeFamOwnersOpen_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K]
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

attribute [local irreducible] CExpr.AddrsIn CExpr.PortsMoved finalKt cutReadsOf
  CutReads.build KeyRuns.slpChains
  SymPlGH.Complexity.Structured.Program.restrictInput SymPlGH.Record.fieldedCheckerboardReplayProgram
attribute [local irreducible] Forced routeEntryEnvL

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
/-- The cut reads of the cut graph at an input. -/
local notation "𝐂𝐑" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (𝐩 ξ)) 𝐡𝐩 (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (𝐩 ξ)) 𝐓𝐏 (routeEnvSs X d Cp finite ξ) (routeEnvRd X d Cp finite ξ)
/-- The typing starts of the compiled respelled state at an input. -/
local notation "𝐌𝐊" ξ:max => routeTypingMarks X (𝐩 ξ) (decoNodePorts (routeTableSide X).NT (routeDeco X (𝐩 ξ)))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X (𝐩 ξ))
    (routeTabVOf 𝐡𝐩 (routeEx X) (routeDeco X (𝐩 ξ)).progOf (routeDeco X (𝐩 ξ)).addrOf (routeDeco X (𝐩 ξ)).segsAt
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (stripLetterVal (routeDeco X (𝐩 ξ)).segsAt)) (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (𝐩 ξ)))
/-- The closed expansions of the expressions of the walks. -/
local notation "𝐞𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose
/-- The positions of the closed expansions of the expressions of the walks. -/
local notation "𝐩𝐬𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose
/-- **The tokens and the words of the expression of an entry of the route on the input are those of the walk**
(Lemma 14.37; `routeEnvIn_fst`). -/
theorem routeEntryCtP_run (ET : RouteEnvTables X) (x : Input D) :
    (routeEntryCtP X d Cp finite ET).run x = ((𝐜𝐟 x).tokens, eraseDecorated (𝐏𝐟 x)) := by
  letI := ET.instΛ
  have h := routeEnvIn_fst X d Cp finite ET x []
  simp only [routeEntryCtP, envTokensWordsProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    constant_run, projectFirst_run, projectSecond_run, EvenProg.tokensP_run, CompileProg.eraseProgram_run, h]

/-- **The positions with sharing of an entry of the route on the input are the build of the reads of the cut graph of
the walk** (`routeEnv_positions`). -/
theorem routeEntryShProgram_run (x : Input D) : (routeEntryShP X d Cp finite).run x = (𝐂𝐑 x).build :=
  by kernel_exact routeEnv_positions X d Cp finite x

/-- **The data of the positions of an entry of the route on the input are the build of the reads of the cut graph,
the compact program and the typing starts of the walk** (Lemmas 14.36 and 14.37;
`routeEntryShProgram_run`, `routeEnv_pc`,
`compactProgProgram_run`, `routeEnv_marks`, `routeTypingMarks_fst`). -/
theorem routeEntrySdP_run (x : Input D) :
    (routeEntrySdP X d Cp finite).run x = ((𝐂𝐑 x).build, (𝐏𝐟 x, (𝐌𝐊 x).1)) := by
  rw [routeTypingMarks_fst X (𝐩 x) 𝐡𝐩]
  simp only [routeEntrySdP, Program.fanout_run, compactProgProgram_run, routeEntryShProgram_run X d Cp finite x,
    (routeEnv_pc X d Cp finite x).1, routeEnv_marks X d Cp finite x] <;> rfl

/-- **The table of the labels of the nodes of an entry of the route on the input is that of the respelled final
state** (`routeEntryLabProgram_run`, `routeEnvStProgram_run`). -/
theorem routeEntryLabProgram_env (x : Input D) :
    (routeEntryLabP X d Cp finite).run x = ((labelTable (respellState (𝐩 x))).1,
      ((ribbonProgram (respellState (𝐩 x))).length, freshRibbon (respellState (𝐩 x)))) := by
  rw [routeEntryLabProgram_run, routeEnvStProgram_run]

/-- **Where the gate of the carried positions of an entry of the route passes, the carried positions of the compiled
state of the decorated replay hold** (Lemmas 14.34 and 14.36): `routeFam_gate_carried`
at the final states of the replay with the facts of the environment of the walks (`routeFamStates_env`) and the run
lemmas of the data programs of the entry. -/
theorem routeEntry_gate_carried (ET : RouteEnvTables X) (x : Input D)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) (hg : (routeEntryZstarP X d Cp finite ET).run (x, Y) = true) :
    RouteFamCarried X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite) x Y := by
  kernel_exact routeFam_gate_carried X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
    (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEntryCtP X d Cp finite ET) (routeEntrySdP X d Cp finite)
    (routeEntryLabP X d Cp finite) (by kernel_exact routeEntryCtP_run X d Cp finite ET)
    (by kernel_exact routeEntrySdP_run X d Cp finite) (by kernel_exact routeEntryLabProgram_env X d Cp finite) x Y hg

/-- **Where the gate of the carried positions of the entries of the route passes, the carried positions hold**
(`RouteEntryGateCarried`; `routeEntry_gate_carried`). -/
theorem routeEntryGateCarried_route : RouteEntryGateCarried X d Cp finite Ct rawt :=
  fun Γ _ _ k val hval x Y _ h => routeEntry_gate_carried X d Cp finite _ x Y h

/-- **The gate of the carried positions of the entries of the route passes the live tuples** (`RouteEntryGateLive`;
Lemmas 14.34 and 14.36): `routeFam_gate` at the final states of the replay, their owner recipes within the program
and typed (`routeFam_hwf`, `routeFam_hty`), their dead ends fed and their ports (`routeDeadAt`, `routeFam_hdead`,
`routeFam_hports`), the closed expansions of the walks (`routeEnv_closed`), the open premises of the compatible turn
tuples (`routeCompatOpen_route`, from the shapes, the read caps, the inputs of the tables, the letters of the coupon
outputs and the flows of the owners `routeFamOwnersOpen_route`), and the run lemmas of the data programs of the
entry. -/
theorem routeEntryGateLive_route
    (hsortL : RouteFamCarriedSorts X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite)) :
    RouteEntryGateLive X d Cp finite Ct rawt := by
  intro Γ _ _ k val hval x Y hY ℓ hcons hag hne
  have hdd := routeDeadAt X d Cp finite
  have hown := routeFamOwnersOpen_route X d Cp finite 𝐡𝐩 (readerCount_le_textLabelCount (routeTDatum X)) (routeML X)
    (fun _ => routeExtraction X)
  have hZ := routeCompatOpen_route X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
    (routeEnvS X d Cp finite) (readerCount_le_textLabelCount (routeTDatum X)) (routeML X)
    (routeFamStates_env X d Cp finite) (fun _ => routeExtraction X) (route_shapes_at X d Cp finite)
    (fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt X d Cp finite).replay.run ξ).1 r)
    (fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ) (routeFinal_probes X d Cp finite ξ)
      (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d Cp finite ξ)
      (routeFinal_labelComponents X d Cp finite ξ))
    (fun ρ k' g tu htu => letters_couponOutLOf _ _ _ _ _ _ _
      (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X))
      (typedCouponOut_letters (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeWalk_readerPos X (routeML X))) ρ k' g tu htu)
    hown
  have hG := routeFam_gate X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
    (routeEnvS X d Cp finite) (readerCount_le_textLabelCount (routeTDatum X)) (routeReaders_le_textLabelCount X)
    (routeML X) (routeML_isLine X) (routeFamStates_env X d Cp finite)
    (routeFam_hwf X 𝐩 (routeEnvS X d Cp finite) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeFamStates_env X d Cp finite))
    (routeFam_hdead X 𝐩 hdd) (routeFam_hports X 𝐩 hdd)
    (routeFam_hty X 𝐩 (routeEnvS X d Cp finite) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeFamStates_env X d Cp finite))
    𝐞𝐟 𝐩𝐬𝐟 (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (fun _ => routeExtraction X) hZ
    (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X))
    (routeEntryCtP X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env)
    (routeEntrySdP X d Cp finite) (routeEntryLabP X d Cp finite)
    (routeEntryCtP_run X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env)
    (by kernel_exact routeEntrySdP_run X d Cp finite) (by kernel_exact routeEntryLabProgram_env X d Cp finite) hsortL
  exact hG x Y hY ℓ ⟨hcons, hag, hne⟩

end Route

end SymPlGH.Record.Direct
