module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHalves
public import SymPlGH.Even.Direct.Route.RouteDesign
public import SymPlGH.Even.Direct.Route.RouteMoveTable
public import SymPlGH.Even.Direct.Route.RouteRayFamily
public import SymPlGH.Even.Direct.Route.RouteSeedFacts
public import SymPlGH.Even.Direct.Table.TableFuseTables

/-!
# The move identities of the replay at the route, closed

See Lemmas 14.22, 14.23 and 14.34, with Lemma 14.21 (the seed). The move identities of the replay at
the route from the core halves (`routePrefixMovesOfCores`) hold at the
data of the route: the folded extraction of its table, its replay ledger, the tables of the fusion of the table, the
typing of the route, the island completion and the table facts of the route, and the design of the route with the
seed program of its entrance coupons, the factor program, the writers of the five tags and the ray tables of the ray
families of the two shores at the type words of the decoders (`routePrefixMovesClosed`), at a cyclic presentation of
the datum of finite raw type. The seed of the design is route-typed (`routeSeedTyped_run`), its entrance coupons being
typed at the typing of the route (`routeEnt_seedTyped`). The constant of the invariant is above the growth constants of
the moves (`routeC`, `routeC_bounds`) and its labels above the labels and letters of the table (`routeΛ`,
`routeΛ_bounds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-! ## The constants -/

/-- The common bound on the exponents of the scale factors of the extraction of the route at its replay ledger. -/
def routeCx (d : ℕ) [NumberField (Fld D d)] : ℕ := Classical.choose (routeReplayLedger X d).factors_rep

/-- The route constant represents the factors of the route extraction. -/
theorem routeCx_spec (d : ℕ) [NumberField (Fld D d)] :
    (routeExtraction X).FactorsRep (routeLedgerVal (routeReplayLedger X d).S (routeReplayLedger X d).embedding
      (routeIota X d)) (routeCx X d) :=
  Classical.choose_spec (routeReplayLedger X d).factors_rep

open scoped Classical in
/-- The bits of the torsion tags of the replay ledger of the route. -/
abbrev routeTorsionBits (d : ℕ) [NumberField (Fld D d)] : ℕ :=
  ∑ t : CommGroup.torsion (routeReplayLedger X d).G,
    (finiteTypeBitEncoding (CommGroup.torsion (routeReplayLedger X d).G)).size t

/-- **The constant of the invariant of the route** (Lemma 14.23, the counts kept during the replay: the decoders, the
physical
nodes, the macro drawing, the new words and the cubic recipe of a fusion each grow by a bound of the counts of the
state, and the bounds are triangular): the maximum of the growth constants of the five moves at the replay ledger of
the route and of the constant `100` of the retirement. -/
def routeC (d : ℕ) [NumberField (Fld D d)] : ℕ :=
  max 25000 (max (tag1GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q))
    (max (tag2GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
        (ledgerMagnitude (routeReplayLedger X d).lt.q))
      (max (tag3GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
          (routeCx X d) (ledgerMagnitude (routeReplayLedger X d).lt.q))
        (tag4GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
          (routeCx X d) (routeReplayLedger X d).lt.vacBound))))

/-- **The labels of the invariant of the route** (Lemma 14.23): a bound of the labels and letters of
the fixed finite table
of the route that the moves, the retirement and the seed read and write, so that the numbers of every state stay below
the bound of its half step. -/
def routeΛ : ℕ := routeLam X + routeSeedLam X

/-- The route bound dominates the route and seed growth constants. -/
theorem routeΛ_bounds : routeLam X ≤ routeΛ X ∧ routeSeedLam X ≤ routeΛ X :=
  ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- The route constant dominates the constants used by the moves. -/
theorem routeC_bounds (d : ℕ) [NumberField (Fld D d)] :
    100 ≤ routeC X d ∧ 25000 ≤ routeC X d ∧
      tag1GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
        (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ routeC X d ∧
      tag2GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
        (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ routeC X d ∧
      tag3GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
        (routeCx X d) (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ routeC X d ∧
      tag4GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
        (routeCx X d) (routeReplayLedger X d).lt.vacBound ≤ routeC X d := by
  unfold routeC
  refine ⟨?_, le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · exact (by norm_num : 100 ≤ 25000).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-! ## The seed is route-typed -/

/-- **The entrance coupons of the seed of the route are typed at the typing of the route** (for
Lemma 14.13): the facts of the typed entrance input of the route at its own entrance coupons. -/
theorem routeEnt_seedTyped : SeedTyped (routeTable X (routeTyping X)) (routeTyping X) (routeEnt X) :=
  EvenTableInputs.seedTyped_routeTypingAt (extraLabels := (routeKeyData X (routeTyping₀ X)).extraLabels)
    (extraTypes := (routeKeyData X (routeTyping₀ X)).extraTypes) (rail := routeRail X) (stripShape := routeStripShape)
    (hrail := routeRail_bankLetter X) (route_fd X) (routeTyping X) (routeEnt X) (routeEnt_spec X).2.2.2.1
    (routeEnt_spec X).2.2.2.2.2.1 (routeExtra_physicalApart X (routeTyping₀ X))
    fun s n hn _ => routeKeyData_extraTypes_decoder X (routeTyping₀ X) ((routeEnt X).decMem s n)
      ((routeEnt_spec X).2.2.2.2.2.2 s n hn)


section Seed

variable {n : ℕ} (Cp : FramedCyclicPresentation D n) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}
  {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
  (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
    (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G kG)

include hseed in
/-- **The seed of the design is route-typed** (the hypothesis `seedTyped` of `routePrefixMoves`; Lemma 14.34 and Section
14). -/
theorem routeSeedTyped_run : ∀ x, (design.seed.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X) := by
  intro x
  rw [routeSeed_run X Cp hseed x]
  obtain ⟨states, grades⟩ := routeSeed_states X Cp x
  exact SeedPlan.owner_routeTyped _ (routeEnt_seedTyped X)
    (seedPlanOf_good (routeTable X (routeTyping X)) (routeEnt X) x x.val.property.1.1 (routeSeedState X Cp x)
      (routeTable X (routeTyping X)).q_nonzero states grades)
    (seedPlanOf_pairing x x.val.property.1.1 seedName (routeSeedState X Cp x) (seed_live x))

end Seed

/-! ## The closed identities -/

open scoped Classical in
/-- **The move identities of the replay at the route, closed** (Lemma 14.13):
`routePrefixMovesOfCores` at the folded extraction of the table of the route, its replay ledger, the tables of the
fusion of the table, the typing of the route, the island completion and the table facts of the route, the design of
the route with the seed program of the entrance coupons of the seed, the factor program, the writers of the five
tags and the ray tables of the ray families of the two shores (`routeTable_rayFamily`) at the type words of the
decoders (`routeTypeWord`), at a cyclic presentation of the datum of finite raw type, for every constant above the
growth constants of the moves and labels above `routeLam` and `routeSeedLam`. -/
def routePrefixMovesClosed (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K]
    {n : ℕ} (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)
    {Λ c : ℕ} (hΛ : routeLam X ≤ Λ) (hΛs : routeSeedLam X ≤ Λ) (hc : 25000 ≤ c)
    (hc₁ : tag1GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₂ : tag2GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₃ : tag3GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₄ : tag4GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (routeReplayLedger X d).lt.vacBound ≤ c) :
    PrefixMoves (routeReplayLedger X d).S (routeReplayLedger X d).embedding (routeIota X d)
      (routeTable X (routeTyping X)) (fun x => dartShore x)
      (routeDesign X (seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
          (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 (routeReplayLedger X d).G (routeReplayLedger X d).k)
        (routeReplayLedger X d).lt (routeTableInputs X).fuseTables
        (tag2CP (ofTable (routeTable X (routeTyping X))) (routeReplayLedger X d).lt)
        (tag4CP (routeTableInputs X).fuseTables (routeReplayLedger X d).lt (ofTable (routeTable X (routeTyping X)))
          (CompileProg.physList (routeTable X (routeTyping X))))
        (routeIslands X)
        (fun b => (routeTable_rayFamily X Cp finite (routeTyping X) b).rayTabs (routeIslands X)
          (routeTypeWord X (routeTyping X) b)) Λ c d
        (factorProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D) Cp.tagPeriod
          (routeEnt_spec X).2.2.2.2.1 d)) :=
  routePrefixMovesOfCores X (routeReplayLedger X d).S (routeReplayLedger X d).embedding
    (routeReplayLedger X d).faithful (routeIota X d) (Xf := routeExtraction X) (routeLetters X).K.complexEmbedding
    (routeLetters X).star_emb
    (routeIslands X) (routeIslandCandidates X) (routeOldWordCubes X) (routeDecoders_apart X) (routeVacua_typed X)
    (routeClosures_typed X) ((by norm_num : 100 ≤ 25000).trans hc) (routeLam_retire X hΛ)
    (routeTableInputs X).fuseTables (routeReplayLedger X d).lt
    ((routeTableInputs X).fuseTables_correct (fixed := X.fixed) (finite := X.finite) (route_fd X) (routeTyping X) rfl)
    (routeReplayLedger X d).correct (routeReplayLedger X d).hq (routeReplayLedger X d).hqr (routeCx_spec X d)
    (EvenTableInputs.fuseRouteTyped_routeTypingAt (extraTypes := (routeKeyData X (routeTyping₀ X)).extraTypes)
      (rail := routeRail X) (stripShape := routeStripShape) (hrail := routeRail_bankLetter X) (fixed := X.fixed)
      (finite := X.finite) (route_fd X) (routeTyping X) rfl (routeTransport_not_extra X))
    (EvenTableInputs.vacOne_routeTypingAt (extraLabels := (routeKeyData X (routeTyping₀ X)).extraLabels)
      (extraTypes := (routeKeyData X (routeTyping₀ X)).extraTypes) (rail := routeRail X) (stripShape := routeStripShape)
      (hrail := routeRail_bankLetter X) (route_fd X) (routeTyping X))
    (EvenTableInputs.vacTypes_routeTypingAt (extraLabels := (routeKeyData X (routeTyping₀ X)).extraLabels)
      (extraTypes := (routeKeyData X (routeTyping₀ X)).extraTypes) (rail := routeRail X) (stripShape := routeStripShape)
      (hrail := routeRail_bankLetter X) (fixed := X.fixed) (finite := X.finite) (route_fd X) (routeTyping X) rfl)
    rfl rfl hc hc₁ hc₂ hc₃ hc₄ (routeLam_tag1 X hΛ) (routeSeedLam_record X hΛs) _
    (fun s step => replayDesign_core0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step)
    (routeDesign_core1 X _ _ _ _ _ _ _ _ _ _ _)
    (fun s step => tag2CP_run _ _ s step)
    (fun s step => replayDesign_core3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step)
    (fun s step => tag4CP_run _ _ _ s step)
    (routeDesign_retire X _ _ _ _ _ _ _ _ _ _ (routeLetters X).K.complexEmbedding (routeLetters X).star_emb
      (routeIslandCandidates X) (routeOldWordCubes X) (routeDecoders_apart X)
      (fun b => routeTable_rayFamily X Cp finite (routeTyping X) b) (routeTypeWord X (routeTyping X))
      (routeTypeWord_offType X (routeTyping X)))
    (routeSeedTyped_run X Cp rfl) (routeSeedAnchor X Cp rfl) (routeSeedNumbers X Cp rfl hΛs) (routeSeedNested X Cp rfl)
    (routeSeedWhiteLegs X Cp rfl)
    (routeSeed_moveFields X Cp d (routeReplayLedger X d).S (routeReplayLedger X d).embedding _ rfl rfl).1
    (routeSeed_moveFields X Cp d (routeReplayLedger X d).S (routeReplayLedger X d).embedding _ rfl rfl).2
    (routeDesign_fits X _ _ _ _ _ _ _ _ _ _ _)

end Route

end SymPlGH.Record.Direct
