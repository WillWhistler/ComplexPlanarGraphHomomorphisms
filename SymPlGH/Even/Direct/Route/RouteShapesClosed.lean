module

public import SymPlGH.Even.Direct.Route.RouteClosed
public import SymPlGH.Even.Direct.Route.RouteShapesTag0
public import SymPlGH.Even.Direct.Core.CoreTag2Shapes
public import SymPlGH.Even.Direct.Route.RouteTag3Shapes
public import SymPlGH.Even.Direct.Route.RouteShapesTag4

/-!
# The design of the route, its core halves and the shapes of its final states

See Lemmas 14.22, 14.23 and 14.34, with Lemmas 14.3 and 14.21 (the seed).

The design of the route (`routeDesignClosed`) is the design of the direct replay at the route with the seed program of
the entrance coupons of the seed, the factor program, the writers of the five tags, the tables of the fusion of the
table and the ray tables of the ray families of the two shores at the type words of the decoders, at a cyclic
presentation of the datum of finite raw type: the design of `routePrefixMovesClosed`. Its cores are core halves at the
route for every constant above the growth constants of the moves and labels above `routeLam` and `routeSeedLam`
(`routeCoreHalvesClosed`), its retirement runs as `ReplayTable.retireAll` at every state with its detached trees and at
most one nesting entry per port (`routeDesignClosed_retire`), and its final states have the shapes of the owners of the
route (`routeShapesClosed`): the seed has them (`routeShapes_seed`) and the cores of the five tags keep them
(`routeCoreShapes_tag0`, …, `routeCoreShapes_tag4`), by `routeShapes_final`. At the end of the schedule the final
state has the invariant of the route, which is route-typed and anchored, and writes the empty live map
(`routeFinal_good`, `routeFinal_denotes`).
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

/-- **The design of the direct replay at the route** (Section 14): `routeDesign` with the seed program of the
entrance coupons of the seed of the route, the ledgers of the scales of its replay ledger, the tables of the fusion of
its table, the writers of the tags 2 and 4, the island completion of its table, the ray tables of the ray families of
the two shores at the type words of the decoders, the factor program, the labels `Λ` and the constant `c`, at a cyclic
presentation of the datum of finite raw type. -/
abbrev routeDesignClosed (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
    (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType) (Λ c : ℕ) :
    DirectDesign D (G := (routeReplayLedger X d).G) (k := (routeReplayLedger X d).k) d MacroState macroStateBits :=
  routeDesign X (seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
      (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 (routeReplayLedger X d).G (routeReplayLedger X d).k)
    (routeReplayLedger X d).lt (routeTableInputs X).fuseTables
    (tag2CP (ofTable (routeTable X (routeTyping X))) (routeReplayLedger X d).lt)
    (tag4CP (routeTableInputs X).fuseTables (routeReplayLedger X d).lt (ofTable (routeTable X (routeTyping X)))
      (CompileProg.physList (routeTable X (routeTyping X))))
    (routeIslands X)
    (fun b => (routeTable_rayFamily X Cp finite (routeTyping X) b).rayTabs (routeIslands X)
      (routeTypeWord X (routeTyping X) b)) Λ c d
    (factorProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D) Cp.tagPeriod
      (routeEnt_spec X).2.2.2.2.1 d)

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The move identities of the design of the route** (Section 14): `routePrefixMovesClosed` read at
`routeDesignClosed`. -/
abbrev routeMovesClosed {Λ c : ℕ} (hΛ : routeLam X ≤ Λ) (hΛs : routeSeedLam X ≤ Λ) (hc : 25000 ≤ c)
    (hc₁ : tag1GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₂ : tag2GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₃ : tag3GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₄ : tag4GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (routeReplayLedger X d).lt.vacBound ≤ c) :
    PrefixMoves (routeReplayLedger X d).S (routeReplayLedger X d).embedding (routeIota X d)
      (routeTable X (routeTyping X)) (fun x => dartShore x) (routeDesignClosed X d Cp finite Λ c) :=
  routePrefixMovesClosed X d Cp finite hΛ hΛs hc hc₁ hc₂ hc₃ hc₄

/-- **The retirement of the design of the route runs as the retirement of its table** at every state that writes a
coloured live map with its detached trees and has at most one nesting entry per port (Lemma 14.22),
the vacua chosen by the
ray tables of the two shores. -/
theorem routeDesignClosed_retire (Λ c : ℕ) :
    ∀ M : LiveMap, M.Coloured → ∀ (entrance : MacroState)
      (s : DirectState MacroState (routeReplayLedger X d).G (routeReplayLedger X d).k) step,
      StateWithDetached (routeTable X (routeTyping X)) entrance M s.1 →
      s.1.nesting.length ≤ (portList s.1.1.2.2).length →
      (routeDesignClosed X d Cp finite Λ c).retire.run (s, step) =
        ((routeTable X (routeTyping X)).retireAll (routeExtraction X) (routeIslands X) s.1, s.2) :=
  routeDesign_retire X _ _ _ _ _ _ _ _ _ _ (routeLetters X).K.complexEmbedding (routeLetters X).star_emb
    (routeIslandCandidates X) (routeOldWordCubes X) (routeDecoders_apart X)
    (fun b => routeTable_rayFamily X Cp finite (routeTyping X) b) (routeTypeWord X (routeTyping X))
    (routeTypeWord_offType X (routeTyping X))

omit [DecidableEq (routeLetters X).K.K] in
/-- **The fusion of the table of the route is route-typed, and its vacua are not of list `1` and are typed at their
currents only** (Theorem 14.1 and Lemma 14.37): the facts of the typing of the route at its tables. -/
theorem routeFusionFacts :
    (routeExtraction X).FuseRouteTyped (routeTyping X) ∧
      (∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', (routeTyping X).listOne ω = false) ∧
      ∀ s', ∀ ω ∈ (routeTable X (routeTyping X)).vacua s', ∀ t ∈ (routeTyping X).types ω,
        t = (([] : Word), [((routeExtraction X).vacLetter ω, true)]) :=
  ⟨EvenTableInputs.fuseRouteTyped_routeTypingAt (extraTypes := (routeKeyData X (routeTyping₀ X)).extraTypes)
      (rail := routeRail X) (stripShape := routeStripShape) (hrail := routeRail_bankLetter X) (fixed := X.fixed)
      (finite := X.finite) (route_fd X) (routeTyping X) rfl (routeTransport_not_extra X),
    EvenTableInputs.vacOne_routeTypingAt (extraLabels := (routeKeyData X (routeTyping₀ X)).extraLabels)
      (extraTypes := (routeKeyData X (routeTyping₀ X)).extraTypes) (rail := routeRail X) (stripShape := routeStripShape)
      (hrail := routeRail_bankLetter X) (route_fd X) (routeTyping X),
    EvenTableInputs.vacTypes_routeTypingAt (extraLabels := (routeKeyData X (routeTyping₀ X)).extraLabels)
      (extraTypes := (routeKeyData X (routeTyping₀ X)).extraTypes) (rail := routeRail X) (stripShape := routeStripShape)
      (hrail := routeRail_bankLetter X) (fixed := X.fixed) (finite := X.finite) (route_fd X) (routeTyping X) rfl⟩

/-- **The cores of the five tags of the design of the route are core halves** (Section 14), at the value of the replay
ledger of the route, for every constant above the growth constants of the moves and labels above `routeLam` and
`routeSeedLam`: `routeCoreHalf_tag0`, …, `routeCoreHalf_tag4` at the writers of the
design. -/
theorem routeCoreHalvesClosed {Λ c : ℕ} (hΛ : routeLam X ≤ Λ) (hΛs : routeSeedLam X ≤ Λ) (hc : 25000 ≤ c)
    (hc₁ : tag1GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₂ : tag2GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₃ : tag3GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₄ : tag4GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (routeReplayLedger X d).lt.vacBound ≤ c) (t : Fin 5) :
    RouteCoreHalf X Λ c (routeDesignClosed X d Cp finite Λ c)
      (routeLedgerVal (routeReplayLedger X d).S (routeReplayLedger X d).embedding (routeIota X d)) t := by
  have inj := routeLedgerVal_injective (routeReplayLedger X d).S (routeReplayLedger X d).embedding (routeIota X d)
    (routeReplayLedger X d).faithful
  have htab := (routeTableInputs X).fuseTables_correct (fixed := X.fixed) (finite := X.finite) (route_fd X)
    (routeTyping X) rfl
  obtain ⟨FR, vacOne, vacTypes⟩ := routeFusionFacts X
  match t with
  | 0 =>
    exact routeCoreHalf_tag0 X hc (fun s step => replayDesign_core0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step) _
      (routeLam_tag1 X hΛ)
  | 1 =>
    exact routeCoreHalf_tag1 X (routeReplayLedger X d).lt _ inj (routeReplayLedger X d).hq
      (routeReplayLedger X d).hqr hc₁ (routeDesign_core1 X _ _ _ _ _ _ _ _ _ _ _) (routeLam_tag1 X hΛ)
  | 2 =>
    exact routeCoreHalf_tag2 X (routeReplayLedger X d).lt _ inj (routeReplayLedger X d).hq
      (routeReplayLedger X d).hqr hc₂ (routeSeedLam_record X hΛs) (fun s step => tag2CP_run _ _ s step)
  | 3 =>
    exact routeCoreHalf_tag3 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ inj htab
      (routeReplayLedger X d).correct (routeCx_spec X d) (routeReplayLedger X d).hqr FR vacOne vacTypes hc₃
      (routeSeedLam_record X hΛs) (vacLetters_le X (routeLam_retire X hΛ))
      (fun s step => replayDesign_core3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step)
  | 4 =>
    exact routeCoreHalf_tag4 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ inj htab
      (routeReplayLedger X d).correct (routeCx_spec X d) (routeReplayLedger X d).hqr FR vacOne vacTypes rfl rfl hc₄
      hc₂ (routeSeedLam_record X hΛs) (vacLetters_le X (routeLam_retire X hΛ))
      (fun s step => tag4CP_run _ _ _ s step)

/-- **The final states of the design of the route have the shapes of the owners of the route**
(Lemmas 14.23 and 14.37): the seed has them (`routeShapes_seed`), and the cores of the five tags
keep them, the retirement as
`routeShapes_retireAll` (`routeShapes_final`). -/
theorem routeShapesClosed {Λ c : ℕ} (hΛ : routeLam X ≤ Λ) (hΛs : routeSeedLam X ≤ Λ) (hc : 25000 ≤ c)
    (hc₁ : tag1GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₂ : tag2GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₃ : tag3GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₄ : tag4GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (routeReplayLedger X d).lt.vacBound ≤ c) :
    ∀ x, routeShapes X ((routeDesignClosed X d Cp finite Λ c).replay.run x).1 := by
  have h := routeCoreHalvesClosed X d Cp finite hΛ hΛs hc hc₁ hc₂ hc₃ hc₄
  have htab := (routeTableInputs X).fuseTables_correct (fixed := X.fixed) (finite := X.finite) (route_fd X)
    (routeTyping X) rfl
  obtain ⟨FR, vacOne, vacTypes⟩ := routeFusionFacts X
  exact routeShapes_final X (routeReplayLedger X d).S (routeReplayLedger X d).embedding
    (routeReplayLedger X d).faithful (routeIota X d) (Xf := routeExtraction X) (routeLetters X).K.complexEmbedding
    (routeLetters X).star_emb (routeIslands X) (routeIslandCandidates X) (routeOldWordCubes X) (routeDecoders_apart X)
    (routeVacua_typed X) (routeClosures_typed X) ((by norm_num : 100 ≤ 25000).trans hc) (routeLam_retire X hΛ)
    (routeReplayLedger X d).lt (routeReplayLedger X d).hq (routeReplayLedger X d).hqr hc₁ (routeLam_tag1 X hΛ) _
    (routeDesign_core1 X _ _ _ _ _ _ _ _ _ _ _) (routeDesignClosed_retire X d Cp finite Λ c)
    (h 0) (h 2) (h 3) (h 4)
    (routeSeedTyped_run X Cp rfl) (routeSeedAnchor X Cp rfl) (routeSeedNumbers X Cp rfl hΛs) (routeSeedNested X Cp rfl)
    (routeSeedWhiteLegs X Cp rfl)
    (routeSeed_moveFields X Cp d (routeReplayLedger X d).S (routeReplayLedger X d).embedding _ rfl rfl).1
    (routeSeed_moveFields X Cp d (routeReplayLedger X d).S (routeReplayLedger X d).embedding _ rfl rfl).2
    (routeDesign_fits X _ _ _ _ _ _ _ _ _ _ _)
    (fun x => routeShapes_seed X Cp _ rfl (routeSeedTyped_run X Cp rfl) x)
    (routeCoreShapes_tag0 X (fun s step => replayDesign_core0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step))
    (routeCoreShapes_tag2 X (routeReplayLedger X d).lt (fun s step => tag2CP_run _ _ s step))
    (routeCoreShapes_tag3 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes
      (fun s step => replayDesign_core3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step))
    (routeCoreShapes_tag4 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes (fun s step => tag4CP_run _ _ _ s step))

/-! ## The design at the constants of the route -/

/-- **The design of the route at its constants** (Lemma 14.23): the labels `routeΛ` above the labels and letters of the
table and the constant `routeC` above the growth constants of the moves. -/
abbrev routeDesignAt : DirectDesign D (G := (routeReplayLedger X d).G) (k := (routeReplayLedger X d).k) d MacroState
    macroStateBits :=
  routeDesignClosed X d Cp finite (routeΛ X) (routeC X d)

/-- **The move identities of the design of the route at its constants** (Section 14). -/
abbrev routeMovesAt :
    PrefixMoves (routeReplayLedger X d).S (routeReplayLedger X d).embedding (routeIota X d)
      (routeTable X (routeTyping X)) (fun x => dartShore x) (routeDesignAt X d Cp finite) :=
  routeMovesClosed X d Cp finite (routeΛ_bounds X).1 (routeΛ_bounds X).2 (routeC_bounds X d).2.1
    (routeC_bounds X d).2.2.1 (routeC_bounds X d).2.2.2.1 (routeC_bounds X d).2.2.2.2.1 (routeC_bounds X d).2.2.2.2.2

/-- **The cores of the five tags of the design of the route at its constants are core halves.** -/
theorem route_core_halves_at (t : Fin 5) :
    RouteCoreHalf X (routeΛ X) (routeC X d) (routeDesignAt X d Cp finite)
      (routeLedgerVal (routeReplayLedger X d).S (routeReplayLedger X d).embedding (routeIota X d)) t :=
  routeCoreHalvesClosed X d Cp finite (routeΛ_bounds X).1 (routeΛ_bounds X).2 (routeC_bounds X d).2.1
    (routeC_bounds X d).2.2.1 (routeC_bounds X d).2.2.2.1 (routeC_bounds X d).2.2.2.2.1 (routeC_bounds X d).2.2.2.2.2 t

/-- **The final states of the design of the route at its constants have the shapes of the owners of the route.** -/
theorem route_shapes_at : ∀ x, routeShapes X ((routeDesignAt X d Cp finite).replay.run x).1 :=
  routeShapesClosed X d Cp finite (routeΛ_bounds X).1 (routeΛ_bounds X).2 (routeC_bounds X d).2.1
    (routeC_bounds X d).2.2.1 (routeC_bounds X d).2.2.2.1 (routeC_bounds X d).2.2.2.2.1 (routeC_bounds X d).2.2.2.2.2

/-- **The final state of the replay has the invariant of the route** (Section 14): it is route-typed and
anchored, at the end of the schedule. -/
theorem routeFinal_good (x : Input D) :
    routeGood X (routeΛ X) (routeC X d) (fun x => dartShore x) (routeDesignAt X d Cp finite) x (trace D x).length
      ((routeDesignAt X d Cp finite).replay.run x) :=
  ((routeMovesAt X d Cp finite).result x).1

/-- **The final state of the replay writes the empty live map** with the state predicate of Section 14. -/
theorem routeFinal_denotes (x : Input D) :
    StateDenotes (routeTable X (routeTyping X)) ((routeDesignAt X d Cp finite).seed.run x).1
      (liveMapAt (fun x => dartShore x) x (trace D x).length) ((routeDesignAt X d Cp finite).replay.run x).1 :=
  ((routeMovesAt X d Cp finite).result x).2.1

/-- **The final state of the replay is route-typed** (Theorem 14.1). -/
theorem routeFinal_typed (x : Input D) :
    ((routeDesignAt X d Cp finite).replay.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X) :=
  (routeFinal_good X d Cp finite x).typed

/-- **The owner recipes of the final state read words of its program** (Lemma 14.23): the recipes of a written state lie
within its word program. -/
theorem routeFinal_within (x : Input D) :
    ∀ v ∈ ((routeDesignAt X d Cp finite).replay.run x).1.1.2.2, ∀ r, v.1 = .inr r →
      r.Within ((routeDesignAt X d Cp finite).replay.run x).1.1.1.length := by
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := routeFinal_denotes X d Cp finite x
  exact shape.wellFormed.recipes

end Route

end SymPlGH.Record.Direct
