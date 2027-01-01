module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryGateEnv

/-!
# The gate of the carried positions of an entry of the route passes the live labellings

Lemmas 14.34 and 14.36.

On the tables `ET` of any environment of an entry of the route, the gate of the carried positions of the entry
(`routeEntryZstarP`) passes every tuple read by a consistent labelling of the closed expansion of the walk with a
nonzero record with lifts, when the carried entries are at their sorts (`routeEntry_liveZ`): the tuple lies in the
domain of the entry (`routeDom_of_consistent_agrees`), and the gate passes the live tuples of the domain
(`routeFam_gate`, at the facts of the final states of the replay, as in `routeEntryGateLive_route`).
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

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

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
/-- The closed expansions of the expressions of the walks. -/
local notation "𝐞𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose
/-- The positions of the closed expansions of the expressions of the walks. -/
local notation "𝐩𝐬𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose
/-- The lifted letters of the route. -/
local notation "𝐓𝐋" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The matrices of the coupons of the route. -/
local notation "𝐌𝐀" => routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The gate of the carried positions of an entry of the route passes the tuples read by the live labellings**
(Lemmas 14.34 and 14.36): on the tables `ET`, when the carried entries of the compiled state are at their sorts
(`hsortL`), every tuple read by a labelling of the closed expansion of the walk consistent at the lifts and with a
nonzero record lies in the domain of the entry (`routeDom_of_consistent_agrees`) and is passed by the gate
(`routeFam_gate`). -/
theorem routeEntry_liveZ (ET : RouteEnvTables X)
    (hsortL : RouteFamCarriedSorts X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite)) :
    ∀ (x : Input D) (Y : List (Fin (textLabelCount (routeTDatum X))))
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeReaders X) (𝐞𝐟 x)),
      (routeTDatum X).LiftConsistentNode (routeTD_laws X (routeTyping X)) (𝐓𝐋).dim (𝐓𝐋).σ
          ((𝐓𝐋).passage (routeTD_laws X (routeTyping X))) 𝐌𝐀 (routeTwist X (routeTyping X)) 𝐚𝐜𝐭 (routeReaders X) 1
          (𝐞𝐟 x) ℓ →
        Agrees (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) (𝐞𝐟 x) ℓ (𝐩𝐬𝐟 x) Y →
        twRecord (routeTDatum X) (routeTD_laws X (routeTyping X)) (𝐓𝐋) 𝐌𝐀 (routeTwist X (routeTyping X))
            (routeReaders X) ((𝐓𝐋).liftedReader (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) (𝐞𝐟 x) ℓ ≠ 0 →
          (routeEntryZstarP X d Cp finite ET).run (x, Y) = true := by
  intro x Y ℓ hcons hag hne
  have hY := routeDom_of_consistent_agrees (routeTDatum X) (routeTD_laws X (routeTyping X)) (𝐓𝐋).dim (𝐓𝐋).σ
    ((𝐓𝐋).passage (routeTD_laws X (routeTyping X))) 𝐌𝐀 (routeTwist X (routeTyping X)) 𝐚𝐜𝐭
    (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) (routeEx X) (eraseDecorated (𝐏𝐟 x))
    (EvenProg.outPC (𝐓𝐋) (routeEx X) (eraseDecorated (𝐏𝐟 x)))
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋) (routeEx X) (eraseDecorated (𝐏𝐟 x)) g hg)
    (routeEnv_closed X d Cp finite x).choose_spec.choose_spec ℓ hcons hag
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
    (routeEntryCtP X d Cp finite ET)
    (routeEntrySdP X d Cp finite) (routeEntryLabP X d Cp finite)
    (routeEntryCtP_run X d Cp finite ET)
    (routeEntrySdP_run X d Cp finite) (routeEntryLabProgram_env X d Cp finite) hsortL
  exact hG x Y hY ℓ ⟨hcons, hag, hne⟩

end Route

end SymPlGH.Record.Direct
