module

public import SymPlGH.Even.Direct.Route.RouteShapesClosed
public import SymPlGH.Even.Direct.DeadRouteFinal

/-!
# The final states of the design of the route feed their dead ends and have their ports

Lemmas 14.23 and 14.34.

The owners of the final states of the replay of the design of the route have the shapes of the route with their dead
ends fed and their ports (`routeDeadClosed`, at the design `routeDesignClosed`, and `routeDeadAt`, at the constants of
the route): the seed has them (`routeDead_seed`) and the cores of the five tags keep them (`routeCoreDead_tag0`, …,
`routeCoreDead_tag4`), by `routeDead_final`, at the data of `routeShapesClosed`.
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

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The final states of the design of the route feed their dead ends and have their ports** (Lemmas 14.23 and 14.34):
the seed has the shapes of the route with its dead ends fed and its ports (`routeDead_seed`), and
the cores of the five tags keep them, the retirement as `routeDead_retireAll` (`routeDead_final`). -/
theorem routeDeadClosed {Λ c : ℕ} (hΛ : routeLam X ≤ Λ) (hΛs : routeSeedLam X ≤ Λ) (hc : 25000 ≤ c)
    (hc₁ : tag1GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₂ : tag2GrowthConst (routeTorsionBits X d) (routeReplayLedger X d).k
      (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₃ : tag3GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (ledgerMagnitude (routeReplayLedger X d).lt.q) ≤ c)
    (hc₄ : tag4GrowthConst (routeExtraction X).vacLetters.length (routeTorsionBits X d) (routeReplayLedger X d).k
      (routeCx X d) (routeReplayLedger X d).lt.vacBound ≤ c) :
    ∀ x, routeDead X ((routeDesignClosed X d Cp finite Λ c).replay.run x).1 := by
  have h := routeCoreHalvesClosed X d Cp finite hΛ hΛs hc hc₁ hc₂ hc₃ hc₄
  have htab := (routeTableInputs X).fuseTables_correct (fixed := X.fixed) (finite := X.finite) (route_fd X)
    (routeTyping X) rfl
  obtain ⟨FR, vacOne, vacTypes⟩ := routeFusionFacts X
  exact routeDead_final X (routeReplayLedger X d).S (routeReplayLedger X d).embedding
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
    (fun x => routeDead_seed X Cp _ rfl (routeSeedTyped_run X Cp rfl) x)
    (routeCoreDead_tag0 X (fun s step => replayDesign_core0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step))
    (routeCoreDead_tag2 X (routeReplayLedger X d).lt (fun s step => tag2CP_run _ _ s step))
    (routeCoreDead_tag3 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes
      (fun s step => replayDesign_core3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step))
    (routeCoreDead_tag4 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes (fun s step => tag4CP_run _ _ _ s step))

/-- **The final states of the replay of the design of the route at its constants feed their dead ends and have their
ports** (Lemmas 14.23 and 14.34; `routeDeadClosed` at `routeΛ` and `routeC`). -/
theorem routeDeadAt : ∀ x, routeDead X ((routeDesignAt X d Cp finite).replay.run x).1 :=
  routeDeadClosed X d Cp finite (routeΛ_bounds X).1 (routeΛ_bounds X).2 (routeC_bounds X d).2.1
    (routeC_bounds X d).2.2.1 (routeC_bounds X d).2.2.2.1 (routeC_bounds X d).2.2.2.2.1 (routeC_bounds X d).2.2.2.2.2

end Route

end SymPlGH.Record.Direct
