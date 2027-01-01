module

public import SymPlGH.Even.Direct.Route.RouteFamSorts
public import SymPlGH.Even.Direct.Route.RouteFinalFlags

/-!
# The carried entries of the compiled states of the walks of the route at their sorts

Lemmas 14.24 and 14.34 and Section 14.

At the final states of the walks of the route (`RouteFamStates`), the instrumented compiled expression of the
decorated replay is the compiled state at the typing flags (`routeDecoFinal_fst_decoFinalW`) and the expression of the
walk moves its ports to the compact program (`routeFam_hc`), keeping the offsets of the variables
(`liftOffsets_mapAddr`); the words of the letters of the carried entries have at most one letter
(`routeFinalW_labels`, `decoWordAt_eq_singleton`); so the carried entries are at their sorts for the gate when they
are at their sorts in the compiled state at the typing flags (`routeFamCarriedSorts_states`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "CR" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)
local notation "𝐏𝐟" => routeFamPf X p hpos TP ss rd S
local notation "𝐜𝐟" => routeFamCf X p hpos S
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "WR[" ξ "]" => (routeDeco X (p ξ)).words (respellState (p ξ))
local notation "PZ[" ξ "]" => (routeDeco X (p ξ)).prog (respellState (p ξ))
local notation "CRp[" ξ "]" => compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (respellState (p ξ))
local notation "TV[" ξ "]" => routeTabVOf hpos (routeEx X) (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf
  (routeDeco X (p ξ)).segsAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (stripLetterVal (routeDeco X (p ξ)).segsAt)
local notation "STR[" ξ "]" => routeStart (routeTL X) (routeEx X) (routeDecoWords X (p ξ))
  (routeDecoFinal X hpos (p ξ)).1.1 (routeDecoFinal X hpos (p ξ)).2
  (labelDefault (routeEx X) (compactProg (CR ξ).build PCW[p ξ, S ξ]))
local notation "NU[" ξ "]" => routeDecoTwist X (routeTL X) hpos (p ξ)
local notation "LRG[" ξ ", " Y "]" => tdLeaf (routeTL X) (routeSlotTwistR X) (textLabelCode (routeTDatum X))
  (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) CRp[ξ] Y
local notation "FWR[" ξ "]" => finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (routeDeco X (p ξ)).segsOf (routeDeco X (p ξ)).entOf
  (decoNodePorts (routeTableSide X).NT (routeDeco X (p ξ)))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X (p ξ)) TV[ξ] (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)))
  (respellState (p ξ))

local notation "DFW[" ξ "]" => decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (p ξ))

/-- **The carried entries of the compiled states of the walks of the route are at their sorts for the gate**
(Lemmas 14.24, 14.34 and 14.36): at the final states of the walks, when the entries of
the compiled state at the typing flags are at their sorts (`hE`, from `entSorts_routeNodes_of` at the facts of
`hst`). -/
theorem routeFamCarriedSorts_states (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hE : ∀ ξ, ∀ e ∈ (routeDecoFinal X hpos (p ξ)).1.2.2.2, ∀ (a : Fin (routeRd X).letters)
      (l : Equiv.Perm (ClassVariant D DL DR C)),
      (CExpr.liftOffsets (routeTL X) (routeEx X) WR[ξ] (routeDecoFinal X hpos (p ξ)).1.1)[e.2.2]? =
          some (some a, l) →
        ∀ t' : DecoLetter, decoWordAt PZ[ξ] e.2.1.1 e.2.1.2.2 = [t'] →
          (routeTDatum X).letterSort ((routeTL X).lo ((STR[ξ] t'.2.1).1 *
            (e.1.eval (leafTwAt (routeTL X) (routeEx X) WR[ξ] (routeDecoFinal X hpos (p ξ)).1.1 1) NU[ξ])⁻¹)
            (STR[ξ] t'.2.1).2) = (routeTDatum X).letterSort ((routeTL X).lo l a)) :
    RouteFamCarriedSorts X p hpos TP ss rd S := by
  have hFW : ∀ ξ, FWR[ξ] = (routeDecoFinal X hpos (p ξ)).1 := fun ξ =>
    (routeDecoFinal_fst_decoFinalW X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos).symm
  have hone : ∀ ξ, ∀ e ∈ (FWR[ξ]).2.2.2, ∀ t', (decoWordAt PZ[ξ] e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      decoWordAt PZ[ξ] e.2.1.1 e.2.1.2.2 = [t'] := fun ξ e he t' ht' => by
    have hB := baseFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    have hSF := startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    exact decoWordAt_eq_singleton (t := e.2.1) ((routeFinalW_labels X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed
      (hst ξ).hlabels (hst ξ).hLC hB.segs hSF.ports (hst ξ).hshp hpos).2 e he) ht'
  refine routeFamCarriedSorts_of X p hpos TP ss rd S hFW (fun ξ => ?_) (fun ξ => ?_) hone hE
  · rw [← hFW ξ]
    exact (routeDecoFinalW_fst X hpos).symm
  · have hc := routeFam_hc X p hpos TP ss rd S hst ξ
    show CExpr.liftOffsets (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) ((DFW[ξ]).1.mapAddr _) = _
    rw [routeDecoFinalW_fst X hpos, liftOffsets_mapAddr (routeTL X) (routeEx X) _ hc]

end Route

end SymPlGH.Record.Direct
