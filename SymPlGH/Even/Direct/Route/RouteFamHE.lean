module

public import SymPlGH.Even.Direct.Route.RouteFamSortsStates
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCoupons
public import SymPlGH.Even.Direct.Elim.ElimEntryOneLetter
public import SymPlGH.Even.Direct.Route.RouteOwnerWrap
public import SymPlGH.Even.Direct.Route.RouteZstarEntries

/-!
# The entries of the compiled states of the walks of the route at their sorts, at the final states

Lemmas 14.24 and 14.34 and Section 14.

At the final states of the walks of the route, the entries are at their sorts (`entSorts_routeNodes_of`) at the lifted
letters of the route with untwisted members: its ports carry the slots of their words (`routeDeco_slotsAt`), the labels
of its typing starts are distinct (`routeTypingMarks_fst_nodup`), its owner nodes are in order (`elimInv_routeOwners`,
from the permutations of the lifted letters), equal sorts stay equal under a common twist
(`letterSort_mul_right_congr`), a port of one letter of the plain program is typed at the sort of its letter
(`sort_one_of_typesPort`), and its coupon nodes have their runs at the decorations (`routeCoupon_hval`); so the entries
are at their sorts when the owner nodes, placed after the frames of the vertices before them, have their entries at
their sorts at their runs (`routeFam_hE`), and the carried entries of the walks are at their sorts for the gate
(`routeFamCarriedSorts_owners`).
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

/-- **The entries at their sorts at the final states of the walks of the route** (Lemmas 14.24, 14.34 and 14.36): at
the lifted letters of the route, with untwisted members, when every owner node, placed
after the frames of the vertices before it, has its entries at their sorts at its runs typed at the lift of its row
(`hownE`, from `entSortsL_routeOwner`). -/
theorem routeFam_hE (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hownE : ∀ ξ, ∀ b : ℕ, ∀ v ∈ (respellState (p ξ)).1.2.2,
      NodeBase (nodePortsDeco (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).segsAt (routeDeco X (p ξ)).memOf
        (routeDecoFlags X (p ξ))) (respellState (p ξ)) v b → v.2.Nodup → ∀ r, v.1 = .inr r →
      PortsTypedL (routeTL X) (routeEx X) WR[ξ] STR[ξ] (fun _ => 1) PZ[ξ]
          ((routeDeco X (p ξ)).segsOf (respellState (p ξ))) ((routeDeco X (p ξ)).addrOf (respellState (p ξ))) NU[ξ]
          (routeDecoLift X (routeTL X) hpos (p ξ) v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos (p ξ) v)) →
        EntSortsL (routeTL X) (routeEx X) WR[ξ] STR[ξ] PZ[ξ] NU[ξ] (routeDecoLift X (routeTL X) hpos (p ξ) v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos (p ξ) v))) :
    ∀ ξ, ∀ e ∈ (routeDecoFinal X hpos (p ξ)).1.2.2.2, ∀ (a : Fin (routeRd X).letters)
      (l : Equiv.Perm (ClassVariant D DL DR C)),
      (CExpr.liftOffsets (routeTL X) (routeEx X) WR[ξ] (routeDecoFinal X hpos (p ξ)).1.1)[e.2.2]? =
          some (some a, l) →
        ∀ t' : DecoLetter, decoWordAt PZ[ξ] e.2.1.1 e.2.1.2.2 = [t'] →
          (routeTDatum X).letterSort ((routeTL X).lo ((STR[ξ] t'.2.1).1 *
            (e.1.eval (leafTwAt (routeTL X) (routeEx X) WR[ξ] (routeDecoFinal X hpos (p ξ)).1.1 1) NU[ξ])⁻¹)
            (STR[ξ] t'.2.1).2) = (routeTDatum X).letterSort ((routeTL X).lo l a) := by
  intro ξ
  have hs := hst ξ
  have hsortR : ∀ (l₁ l₂ : Equiv.Perm (ClassVariant D DL DR C)) (a b : Fin (routeRd X).letters)
      (v : Equiv.Perm (ClassVariant D DL DR C)),
      (routeTDatum X).letterSort ((routeTL X).lo l₁ a) = (routeTDatum X).letterSort ((routeTL X).lo l₂ b) →
        (routeTDatum X).letterSort ((routeTL X).lo (l₁ * v) a) =
          (routeTDatum X).letterSort ((routeTL X).lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr (routeSlotTwistR X) hpos v h
  exact entSorts_routeNodes_of X hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC hs.hshp hpos (routeTL X)
    (routeTurnCoords X (p ξ)) (fun _ => 1) (labelDefault (routeEx X) (compactProg (CR ξ).build PCW[p ξ, S ξ]))
    (routeTL_mate X) (routeTL_dual X) (routeDeco_slotsAt X hs.hT hs.hprobes (routeTL X))
    (routeTypingMarks_fst_nodup X hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC hs.hshp
      (nodePortsDeco (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).segsAt (routeDeco X (p ξ)).memOf
        (routeDecoFlags X (p ξ)))
      (nodeTurnsOf (routeTableSide X).NT (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf
        (routeDeco X (p ξ)).raOf (routeDeco X (p ξ)).cutsAt (routeDeco X (p ξ)).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
          (routeDeco X (p ξ)).cutsAt (routeDeco X (p ξ)).segsAt (routeDeco X (p ξ)).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
          (routeDeco X (p ξ)).cutsAt (routeDeco X (p ξ)).segsAt (routeDeco X (p ξ)).memOf) TV[ξ] (routeRail X))
      (nodeCarriedOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)).progOf
        (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf (routeDeco X (p ξ)).cutsAt (routeDeco X (p ξ)).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
          (routeDeco X (p ξ)).cutsAt (routeDeco X (p ξ)).segsAt (routeDeco X (p ξ)).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
          (routeDeco X (p ξ)).cutsAt (routeDeco X (p ξ)).segsAt (routeDeco X (p ξ)).memOf)
        ((routeDeco X (p ξ)).resetFlags (routeTableSide X).NT)))
    (elimInv_routeOwners X hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC hs.hshp hs.hcups hpos (routeTL X) _
      (fun _ => 1) (routeTL_mate X) (routeTL_dual X) (routeTL_rail X) (fun s b => routeTL_strand X s b)
      (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false))
    hsortR
    (sort_one_of_typesPort _ (fun _ => 1) (routeProg_plain X (p ξ)) hsortR (routeWord_hlo X) (routeWord_hdual X)
      (routeWord_hsd X) (routeTL_mate X))
    (routeCoupon_hval X hs.hT hs.hprobes hs.typed hs.hlabels hs.hLC) (hownE ξ)

/-- **The carried entries of the compiled states of the walks of the route are at their sorts for the gate, given the
owner nodes** (Lemmas 14.24, 14.34 and 14.36): `routeFamCarriedSorts_states` at
`routeFam_hE`. -/
theorem routeFamCarriedSorts_owners (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hownE : ∀ ξ, ∀ b : ℕ, ∀ v ∈ (respellState (p ξ)).1.2.2,
      NodeBase (nodePortsDeco (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).segsAt (routeDeco X (p ξ)).memOf
        (routeDecoFlags X (p ξ))) (respellState (p ξ)) v b → v.2.Nodup → ∀ r, v.1 = .inr r →
      PortsTypedL (routeTL X) (routeEx X) WR[ξ] STR[ξ] (fun _ => 1) PZ[ξ]
          ((routeDeco X (p ξ)).segsOf (respellState (p ξ))) ((routeDeco X (p ξ)).addrOf (respellState (p ξ))) NU[ξ]
          (routeDecoLift X (routeTL X) hpos (p ξ) v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos (p ξ) v)) →
        EntSortsL (routeTL X) (routeEx X) WR[ξ] STR[ξ] PZ[ξ] NU[ξ] (routeDecoLift X (routeTL X) hpos (p ξ) v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos (p ξ) v))) :
    RouteFamCarriedSorts X p hpos TP ss rd S :=
  routeFamCarriedSorts_states X p hpos TP ss rd S hst (routeFam_hE X p hpos TP ss rd S hst hownE)

end Route

end SymPlGH.Record.Direct
