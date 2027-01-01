module

public import SymPlGH.Even.Direct.Route.RouteFamRootInputs
public import SymPlGH.Even.Direct.Route.RouteTableLeafL
public import SymPlGH.Even.Direct.CouponSidesTyped
public import SymPlGH.Even.Direct.Lifted.LiftedTableFit
public import SymPlGH.Even.Direct.Route.RouteFamStatesEnv
public import SymPlGH.Even.Direct.Route.RouteFinalLeaves
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.RouteTurnsOffRails

/-!
# The tables of the owners of the replay of the route flow at their lifts, at the route

Lemmas 14.34, 14.36 and 14.37, read at the typed datum (Lemma 14.24).

At every input and every tuple of the domain, the tables of list `1` of every owner of the respelled terminal state of
the replay flow at the atoms of the owner, at the lift of its row in the elimination, under the members read at any
leaves and frames admissible at its base (`RouteFamOwnersOpen`, `routeFamOwnersOpen_of_states`). This is
`routeOwner_tableFlowL_leaves` at the coupon image of the typed coupons of the route (`routeWalkImage`), the carrying
coupons and the summed letters of the route: the facts of the typed datum at the reading of the typing starts
(`routeTDInputs`, the starts of dual letters agreeing by `startsReading_dual_route`), its dual law
(`dualLaw_tdMemberReading`), the entries of the table side untwisted (`routeTableSide_untwisted`), the coupon outputs at
the lifts fitting the typed coupon outputs (`couponOutLOf_spec`, `letters_couponOutLOf`), the turn coordinates of the
tables their reader slots (`turnCoords_table_of`), the laws of the typed gates of the strips at the Morita lines of the
route (`routeStrip_gateLaws`, `routeML_lineOld`), the rail letters summed (`routeSm_letterOf_rail`), the typed coupons
carrying alike at every right lift (`typedCarries_routeTypedCoupon`), the lengths of the words read
(`length_tdWordReader_table`, `length_sideDenL`) and the targets of the coupons typed from the typed sides of the owners
(`routeFam_hsideH`, `couponSidesL_of_sidesTypedH_right`). At the final states of the replay of the design of the route
the facts of the states and the anchor hold (`routeFamStates_env`, `routeFinal_good`), which gives the flows at the
route (`routeFamOwnersOpen_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField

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


local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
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
local notation "𝐦𝐤𝐟" => routeFamMk X p
local notation "𝐓𝐦𝐟" => routeFamTm X p hpos TP ss rd S
local notation "𝐖𝐬𝐟" => routeFamWs X p hpos TP ss rd
local notation "𝐖𝐨𝐟" => routeFamWo X p hpos TP ss rd S
local notation "𝐰𝐩𝐟" => routeFamWp X p hpos TP ss rd S
local notation "𝐃₀𝐟" => routeFamD₀ X p hpos
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "𝐨𝐋" => routeCouponOutL X (routeWalkImage X) (routeWalk_readerPos X M) (routeUntyped X (routeTyping X))
  (routeWalk_hun X)
local notation "WR[" ξ "]" => (routeDeco X (p ξ)).words (respellState (p ξ))
local notation "PZ[" ξ "]" => (routeDeco X (p ξ)).prog (respellState (p ξ))
local notation "CRp[" ξ "]" => compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (respellState (p ξ))
local notation "DFW[" ξ "]" => decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (p ξ))
local notation "TV[" ξ "]" => routeTabVOf hpos (routeEx X) (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf
  (routeDeco X (p ξ)).segsAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (stripLetterVal (routeDeco X (p ξ)).segsAt)
local notation "STR[" ξ "]" => routeStart (routeTL X) (routeEx X) (routeDecoWords X (p ξ))
  (routeDecoFinal X hpos (p ξ)).1.1 (routeDecoFinal X hpos (p ξ)).2
  (labelDefault (routeEx X) (compactProg (CR ξ).build PCW[p ξ, S ξ]))
local notation "PVW[" ξ ", " Y "]" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR ξ).build.words
  (liftLeaf (routeTL X) (textLabelCode (routeTDatum X))
    (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (compactProg (CR ξ).build PCW[p ξ, S ξ])))
    (𝐜𝐟 ξ) Y)
local notation "KZ[" ξ ", " Y "]" => decoKappa (routeTL X) (routeEx X).letterOf STR[ξ]
  (fun h => (PVW[ξ, Y] h).right) PZ[ξ]
local notation "NU[" ξ "]" => routeDecoTwist X (routeTL X) hpos (p ξ)
local notation "LRG[" ξ ", " Y "]" => tdLeaf (routeTL X) (routeSlotTwistR X) (textLabelCode (routeTDatum X))
  (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) CRp[ξ] Y
local notation "PVO[" ξ ", " Y "]" => codedValue (DFW[ξ]).2.2.1 LRG[ξ, Y]
  (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ])
local notation "DS[" ξ ", " Y "]" => startsReading (routeEx X) WR[ξ] (routeLetterCup X) hpos
  (routeTypingMarks X (p ξ) (decoNodePorts (routeTableSide X).NT (routeDeco X (p ξ)))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X (p ξ)) TV[ξ] (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ))))
  CRp[ξ] Y [] (routeFamVals X)
local notation "PL[" ξ "]" => fun (lam : Equiv.Perm (ClassVariant D DL DR C)) (q : ℕ × Bool) =>
  (permLift (portPermL (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) ((routeDeco X (p ξ)).addrOf (respellState (p ξ)))
    q) lam : Equiv.Perm (ClassVariant D DL DR C))
local notation "TC[" ξ "]" => RouteLiftTabC X (routeEx X) WR[ξ] (routeWalkImage X) (routeWalk_readerPos X M)
local notation "TF[" ξ "]" => routeLiftTabF X (routeEx X) WR[ξ] (routeWalkImage X) 𝐨𝐋
/-- The permutations of the input words of the compiled state at an input. -/
local notation "IPR[" ξ "]" => EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]
/-- The permutations of the output words of the compiled state at an input. -/
local notation "OPR[" ξ "]" => EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]

/-- **The tables of the owners of the replay of the route flow at their lifts at every input and every tuple of the
domain** (Lemmas 14.24, 14.34, 14.36 and 14.37): at
final states of walks of the route with their anchors, the premises of the flows of the owners (`RouteFamOwnersOpen`)
hold. At an input and a tuple, the tables of list `1` of an owner of the respelled terminal state flow at its atoms at
the lift of its row, under the members read at leaves and frames admissible at its base: `routeOwner_tableFlowL_leaves`
at the coupon image of the typed coupons of the route, the typed coupon outputs, the carrying coupons and the summed
letters of the route, with the targets of its coupons typed from the typed sides of the owner (`routeFam_hsideH`). -/
theorem routeFamOwnersOpen_of_states (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) (hA : ∀ ξ, RouteAnchor X (p ξ)) :
    RouteFamOwnersOpen X p hpos TP ss rd S hrd M Xf := by
  intro ξ Y _
  refine ⟨fun b v hv hb recipe hrc leaf fr hadm => ?_⟩
  -- the facts of the typed datum at the reading of the typing starts
  have ITD := routeTDInputs X (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] PZ[ξ] STR[ξ]
    (startsReading_dual_route X WR[ξ] (routeLetterCup X) hpos _ CRp[ξ] Y [] (routeFamVals X))
  -- the sides of the atoms of the owner typed at the lift of its row
  have hside := routeFam_hsideH X TV[ξ] 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 KZ[ξ, Y] (hst ξ).hT
    (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC (hst ξ).hshp (hst ξ).hcups hpos (hst ξ).hS (CR ξ).build
    b v hv hb recipe hrc leaf fr hadm
  have h := routeOwner_tableFlowL_leaves X (routeWalkImage X) rfl (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
    (hτ := routeSlotTwistR X) (pv := PVW[ξ, Y]) (D₀ := DS[ξ, Y]) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (κ := KZ[ξ, Y])
    (st := STR[ξ]) (code := textLabelCode (routeTDatum X)) (hr := hrd) (inProgram := IPR[ξ]) (outP := OPR[ξ])
    (wp := routeTurnCoords X (p ξ)) (letterCup := routeLetterCup X) (couponOutL := 𝐨𝐋)
    (carries := (routeCouponsAt X (routeTyping X)).routeCarries 𝐟 𝐜)
    (sm := RouteCoupons.routeSm (routeKeyData X (routeTyping X))) (ev := AccTerm.eval leaf fr) (hpos := hpos)
    (hposT := routeWalk_readerPos X M) (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hshp (hA ξ) ITD
    (dualLaw_tdMemberReading _ _ _ _ _ _ _ _ ITD.dual ITD.sortDual
      (tdReading_start_dual (routeTL X) _ (routeSlotTwistR X) PVW[ξ, Y] _ _ 𝐡𝐜𝐔 _ _
        (fun lab a₁ a₂ e => startsReading_start_congr _ _ _ hpos _ _ _ _ _ lab e) ITD.sortDual))
    (routeTableSide_untwisted X)
    (fun ρ k g tu htu => couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X))
      (typedCouponOut_letters (routeTD X (routeTyping X)) 𝐟 𝐜 (routeWalk_readerPos X M)) ρ k g tu htu)
    (fun ρ k g tu htu => letters_couponOutLOf _ _ _ _ _ _ _ (routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X))
      (typedCouponOut_letters (routeTD X (routeTyping X)) 𝐟 𝐜 (routeWalk_readerPos X M)) ρ k g tu htu)
    (fun _ => rfl) (fun _ _ _ _ he => turnCoords_table_of he)
    (routeStrip_gateLaws X (routeML X) (routeML_lineOld X)) (fun x hx => routeSm_letterOf_rail X x hx)
    (typedCarries_routeTypedCoupon (routeTD X (routeTyping X)) 𝐟 𝐜 (routeCouponsAt X (routeTyping X))
      (routeTypedCouponsOf X (routeTyping X)))
    (fun ρ l s t σ => length_tdWordReader_table (T := routeTL X) (lo := (routeEx X).letterOf) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
      (hτ := routeSlotTwistR X) (pv := PVW[ξ, Y]) (D₀ := DS[ξ, Y]) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (P := PZ[ξ])
      (κ := KZ[ξ, Y]) (X := routeEx X) (ws := WR[ξ]) (wp := routeTurnCoords X (p ξ)) (outP := OPR[ξ]) ρ l s t σ)
    (fun ρ qs ms hl => length_sideDenL _ _ _ _ _ _ ρ qs ms hl) leaf fr (fun _ => rfl) hv hrc (fun _ h => h) _
    (couponSidesL_of_sidesTypedH_right (outP := OPR[ξ]) (hout := fun _ => rfl) (h := hside))
  exact h

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

/-- **The tables of the owners of the replay of the route flow at their lifts, at the route**
(Lemmas 14.24, 14.34, 14.36 and 14.37): the premises of the
flows of the owners (`RouteFamOwnersOpen`) at the final states of the replay of the design of the route, the table
pieces of its letters and the programs of the environment of its walks, at every bound of the readers, every Morita
datum of the typed datum and every folded extraction: `routeFamOwnersOpen_of_states` at the facts of the final states
(`routeFamStates_env`) and their anchors (`routeFinal_good`). -/
theorem routeFamOwnersOpen_route (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction) :
    RouteFamOwnersOpen X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) hpos
      (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
        (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeTableSide X).NT.listOne)
      (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) hrd M Xf :=
  routeFamOwnersOpen_of_states X _ hpos _ _ _ _ hrd M Xf (routeFamStates_env X d Cp finite)
    (fun x => (routeFinal_good X d Cp finite x).anchored)

end Route

end SymPlGH.Record.Direct
