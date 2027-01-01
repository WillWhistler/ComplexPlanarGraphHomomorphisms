module

public import SymPlGH.Even.Direct.Route.RouteFamLiveA
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDenOpenRoute
public import SymPlGH.Even.Direct.Route.RouteCompatInputs
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInputs
public import SymPlGH.Even.Direct.TrOffsetsNodes
public import SymPlGH.Even.Direct.Route.RouteFlowInputsMoved
public import SymPlGH.Even.Direct.Typed.TypedReaderStarts

/-!
# The root of the walk of an entry of the route reads its inputs at the oracle words, at the replay of the route

Lemmas 14.34, 14.36 and 14.37, in the labelled frame of Lemma 14.24.

The inputs sibling of the root labelling of the walk (`routeRoot_of_turnValues`): at every input and every tuple of the
domain where the carried positions of the compiled state of the decorated replay hold, the empty input of the root of
the walk of the entry is compatible with the strands and is the decorated input word at every transport, at the turn
tuple of the oracle of the walk (`routeFam_rootInputs`). The replay reads a compatible turn tuple and the inputs of its
transports (`compatZ_routeAt_ofCarried`, `compatZ_routeAt_inputs`) at the reading of the typing starts, which agrees
with the reading of the walk on the words of the replay (`routeStarts_agree`: `oracleTurns_tdReading_congr`,
`typedInputReader_tdReading_congr`); there its turn tuple is the walk tuple (`routeWalk_turnsAt`). The expression of
the entry is the compiled expression with its ports moved to ports carrying the same words (`routeWalk_portsMoved`,
`routeDecoFinalW_fst`), which keeps compatibility and the inputs (`strandCompatibleCL_mapAddr`,
`flowInputsL_mapAddr`, the tables of the lifts read through the moved ports by `liftTabC_movedPorts`,
`liftTabF_movedPorts`); at every transport the input oracle of the base of the walk is the word the reader of the inputs
reads in the run on the inputs (`routeWalk_inputs`, at the offsets of the transports by
`wordNodeAt_of_mem_trOffsets` and `flowInputsL_congr_tr`).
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
  (d := textLabelCount (routeTDatum X))
local notation "TF[" ξ "]" => routeLiftTabF X (routeEx X) WR[ξ] (routeWalkImage X) 𝐨𝐋
  (d := textLabelCount (routeTDatum X))
local notation "RDX" ξ:max Y:max => RouteDom (routeReaders X) (textLabelCode (routeTDatum X))
  (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X))
    (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k)
  (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y

/-- The run of the elimination with the oracle values of the compiled state at an input. -/
local notation "FWD[" ξ "]" => finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (routeDeco X (p ξ)).segsOf (routeDeco X (p ξ)).entOf
  (decoNodePorts (routeTableSide X).NT (routeDeco X (p ξ)))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X (p ξ)) TV[ξ] (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)))
  (respellState (p ξ))
/-- The permutations of the input words of the compiled state at an input. -/
local notation "IPR[" ξ "]" => EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]
/-- The permutations of the output words of the compiled state at an input. -/
local notation "OPR[" ξ "]" => EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]
/-- The word program of the walk at an input. -/
local notation "WSW[" ξ "]" => eraseDecorated (𝐏𝐟 ξ)
/-- The permutations of the input words of the walk at an input. -/
local notation "IPW[" ξ "]" => EvenProg.inPC (routeTL X) (routeEx X) WSW[ξ]
/-- The permutations of the output words of the walk at an input. -/
local notation "OPW[" ξ "]" => EvenProg.outPC (routeTL X) (routeEx X) WSW[ξ]
/-- The carried positions of the compiled state at the start readers of the decorated replay. -/
local notation "CARD[" ξ ", " Y "]" => VarCarriedL (d := textLabelCount (routeTDatum X)) OPR[ξ]
  (SlotAtTD (routeTL X) (routeEx X).letterOf (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] PZ[ξ] STR[ξ]
    (textLabelCount (routeTDatum X)))
/-- The frames of the elimination at the twists of the replay. -/
local notation "FRR[" ξ "]" => tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ]
/-- The table clauses at the lifts over the word program of the walk. -/
local notation "TCW[" ξ "]" => RouteLiftTabC X (routeEx X) WSW[ξ] (routeWalkImage X) (routeWalk_readerPos X M)
  (d := textLabelCount (routeTDatum X))
/-- The table outputs at the lifts over the word program of the walk. -/
local notation "TFW[" ξ "]" => routeLiftTabF X (routeEx X) WSW[ξ] (routeWalkImage X) 𝐨𝐋
  (d := textLabelCount (routeTDatum X))
/-- The typed decorated program of the walk at an input. -/
local notation "PTW[" ξ "]" => typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ)
/-- The typed reading of the walk at an input and a tuple. -/
local notation "DTW[" ξ ", " Y "]" => rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝐗 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y
/-- The typed oracle of the walk at an input and a tuple. -/
local notation "ORW[" ξ ", " Y "]" => rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝐗 𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y
/-- The turn tuple of the oracle of the walk at the root, at an input and a tuple. -/
local notation "TW[" ξ ", " Y "]" => oracleTurns hrd (decoAlg PTW[ξ] DTW[ξ, Y]) ORW[ξ, Y] (𝐜𝐟 ξ) 0
/-- The input oracle of the base of the walk at an input and a tuple. -/
local notation "IEW[" ξ ", " Y "]" => routeBaseIr X (𝐏𝐟 ξ) (𝐜𝐟 ξ) (routeFamInputMerged X (p ξ) hpos (CR ξ) (S ξ)) Y
/-- The turn tuple of the typed oracle of the replay at the root, at a reading of the decorations. -/
local notation "TZ[" ξ ", " Y ", " D "]" => oracleTurns hrd
  (decoAlg (typedDecoProgram (routeTL X) (routeEx X).letterOf 𝐭𝐥 PZ[ξ])
    (tdReading D 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (PVW[ξ, Y] h).left) PZ[ξ] 𝔞 KZ[ξ, Y]))
  (tdOracleL (routeTL X) (routeEx X).letterOf 𝐡𝐫₀ PZ[ξ] (tableOracle (codedTable (DFW[ξ]).2.2.1)
      fun m => (PVO[ξ, Y] m).left)
    (slotLiftsC (routeTL X) (routeEx X) WR[ξ] (turnCoords (routeEx X) (routeLetterCup X) WR[ξ]) OPR[ξ] 1 CRp[ξ]))
  CRp[ξ] 0

/-- The table of the address map of the compressed program at an input. -/
local notation "PHX[" ξ "]" => phiTableW (fun _ => routeRecipeDatum X (p ξ)) (respellState (p ξ))
  (slpChains (respellState (p ξ)) (S ξ)) (routeRecipeDatum X (p ξ)).cuts
/-- The move of the ports of the compiled state to the compressed program at an input. -/
local notation "GPH[" ξ "]" => fun (q : ℕ × Bool) => (phiOf PHX[ξ] q.1, q.2)

/-- **The premises of the flows of the owners of the replay of the route at every input and every tuple of the
domain** (`RouteOwnerOpen` at the data of the route): the flows of the tables of the owners at their atoms. -/
def RouteFamOwnersOpen (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction) : Prop :=
  ∀ ξ Y, RDX ξ Y → RouteOwnerOpen X TV[ξ] (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔
    KZ[ξ, Y] STR[ξ] (textLabelCode (routeTDatum X)) hrd IPR[ξ] OPR[ξ] (routeTurnCoords X (p ξ)) (routeLetterCup X) 𝐨𝐋
    TC[ξ] TF[ξ] NU[ξ] PL[ξ] (p ξ) (Xf ξ) (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) Y

/-- **The carried positions of the compiled state of the replay of the route at an input and a
tuple** (Section 12): every final entry of the run of the elimination is carried at the start readers of the decorated
replay, at the leaves and the frames of the replay. -/
def RouteFamCarried (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (ξ : Input D) (Y : List (Fin (textLabelCount (routeTDatum X)))) : Prop :=
  ∀ e ∈ (FWD[ξ]).2.2.2, CARD[ξ, Y] 1 CRp[ξ] Y e.2.1 e.2.2 (e.1.eval LRG[ξ, Y] FRR[ξ])

set_option maxHeartbeats 1600000 in
/-- **The empty input of the root of the walk of an entry of the route is compatible with the strands and is the
decorated input word at every transport, at the turn tuple of the walk, wherever the carried positions of the replay
hold** (Lemmas 14.24, 14.34, 14.36 and 14.37; the inputs sibling of
`routeRoot_of_turnValues`): at every input and every tuple of the domain at which the carried positions of the compiled
state of the decorated replay hold (`RouteFamCarried`), `compatZ_routeAt_ofCarried` and `compatZ_routeAt_inputs` at the
data of the route (the premises `RouteCompatOpen` by `routeCompatOpen_route`, from the shapes, the read caps, the
inputs
of the tables, the letters of the coupon outputs and the flows of the owners `RouteFamOwnersOpen`) read a compatible
turn tuple and the inputs of the transports at the reading of the typing starts; that reading agrees with the reading
of
the walk on the words of the replay (`routeStarts_agree`), so the turn tuple and the reader of the inputs are those at
the reading of the walk (`oracleTurns_tdReading_congr`, `typedInputReader_tdReading_congr`), and the turn tuple is the
walk tuple (`routeWalk_turnsAt`, the premises `RouteWalkDenOpen` by `routeFam_hW`). Moving the ports of the compiled
state to the compressed program gives the expression of the entry (`routeWalk_portsMoved`, `routeDecoFinalW_fst`),
keeping compatibility and the inputs with the tables of the lifts read through the moved ports; at each transport the
input oracle of the base of the walk is the word read by the reader of the inputs (`routeWalk_inputs`). -/
theorem routeFam_rootInputs (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (hfit : ∀ ξ, KindsFitC (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ))
      (𝐰𝐩𝐟 ξ) 𝐭𝐥 𝐥𝐨𝐓 𝐡𝐫₀ (𝐓𝐦𝐟 ξ) (𝐏𝐟 ξ) 1 (𝐜𝐟 ξ) 0)
    (hQw : ∀ ξ Y, RDX ξ Y → WordNodesFit (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
      (eraseDecorated (𝐏𝐟 ξ)) (fun _ J off => StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X) J
        (DecoSel.den PTW[ξ] DTW[ξ, Y] (ORW[ξ, Y] off))) 1 (𝐜𝐟 ξ) 0)
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hshapes : ∀ ξ, RouteOwnerShapes (routeTable X (routeTyping X)) (Xf ξ) (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel (routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) (routeTable X
      (routeTyping X)).transportLabel (p ξ))
    (hcapR : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → RecipeCapsRead ((routeDeco X (p ξ)).words
      (respellState (p ξ))) ((routeDeco X (p ξ)).raOf (respellState (p ξ))) (routeRail X) (routeEx X) (routeLetterCup
      X) r)
    (hTin : ∀ ξ, ∀ v ∈ (respellState (p ξ)).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, (routeTableSide
      X).NT.listOne c.1 = true → ∀ j s, ((routeDeco X (p ξ)).segsAt (respellState (p ξ)) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.1))[j]? = some s → segInFresh (routeTableSide X).NT ((routeDeco X (p ξ)).segsAt
      (respellState (p ξ))) c.1 ((routeDeco X (p ξ)).raOf (respellState (p ξ)) c.2.1) ((routeDeco X (p ξ)).raOf
      (respellState (p ξ)) c.2.2) j = true → s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms, ((routeDeco X (p
      ξ)).memOf (respellState (p ξ)) v s).eval leaf fr = 1)
    (hcoL : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      TSel.letters (𝐨𝐋 ρ k g tu) = (routeRd X).signature.output k)
    (hown : RouteFamOwnersOpen X p hpos TP ss rd S hrd M Xf) :
    ∀ ξ Y, RDX ξ Y → RouteFamCarried X p hpos TP ss rd S ξ Y →
      (routeTL X).StrandCompatibleCL 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 IPW[ξ] OPW[ξ] (routeEx X) WSW[ξ]
        (routeLetterCup X) 𝐨𝐋 (routeCarry X) TCW[ξ] TFW[ξ] 1 (𝐜𝐟 ξ) Y TW[ξ, Y] [] ∧
      (routeTL X).FlowInputsL 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 IPW[ξ] OPW[ξ] (routeEx X) WSW[ξ]
        (routeLetterCup X) 𝐨𝐋 (routeCarry X) TFW[ξ] (routeTable X (routeTyping X)).transportLabel
        (fun k => untypeSel (routeRd X).readerCount 𝐮𝐧 (fun a => (𝐡𝐜𝐔 a).symm)
          (DecoSel.den PTW[ξ] DTW[ξ, Y] (IEW[ξ, Y] k)))
        1 (𝐜𝐟 ξ) Y TW[ξ, Y] 0 [] := by
  intro ξ Y hY hC
  have hdom := routeFam_domReplay X p hpos TP ss rd S ξ Y hY
  -- the reading of the typing starts and the reading of the walk agree on the words of the replay
  have h0 := routeFamD₀_startDual X p hpos ξ Y
  have hag := routeStarts_agree X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos WR[ξ]
    (routeLetterCup X) (decoNodePorts (routeTableSide X).NT (routeDeco X (p ξ)))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X (p ξ)) TV[ξ] (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)))
    (textLabelCode (routeTDatum X)) Y hdom.2 (routeFamVals X)
  have eT : TZ[ξ, Y, DS[ξ, Y]] = TZ[ξ, Y, 𝐃₀𝐟 ξ Y] :=
    oracleTurns_tdReading_congr (routeTL X) 𝐡𝐜𝐔 (fun h => (PVW[ξ, Y] h).left) 𝔞 KZ[ξ, Y] (routeWord_hmate X)
      (routeWord_hdual X) (routeWord_hlo X) (fun l a => routeUntyped_lo X (routeTyping X) _ _ (routePerm X) l a)
      (𝐃₀𝐟 ξ Y) DS[ξ, Y] PZ[ξ]
      (startsReading_dual_route X WR[ξ] (routeLetterCup X) hpos _ CRp[ξ] Y [] (routeFamVals X)) h0 hag hrd _ _ _
  have eI := typedInputReader_tdReading_congr (routeTL X) 𝐡𝐜𝐔 (fun h => (PVW[ξ, Y] h).left) 𝔞 KZ[ξ, Y]
    (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X)
    (fun l a => routeUntyped_lo X (routeTyping X) _ _ (routePerm X) l a) (𝐃₀𝐟 ξ Y) DS[ξ, Y] PZ[ξ]
    (startsReading_dual_route X WR[ξ] (routeLetterCup X) hpos _ CRp[ξ] Y [] (routeFamVals X)) h0 hag 𝐡𝐫₀
    IPR[ξ] (rdTD (routeTL X) (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 PZ[ξ]
      KZ[ξ, Y]) (fun x => x.left)
  -- the replay at the reading of the typing starts
  have hZc := compatZ_routeAt_ofCarried X (tabVOf := TV[ξ]) (lo := (routeEx X).letterOf) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
    (hτ := routeSlotTwistR X) (pv := PVW[ξ, Y]) (D₀ := DS[ξ, Y]) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (κ := KZ[ξ, Y])
    (st := STR[ξ]) (code := textLabelCode (routeTDatum X)) (hr := hrd) (inProgram := IPR[ξ]) (outP := OPR[ξ])
    (wp := routeTurnCoords X (p ξ)) (letterCup := routeLetterCup X) (couponOutL := 𝐨𝐋) (tabC := TC[ξ])
    (tabF := TF[ξ]) (ν := NU[ξ]) (pl := PL[ξ]) (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels
    (hst ξ).hLC hpos (hst ξ).hshp (hst ξ).hcups (hst ξ).hS (CR ξ).build rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl Y rfl (copySlotConj_apply_one _ _)
    (routeCompatOpen_route X p hpos TP ss rd S hrd M hst Xf hshapes hcapR hTin hcoL hown ξ Y hY) hdom.1 hdom.2
    hC
  have hZi := compatZ_routeAt_inputs X (tabVOf := TV[ξ]) (lo := (routeEx X).letterOf) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓)
    (hτ := routeSlotTwistR X) (pv := PVW[ξ, Y]) (D₀ := DS[ξ, Y]) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (κ := KZ[ξ, Y])
    (st := STR[ξ]) (code := textLabelCode (routeTDatum X)) (hr := hrd) (inProgram := IPR[ξ]) (outP := OPR[ξ])
    (wp := routeTurnCoords X (p ξ)) (letterCup := routeLetterCup X) (couponOutL := 𝐨𝐋) (tabC := TC[ξ])
    (tabF := TF[ξ]) (ν := NU[ξ]) (pl := PL[ξ]) (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels
    (hst ξ).hLC hpos (hst ξ).hshp (hst ξ).hcups (hst ξ).hS (CR ξ).build rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl Y rfl (copySlotConj_apply_one _ _)
    (routeCompatOpen_route X p hpos TP ss rd S hrd M hst Xf hshapes hcapR hTin hcoL hown ξ Y hY) hdom.1 hdom.2
    hC
  -- the turn tuple of the replay is the walk tuple
  have hc1 : (routeTL X).StrandCompatibleCL 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 IPR[ξ] OPR[ξ] (routeEx X) WR[ξ]
      (routeLetterCup X) 𝐨𝐋 (routeCarry X) TC[ξ] TF[ξ] 1 CRp[ξ] Y TZ[ξ, Y, 𝐃₀𝐟 ξ Y] [] := by
    rw [← eT]
    exact hZc.1
  have hTW : TW[ξ, Y] = TZ[ξ, Y, DS[ξ, Y]] :=
    (routeWalk_turnsAt X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
      (hst ξ).hshp (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd
      (textLabelCode (routeTDatum X)) (𝐃₀𝐟 ξ) Y h0 NU[ξ] (routeFam_hW X p hpos TP ss rd S hst e₀f psf hEf ξ Y)
      (rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀)
        (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := 𝐡𝐫₀)
        (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
        (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ) (Tm := 𝐓𝐦𝐟 ξ)
        (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (routeStripL X) (hEf ξ) (hfit ξ)
        (fun Y => RDX ξ Y) (hQw ξ) Y hY)
      hrd _ _ 𝐨𝐋 (routeCarry X) TC[ξ] TF[ξ] 1 Y [] hc1).trans eT.symm
  -- the expression of the entry is the compiled state with its ports moved
  have hcf : 𝐜𝐟 ξ = CRp[ξ].mapAddr GPH[ξ] := by
    unfold routeFamCf routeExpr
    rw [routeDecoFinalW_fst X hpos]
  have hPM : CRp[ξ].PortsMoved WR[ξ] WSW[ξ] GPH[ξ] := by
    have h := routeWalk_portsMoved X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos
      (hst ξ).hS (CR ξ).build
    rw [routeDecoFinalW_fst X hpos] at h
    exact h
  have hin : ∀ g : CExpr (routeRd X).signature, g.PortsMoved WR[ξ] WSW[ξ] GPH[ξ] →
      IPW[ξ] (g.mapAddr GPH[ξ]) = IPR[ξ] g := fun g h => inPC_mapAddr (routeTL X) (routeEx X) g h
  have hout : ∀ g : CExpr (routeRd X).signature, g.PortsMoved WR[ξ] WSW[ξ] GPH[ξ] →
      OPW[ξ] (g.mapAddr GPH[ξ]) = OPR[ξ] g := fun g h => outPC_mapAddr (routeTL X) (routeEx X) g h
  have htabC : ∀ l s t, (CExpr.table (S := (routeRd X).signature) l s t).PortsMoved WR[ξ] WSW[ξ] GPH[ξ] →
      TCW[ξ] l (GPH[ξ] s) (GPH[ξ] t) = TC[ξ] l s t := fun l s t h => by
    funext ρ τ σ
    exact LiftedLetters.liftTabC_movedPorts _ _ _ _ _ _ _ _ l h.1 h.2 ρ τ σ
  have htabF : ∀ l s t, (CExpr.table (S := (routeRd X).signature) l s t).PortsMoved WR[ξ] WSW[ξ] GPH[ξ] →
      TFW[ξ] l (GPH[ξ] s) (GPH[ξ] t) = TF[ξ] l s t := fun l s t h => by
    funext ρ τ σ
    exact LiftedLetters.liftTabF_movedPorts _ _ _ _ _ _ l h.1 h.2 ρ τ σ
  rw [hTW]
  refine ⟨(congrArg (fun c' => (routeTL X).StrandCompatibleCL 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 IPW[ξ] OPW[ξ]
      (routeEx X) WSW[ξ] (routeLetterCup X) 𝐨𝐋 (routeCarry X) TCW[ξ] TFW[ξ] 1 c' Y TZ[ξ, Y, DS[ξ, Y]] []) hcf).mpr
    ((strandCompatibleCL_mapAddr (routeTL X) 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 (routeEx X) (routeLetterCup X) 𝐨𝐋
      (routeCarry X) GPH[ξ] htabC htabF hin hout CRp[ξ] hPM 1 Y _ []).mpr hZc.1), ?_⟩
  refine (congrArg (fun c' => (routeTL X).FlowInputsL 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 IPW[ξ] OPW[ξ] (routeEx X)
      WSW[ξ] (routeLetterCup X) 𝐨𝐋 (routeCarry X) TFW[ξ] (routeTable X (routeTyping X)).transportLabel
      (fun k => untypeSel (routeRd X).readerCount 𝐮𝐧 (fun a => (𝐡𝐜𝐔 a).symm)
        (DecoSel.den PTW[ξ] DTW[ξ, Y] (IEW[ξ, Y] k))) 1 c' Y TZ[ξ, Y, DS[ξ, Y]] 0 []) hcf).mpr ?_
  refine (flowInputsL_mapAddr (routeTL X) 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 (routeEx X) (routeLetterCup X) 𝐨𝐋
    (routeCarry X) (routeTable X (routeTyping X)).transportLabel GPH[ξ] _ htabF hin hout CRp[ξ] hPM 1 Y _ 0 []).mpr ?_
  -- at the offsets of the transports the input oracle of the walk is the input read by the reader of the inputs
  refine flowInputsL_congr_tr (routeTL X) 𝐡𝐫₀ (textLabelCode (routeTDatum X)) 𝔞 (routeEx X) (routeLetterCup X) 𝐨𝐋
    (routeCarry X) (routeTable X (routeTyping X)).transportLabel _ _ 1 CRp[ξ] Y _ 0 [] (fun k hk => ?_) hZi
  obtain ⟨-, s₀, t₀, hJ⟩ := wordNodeAt_of_mem_trOffsets (routeTable X (routeTyping X)).transportLabel CRp[ξ] 0 k hk
  rw [Nat.sub_zero] at hJ
  exact (congrArg (untypeSel (routeRd X).readerCount 𝐮𝐧 (fun a => (𝐡𝐜𝐔 a).symm))
    (routeWalk_inputs X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC (hst ξ).hshp
      (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd (𝐃₀𝐟 ξ) Y NU[ξ] (hEf ξ)
      (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 PVW[ξ, Y] DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 PZ[ξ] KZ[ξ, Y] hJ)).trans
    (congrArg (fun iv => untypeSel (routeRd X).readerCount 𝐮𝐧 (fun a => (𝐡𝐜𝐔 a).symm)
      (nodeOL (rdTD (routeTL X) (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 PZ[ξ]
        KZ[ξ, Y]) OPR[ξ] iv 1 LRG[ξ, Y] FRR[ξ]
        (inputsW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ))
          (routeTable X (routeTyping X)).transportLabel (respellState (p ξ))) k)) eI.symm)

end Route

end SymPlGH.Record.Direct
