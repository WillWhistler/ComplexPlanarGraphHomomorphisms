module

public import SymPlGH.Even.Direct.Route.RouteFamLiveA
public import SymPlGH.Even.Direct.Route.RouteLiveZStar
public import SymPlGH.Even.Direct.Route.RouteZstarEntries
public import SymPlGH.Even.Direct.Route.RouteZstarBridges
public import SymPlGH.Even.Direct.Route.RouteCarriedCoords
public import SymPlGH.Even.Direct.Cut.CutCarriedGroup
public import SymPlGH.Even.Direct.Route.RouteFramesFree
public import SymPlGH.Even.Direct.DenRouteMoved
public import SymPlGH.Even.Direct.Route.RouteFamInputs
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.Cut.CutGraphCorrectRoute
public import SymPlGH.Even.Direct.Cut.CutPartnersClosed
public import SymPlGH.Even.Direct.Cut.CutStartsRoute
public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.MarksTrack

/-!
# The gate of the carried positions passes the live tuples of the route

Lemmas 14.24, 14.34, 14.36 and 14.37.

A labelling of the text of the entry of the walk of the route at an input, consistent at the lifts, agreeing with a
tuple of the domain and with a nonzero lifted record, puts the tuple in `Z_*` of the replay (`zStar_routeWalkFam`);
there the replay oracle reads a compatible turn tuple and the carried positions of the compiled state hold
(`compatZ_routeAt`): `routeFam_carried`. At the build of the reads of the cut graph of the walk, the compact program and
the typing starts, where the gate passes these carried positions hold (`routeFam_gate_carried`), and where they hold at
their sorts the gate passes (`routeFam_gate_of_carried`): the positions have the coordinates and the values of the
carried entries (`routeFam_hcoord`, `routeFam_hval`), the start readers are the typing starts (`routeFam_hstR`) and the
letters are those of `RouteZstarEntries`. So the gate passes the live tuples (`routeFam_gate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

section Marks

variable {L' : ExactFieldPresentation} {R₀' RT' : RecordDatum L'} {H' : Type} [Group H']

/-- **Marks at reader variables have the offsets of readers**: a variable whose kind is a letter has an offset with that
letter (`map_fst_liftOffsets`). -/
theorem marks_offsets_of_kinds (T' : LiftedLetters RT' R₀'.letters H') (X' : CompressedExpansion R₀'.signature)
    (ws : WordProgram) (c : CExpr R₀'.signature) (mk : List ((ℕ × ℕ) × ℕ))
    (h : ∀ s ∈ mk, ∃ a, (CExpr.varKinds c)[s.2]? = some (some a)) :
    ∀ s ∈ mk, ∃ a π, (CExpr.liftOffsets T' X' ws c)[s.2]? = some (some a, π) := by
  intro s hs
  obtain ⟨a, ha⟩ := h s hs
  rw [← map_fst_liftOffsets T' X' ws c, List.getElem?_map] at ha
  obtain ⟨⟨o, π⟩, hx, ho⟩ := Option.map_eq_some_iff.mp ha
  change o = some a at ho
  subst ho
  exact ⟨a, π, hx⟩

end Marks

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
local notation "RDX" ξ:max Y:max => RouteDom (routeReaders X) (textLabelCode (routeTDatum X))
  (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X))
    (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k)
  (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y

local notation "FWR[" ξ "]" => finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (routeDeco X (p ξ)).segsOf (routeDeco X (p ξ)).entOf
  (decoNodePorts (routeTableSide X).NT (routeDeco X (p ξ)))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X (p ξ)) TV[ξ] (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)))
  (respellState (p ξ))
local notation "PHR[" ξ "]" => phiTableW (fun _ => routeRecipeDatum X (p ξ)) (respellState (p ξ))
  (slpChains (respellState (p ξ)) (S ξ)) (routeRecipeDatum X (p ξ)).cuts
local notation "MKR[" ξ "]" => routeTypingMarks X (p ξ) (decoNodePorts (routeTableSide X).NT (routeDeco X (p ξ)))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X (p ξ)) TV[ξ] (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)))
local notation "CRL[" ξ ", " Y "]" => VarCarriedL (d := textLabelCount (routeTDatum X))
  (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
  (SlotAtTD (routeTL X) (routeEx X).letterOf (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] PZ[ξ] STR[ξ]
    (textLabelCount (routeTDatum X)))
local notation "LIVE[" ξ ", " Y ", " ℓ "]" =>
  ((𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
      ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 (e₀f ξ) ℓ ∧
    Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (psf ξ) Y ∧
    twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
      ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftedReader (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) (e₀f ξ) ℓ ≠ 0)

/-- **The carried positions of the compiled state of the route hold at every live labelling of the
walk** (Lemmas 14.24, 14.34, 14.36 and 14.37): a labelling consistent at the lifts, agreeing with a tuple
of the domain and with a nonzero record puts the tuple in `Z_*` of the replay (`zStar_routeWalkFam`), and there the
carried positions hold at the leaves `tdLeaf` and the frames `tdFrames` (`compatZ_routeAt`, its last conjunct). -/
theorem routeFam_carried (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n,
      false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hwf : ∀ ξ, ∀ v ∈ (p ξ).1.2.2, ∀ r, v.1 = .inr r → r.Within (p ξ).1.1.length)
    (hdead : ∀ ξ, DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (p ξ))
    (hports : ∀ ξ, PortsJunctionShapes (p ξ)) (hty : ∀ ξ, (p ξ).1.OwnersTyped)
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hZ : ∀ ξ Y, RDX ξ Y → RouteCompatOpen X TV[ξ] (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y]
      DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 KZ[ξ, Y] STR[ξ] (textLabelCode (routeTDatum X)) hrd
      (EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]) (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
      (routeTurnCoords X (p ξ)) (routeLetterCup X) 𝐨𝐋 TC[ξ] TF[ξ] NU[ξ] PL[ξ] (p ξ) (Xf ξ)
      (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) Y) :
    ∀ ξ Y, RDX ξ Y → ∀ ℓ, LIVE[ξ, Y, ℓ] →
      ∀ e ∈ (FWR[ξ]).2.2.2, CRL[ξ, Y] 1 CRp[ξ] Y e.2.1 e.2.2
        (e.1.eval LRG[ξ, Y] (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ])) := by
  intro ξ Y hY ℓ ⟨hcons, hag, hne⟩
  obtain ⟨t', hlen, hc'⟩ := zStar_routeWalkFam X M hML p hpos TP ss rd S hwf (fun ξ => (hst ξ).typed)
    (fun ξ => (hst ξ).hshp) (fun ξ => (hst ξ).hT) (fun ξ => (hst ξ).hprobes) (fun ξ => (hst ξ).hlabels)
    (fun ξ => (hst ξ).hLC) (fun ξ => (hst ξ).hS) hdead hports hty (textLabelCode (routeTDatum X)) hrL hrd e₀f psf hEf
    (fun ξ Y => RDX ξ Y) ξ Y hY ℓ hcons hag hne
  have hC := compatZ_routeAt X (tabVOf := TV[ξ]) (lo := (routeEx X).letterOf) (tl := 𝐭𝐥)
    (loT := 𝐥𝐨𝐓) (hτ := routeSlotTwistR X) (pv := PVW[ξ, Y]) (D₀ := DS[ξ, Y]) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
    (κ := KZ[ξ, Y]) (st := STR[ξ]) (code := textLabelCode (routeTDatum X)) (hr := hrd)
    (inProgram := EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]) (outP := EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
    (wp := routeTurnCoords X (p ξ)) (letterCup := routeLetterCup X) (couponOutL := 𝐨𝐋) (tabC := TC[ξ])
    (tabF := TF[ξ]) (ν := NU[ξ]) (pl := PL[ξ]) (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels
    (hst ξ).hLC hpos (hst ξ).hshp (hst ξ).hcups (hst ξ).hS (CR ξ).build rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl Y rfl (copySlotConj_apply_one _ _) (hZ ξ Y hY)
    (routeFam_domReplay X p hpos TP ss rd S ξ Y hY).1 (routeFam_domReplay X p hpos TP ss rd S ξ Y hY).2 t' hlen
    hc'
  exact hC.2.2

/-- **The expression of the walk at an input has the kinds of the variables of the compiled state** (`varKinds_mapAddr`,
`routeDecoFinalW_fst`). -/
theorem routeFam_kinds (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (S : Input D → KeySLP) (ξ : Input D) : CExpr.varKinds CRp[ξ] = CExpr.varKinds (𝐜𝐟 ξ) := by
  show _ = CExpr.varKinds ((DFW[ξ]).1.mapAddr _)
  rw [varKinds_mapAddr, routeDecoFinalW_fst X hpos]

/-- **The compiled respelled state of a walk of the route moves its ports to the compact program of the walk**
(`routeWalk_portsMoved` at the build of the reads of the cut graph, `routeDecoFinalW_fst`). -/
theorem routeFam_hc (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) (ξ : Input D) :
    (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated (𝐏𝐟 ξ))
      fun q => (KeyRuns.phiOf PHR[ξ] q.1, q.2) := by
  have h := routeWalk_portsMoved X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos
    (hst ξ).hS (CR ξ).build
  rw [routeDecoFinalW_fst X hpos] at h
  exact h

/-- **The positions with sharing of a walk of the route have the coordinates of the carried entries of the compiled
state**, in order (Lemmas 14.34 and 14.36): the build lists the carried positions of the reads of the cut graph
(`CutReads.map_zipWith_pair`), those of the tracking elimination (`cutReads_carried_route`), which has the carried
coordinates of the compiled state (`carried_snd_route`). -/
theorem routeFam_hcoord (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) (ξ : Input D) :
    (CR ξ).build.carried.map Prod.snd = (FWR[ξ]).2.2.2.map Prod.snd := by
  have hB := baseFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
  have hSF := startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
  have h1 := CutReads.map_zipWith_pair (CR ξ).members.2 (CR ξ).carried
    (by rw [(CR ξ).members_spec.2.1, List.length_map])
  have h2 := CutGraph.cutReads_carried_route (hst ξ).hT (hst ξ).hprobes hB.segs hSF.ports (hst ξ).typed (hst ξ).hshp
    (routeEx X) (routeTable X (routeTyping X)) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) LO TS (TP ξ) (ss ξ) (rd ξ)
  have h3 := carried_snd_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos
  have h4 : (CR ξ).build.carried.map Prod.snd = (CR ξ).carried.map Prod.snd := h1.2
  rw [h4, h2, List.map_map]
  exact h3.symm

/-- **The shared group words of the carried positions of a walk of the route have the values of the carried entries of
the compiled state** at the leaves of the replay at the lifts and its frames (Lemmas 14.24, 14.34, 14.36 and 14.37):
the
leaves of the walk are those of the compiled state, its ports moved (`liftLeaf_mapAddr`), the members of the build have
the values of the terms off the rails in every group (`positionsSharedAt_carried_group`), every carried entry is off
the rails (`carriedOff_decoFinalW`) and free of frames (`framesIn_decoFinal`). -/
theorem routeFam_hval (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) (ξ : Input D)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) :
    (CR ξ).build.carried.map (fun e => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR ξ).build.words
        (liftLeaf (routeTL X) (textLabelCode (routeTDatum X))
          (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) e.1) =
      (FWR[ξ]).2.2.2.map fun e => e.1.eval LRG[ξ, Y] (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ]) := by
  have hT := (hst ξ).hT
  have hprobes := (hst ξ).hprobes
  have typed := (hst ξ).typed
  have hlabels := (hst ξ).hlabels
  have hLC := (hst ξ).hLC
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hcf : 𝐜𝐟 ξ = CRp[ξ].mapAddr fun q => (KeyRuns.phiOf PHR[ξ] q.1, q.2) := by
    unfold routeFamCf routeExpr
    rw [routeDecoFinalW_fst X hpos]
  have hPM : CRp[ξ].PortsMoved WR[ξ] (eraseDecorated (𝐏𝐟 ξ)) fun q => (KeyRuns.phiOf PHR[ξ] q.1, q.2) := by
    have h := routeWalk_portsMoved X hT hprobes typed hlabels hLC hpos (hst ξ).hS (CR ξ).build
    rw [routeDecoFinalW_fst X hpos] at h
    exact h
  have hl : liftLeaf (routeTL X) (textLabelCode (routeTDatum X))
      (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) =
      liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) CRp[ξ] := by
    rw [hcf]
    exact liftLeaf_mapAddr (routeTL X) (routeEx X) (textLabelCode (routeTDatum X)) CRp[ξ] hPM
  have hseg : ∀ v < (respellState (p ξ)).1.2.2.length, ∀ r, (vertexAt (respellState (p ξ)) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X (p ξ)).segsAt (respellState (p ξ))
        ((routeDeco X (p ξ)).raOf (respellState (p ξ)) a)).length = ((respellState (p ξ)).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hE := partnersClosed_route X hT hprobes typed hlabels hLC
  have hcar := carried_snd_route X hT hprobes typed hlabels hLC hpos
  have hoffAt := CutGraph.routeCut_carriedOffAt hT hprobes hB.segs hSF.ports typed (hst ξ).hshp (routeEx X)
    (routeTable X (routeTyping X)) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  have hF4 := CutGraph.routeCut_carriedOff hT hprobes hB.segs hSF.ports hSF.rails typed (hst ξ).hshp (routeEx X)
    (routeTable X (routeTyping X)) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  have hG := positionsSharedAt_carried_group (TP := TP ξ) hseg (hst ξ).hss (hst ξ).hrd hC hE hSF.ports hSF.rails
    hSF.off hcar (fun c hc _ => hF4 c hc (hoffAt c hc)) LRG[ξ, Y]
  have hoff := CutGraph.carriedOff_decoFinalW hT hprobes hB.segs hSF.ports typed (hst ξ).hshp hpos hlabels hLC
  have hfr : ∀ e ∈ (FWR[ξ]).2.2.2, AccTerm.frames e.1 = [] := by
    intro e he
    have hFI := framesIn_decoFinal (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState (p ξ)) (respellState_terminal (routeTable X (routeTyping X)) (p ξ) hT hprobes)
      (routeDeco_laws X hT hprobes typed hlabels hLC).passage (memFramesEnter_route X hT hprobes typed hlabels)
    exact List.eq_nil_iff_forall_not_mem.mpr fun f hf => by simpa using hFI.2.2 e he f hf
  calc (CR ξ).build.carried.map (fun e => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
          (CR ξ).build.words (liftLeaf (routeTL X) (textLabelCode (routeTDatum X))
            (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) e.1)
      = (CR ξ).build.carried.map (fun e => groupWordValue (CR ξ).build.words LRG[ξ, Y] e.1) := by
        rw [hl]
        rfl
    _ = (carriedOff (routeRail X) PZ[ξ] (DFW[ξ]).2.2.2).map (fun e => e.1.eval LRG[ξ, Y] (fun _ => 1)) := hG
    _ = (FWR[ξ]).2.2.2.map (fun e => e.1.eval LRG[ξ, Y] (fun _ => 1)) := by
        rw [carriedOff_eq_self hoff]
        rfl
    _ = (FWR[ξ]).2.2.2.map fun e => e.1.eval LRG[ξ, Y] (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ]) :=
        List.map_congr_left fun e he => eval_frameFree (hfr e he) _ _ _

/-- **The typing starts of the compiled respelled state of the route are the typing starts of the walk**: both are
the starts of the vertices at the variable offsets of the tracking elimination (`finalM_marks_finalKt`), which do not
read the data of the nodes. -/
theorem routeTypingMarks_fst (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    (routeTypingMarks X p (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))).1 =
      routeFamMarks X p := by
  have hturn : ∀ v ∈ (respellState p).1.2.2,
      (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) (respellState p) v).2
        = [] := fun v _ => decoTypingNodeMarks_turns _ _ _ _ v
  exact (finalM_marks_finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) _ _ _
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)
    hturn).trans
    (finalM_marks_finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])
      (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)
      hturn).symm

/-- **The typing starts of the compiled state of the route are the start readers of the walk** (Lemmas 14.34 and 14.37):
at the compact program of the walk, whose default letters are those of the compiled state
(`routeFam_start`, `routeTypingMarks_fst`). -/
theorem routeFam_hstR (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) (ξ : Input D) :
    STR[ξ] = routeStart (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) MKR[ξ]
      (labelDefault (routeEx X) (𝐏𝐟 ξ)) := by
  rw [routeStart_marks_fst (routeTL X) (routeEx X) (𝐜𝐟 ξ) (mk' := 𝐦𝐤𝐟 ξ) (routeTypingMarks_fst X (p ξ) hpos)]
  exact (routeFam_start X (p ξ) hpos PHR[ξ] (routeFam_hc X p hpos TP ss rd S hst ξ) (routeTL X)
    (labelDefault (routeEx X) (𝐏𝐟 ξ))).symm

/-- **The typing starts of the compiled state of the route are at reader variables of the expression of the walk**
(Lemma 14.34; the premise `hmk` of the labels of the gate): the typing starts are reader variables of the
compiled state (`routeTypingMarks_kinds`), whose kinds are those of the expression of the walk (`routeFam_kinds`). -/
theorem routeFam_hmk (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) (ξ : Input D) :
    ∀ s ∈ MKR[ξ].1, ∃ a π,
      (CExpr.liftOffsets (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ))[s.2]? = some (some a, π) :=
  marks_offsets_of_kinds (routeTL X) (routeEx X) _ _ _ fun s hs => by
    obtain ⟨a, ha⟩ := (routeTypingMarks_kinds X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
      hpos (routeLetterCup X) _ _ _).1 s hs
    exact ⟨a, by rw [← routeFam_kinds X p hpos S ξ]; exact ha⟩

/-- **The carried entries of the compiled state of the route at their sorts** (Lemma 14.37: a key is kept when
its sort action sends the start sorts to the prescribed global reader sorts): at every input and tuple, the member of
every carried entry of the compiled state carries the sort of the start reader of the label of its letter to the sort
of the typed letter of its variable at its offset (`CarriedSortsL`). -/
def RouteFamCarriedSorts (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) : Prop :=
  ∀ ξ (Y : List (Fin (textLabelCount (routeTDatum X)))), CarriedSortsL (routeTL X) (routeSlotTwistR X) PZ[ξ] STR[ξ]
    (routeEx X) (𝐜𝐟 ξ) (eraseDecorated (𝐏𝐟 ξ)) (FWR[ξ]).2.2.2 fun m =>
      m.eval LRG[ξ, Y] (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ])

/-- **Where the gate of the carried positions of a walk of the route passes, the carried positions of the compiled
state hold** (Lemmas 14.24, 14.34 and 14.36): at an input whose data programs compute the tokens
and the words of the expression of the walk, the build of the reads of its cut graph with the compact program of the
walk and the typing starts, and the table of the labels of the nodes of the respelled state
(`routeZstarGateP_carried`): the positions have the coordinates and the values of the carried entries
(`routeFam_hcoord`, `routeFam_hval`), the starts are the typing starts (`routeFam_hstR`, `startsReading_start_val`),
the
letters of the carried entries are read at variables of those letters or their duals and labelled by their nodes, at
words of one letter of a plain program
(`routeFinalW_letterKinds`, `routeFinalW_labels`, `routeProg_plain`), undecorated (`decoPairU_of_plain`), the starts of
dual letters agree (`TDInputs.startDual`) and letters and their duals are typed alike (`sortsDualShift_of_inputs`). -/
theorem routeFam_gate_carried (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = ((routeEx X).letterOf x).val)
    {enc : BitEncoding (Input D)}
    (ctProgram : Program (Input D) (List CToken × WordProgram) enc
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdP : Program (Input D) (SharedPositions (routeRd X) × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc
      (sharedDataBits (routeRd X)))
    (labP : Program (Input D) (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
    (hct : ∀ ξ, ctProgram.run ξ = ((𝐜𝐟 ξ).tokens, eraseDecorated (𝐏𝐟 ξ)))
    (hsd : ∀ ξ, sdP.run ξ = ((CR ξ).build, (𝐏𝐟 ξ, MKR[ξ].1)))
    (hlb : ∀ ξ, labP.run ξ = ((labelTable (respellState (p ξ))).1,
      ((ribbonProgram (respellState (p ξ))).length, freshRibbon (respellState (p ξ))))) :
    ∀ ξ Y, (routeZstarGateP (routeTL X)
        (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (routeEx X) letterP letter_run (textLabelCode (routeTDatum X)) 𝔞 ctProgram sdP labP).run (ξ, Y) = true →
      ∀ e ∈ (FWR[ξ]).2.2.2, CRL[ξ, Y] 1 CRp[ξ] Y e.2.1 e.2.2
        (e.1.eval LRG[ξ, Y] (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ])) := by
  intro ξ Y hg
  have hplain := routeProg_plain X (p ξ)
  have hB := baseFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
  have hSF := startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
  have hI := routeTDInputs X (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] PZ[ξ] STR[ξ]
    (startsReading_dual_route X WR[ξ] (routeLetterCup X) hpos _ CRp[ξ] Y [] (routeFamVals X))
  obtain ⟨hlab, hone⟩ := routeFinalW_labels X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    hB.segs hSF.ports (hst ξ).hshp hpos
  exact routeZstarGateP_carried (routeTL X) (routeEx X).letterOf (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] PZ[ξ]
    STR[ξ] (routeEx X) letterP letter_run (textLabelCode (routeTDatum X)) ctProgram sdP labP ξ (𝐜𝐟 ξ)
    (eraseDecorated (𝐏𝐟 ξ)) Y (CR ξ).build (𝐏𝐟 ξ) MKR[ξ] (labelTable (respellState (p ξ))).1
    (ribbonProgram (respellState (p ξ))).length (freshRibbon (respellState (p ξ))) (hct ξ) (hsd ξ) (hlb ξ)
    (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) CRp[ξ] (FWR[ξ]).2.2.2 LRG[ξ, Y]
    (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ]) (routeFam_hcoord X p hpos TP ss rd S hst ξ)
    (routeFam_hval X p hpos TP ss rd S hst ξ Y) (routeFam_kinds X p hpos S ξ)
    (routeFam_hstR X p hpos TP ss rd S hst ξ)
    (fun lab a => startsReading_start_val (routeEx X) WR[ξ] (routeLetterCup X) hpos MKR[ξ] CRp[ξ] Y
      (routeFamVals X) lab a)
    (routeFinalW_letterKinds X TV[ξ] (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos)
    (fun e he t' ht' => by rw [hlab e he t' ht', CutGraph.nodeLabelT_eq])
    hone hplain
    (fun e _ t' ht' => decoPairU_of_plain (routeSlotTwistR X).act (routeSlotTwistR X).mul PVW[ξ, Y] hplain _ _ _ t'
      ht')
    hI.startDual (sortsDualShift_of_inputs (routeTL X) (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y]
      DS[ξ, Y] 𝐮𝐧 PZ[ξ] KZ[ξ, Y] STR[ξ] hpos hI) hg

/-- **The gate of the carried positions of a walk of the route passes where the carried positions of the compiled
state hold at their sorts** (Lemmas 14.24, 14.34 and 14.36;
`routeZstarGateP_of_carried`): at the data of `routeFam_gate_carried`, when the member of every carried entry carries
the sort of its start to the sort of the typed letter of its variable at its offset (`CarriedSortsL`). -/
theorem routeFam_gate_of_carried (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = ((routeEx X).letterOf x).val)
    {enc : BitEncoding (Input D)}
    (ctProgram : Program (Input D) (List CToken × WordProgram) enc
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdP : Program (Input D) (SharedPositions (routeRd X) × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc
      (sharedDataBits (routeRd X)))
    (labP : Program (Input D) (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
    (hct : ∀ ξ, ctProgram.run ξ = ((𝐜𝐟 ξ).tokens, eraseDecorated (𝐏𝐟 ξ)))
    (hsd : ∀ ξ, sdP.run ξ = ((CR ξ).build, (𝐏𝐟 ξ, MKR[ξ].1)))
    (hlb : ∀ ξ, labP.run ξ = ((labelTable (respellState (p ξ))).1,
      ((ribbonProgram (respellState (p ξ))).length, freshRibbon (respellState (p ξ)))))
    (hsortL : RouteFamCarriedSorts X p hpos TP ss rd S) :
    ∀ ξ Y, (∀ e ∈ (FWR[ξ]).2.2.2, CRL[ξ, Y] 1 CRp[ξ] Y e.2.1 e.2.2
        (e.1.eval LRG[ξ, Y] (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ]))) →
      (routeZstarGateP (routeTL X)
        (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (routeEx X) letterP letter_run (textLabelCode (routeTDatum X)) 𝔞 ctProgram sdP labP).run (ξ, Y) = true
:= by
  intro ξ Y hC
  have hplain := routeProg_plain X (p ξ)
  have hB := baseFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
  have hSF := startsFacts_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
  have hI := routeTDInputs X (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] PZ[ξ] STR[ξ]
    (startsReading_dual_route X WR[ξ] (routeLetterCup X) hpos _ CRp[ξ] Y [] (routeFamVals X))
  obtain ⟨hlab, hone⟩ := routeFinalW_labels X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    hB.segs hSF.ports (hst ξ).hshp hpos
  exact routeZstarGateP_of_carried (routeTL X) (routeEx X).letterOf (routeSlotTwistR X) PVW[ξ, Y] DS[ξ, Y] PZ[ξ]
    STR[ξ] (routeEx X) letterP letter_run (textLabelCode (routeTDatum X)) ctProgram sdP labP ξ (𝐜𝐟 ξ)
    (eraseDecorated (𝐏𝐟 ξ)) Y (CR ξ).build (𝐏𝐟 ξ) MKR[ξ] (labelTable (respellState (p ξ))).1
    (ribbonProgram (respellState (p ξ))).length (freshRibbon (respellState (p ξ))) (hct ξ) (hsd ξ) (hlb ξ)
    (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) CRp[ξ] (FWR[ξ]).2.2.2 LRG[ξ, Y]
    (tdFrames (routeTL X) (routeSlotTwistR X) NU[ξ]) (routeFam_hcoord X p hpos TP ss rd S hst ξ)
    (routeFam_hval X p hpos TP ss rd S hst ξ Y) (routeFam_kinds X p hpos S ξ)
    (routeFam_hstR X p hpos TP ss rd S hst ξ)
    (fun lab a => startsReading_start_val (routeEx X) WR[ξ] (routeLetterCup X) hpos MKR[ξ] CRp[ξ] Y
      (routeFamVals X) lab a)
    (routeFinalW_letterKinds X TV[ξ] (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos)
    (fun e he t' ht' => by rw [hlab e he t' ht', CutGraph.nodeLabelT_eq])
    hone hplain
    (fun e _ t' ht' => decoPairU_of_plain (routeSlotTwistR X).act (routeSlotTwistR X).mul PVW[ξ, Y] hplain _ _ _ t'
      ht')
    hI.startDual (sortsDualShift_of_inputs (routeTL X) (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y]
      DS[ξ, Y] 𝐮𝐧 PZ[ξ] KZ[ξ, Y] STR[ξ] hpos hI) (hsortL ξ Y) hC

/-- **The gate of the carried positions passes every live tuple of the route** (Section 12): at the
data programs of `routeFam_gate_carried`, a tuple of the domain read by a live labelling has its carried positions
(`routeFam_carried`), carried at their sorts (`CarriedSortsL`), so the gate passes it (`routeFam_gate_of_carried`). -/
theorem routeFam_gate (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n,
      false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hwf : ∀ ξ, ∀ v ∈ (p ξ).1.2.2, ∀ r, v.1 = .inr r → r.Within (p ξ).1.1.length)
    (hdead : ∀ ξ, DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (p ξ))
    (hports : ∀ ξ, PortsJunctionShapes (p ξ)) (hty : ∀ ξ, (p ξ).1.OwnersTyped)
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hZ : ∀ ξ Y, RDX ξ Y → RouteCompatOpen X TV[ξ] (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y]
      DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 KZ[ξ, Y] STR[ξ] (textLabelCode (routeTDatum X)) hrd
      (EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]) (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
      (routeTurnCoords X (p ξ)) (routeLetterCup X) 𝐨𝐋 TC[ξ] TF[ξ] NU[ξ] PL[ξ] (p ξ) (Xf ξ)
      (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) Y)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = ((routeEx X).letterOf x).val)
    {enc : BitEncoding (Input D)}
    (ctProgram : Program (Input D) (List CToken × WordProgram) enc
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdP : Program (Input D) (SharedPositions (routeRd X) × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc
      (sharedDataBits (routeRd X)))
    (labP : Program (Input D) (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
    (hct : ∀ ξ, ctProgram.run ξ = ((𝐜𝐟 ξ).tokens, eraseDecorated (𝐏𝐟 ξ)))
    (hsd : ∀ ξ, sdP.run ξ = ((CR ξ).build, (𝐏𝐟 ξ, MKR[ξ].1)))
    (hlb : ∀ ξ, labP.run ξ = ((labelTable (respellState (p ξ))).1,
      ((ribbonProgram (respellState (p ξ))).length, freshRibbon (respellState (p ξ)))))
    (hsortL : RouteFamCarriedSorts X p hpos TP ss rd S) :
    ∀ ξ Y, RDX ξ Y → ∀ ℓ, LIVE[ξ, Y, ℓ] →
      (routeZstarGateP (routeTL X)
        (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        (routeEx X) letterP letter_run (textLabelCode (routeTDatum X)) 𝔞 ctProgram sdP labP).run (ξ, Y) = true := by
  intro ξ Y hY ℓ hlive
  exact routeFam_gate_of_carried X p hpos TP ss rd S hst letterP letter_run ctProgram sdP labP hct hsd hlb hsortL ξ Y
    (routeFam_carried X p hpos TP ss rd S hrd hrL M hML hst hwf hdead hports hty e₀f psf hEf Xf hZ ξ Y hY
    ℓ hlive)

end Route

end SymPlGH.Record.Direct
