module

public import SymPlGH.Even.Direct.Route.RouteLiveWalkFam
public import SymPlGH.Even.Direct.Route.RouteFamCompatZ
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurnsAt
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.Route.RouteOwnerTablesL
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields

/-!
# The live labellings of the walks of the route read the walk tuple, at the replay of the route

Lemmas 14.34, 14.36 and 14.37, in the labelled frame
of Lemma 14.24.

The hypothesis `hliveA` of the support witness at the route (`routeFam_hliveA`): `liveAgrees_routeWalkFam` at the
family of inputs, against the typed oracle of the replay of every input read through the coded oracle table of its
instrumented compiled expression, at the twists `decoKappa` of the decorations at the start readers of its compiled
state. The replay oracle reads a compatible turn tuple at every compatible tuple (`compatZ_routeAt`), and wherever it
does, its turn tuple is the walk tuple (`routeWalk_turnsAt`); the starts of the reading of the decorations of the walk
agree at dual letters (`routeFamD₀_startDual`), and a tuple of the domain has the kinds of the variables of the
compiled state (`routeFam_domReplay`).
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
local notation "TF[" ξ "]" => routeLiftTabF X (routeEx X) WR[ξ] (routeWalkImage X) 𝐨𝐋
local notation "RDX" ξ:max Y:max => RouteDom (routeReaders X) (textLabelCode (routeTDatum X))
  (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X))
    (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k)
  (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y

/-- **The starts of the reading of the decorations of a walk of the route agree at dual letters** (the diagonal rule at
bends, Lemma 14.34; `marksReading_start_dualAt`). -/
theorem routeFamD₀_startDual {Ctx : Type} (p : Ctx → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (ξ : Ctx) (Y : List (Fin (textLabelCount (routeTDatum X)))) (lab : ℕ × ℕ) (x : Letter) :
    ((routeFamD₀ X p hpos ξ Y).start lab ((routeDatumAt X (routeTyping X)).lo (dualLetter x))).val =
      ((routeFamD₀ X p hpos ξ Y).start lab ((routeDatumAt X (routeTyping X)).lo x)).val := by
  rw [(routeDatumAt X (routeTyping X)).lo_dual_datum (f := 𝐟) (conj := 𝐜) x]
  exact marksReading_start_dualAt _ _ (routeFamSlot0_val X hpos) _ _ _ _
    (fun a => ((routeDatumAt X (routeTyping X)).letterSort_dual a).symm) lab _

/-- **A tuple of the domain of the walk of an entry of the route has the lengths and kinds of the variables of the
compiled state of the decorated replay**: the expression of the entry is the compiled state with its ports moved
(`routeDecoFinalW_fst`), which keeps the kinds of the variables (`varKinds_mapAddr`). -/
theorem routeFam_domReplay (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (ξ : Input D) (Y : List (Fin (textLabelCount (routeTDatum X)))) (hY : RDX ξ Y) :
    Y.length = nVars CRp[ξ] ∧ ∀ (j : ℕ) (k : Option (Fin (routeRd X).letters))
      (t : Fin (textLabelCount (routeTDatum X))), (CExpr.varKinds CRp[ξ])[j]? = some k → Y[j]? = some t →
        LabelDecodesL (routeRd X).readerCount (textLabelCode (routeTDatum X)) k t := by
  have hk : CExpr.varKinds (𝐜𝐟 ξ) = CExpr.varKinds CRp[ξ] := by
    show CExpr.varKinds ((DFW[ξ]).1.mapAddr _) = _
    rw [varKinds_mapAddr, routeDecoFinalW_fst X hpos]
  refine ⟨?_, fun j k t hj hy => hY.2.1 j k t (by erw [hk]; exact hj) hy⟩
  show Y.length = (CExpr.varKinds CRp[ξ]).length
  rw [← hk]
  exact hY.1

/-- **The premises of the compatible turn tuple of the replay at the route** (Lemmas 14.24, 14.34, 14.36 and 14.37): at
every input and every tuple of the domain, the premises `RouteCompatOpen` of
`compatZ_routeAt` at the data of the route and the reading of the typing starts: the shapes, the read caps of the
recipes and the inputs of the tables of the owners of the respelled terminal states, the letters of the coupon outputs
at the lifts, the tables of the owners (`routeOwner_tablesOKL`) and the premises `RouteOwnerOpen` of the flows of the
owners. -/
theorem routeCompatOpen_route (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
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
    (hown : ∀ ξ Y, RDX ξ Y → RouteOwnerOpen X TV[ξ] (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y]
      DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 KZ[ξ, Y] STR[ξ] (textLabelCode (routeTDatum X)) hrd
      (EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]) (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
      (routeTurnCoords X (p ξ)) (routeLetterCup X) 𝐨𝐋 TC[ξ] TF[ξ] NU[ξ] PL[ξ] (p ξ) (Xf ξ)
      (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) Y) :
    ∀ ξ Y, RDX ξ Y → RouteCompatOpen X TV[ξ] (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y]
      DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 KZ[ξ, Y] STR[ξ] (textLabelCode (routeTDatum X)) hrd
      (EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]) (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
      (routeTurnCoords X (p ξ)) (routeLetterCup X) 𝐨𝐋 TC[ξ] TF[ξ] NU[ξ] PL[ξ] (p ξ) (Xf ξ)
      (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) Y := fun ξ Y hY =>
  ⟨hshapes ξ, hcapR ξ, hTin ξ, hcoL,
    routeOwner_tablesOKL X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed M (routeLetterCup X), hown ξ Y hY⟩

/-- **Every live labelling of the text of the entry of the walk of the route at every input reads the walk tuple,
against the replay** (Lemmas 14.24, 14.34, 14.36 and 14.37; the hypothesis `hliveA` of the support witness at the
route):
`liveAgrees_routeWalkFam` with the replay oracle of every input read through the coded oracle table of its
instrumented compiled expression at the leaves at the lifts of the replay and the frames at the twists of the
elimination, at the twists `decoKappa` of the decorations at the start readers of its compiled state. The replay
oracle reads a compatible turn tuple at every compatible tuple of the domain (`compatZ_routeAt`, its open premises
`RouteCompatOpen`), and there its turn tuple is the walk tuple (`routeWalk_turnsAt`, its open premises
`RouteWalkDenOpen`, the walk fitting its expression under the strip condition by `rwOracleFits_strip`). -/
theorem routeFam_hliveA (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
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
    (hfit : ∀ ξ, KindsFitC (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ))
      (𝐰𝐩𝐟 ξ) 𝐭𝐥 𝐥𝐨𝐓 𝐡𝐫₀ (𝐓𝐦𝐟 ξ) (𝐏𝐟 ξ) 1 (𝐜𝐟 ξ) 0)
    (hQw : ∀ ξ Y, RDX ξ Y → WordNodesFit (R₀ := 𝐂₀.datum 𝐟 𝐜) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
      (eraseDecorated (𝐏𝐟 ξ)) (fun _ J off => StripPairW (eraseDecorated (𝐏𝐟 ξ)) (routeStripL X) J
        (DecoSel.den (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ))
          (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 𝐡𝐫₀
            (textLabelCode (routeTDatum X)) 𝐗 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ)
            (𝐃₀𝐟 ξ) Y)
          (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 𝐡𝐫₀
            (textLabelCode (routeTDatum X)) 𝐗 𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y
            off))) 1 (𝐜𝐟 ξ) 0)
    (Xf : Input D → (routeTable X (routeTyping X)).FoldedExtraction)
    (hZ : ∀ ξ Y, RDX ξ Y → RouteCompatOpen X TV[ξ] (routeEx X).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) PVW[ξ, Y]
      DS[ξ, Y] 𝐮𝐧 𝐡𝐜𝐔 KZ[ξ, Y] STR[ξ] (textLabelCode (routeTDatum X)) hrd
      (EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]) (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
      (routeTurnCoords X (p ξ)) (routeLetterCup X) 𝐨𝐋 TC[ξ] TF[ξ] NU[ξ] PL[ξ] (p ξ) (Xf ξ)
      (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) Y)
    (hW : ∀ ξ Y, RDX ξ Y → RouteWalkDenOpen X (p ξ) hpos (TP ξ) (ss ξ) (rd ξ) (S ξ) (textLabelCode (routeTDatum X)) Y
      NU[ξ]) :
    ∀ ξ Y, RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
        (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y → ∀ ℓ,
      (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
          ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 (e₀f ξ) ℓ →
        Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (psf ξ) Y →
        twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeMat 𝐂₀ 𝐟
        𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
            ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftedReader (routeReaders X) (routeTD_readerCount_lifted X
            (routeTyping X) _ _ (routePerm X))) (e₀f ξ) ℓ ≠ 0 →
          Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) 𝐗 (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
            (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf 𝐭𝐥 (𝐏𝐟 ξ))
                (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
                (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 𝐥𝐨𝐓
                𝐮𝐧 𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y))
              (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗
              𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y) (𝐜𝐟 ξ) 0)
 :=
  liveAgrees_routeWalkFam X M hML p hpos TP ss rd S hwf (fun ξ => (hst ξ).typed) (fun ξ => (hst ξ).hshp)
    (fun ξ => (hst ξ).hT) (fun ξ => (hst ξ).hprobes) (fun ξ => (hst ξ).hlabels) (fun ξ => (hst ξ).hLC)
    (fun ξ => (hst ξ).hS) hdead hports hty (textLabelCode (routeTDatum X)) hrL hrd 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 𝐡𝐫₀ 𝐦𝐤𝐟 𝐓𝐦𝐟
    𝐖𝐬𝐟 𝐖𝐨𝐟 𝐃₀𝐟 e₀f psf hEf (fun ξ Y => RDX ξ Y) (routeStripL X) hfit hQw
    (fun ξ Y => decoAlg (typedDecoProgram (routeTL X) (routeEx X).letterOf 𝐭𝐥 PZ[ξ])
      (tdReading (𝐃₀𝐟 ξ Y) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (PVW[ξ, Y] h).left) PZ[ξ] 𝔞 KZ[ξ, Y]))
    (fun ξ Y => tdOracleL (routeTL X) (routeEx X).letterOf 𝐡𝐫₀ PZ[ξ] (tableOracle (codedTable (DFW[ξ]).2.2.1)
      fun m => (PVO[ξ, Y] m).left)
      (slotLiftsC (routeTL X) (routeEx X) WR[ξ] (turnCoords (routeEx X) (routeLetterCup X) WR[ξ])
        (EvenProg.outPC (routeTL X) (routeEx X) WR[ξ]) 1 CRp[ξ]))
    (fun ξ Y hY t' hlen hc' => by
      beta_reduce
      rw [← oracleTurns_tdReading_congr (routeTL X) 𝐡𝐜𝐔 (fun h => (PVW[ξ, Y] h).left) 𝔞 KZ[ξ, Y] (routeWord_hmate X)
        (routeWord_hdual X) (routeWord_hlo X) (fun l a => routeUntyped_lo X (routeTyping X) _ _ (routePerm X) l a)
        (𝐃₀𝐟 ξ Y) DS[ξ, Y] PZ[ξ]
        (startsReading_dual_route X WR[ξ] (routeLetterCup X) hpos _ CRp[ξ] Y [] (routeFamVals X))
        (routeFamD₀_startDual X p hpos ξ Y)
        (routeStarts_agree X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC hpos WR[ξ]
          (routeLetterCup X) _ _ _ (textLabelCode (routeTDatum X)) Y (routeFam_domReplay X p hpos TP ss rd S ξ Y hY).2
          (routeFamVals X)) hrd _ _ _]
      exact (compatZ_routeAt X (tabVOf := TV[ξ]) (lo := (routeEx X).letterOf) (tl := 𝐭𝐥)
        (loT := 𝐥𝐨𝐓) (hτ := routeSlotTwistR X) (pv := PVW[ξ, Y]) (D₀ := DS[ξ, Y]) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
        (κ := KZ[ξ, Y]) (st := STR[ξ]) (code := textLabelCode (routeTDatum X)) (hr := hrd)
        (inProgram := EvenProg.inPC (routeTL X) (routeEx X) WR[ξ]) (outP := EvenProg.outPC (routeTL X) (routeEx X) WR[ξ])
        (wp := routeTurnCoords X (p ξ)) (letterCup := routeLetterCup X) (couponOutL := 𝐨𝐋) (tabC := TC[ξ])
        (tabF := TF[ξ]) (ν := NU[ξ]) (pl := PL[ξ]) (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels
        (hst ξ).hLC hpos (hst ξ).hshp (hst ξ).hcups (hst ξ).hS (CR ξ).build rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl Y rfl (copySlotConj_apply_one _ _) (hZ ξ Y hY)
        (routeFam_domReplay X p hpos TP ss rd S ξ Y hY).1 (routeFam_domReplay X p hpos TP ss rd S ξ Y hY).2 t' hlen
        hc').1)
    (fun ξ Y hY hc => routeWalk_turnsAt X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
      (hst ξ).hshp (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd
      (textLabelCode (routeTDatum X)) (𝐃₀𝐟 ξ) Y (routeFamD₀_startDual X p hpos ξ Y) NU[ξ] (hW ξ Y hY)
      (rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀)
        (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := 𝐡𝐫₀)
        (code := textLabelCode (routeTDatum X)) (X := 𝐗) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔)
        (hreaders₀ := 𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ) (Tm := 𝐓𝐦𝐟 ξ)
        (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (routeStripL X) (hEf ξ) (hfit ξ)
        (fun Y => RDX ξ Y) (hQw ξ) Y hY)
      hrd _ _ 𝐨𝐋 (routeCarry X) TC[ξ] TF[ξ] 1 Y [] hc)

end Route

end SymPlGH.Record.Direct
