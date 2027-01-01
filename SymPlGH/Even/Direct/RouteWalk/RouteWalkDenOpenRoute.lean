module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDenTyped
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurnsAt
public import SymPlGH.Even.Direct.Route.RouteFamData
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData

/-!
# The open premises of the turn tuple of the walk of an entry of the route, at the route

See Lemmas 14.36 and 14.37, at the typed datum of Lemmas 13.25 and 14.37.

Every premise of `routeWalk_turnsAt` bundled in `RouteWalkDenOpen` holds at the walk of an entry of the route, at
every input of the family (`routeWalkDenOpen_route`, `routeFam_hW`): the lifts along the stretches of the pieces
(`routeWalk_hrunKeys`), the typing of the split merged values (`routeWalk_htyKeys`), the split merged values along one
path (`routeWalk_hpNKeys`), the lifts along their letters off the island leaves (`routeWalk_hrunNodes`) and inside
their references at the island leaves (`routeWalk_hleafNodes`), the same lifts at the keys with a rail
(`routeWalk_hliftsKeys`), the aligned midpoints and the lifts along the merged values at the read caps
(`routeWalk_hmidCaps`, `routeWalk_hrunCaps`); the table of the replay reads the values of the instrumented elimination
at the leaves of the replay with the frames at any twists (`codedTable_spec`, `nodeO_routeFinal_frames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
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

local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐋" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "𝐆" => (𝐓).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
local notation "TT" => routeTable X (routeTyping X)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "FK" =>
  finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "DFW" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "OT" => (FK).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p)
  hpos TLab CO (routeRail X) (respellState p) t.2)
local notation "CRB" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd).build
local notation "PZ" => (routeDeco X p).prog (respellState p)
local notation "PCW" => compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PF" => compactProg CRB PCW
local notation "CF" => routeExpr (DFW).1 PHI
local notation "CR" => compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
  (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)
local notation "KD" => wordKinds (routeStripL X) TLab CF
local notation "LW" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) CF Y
local notation "LR" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) ((routeDeco X p).words (respellState p))) CR Y
local notation "PVW" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRB).words LW
local notation "WPW" => turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF)
local notation "LIW" =>
  slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) WPW (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF
local notation "ORG" => fun o => ((OT).lookup o).getD []
local notation "RV" => fun k => ((Tm.lookup k).getD (.lit [])).map pvO
local notation "MO" k:max => normAt (compactProg CRB PZ).len ((KD).getD k 0)
  (mergedOracle (compactProg CRB PZ) PVW (routeRail X) ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length))
    ORG k)
local notation "MM" k:max => mergedOracle (compactProg CRB PZ) PVW (routeRail X)
  ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length)) ORG k
local notation "TAU" k:max => (((CRB).turns.lookup k).getD (.lit []))

local notation "𝐋𝐑𝐆" => tdLeaf 𝐋 (routeSlotTwistR X) code (EvenProg.outPC 𝐋 (routeEx X)
  ((routeDeco X p).words (respellState p))) CR Y
local notation "𝐓𝐦𝐑" => codedTable (DFW).2.2.1
local notation "𝐩𝐯𝐎" => codedValue (DFW).2.2.1 𝐋𝐑𝐆 (tdFrames 𝐋 (routeSlotTwistR X) ν)

/-- **The open premises of the turn tuple of the walk of an entry of the route hold at the route**
(Lemmas 13.25, 14.36 and 14.37), at the expression of the entry with an expansion: the theorems
establishing the fields of `RouteWalkDenOpen`,
the table of the replay read through the coded oracle table of the instrumented compiled expression at the leaves of the
replay and at the frames at the twists `ν` (`codedTable_spec`, the table being frame-free by
`nodeO_routeFinal_frames`). -/
theorem routeWalkDenOpen_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C)) {E : Σ u v, OExpr (routeRd X).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) :
    RouteWalkDenOpen X p hpos TP ss rd S code Y ν := by
  have hTmD : ∀ k, ((𝐓𝐦𝐑.lookup k).getD (.lit [])).map 𝐩𝐯𝐎 =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1) :=
    fun k => (codedTable_spec (DFW) 𝐋𝐑𝐆 (tdFrames 𝐋 (routeSlotTwistR X) ν) k).trans
      (nodeO_routeFinal_frames X hT hprobes typed hlabels hLC hpos TLab CO 𝐋𝐑𝐆 _ (fun _ => 1) k)
  exact ⟨routeWalk_hrunKeys X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hE,
    routeWalk_htyKeys X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd code Y hE,
    routeWalk_hpNKeys X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code Y hE,
    routeWalk_hrunNodes X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code Y hE,
    routeWalk_hleafNodes X hT hprobes typed hlabels hLC hpos TP ss rd code Y 𝐓𝐦𝐑 𝐩𝐯𝐎 hTmD,
    routeWalk_hliftsKeys X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code Y hE 𝐓𝐦𝐑 𝐩𝐯𝐎 hTmD,
    routeWalk_hmidCaps X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd,
    routeWalk_hrunCaps X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code Y hE⟩

/-- **The open premises of the turn tuple of the walk of the route hold at every input of the family** (the binder
`hW` of `routeFam_hliveA`): `routeWalkDenOpen_route` at the states of the inputs, at the expansion of the expression of
every input (`hEf`), at the twists of the decorations of the replay. -/
theorem routeFam_hW (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
    (S : Input D → KeySLP) (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (e₀f : Input D → OExpr (routeRd X).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars (routeEx X) (eraseDecorated (routeFamPf X p hpos TP ss rd S ξ))
      (routeFamCf X p hpos S ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)) :
    ∀ ξ (Y : List (Fin (textLabelCount (routeTDatum X)))), RouteWalkDenOpen X (p ξ) hpos (TP ξ) (ss ξ) (rd ξ) (S ξ)
      (textLabelCode (routeTDatum X)) Y (routeDecoTwist X (routeTL X) hpos (p ξ)) :=
  fun ξ Y => routeWalkDenOpen_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hshp (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd
    (textLabelCode (routeTDatum X)) Y (routeDecoTwist X (routeTL X) hpos (p ξ)) (hEf ξ)

end Route

end SymPlGH.Record.Direct
