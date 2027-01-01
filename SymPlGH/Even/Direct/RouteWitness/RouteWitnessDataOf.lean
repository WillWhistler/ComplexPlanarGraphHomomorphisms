module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Even.Direct.Route.RouteFamValues
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields

/-!
# The facts of the datum and of the walks of the route for the data of the support witness

See Lemmas 14.36 and 14.37, read in the labelled frame of Lemmas 13.19, 13.25, 13.27 and 14.37.

* The typed datum of the route has a slot (`routeTD_slotWidth_pos`): the readers of its untyped letters are positive
  and its names are not empty.
* The merged values of a walk of the route at the facts of its final state are typed at the lifts of the turn
  coordinates (`routeFam_htm`): `routeFam_typedMerged_full` at the slot twists, the duals, the datum letters and the
  sorts of the typed letters of the route (`routeSlotTwistR`, `routeWord_hdual`, `routeWord_hlo`, `routeWord_hsd`),
  the expression of the walk expanding to a closed expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The datum of the typed names -/

/-- **The typed datum of the route has a slot**: the first untyped letter has a reader, which is a slot of its typed
letter. -/
theorem routeTD_slotWidth_pos (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))) :
    0 < (routeTDatum X).slotWidth := by
  have ha : 0 < 2 * (routeKeyData X (routeTyping X)).names.length := by
    have := routeNames_pos X (routeTyping X)
    omega
  have h := routeReaders_pos X M ⟨0, ha⟩
  exact lt_of_lt_of_le (h.trans_eq (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) 1 ⟨0, ha⟩).symm) ((routeTDatum X).slots_le_slotWidth _)

/-! ## The merged values of the walks -/

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "CRT[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1
local notation "PF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]
local notation "WSF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "𝐲₀" => ([] : List (Fin (textLabelCount (routeTDatum X))))
local notation "PV[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRT[p, hpos, TP, ss, rd]).build.words
    (liftLeaf TLr (textLabelCode (routeTDatum X)) (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
      (routeExpr WF[p, hpos] PHI[p, S]) 𝐲₀)

/-- **The merged values of a walk of the route are typed at the lifts of the turn coordinates**
(Lemma 14.37): `routeFam_typedMerged_full` at the facts of the final state of the walk, at the slot twists of the
route, the duals, the datum letters and the sorts of its typed letters, the expression of the walk expanding to a
closed expression. -/
theorem routeFam_htm {p : MacroState} (hpos : ∀ a, 0 < (routeRd X).readerCount a) {TP : TablePieces LO TS}
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)} {S : KeySLP} (hst : RouteFamStates X p S ss rd)
    {e₀ : OExpr (routeRd X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) =
      some (⟨[], [], e₀⟩, ps)) :
    TypedMergedL (routeSlotTwistR X) PV[p, hpos, TP, ss, rd, S] (routeEx X).letterOf
      (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
        (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
      PF[p, hpos, TP, ss, rd, S] (routeRail X) (compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length)
      (fun o => ((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup o).getD [])
      (slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
        (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
        (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1 (routeExpr WF[p, hpos] PHI[p, S]))
      (routeExpr WF[p, hpos] PHI[p, S]) :=
  (routeFam_typedMerged_full X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hshp hst.hcaps hst.hcups hpos
    hst.hS TP hst.hss hst.hrd (routeSlotTwistR X) (routeWord_hdual X) (routeWord_hlo X) (routeWord_hsd X)
    (textLabelCode (routeTDatum X)) 𝐲₀ hE).1

end Route

end SymPlGH.Record.Direct
