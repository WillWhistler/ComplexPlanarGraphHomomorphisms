module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataOf
public import SymPlGH.Even.Direct.Route.RouteFamKinds
public import SymPlGH.Even.Direct.CupCapLifts

/-!
# The split values and the lifts of the walks of the route

Lemmas 14.34 and 14.37 (decision of the split at the letter midpoint), read in the
labelled frame of Lemma 14.24.

At the facts of the final state of a walk of the route:

* the turn coordinates carry the readers of the letters of the merged values (`routeWalk_letterFit_route`) and the
  moved pieces of the origins are pure (`routeFam_hpure`), so at every word node of a split kind the merged value is a
  term along one path, its midpoint on a reference boundary at the read cups and read caps (`routeFam_hsplit`, from
  `routeSplit_route`);
* hence the turn coordinates carry the readers of the letters of the split values
  (`wordNodesFit_letterFit_normTurns`), and at every read cup and read cap the lifts of the turn coordinates run along
  the letters of the split value from the left lift of the output of the node (`routeFam_hlifts`, from
  `wordNodesFit_liftsRunAt_normTurns`).

Over a family of walks indexed by the inputs, with the facts of every final state and the expression of every walk
expanding to a closed expression, these are the conditions `htm`, `hsplit` and `hlifts` of the data of the support
witness (`routeWitnessOpen_htm`, `routeWitnessOpen_hsplit`, `routeWitnessOpen_hlifts`; the first from `routeFam_htm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.KeyRuns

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

local notation "TT" => routeTable X (routeTyping X)
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd).build
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PFC[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]
local notation "CF[" p ", " hpos ", " S "]" =>
  routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1 PHI[p, S]
local notation "MX[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
    (routeOriginTable X p hpos)

/-! ## At the final state of a walk -/

/-- **The split values of a walk of the route are aligned** (Lemmas 14.34 and 14.37, decision of the
split at the letter midpoint): at the facts of the final state of the walk, at every word node of a split kind of the
expression of the entry the merged value is a term along one path, and at every read cup and read cap its midpoint
lies on a reference boundary; `routeSplit_route` with the pure moved pieces of the origins (`routeFam_hpure`) and the
letter fit over the merged table (`routeWalk_letterFit_route`). -/
theorem routeFam_hsplit {p : MacroState} {S : KeySLP} {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hst : RouteFamStates X p S ss rd) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (TP : TablePieces LO TS) :
    WordNodesFit (routeTL X) (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S])
      (fun _ J off =>
        ((wordKinds (routeStripL X) TLab J).getD 0 0 ≠ 0 →
          PathTerm (((MX[p, hpos, TP, ss, rd, S]).1.lookup off).getD (.lit []))) ∧
        ((wordKinds (routeStripL X) TLab J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) TLab J).getD 0 0 = 2 →
          MidAligned PFC[p, hpos, TP, ss, rd, S] (((MX[p, hpos, TP, ss, rd, S]).1.lookup off).getD (.lit []))))
      1 CF[p, hpos, S] 0 :=
  routeSplit_route X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups hpos hst.hS TP hst.hss
    hst.hrd (routeTL X) 1
    (routeFam_hpure X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups hpos hst.hS TP ss rd)
    (routeWalk_letterFit_route X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups hpos hst.hS TP
      hst.hss hst.hrd (routeTL X) 1)

/-- **The lifts of the read cups and read caps of a walk of the route run along its split values**
(Lemmas 14.24 and 14.37): at the facts of the final state of the walk, with the expression of the
entry expanding, the turn
coordinates carry the readers of the letters of the values split by the kinds of the word nodes
(`wordNodesFit_letterFit_normTurns` at `routeFam_hsplit`), so at every read cup and read cap the lifts of the turn
coordinates, taken to the length of the split value, are the running lifts of its letters from the left lift of the
output of the node (`wordNodesFit_liftsRunAt_normTurns`). -/
theorem routeFam_hlifts {p : MacroState} {S : KeySLP} {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hst : RouteFamStates X p S ss rd) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (TP : TablePieces LO TS)
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) CF[p, hpos, S] = some (E, ps)) :
    WordNodesFit (routeTL X) (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) (fun ρ J off =>
      ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S])
          (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S])) ρ J).take
          (decoSelLetters (routeEx X).letterOf PFC[p, hpos, TP, ss, rd, S]
            (normAt (PFC[p, hpos, TP, ss, rd, S]).len ((wordKinds (routeStripL X) TLab CF[p, hpos, S]).getD off 0)
              (((MX[p, hpos, TP, ss, rd, S]).1.lookup off).getD (.lit [])))).length =
        runLifts (leftLift (routeTL X).σ (outLettersC (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) J) ρ)
          ((decoSelLetters (routeEx X).letterOf PFC[p, hpos, TP, ss, rd, S]
            (normAt (PFC[p, hpos, TP, ss, rd, S]).len ((wordKinds (routeStripL X) TLab CF[p, hpos, S]).getD off 0)
              (((MX[p, hpos, TP, ss, rd, S]).1.lookup off).getD (.lit [])))).map (routeTL X).σ))
      1 CF[p, hpos, S] 0 := by
  have hletM := routeWalk_letterFit_route X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups hpos
    hst.hS TP hst.hss hst.hrd (routeTL X) 1
  have hletN := wordNodesFit_letterFit_normTurns (routeTL X) (routeEx X)
    (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) (MX[p, hpos, TP, ss, rd, S]).1 PFC[p, hpos, TP, ss, rd, S]
    (routeStripL X) TLab (routeLetterCup X) (routeLetterCap X) (routeRail X) (fun _ => rfl) (fun _ => rfl)
    (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a)
    (fun a => (routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K) a) CF[p, hpos, S] 1 hletM (routeFam_hsplit X hst hpos TP)
  exact wordNodesFit_liftsRunAt_normTurns (routeTL X) (X := routeEx X)
    (ws := eraseDecorated PFC[p, hpos, TP, ss, rd, S]) (P := PFC[p, hpos, TP, ss, rd, S])
    (letterCup := routeLetterCup X) (letterCap := routeLetterCap X) (rail := routeRail X) (fun _ => rfl)
    (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) (routeTL_mate X)
    (PFC[p, hpos, TP, ss, rd, S]).len (wordKinds (routeStripL X) TLab CF[p, hpos, S]) (MX[p, hpos, TP, ss, rd, S]).1
    CF[p, hpos, S] 1 0 hE hletN

/-! ## Over the family of walks at the inputs -/

local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "CR" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)
local notation "𝐏𝐟" => routeFamPf X p hpos TP ss rd S
local notation "𝐜𝐟" => routeFamCf X p hpos S
local notation "𝐦𝐤𝐟" => routeFamMk X p
local notation "𝐬𝐭𝐚" ξ:max => routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ)
  (𝐦𝐤𝐟 ξ) (labelDefault 𝐗 (𝐏𝐟 ξ))
local notation "𝐲₀" => ([] : List (Fin (textLabelCount (routeTDatum X))))

variable (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
  (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
  (S : Input D → KeySLP)

/-- **The merged values of the walks of the route are typed** (Lemmas 14.34 and 14.37): the condition
`htm` of the data of the support witness, `routeFam_htm` at the facts of the final state of every walk, the
expression of every walk expanding to a closed expression. -/
theorem routeWitnessOpen_htm (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)) :
    ∀ ξ, TypedMergedL (routeSlotTwistR X) (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CR
      ξ).build.words
        (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated
          ((𝐏𝐟 ξ))))
          ((𝐜𝐟 ξ)) 𝐲₀))
      (routeEx X).letterOf (𝐬𝐭𝐚 ξ) ((𝐏𝐟 ξ)) (routeRail X)
      (compactTurns (CR ξ).build (PCW[p ξ, S ξ]).length)
      (fun o => ((moveOrigins PHI[p ξ, S ξ] (routeOriginTable X (p ξ) hpos)).lookup o).getD [])
      (slotLiftsC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ))))
        (EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))) 1 ((𝐜𝐟 ξ)))
      ((𝐜𝐟 ξ)) :=
  fun ξ => routeFam_htm X hpos (TP := TP ξ) (hst ξ) (hEf ξ)

/-- **The split values of the walks of the route are aligned** (Lemmas 14.34 and 14.37): the condition
`hsplit` of the data of the support witness, `routeFam_hsplit` at the facts of the final state of every walk. -/
theorem routeWitnessOpen_hsplit (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ)) :
    ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun _ J off =>
      ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 ≠ 0 →
        PathTerm ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit []))) ∧
      ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 1 ∨ (wordKinds
        (routeStripL X) (routeTable X (routeTyping X)).transportLabel J).getD 0 0 = 2 →
        2 * ((((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.take
          (midRefs ((𝐏𝐟 ξ)).len
            ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map
          fun r => ((𝐏𝐟 ξ)).len r.1).sum =
        (((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])).refs.map
          fun r => ((𝐏𝐟 ξ)).len r.1).sum)) 1 ((𝐜𝐟 ξ)) 0 :=
  fun ξ => routeFam_hsplit X (hst ξ) hpos (TP ξ)

/-- **The lifts of the read cups and read caps of the walks of the route run along their split
values** (Lemmas 14.24 and 14.37): the condition `hlifts` of the data of the support witness,
`routeFam_hlifts` at the facts of the
final state of every walk, the expression of every walk expanding to a closed expression. -/
theorem routeWitnessOpen_hlifts (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)) :
    ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) (fun ρ J off =>
      ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts (routeTL X) (routeEx X) (eraseDecorated ((𝐏𝐟 ξ)))
          (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated ((𝐏𝐟 ξ)))) ρ J).take
          (decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
            (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
              ξ))).getD off 0)
              ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).length =
        runLifts (leftLift (routeTL X).σ (outLettersC (routeEx X) (eraseDecorated ((𝐏𝐟 ξ))) J) ρ)
          ((decoSelLetters (routeEx X).letterOf ((𝐏𝐟 ξ))
            (normAt ((𝐏𝐟 ξ)).len ((wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel ((𝐜𝐟
              ξ))).getD off 0)
              ((((routeFamMerged X p hpos TP ss rd S ξ)).1.lookup off).getD (.lit [])))).map (routeTL X).σ)) 1
      ((𝐜𝐟 ξ)) 0 :=
  fun ξ => routeFam_hlifts X (hst ξ) hpos (TP ξ) (hEf ξ)

end Route

end SymPlGH.Record.Direct
