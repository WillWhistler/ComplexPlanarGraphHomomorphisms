module

public import SymPlGH.Even.Direct.Route.RouteFamSplitLifts
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises

/-!
# The permutations of the split values of the walks of the route at the strips

Lemma 14.37 (at a strip, the two runs of the far word), with Lemma 14.24.

At the facts of the final state of a walk of the route the turn coordinates carry the readers of the letters of the
values split by the kinds of the word nodes (`wordNodesFit_letterFit_normTurns` at `routeWalk_letterFit_route` and
`routeFam_hsplit`). At a strip the turn coordinates are the reader slots of the strip entry (`turnCoords_table_of`),
and the letters read by the entry have the permutation of its output word, the letters of the strands having the
trivial permutation and a dual letter the inverse one (`routeStrip_wordPerm`, `routeTL_strand`, `routeTL_mate_lo`).
So the letters of the split value at every strip have the permutation of the output word of the strip
(`routeFam_hperm`, by `wordNodesFit_stripPerm`): over the family of walks indexed by the inputs, the field `hperm` of
the facts of the table of turns of the support witness (`routeWitnessOpen_hperm`).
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

/-- **The letters of the split value of a walk of the route at a strip have the permutation of its output word**
(Lemma 14.37): at the facts of the final state of the walk, with the expression of the
entry expanding, the turn coordinates carry the readers of the letters of the split values
(`wordNodesFit_letterFit_normTurns`), at a strip they are the reader slots of the entry, whose letters have the
permutation of its output word (`routeStrip_wordPerm`); `wordNodesFit_stripPerm`. -/
theorem routeFam_hperm {p : MacroState} {S : KeySLP} {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hst : RouteFamStates X p S ss rd) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (TP : TablePieces LO TS)
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) CF[p, hpos, S] = some (E, ps)) :
    WordNodesFit (routeTL X) (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) (fun _ J off =>
      isStripT (routeStripL X) TLab J = true →
        wordPerm (routeTL X).σ (decoSelLetters (routeEx X).letterOf PFC[p, hpos, TP, ss, rd, S]
          (((normTurns (PFC[p, hpos, TP, ss, rd, S]).len (wordKinds (routeStripL X) TLab CF[p, hpos, S])
            (MX[p, hpos, TP, ss, rd, S]).1).lookup off).getD (.lit []))) =
          EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) J)
      1 CF[p, hpos, S] 0 := by
  have hletM := routeWalk_letterFit_route X hst.hT hst.hprobes hst.typed hst.hlabels hst.hLC hst.hcaps hst.hcups hpos
    hst.hS TP hst.hss hst.hrd (routeTL X) 1
  have hletN := wordNodesFit_letterFit_normTurns (routeTL X) (routeEx X)
    (eraseDecorated PFC[p, hpos, TP, ss, rd, S]) (MX[p, hpos, TP, ss, rd, S]).1 PFC[p, hpos, TP, ss, rd, S]
    (routeStripL X) TLab (routeLetterCup X) (routeLetterCap X) (routeRail X) (fun _ => rfl) (fun _ => rfl)
    (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a)
    (fun a => (routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K) a) CF[p, hpos, S] 1 hletM (routeFam_hsplit X hst hpos TP)
  exact wordNodesFit_stripPerm (routeTL X) (routeEx X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S])
    (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PFC[p, hpos, TP, ss, rd, S]))
    (normTurns (PFC[p, hpos, TP, ss, rd, S]).len (wordKinds (routeStripL X) TLab CF[p, hpos, S])
      (MX[p, hpos, TP, ss, rd, S]).1) PFC[p, hpos, TP, ss, rd, S] (routeStripL X) TLab
    (fun l a b E' ps' _ hE' => by
      obtain ⟨e', he', rfl⟩ := table_of_expandVars hE'
      exact turnCoords_table_of he')
    (fun l a b E' ps' hs hE' => routeStrip_wordPerm X (routeTL X) (routeTL_mate_lo X)
      (fun s => routeTL_strand X s true) (fun s => routeTL_strand X s false) _ (isStripT_table.mp hs).2 hE')
    hE 1 0 hletN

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

/-- **The letters of the split values of the walks of the route at the strips have the permutations of their output
words** (Lemma 14.37): the field `hperm` of the facts of the table of turns of the
support witness, `routeFam_hperm` at the facts of the final state of every walk, the expression of every walk
expanding to a closed expression. -/
theorem routeWitnessOpen_hperm (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)) :
    ∀ ξ, WordNodesFit (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (fun _ J off =>
      isStripT (routeStripL X) (routeTable X (routeTyping X)).transportLabel J = true →
        wordPerm (routeTL X).σ (decoSelLetters (routeEx X).letterOf (𝐏𝐟 ξ)
          (((routeFamTm X p hpos TP ss rd S ξ).lookup off).getD (.lit []))) =
          EvenProg.outPC (routeTL X) (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) J) 1 (𝐜𝐟 ξ) 0 :=
  fun ξ => routeFam_hperm X (hst ξ) hpos (TP ξ) (hEf ξ)

end Route

end SymPlGH.Record.Direct
