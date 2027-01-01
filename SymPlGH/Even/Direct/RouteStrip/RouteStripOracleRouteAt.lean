module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleRoute
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleAt

/-!
# The two runs of the strip values of the oracle of the walk of an entry of the route

See Lemmas 14.36 and 14.37, at the lifts of the letters
(Lemma 14.37).

At the respelled state of a typed terminal state of the route, the typed oracle of the walk of an entry over the split
merged table reads at every island strip on a nonempty node `n` the typed copy of `n` at the right lift of the strip
under the unit, and then the same copy under the unit as its dual (`CutGraph.routeStrips_stripOracle_routeAt`, from
`wordNodesFit_stripKeyOracleAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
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
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1
local notation "HRD" => fun l a => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **At every island strip of the expression of an entry of the route the two runs of the typed oracle of the walk read
the typed copy of its node at its right lift** (Lemmas 14.36 and 14.37): as `routeStrips_stripOracle_route`, the typed
oracle at every strip table on a nonempty `n` is the typed copy of `n` at the right lift of the table under the unit and
then the same copy under the unit read as its dual, each followed by the empty word. -/
theorem routeStrips_stripOracle_routeAt {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hs : routeShapes X p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) (val : ℕ → (routeTDatum X).Perms)
    (hval : val 0 = 1) :
    WordNodesFit (routeTL X) (routeEx X)
      (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun ρ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → ∃ n,
        (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
          (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []) =
            .cat (.ref n 0 true) (.ref n 0 false)) ∧
        ((compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len n ≠ 0 →
            tdOracleL (routeTL X) (routeEx X).letterOf HRD (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
              (tableOracle (normTurns (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len
                (wordKinds (routeStripL X) TL (routeExpr WF[p, hpos] PHI[p, S]))
                (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
                  (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1) val)
              (slotLiftsC (routeTL X) (routeEx X)
                (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
                (turnCoords (routeEx X) (routeLetterCup X)
                  (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
                (EvenProg.outPC (routeTL X) (routeEx X)
                  (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
                1 (routeExpr WF[p, hpos] PHI[p, S])) off =
              .cat (.cat (.ref (typedAddr n ρ) 1 true) (.lit [])) (.cat (.ref (typedAddr n ρ) 1 false) (.lit []))))
      1 (routeExpr WF[p, hpos] PHI[p, S]) 0 := by
  have hcaps : PureCapsAt (routeRail X) p := hs.pure_caps
  obtain ⟨e₀, ps₀, hE₀⟩ := routeEntry_closed_at X hT hprobes typed hlabels hLC hpos hS
    CRB[p, hpos, TP, ss, rd]
  have hpre := routeStrips_pre X (routeTL X) (routeTL_mate_lo X) (fun sh => routeTL_strand X sh true)
    (fun sh => routeTL_strand X sh false)
    (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
    (turnCoords (routeEx X) (routeLetterCup X)
      (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
    (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
    (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
      (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1 val LeafR
    (routeStripL_leaf X) (routeExpr WF[p, hpos] PHI[p, S]) hE₀ (routeTurnCoords_strips X _)
    (routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1)
    (routeWalk_nodeLifts X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd val 1 hE₀)
  have hkey := WordNodesFit.mono (fun _ _ _ h l a b hJ hsl => h l a b hJ hsl (routeStripL_ne_transportLabel X hsl))
    1 _ 0 (routeStripKey_fit_zero X hT hprobes typed hlabels hLC hcaps hcups hpos hS LO TS TP ss rd
      (routeOriginTable X p hpos) rfl (routeTL X) (routeEx X)
      (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) 1)
  exact wordNodesFit_stripKeyOracleAt (routeTL X) HRD (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeEx X)
    (routeStripL X) TL (fun _ h => routeStripL_ne_transportLabel X h) (routeTL_mate X) _ _ _ val hval _ hkey hpre

end Route

end CutGraph

end SymPlGH.Record.Direct
