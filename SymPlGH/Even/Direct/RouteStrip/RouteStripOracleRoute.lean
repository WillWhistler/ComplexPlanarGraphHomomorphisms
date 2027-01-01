module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.Route.RouteStripsRoute
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPrograms

/-!
# The strip values of the oracle of the walk of an entry of the route

See Lemmas 14.36 and 14.37, at the lifts of the letters
(Lemma 14.37).

At the respelled state of a typed terminal state of the route, the merged table of an entry reads at every island
strip one node `n` forward and then as its dual under the address `0` of the unit (`routeStripKey_fit_zero`), and the
lifts of the turn coordinates of the strip run from its right lift along the letters of the value (`routeStrips_pre`
with `routeWalk_letterFit_route` and `routeWalk_nodeLifts`). So the typed oracle of the walk over the split merged
table is there a run of the typed copy of `n` and then the reference under the unit to the typed copy of `n` at the
right lift of the strip (`CutGraph.routeStrips_stripOracle_route`, from `wordNodesFit_stripKeyOracle`), and the key of
its word table read off the tokens of the typed value is `(n, false)` (`stripKeyOfToks_otAt`). The entry of a strip
table of the route has the enlarged leg as source and `F`, the leg and `Fᵛ` as target, its letters those of `F` and
`Fᵛ` (`routeStrip_ports`); so at a word subdivision whose source is between its outer words of equal lengths, the
outer words are `F` and `Fᵛ`, the key node `n` reads `F`, and the right outer word has the letters of the port word of
`(n, true)` (`routeStrip_keyWords`).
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

/-- **The ports of a strip table of the route** (Lemma 14.37): its entry is the read gate of a far word `F` on the
enlarged leg of a strand, so its source is the enlarged leg, its target `F`, the leg and `Fᵛ`, and the letters it
reads are those of `F` and `Fᵛ`. -/
theorem routeStrip_ports {ws : WordProgram} {l : ℕ} {a b : ℕ × Bool}
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) ws (.table l a b) = some (E, ps)) (hsl : routeStripL X l = true) :
    ∃ (A : ℕ) (F : Word), portWordAt ws a = enlargedLegWord A ∧
      portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F) ∧
      Expr.readLetters E.2.2 = (F ++ WordNode.dualWord F).map (routeEx X).letterOf := by
  obtain ⟨sh, hk⟩ := routeStripL_sl X l hsl
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  have he' : (routeTableSide X).table l (portWordAt ws a) (portWordAt ws b) = some e := he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he'
  obtain ⟨F, hv, hr⟩ := coreAt_sl_letters (L := (routeLetters X).K) _ he'
  have hu := coreAt_sl_leg (L := (routeLetters X).K) _ he'
  exact ⟨_, F, hu, hv.trans (by rw [hu]), hr⟩

end Route

end CutGraph

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH.Record.Direct (typedAddr)

end SymPlGH.Evaluation.Odd.Record.EvenProg
