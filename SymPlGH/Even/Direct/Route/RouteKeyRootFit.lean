module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleRoute
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeysOne
public import SymPlGH.Even.Direct.Route.RouteBlocksAligned
public import SymPlGH.Even.Direct.LetterFitStripPerms
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLeftKeyLift

/-!
# The keys of the strip tables of an entry of the route at the root of its expression

See Lemmas 14.36 and 14.37 (at a word subdivision), read at the lifts of the letters.

At the respelled state of a typed terminal state of the route, at every strip table of the expression of an entry
other than the transports, the merged table lists one node `n` of the compact program read forward and then as its
dual under the address `0` (`routeStripKey_fit_zero_lt`); the strip entry reads on the enlarged leg of its strand
(`coreAt_sl_leg`), whose letters have the trivial permutation at the lifts (`routeTL_strand`), its target is `F`, the
leg and `Fᵛ` (`routeStrip_ports`), and `n` reads the letters of `F` (`keyWords_of_letters` at the letter fit
`routeWalk_letterFit_route`): `routeKeyRoot_fit`.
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

/-- **A strip entry of the route reads on the enlarged leg of its strand, of trivial permutation**
(Lemmas 14.24 and 14.37): its source is the enlarged leg, whose letters the lifts fix, its target
`F`, the leg and `Fᵛ`, and its
letters those of `F` and `Fᵛ`. -/
theorem routeStrip_portsLeg {ws : WordProgram} {l : ℕ} {a b : ℕ × Bool}
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) ws (.table l a b) = some (E, ps)) (hsl : routeStripL X l = true) :
    ∃ (A : ℕ) (F : Word), portWordAt ws a = enlargedLegWord A ∧
      wordPerm (routeTL X).σ ((enlargedLegWord A).map (routeEx X).letterOf) = 1 ∧
      portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F) ∧
      Expr.readLetters E.2.2 = (F ++ WordNode.dualWord F).map (routeEx X).letterOf := by
  obtain ⟨sh, hk⟩ := routeStripL_sl X l hsl
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  have he' : (routeTableSide X).table l (portWordAt ws a) (portWordAt ws b) = some e := he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he'
  obtain ⟨F, hv, hr⟩ := coreAt_sl_letters (L := (routeLetters X).K) _ he'
  have hu := coreAt_sl_leg (L := (routeLetters X).K) _ he'
  exact ⟨_, F, hu, wordPerm_enlargedLegWord (T := routeTL X) (X := routeEx X) _ (routeTL_strand X sh true)
    (routeTL_strand X sh false), hv.trans (by rw [hu]), hr⟩

/-- **The keys of the strip tables of an entry of the route at the root of its expression** (Lemmas 14.36 and 14.37 Kind
S; Lemma 14.37): at every strip table other than the transports the merged table lists one node
`n` of the compact program read forward and then as its dual, the strip entry has the enlarged leg of trivial
permutation as source and `F`, the leg and `Fᵛ` as target, and `n` reads the letters of `F`. -/
theorem routeKeyRoot_fit {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    WordNodesFit (routeTL X) (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → l ≠ TL →
        ∃ n, ((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
          (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []) =
            .cat (.ref n 0 true) (.ref n 0 false) ∧
          (n < (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).length ∧ ∃ (A : ℕ) (F : Word),
            portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) a = enlargedLegWord A ∧
            wordPerm (routeTL X).σ ((enlargedLegWord A).map (routeEx X).letterOf) = 1 ∧
            portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) b =
              F ++ (enlargedLegWord A ++ WordNode.dualWord F) ∧
            (((compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).word n).map Prod.fst).map (routeEx X).letterOf =
              F.map (routeEx X).letterOf))
      ρ (routeExpr WF[p, hpos] PHI[p, S]) 0 := by
  obtain ⟨e₀, ps₀, hE₀⟩ := routeEntry_closed_at X hT hprobes typed hlabels hLC hpos hS
    CRB[p, hpos, TP, ss, rd]
  have hkey := routeStripKey_fit_zero_lt X hT hprobes typed hlabels hLC hcaps hcups hpos hS LO TS TP ss rd
    (routeOriginTable X p hpos) rfl (routeTL X) (routeEx X)
    (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) ρ
  have hlet := routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) ρ
  have hexp := wordNodesFit_expands (T := routeTL X) (X := routeEx X)
    (ws := eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) _ ρ 0 hE₀
  have h3 := WordNodesFit.and ρ _ 0 (WordNodesFit.and ρ _ 0 hkey hlet) hexp
  refine WordNodesFit.mono (fun _ J off h l a b hJ hsl htl => ?_) ρ _ 0 h3
  obtain ⟨⟨h1, h2⟩, ⟨E, ps, hE⟩⟩ := h
  subst hJ
  obtain ⟨n, hlk, hlt, -⟩ := h1 l a b rfl hsl htl
  obtain ⟨A, F, ha, hleg, hb, hr⟩ := routeStrip_portsLeg X hE hsl
  have hl := (decoSelLetters_of_nodeLetterFit (routeEx X)
    (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) _ _ _ h2 hE
    (routeTurnCoords_table X _ hE)).trans hr
  rw [hlk] at hl
  obtain ⟨k1, -⟩ := keyWords_of_letters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) n
    (0 : ℕ) hl
  exact ⟨n, hlk, hlt, A, F, ha, hleg, hb, k1⟩

end Route

end CutGraph

end SymPlGH.Record.Direct
