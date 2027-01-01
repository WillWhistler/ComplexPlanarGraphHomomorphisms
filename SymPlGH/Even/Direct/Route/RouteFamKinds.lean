module

public import SymPlGH.Even.Direct.Route.RouteNormKinds
public import SymPlGH.Even.Direct.Route.RouteSplitAligned
public import SymPlGH.Even.Direct.Route.RouteLeafRefs
public import SymPlGH.Even.Direct.Route.RouteLiftPremises

/-!
# The kinds of the turn coordinates of the walks of the route

Lemmas 14.34 and 14.37 (Lemma 14.24), at the merged
table of an entry of the route split by the kinds of the word nodes of its expression.

The turn coordinates carry the readers of the letters of the merged values (`routeWalk_letterFit_route`), whose split
values are along one path with aligned midpoints (`routeSplit_route`), so they carry those of the split values
(`wordNodesFit_letterFit_normTurns`). The values at the island leaves have references of at most one letter
(`routeLeafRefs`), kept by the split since the leaves are no strips (`routeLeaf_stripL`), so the lifts of every word
node run along the letters of its split value (`routeNodeLifts_atRoute`), and the kinds of the turn coordinates fit the
typed letters (`routeFam_hkind`, from `kindsFitC_of_nodeLifts`): the hypothesis `hfit` of `rwTurnValues`. The moved
pieces of the origins are pure (`routeFam_hpure`).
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

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd).build

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "CF[" p ", " hpos ", " S "]" =>
  routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1 PHI[p, S]

set_option quotPrecheck false in
local notation "MX[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
    (routeOriginTable X p hpos)

/-- **The moved pieces of the origins of the route are pure** (Lemma 14.37): every piece of an origin is pure over
the decorated replay (`routePieces_pure`) and its node is moved to a node of the compressed program with the same word
(`routePhiOfW_origins`, the pieces reading ports and recipe words, `keyPieces_live`). -/
theorem routeFam_hpure {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) :
    ∀ o ∈ moveOrigins PHI[p, S] (routeOriginTable X p hpos), ∀ x ∈ o.2,
      PiecePure (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X) x := by
  intro o ho x hx
  unfold moveOrigins at ho
  obtain ⟨⟨k, ps⟩, hk, rfl⟩ := List.mem_map.mp ho
  have hx' : x ∈ ps.map (movePiece (phiOf PHI[p, S])) := hx
  obtain ⟨t, -, ht'⟩ := List.mem_map.mp hk
  cases ht'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx'
  rcases q with a | ⟨w, b, s, e, y⟩
  · trivial
  · have horig : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈
        (([(0, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p) t.2)] : List (ℕ × List (KeyPiece (routeRd X)))).lookup off).getD [] →
        (∃ e', w = (routeDeco X p).addrOf (respellState p) e') ∨ ∃ t, w = (routeDeco X p).raOf (respellState p) t :=
      fun off w b s e y h => by
        rcases keyPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p) [(0, t.2)] off h with ⟨_, _, e', _, rfl⟩ | ⟨_, _, _, t', _, rfl⟩
        · exact Or.inl ⟨e'.1, rfl⟩
        · exact Or.inr ⟨t', rfl⟩
    obtain ⟨hlt, hw⟩ := routePhiOfW_origins X hT hprobes typed hlabels hLC hS _ horig 0 w b s e y
      (by simpa using hq)
    have hpq := (routePieces_pure X hT hprobes typed hlabels hcaps hcups hpos).1 t.2 _ hq
    refine PiecePure.moved ?_ hpq
    rw [compactProg, DecoProgram.word_append _ _ hlt]
    exact hw

/-- **The kinds of the turn coordinates of the walk of an entry of the route fit the typed letters**
(Lemmas 14.24, 14.34 and 14.37; the hypothesis `hfit` of `rwTurnValues` at the merged table
split by the kinds of the word nodes): at the respelled terminal state, under the hypotheses of `routeDeco_laws` with
pure caps and cups off the rails, the turn coordinates carry the readers of the letters of the
split values, the lifts of every word node run along them, and the values at the leaves have references of at most one
letter. -/
theorem routeFam_hkind {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
    (hreaders₀ : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a)
    (hdual : ∀ x l, tl (dualLetter x) ((routeTL X).σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = (routeTL X).lo l ((routeEx X).letterOf x))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (CF[p, hpos, S]) = some (E, ps)) :
    KindsFitC (routeTL X) (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
      tl loT hreaders₀
      (normTurns (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (wordKinds (routeStripL X) TLab (CF[p, hpos, S]))
        (MX[p, hpos, TP, ss, rd, S]).1)
      (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) 1 (CF[p, hpos, S]) 0 := by
  have hletM := routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1
  have hsplit := routeSplit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1
    (routeFam_hpure X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP ss rd) hletM
  have hletN := wordNodesFit_letterFit_normTurns (routeTL X) (routeEx X)
    (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (MX[p, hpos, TP, ss, rd, S]).1
    (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeStripL X) TLab (routeLetterCup X) (routeLetterCap X)
    (routeRail X) (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a)
    (fun a => readSlots_letterCapOf _ _ a)
    (fun a => (routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K) a) (CF[p, hpos, S]) 1 hletM hsplit
  have hone := wordNodesFit_leafRefs_normTurns (routeTL X) (routeEx X)
    (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (MX[p, hpos, TP, ss, rd, S]).1
    (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) LeafR (routeStripL X) TLab (routeLeaf_stripL X) (CF[p, hpos, S]) 1
    (routeLeafRefs X hT hprobes typed hlabels hLC hpos (S := S) TP ss rd (routeTL X) 1)
  exact kindsFitC_of_nodeLifts (routeTL X) (routeEx X)
    (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
    (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
    _ (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (fun _ => 1) LeafR tl loT hreaders₀ (routeTL_mate X) hdual
    hlo (CF[p, hpos, S]) 1 hE hletN hone
    (routeNodeLifts_atRoute X _ _ _ (fun _ => 1) (CF[p, hpos, S]) 1 0 hE hletN hone)

end Route

end SymPlGH.Record.Direct
