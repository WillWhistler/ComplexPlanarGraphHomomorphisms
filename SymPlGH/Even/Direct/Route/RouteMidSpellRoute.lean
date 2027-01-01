module

public import SymPlGH.Even.Direct.Route.RouteSplitAligned
public import SymPlGH.Even.Direct.Route.RoutePiecesPure
public import SymPlGH.Even.Direct.Route.RouteFamKinds

/-!
# The midpoint keys of the merged values of an entry of the route spell the port words

Lemmas 14.36 and 14.37 (decision of the split at the letter midpoint), at the merged table of
an entry of the route.

At every read cup of the expression of an entry of the route the keys of the merged value at its midpoint spell the
port word of the cup, and at every read cap off the rails likewise (`routeMidSpell_route`, with the split condition of
`routeSplit_route`): the pieces of a value with a rail are the two whole readings of the port word
(`cupRail_origins`, `capRail_origins`, `segWord_cupMidKeys_merged_pair`), a value without a rail is the compact value,
whose keys spell the port word (`cupMidSpell`, `capMidSpell_free`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph

/-! ## The shapes of the split values from the spelling of their midpoint keys -/

section Spell

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H}

/-- **The split values of a table have the shapes of the oracle values at every word node** (Section 14; `ShapeAt` at
the table split by the kinds of the word nodes): at a read cup, and at a read cap accepted by `capOK`, the split value
is a cup or cap list spelling the port word when the keys of the value at its midpoint spell it (`cupNorm_shape`,
`capNorm_shape`); the lifts at the read cups and caps and the input values at the transports are given. -/
theorem wordNodesFit_shapeAt_of_spell (tl : Letter → H → Letter) (X : CompressedExpansion R₀.signature)
    (trLabel : ℕ) (stripL : ℕ → Bool) (wp : CExpr R₀.signature → List ℕ) (P : DecoProgram)
    (Tm₀ : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (capOK : ℕ × Bool → Prop)
    (Ir : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature)
    (hspell : WordNodesFit T X (eraseDecorated P) (fun _ J off =>
      (∀ q, J = .cup q → segWord P (cupMidKeys P.len ((Tm₀.lookup off).getD (.lit []))) =
        portWordAt (eraseDecorated P) q) ∧
      (∀ q, J = .cap q → capOK q → segWord P (capMidKeys P.len ((Tm₀.lookup off).getD (.lit []))) =
        portWordAt (eraseDecorated P) q)) 1 c 0)
    (hlifts : WordNodesFit T X (eraseDecorated P) (fun ρ J off => ∀ q, J = .cup q ∨ (J = .cap q ∧ capOK q) →
      (nodeSlotLifts T X (eraseDecorated P) wp ρ J).take
          (decoSelLetters X.letterOf P (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm₀) val
            off)).length =
        runLifts (leftLift T.σ (outLettersC X (eraseDecorated P) J) ρ)
          ((decoSelLetters X.letterOf P (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm₀) val
            off)).map T.σ)) 1 c 0)
    (htr : WordNodesFit T X (eraseDecorated P) (fun ρ J off => ∀ l s t, J = .table l s t → l = trLabel →
      ∃ i g fb, Ir off = .ref i g fb ∧
        pw (eraseDecorated (typedDecoProgram T X.letterOf tl P)) i (!fb) =
          typedWordAt T X.letterOf tl (portWordAt (eraseDecorated P) s)
            (leftLift T.σ ((portWordAt (eraseDecorated P) s).map X.letterOf) ρ)) 1 c 0) :
    WordNodesFit T X (eraseDecorated P)
      (ShapeAt (T := T) X tl P wp trLabel capOK (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm₀) val)
        Ir) 1 c 0 := by
  have hkind := wordNodesFit_kinds_self stripL trLabel T X (eraseDecorated P) 1 c
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hspell hkind) (WordNodesFit.and 1 c 0 hlifts htr))
  obtain ⟨⟨⟨hu, hk⟩, hkd⟩, hl, ht⟩ := h
  dsimp only [ShapeAt]
  refine ⟨fun q hq => ?_, fun q hq hok => ?_, hl, ht⟩
  · subst hq
    unfold tableOracle
    rw [getD_lookup_normTurns, show (wordKinds stripL trLabel c).getD off 0 = 1 from hkd]
    exact cupNorm_shape _ val _ _ (hu q rfl)
  · subst hq
    unfold tableOracle
    rw [getD_lookup_normTurns, show (wordKinds stripL trLabel c).getD off 0 = 2 from hkd]
    exact capNorm_shape _ val _ _ (hk q rfl hok)

/-- **The lifts of the turn coordinates of the read cups and caps along the letters of the split values**
(the lifts clause of `ShapeAt`): the split values keep the letters of the values at the read cups, and at the read
caps accepted by `capOK`, and the lifts of the turn coordinates of every other word node than an island leaf run from
the left lift along the letters of its value (`RouteNodeLifts`). -/
theorem wordNodesFit_liftsAt_of_nodeLifts (X : CompressedExpansion R₀.signature) (trLabel : ℕ) (stripL : ℕ → Bool)
    (wp : CExpr R₀.signature → List ℕ) (P : DecoProgram) (Tm₀ : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms)
    (isLeaf : ℕ → Bool) (capOK : ℕ × Bool → Prop) (c : CExpr R₀.signature)
    (hnl : WordNodesFit T X (eraseDecorated P) (RouteNodeLifts T X (eraseDecorated P) wp P Tm₀ val isLeaf) 1 c 0)
    (hlet : WordNodesFit T X (eraseDecorated P) (fun _ J off =>
      (∀ q, J = .cup q → decoSelLetters X.letterOf P (cupNorm P.len ((Tm₀.lookup off).getD (.lit []))) =
        decoSelLetters X.letterOf P ((Tm₀.lookup off).getD (.lit []))) ∧
      (∀ q, J = .cap q → capOK q → decoSelLetters X.letterOf P (capNorm P.len ((Tm₀.lookup off).getD (.lit []))) =
        decoSelLetters X.letterOf P ((Tm₀.lookup off).getD (.lit [])))) 1 c 0) :
    WordNodesFit T X (eraseDecorated P) (fun ρ J off => ∀ q, J = .cup q ∨ (J = .cap q ∧ capOK q) →
      (nodeSlotLifts T X (eraseDecorated P) wp ρ J).take
          (decoSelLetters X.letterOf P (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm₀) val
            off)).length =
        runLifts (leftLift T.σ (outLettersC X (eraseDecorated P) J) ρ)
          ((decoSelLetters X.letterOf P (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm₀) val
            off)).map T.σ)) 1 c 0 := by
  have hkind := wordNodesFit_kinds_self stripL trLabel T X (eraseDecorated P) 1 c
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hnl hlet) hkind)
  obtain ⟨⟨hn, hcu, hca⟩, hkd⟩ := h
  intro q hq
  rcases hq with rfl | ⟨rfl, hok⟩
  · unfold tableOracle
    rw [getD_lookup_normTurns, show (wordKinds stripL trLabel c).getD off 0 = 1 from hkd, decoSelLetters_map,
      normAt_cup, hcu q rfl]
    exact hn.2 rfl
  · unfold tableOracle
    rw [getD_lookup_normTurns, show (wordKinds stripL trLabel c).getD off 0 = 2 from hkd, decoSelLetters_map,
      normAt_cap, hca q rfl hok]
    exact hn.2 rfl

end Spell

section Route

open SymPlGH.Record.Direct.KeyRuns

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
local notation "FKT[" p ", " hpos "]" =>
  finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

set_option quotPrecheck false in
local notation "OPC[" p ", " hpos "]" =>
  originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

/-- **The moved pieces of the origins of the keys of an entry of the route are pure** (Lemmas 14.36 and 14.37):
every piece of an origin is pure in the decorated replay (`routePieces_pure`), and is moved to a node of the compact
program with the same word (`routePhiOfW_origins`, its node a live address: `originPieces_live`). The hypothesis
`hpure` of `routeSplit_route` and `routeMidSpell_route`. -/
alias routeMovedPieces_pure := SymPlGH.Record.Direct.routeFam_hpure

set_option maxHeartbeats 600000 in
/-- **The midpoint keys of the merged values of an entry of the route spell the port words** (Lemmas 14.36 and 14.37):
at the respelled terminal state, under the hypotheses of `routeSplit_route`, at every word node of the expression of
an entry the split condition holds (as in `routeSplit_route`), at every read cup the keys of the merged value at its
midpoint spell the port word of the cup, and at every read cap off the rails likewise.-/
theorem routeMidSpell_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H) (ρ : H)
    (hpure : ∀ o ∈ moveOrigins PHI[p, S] (routeOriginTable X p hpos), ∀ x ∈ o.2,
      PiecePure (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X) x)
    (hlet : WordNodesFit Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off => NodeLetterFit (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
        (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1
        (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) J off) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)).1 PHI[p, S]) 0) :
    WordNodesFit Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off =>
        (((wordKinds (routeStripL X) TLab J).getD 0 0 ≠ 0 → PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd]
          PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
            off).getD (.lit []))) ∧
        ((wordKinds (routeStripL X) TLab J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) TLab J).getD 0 0 = 2 →
          MidAligned (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p, hpos, TP, ss, rd]
            PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
              off).getD (.lit [])))) ∧
        (∀ q, J = .cup q → segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (cupMidKeys (compactProg CRB[p,
          hpos, TP, ss, rd] PCW[p, S]).len
          (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
            hpos, TP, ss, rd] PCW[p, S])) q) ∧
        (∀ q, J = .cap q → railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
          PCW[p, S])) q) = false →
          segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capMidKeys (compactProg CRB[p, hpos, TP, ss, rd]
            PCW[p, S]).len
            (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
            hpos, TP, ss, rd] PCW[p, S])) q) ∧
        (∀ q, J = .cup q → decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
          (cupNorm (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len
          (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
            (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) =
            decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p,
              hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
            (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) ∧
        (∀ q, J = .cap q → railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
          PCW[p, S])) q) = false →
          decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capNorm (compactProg
            CRB[p, hpos, TP, ss, rd] PCW[p, S]).len
            (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
            (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) =
            decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p,
              hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
            (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])))) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)).1 PHI[p, S]) 0 := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hE := partnersClosed_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false :=
    fun v hv l hl => (routeDeco_couponNodes X hT hprobes typed v hv l hl).1
  have hbase := build_words_zero (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
    (routeRail X) LO TS (respellState p) TP ss rd)
  have hrailD : ∀ a, routeRail X (dualLetter a) = routeRail X a := hSF.rails.dual
  have hfits : ∀ off, ∀ x ∈ ((routeOriginTable X p hpos).lookup off).getD [],
      PieceFits ((routeDeco X p).prog (respellState p)) x := by
    intro off x hx
    rw [lookup_map_snd] at hx
    cases ho : (FKT[p, hpos].2.2.1.lookup off) with
    | none => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | some o =>
        rw [ho] at hx
        exact originPieces_fits (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
          (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr o x hx
  have hmv := routePhiOfW_origins X hT hprobes typed hlabels hLC hS (routeOriginTable X p hpos)
    fun off w b s e y h => by
    rcases keyPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p) _ off h with ⟨_, _, e', _, rfl⟩ | ⟨_, _, _, t, _, rfl⟩
    · exact Or.inl ⟨e'.1, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  have hlook : ∀ off, ((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD [] =
      (((routeOriginTable X p hpos).lookup off).getD []).map (movePiece (phiOf PHI[p, S])) := by
    intro off
    rw [moveOrigins, lookup_map_snd]
    cases (routeOriginTable X p hpos).lookup off <;> rfl
  have hcut : ∀ off, ((routeOriginTable X p hpos).lookup off).getD [] =
      ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] := by
    intro off
    rw [lookup_map_snd]
  have hany : ∀ off, (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) =
      (((routeOriginTable X p hpos).lookup off).getD []).any
        (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] ((routeDeco X p).prog (respellState p))) (routeRail X)) :=
          by
    intro off
    rw [hlook off]
    have h : ∀ l : List (KeyPiece (routeRd X)), (∀ x ∈ l, x ∈ ((routeOriginTable X p hpos).lookup off).getD []) →
        (l.map (movePiece (phiOf PHI[p, S]))).any
          (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) =
        l.any (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] ((routeDeco X p).prog (respellState p)))
          (routeRail X)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
          intro hl
          have hx := hl x List.mem_cons_self
          simp only [List.map_cons, List.any_cons]
          rw [pieceHasRail_movePiece (routeRail X) (phiOf PHI[p, S]) x (fun w b s e i hxe => by
              subst hxe
              obtain ⟨hlt, hw⟩ := hmv off w b s e i hx
              rw [compactProg, DecoProgram.word_append _ _ hlt]
              exact hw),
            pieceHasRail_compactProg _ _ (routeRail X) (hfits off x hx),
            ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    exact h _ fun _ hx => hx
  have hpureE : ∀ off, ∀ x ∈ ((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD [],
      PiecePure (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X) x := by
    intro off x hx
    cases hl : (moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off with
    | none => rw [hl] at hx; exact absurd hx List.not_mem_nil
    | some v =>
        rw [hl] at hx
        exact hpure (off, v) (mem_of_lookup_key hl) x hx
  have hA := addrsIn_decoFinalW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
    (routeEx X) TT hpos TLab CO (routeRail X) (routeTableSide_listOneNode X)
  have hPhi := fun a ha => routePhiOfW_ports X hT hprobes typed hlabels hLC hS a ha
  refine wordNodesFit_of_wordNodeAt Tl (routeEx X) _ (fun J off =>
    (((wordKinds (routeStripL X) TLab J).getD 0 0 ≠ 0 → PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd]
      PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
        off).getD (.lit []))) ∧
    ((wordKinds (routeStripL X) TLab J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) TLab J).getD 0 0 = 2 →
      MidAligned (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p, hpos, TP, ss, rd]
        PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
          off).getD (.lit [])))) ∧
    (∀ q, J = .cup q → segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (cupMidKeys (compactProg CRB[p,
      hpos, TP, ss, rd] PCW[p, S]).len
      (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
      (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
        hpos, TP, ss, rd] PCW[p, S])) q) ∧
    (∀ q, J = .cap q → railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
      PCW[p, S])) q) = false →
      segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capMidKeys (compactProg CRB[p, hpos, TP, ss, rd]
        PCW[p, S]).len
        (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
      (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
        hpos, TP, ss, rd] PCW[p, S])) q) ∧
    (∀ q, J = .cup q → decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
      (cupNorm (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len
      (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
        (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) =
        decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p,
          hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
        (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) ∧
    (∀ q, J = .cap q → railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
      PCW[p, S])) q) = false →
      decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capNorm (compactProg
        CRB[p, hpos, TP, ss, rd] PCW[p, S]).len
        (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
        (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) =
        decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p,
          hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
        (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])))) _ ρ 0 fun
              off J hJ => ?_
  rw [Nat.zero_add]
  have hletN := wordNodeAt_of_wordNodesFit Tl (routeEx X) _ _ _ ρ 0 hlet off J hJ
  rw [Nat.zero_add] at hletN
  unfold routeExpr at hJ
  obtain ⟨J₀, hJ₀, rfl⟩ := wordNodeAt_mapAddr _ _ off J hJ
  have hJk : WordNodeAt FKT[p, hpos].1 off J₀ := by
    rw [← finalExpr_route X hT hprobes typed hlabels hLC hpos]
    exact hJ₀
  cases J₀ with
  | table l s t =>
      refine ⟨⟨fun hk => ?_, fun hk => ?_⟩, fun q hq => by simp [CExpr.mapAddr] at hq,
        fun q hq => by simp [CExpr.mapAddr] at hq, fun q hq => by simp [CExpr.mapAddr] at hq,
        fun q hq => by simp [CExpr.mapAddr] at hq⟩
      · have hl : routeStripL X l = true := by
          by_contra hn
          simp [wordKinds, CExpr.mapAddr, Bool.eq_false_iff.mpr hn] at hk
        obtain ⟨n, x, hx⟩ := routeStripKey_shape_one X hT hprobes typed hlabels hLC hcaps hcups hpos hS LO TS TP ss
          rd (routeOriginTable X p hpos) rfl (stripAt_of_wordNodeAt (routeStripL X) hl _ off hJ₀)
        rw [hx]
        exact ⟨trivial, trivial⟩
      · exfalso
        simp only [wordKinds, CExpr.mapAddr] at hk
        split_ifs at hk <;> simp at hk
  | identity w =>
      refine ⟨⟨fun hk => absurd rfl hk, fun hk => ?_⟩, fun q hq => by simp [CExpr.mapAddr] at hq,
        fun q hq => by simp [CExpr.mapAddr] at hq, fun q hq => by simp [CExpr.mapAddr] at hq,
        fun q hq => by simp [CExpr.mapAddr] at hq⟩
      simp [wordKinds, CExpr.mapAddr] at hk
  | cup qc =>
      have hAq : RoutePortAddr (fun _ => routeRecipeDatum X p) (respellState p) qc.1 :=
        addrsIn_of_wordNodeAt _ off _ hA hJ₀
      obtain ⟨hi, hj, hw⟩ := hPhi qc.1 hAq
      have hpw := portWordAt_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw qc.2
      have hEx : CExpr.expandVars (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (.cup
        (phiOf PHI[p, S] qc.1, qc.2)) =
          some (⟨_, _, readCup (routeEx X).letterOf (routeLetterCup X)
            (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
              qc.2))⟩, []) := rfl
      have hwp : turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
        PCW[p, S])) (.cup (phiOf PHI[p, S] qc.1, qc.2)) =
          readSlots (readCup (routeEx X).letterOf (routeLetterCup X)
            (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
              qc.2))) := by
        change _ = (readSlots (wordCup (routeEx X).letterOf (routeLetterCup X) _)).map (· + 1) ++ _
        rw [readSlots_wordCup_of (fun a => readSlots_letterCupOf _ _ a), readSlots_readsOn]
        rfl
      have hl := letters_eq_readLetters hEx hwp hletN
      replace hl := hl.trans (readLetters_readCup _ (fun a => readSlots_letterCupOf _ _ a) _)
      have key : PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP,
        ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])) ∧
          segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (cupMidKeys (compactProg CRB[p, hpos, TP, ss, rd]
            PCW[p, S]).len (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP,
              ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
            hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2) := by
        by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
        · have hrc := hr
          rw [hany off, hcut off] at hrc
          obtain ⟨p₀, p₁, ho, -⟩ := cupRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab
            CO
            (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr TP ss rd hcoupon hJk hrc
          have hoE : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []) = [.inr (phiOf PHI[p,
            S] qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1), p₀),
              .inr (phiOf PHI[p, S] qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p,
                S] qc.1), p₁)] := by
            rw [hlook off, hcut off]
            have ho' : ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] =
                [.inr (qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1), p₀),
                  .inr (qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                    p₁)] := by
              rw [len_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw]
              exact ho
            rw [ho']
            rfl
          refine ⟨pathTerm_routeMerged_rail _ _ _ _ _ hbase hr ?_, ?_⟩
          · rw [hoE]
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
          · refine (segWord_cupMidKeys_routeMerged _ _ _ _ _ hbase off).trans ?_
            exact segWord_cupMidKeys_merged_pair _ _ _ (routeRail X) _ off (phiOf PHI[p, S] qc.1, qc.2) p₀ p₁ hrailD hoE
              (hpureE off) hr
        · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
          have hfc := hr'
          rw [hany off, hcut off] at hfc
          refine ⟨pathTerm_routeMerged_free _ _ _ _ _ hbase hr' (cupKey_pathTerm (routeEx X) (routeTableSide X).NT TT
            hpos
            TLab CO LO TS (routeRail X) (respellState p) TP ss rd joinSels (fun l h => pathTerm_joinSels l h)
            (CutReads.buildJoins_joinSels _) hcoupon hJk), ?_⟩
          exact (segWord_cupMidKeys_routeMerged _ _ _ _ _ hbase off).trans
            ((segWord_cupMidKeys_merged_free _ _ _ (routeRail X) _ off hr').trans
              ((cupMidSpell (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL TT) LO TS
                (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP hss hrd joinSels refs_joinSels
                (CutReads.buildJoins_joinSels _) hcoupon hJk hfc).trans hpw.symm))
      obtain ⟨hpath, hsg⟩ := key
      have hmid : MidAligned (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p, hpos, TP, ss, rd]
          PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
            off).getD (.lit [])) := by
        refine midAligned_of_cupSeg (lo := (routeEx X).letterOf) hpath ?_
        rw [hsg, hl]
        simp only [List.length_map, List.length_append, length_dualWord]
        omega
      refine ⟨⟨fun _ => hpath, fun _ => hmid⟩, fun q hq => ?_, fun q hq => by simp [CExpr.mapAddr] at hq,
        fun q hq => ?_, fun q hq => by simp [CExpr.mapAddr] at hq⟩
      · simp only [CExpr.mapAddr, CExpr.cup.injEq] at hq
        subst hq
        exact hsg
      · exact decoSelLetters_cupNorm_eq (routeDatumAt X (routeTyping X)).lo_dual_datum hpath hmid _ hl
  | cap qc =>
      have hAq : RoutePortAddr (fun _ => routeRecipeDatum X p) (respellState p) qc.1 :=
        addrsIn_of_wordNodeAt _ off _ hA hJ₀
      obtain ⟨hi, hj, hw⟩ := hPhi qc.1 hAq
      have hpw := portWordAt_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw qc.2
      have hl : decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged
        CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])) =
          Expr.readLetters (wordCapAt (routeEx X).letterOf (letterCapOf _ _) (routeRail X)
            (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
              qc.2))) :=
        letters_eq_readLetters (ps := []) rfl (turnCoords_cap_of rfl) hletN
      have hpath : PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos,
        TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])) := by
        by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
        · have hrc := hr
          rw [hany off, hcut off] at hrc
          obtain ⟨p₀, p₁, ho⟩ := capRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
            (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr CRB[p, hpos, TP, ss, rd] hcoupon
              hJk hrc
          refine pathTerm_routeMerged_rail _ _ _ _ _ hbase hr ?_
          rw [hlook off, hcut off]
          rw [show ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] = _ from ho]
          intro x hx
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
        · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
          exact pathTerm_routeMerged_free _ _ _ _ _ hbase hr' (capKey_pathTerm (routeEx X) (routeTableSide X).NT TT hpos
            TLab CO LO TS (routeRail X) (respellState p) TP ss rd joinSels (fun l h => pathTerm_joinSels l h)
            (CutReads.buildJoins_joinSels _) hcoupon hJk)
      refine ⟨⟨fun _ => hpath, fun _ => ?_⟩, fun q hq => by simp [CExpr.mapAddr] at hq, fun q hq hrq => ?_,
        fun q hq => by simp [CExpr.mapAddr] at hq, fun q hq hrq => ?_⟩
      · by_cases hrw : railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p,
          S])) (phiOf PHI[p, S] qc.1, qc.2)) = true
        · replace hl := hl.trans (readLetters_wordCapAt_rail _ _ _ hrw)
          exact midAligned_of_nil hpath hl
        · replace hl := hl.trans (readLetters_wordCapAt_read _ _ _ (by simpa using hrw))
          have hsg : segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capMidKeys (compactProg CRB[p, hpos, TP,
            ss, rd] PCW[p, S]).len (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p,
              hpos, TP, ss, rd]).turns
            (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
              hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2) := by
            by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
              (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
            · have hrc := hr
              rw [hany off, hcut off] at hrc
              obtain ⟨p₀, p₁, ho⟩ := capRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab
                CO (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr CRB[p, hpos, TP, ss, rd]
                  hcoupon hJk hrc
              have hoE : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []) = [.inr (phiOf
                PHI[p, S] qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                  p₀),
                  .inr (phiOf PHI[p, S] qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf
                    PHI[p, S] qc.1), p₁)] := by
                rw [hlook off, hcut off]
                have ho' : ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] =
                    [.inr (qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                      p₀),
                      .inr (qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                        p₁)] := by
                  rw [len_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw]
                  exact ho
                rw [ho']
                rfl
              refine (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans ?_
              exact segWord_capMidKeys_merged_pair _ _ _ (routeRail X) _ off (phiOf PHI[p, S] qc.1, qc.2) p₀ p₁ hrailD
                hoE (hpureE off) hr
            · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
              (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
              have hfc := hr'
              rw [hany off, hcut off] at hfc
              have hrwq : railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p)) qc) = false := by
                have e : portWordAt ((routeDeco X p).words (respellState p)) qc =
                    portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
                      qc.2) := by
                  show portWordAt (eraseDecorated ((routeDeco X p).prog (respellState p))) (qc.1, qc.2) = _
                  exact (portWordAt_compactProg_lt _ hi qc.2).symm.trans hpw.symm
                rw [e]
                simpa using hrw
              exact (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans
                ((segWord_capMidKeys_merged_free _ _ _ (routeRail X) _ off hr').trans
                  ((capMidSpell_free (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL
                    TT)
                    LO TS (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP hss hrd joinSels
                    refs_joinSels (CutReads.buildJoins_joinSels _) hcoupon hJk hrwq hfc).trans hpw.symm))
          refine midAligned_of_capSeg (lo := (routeEx X).letterOf) hpath ?_
          rw [hsg, hl]
          simp only [List.length_map, List.length_append, length_dualWord]
          omega
      · simp only [CExpr.mapAddr, CExpr.cap.injEq] at hq
        subst hq
        have hrw : ¬ railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
          PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2)) = true := by simp [hrq]
        have hsg : segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capMidKeys (compactProg CRB[p, hpos, TP,
          ss, rd] PCW[p, S]).len (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p,
            hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
            hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2) := by
          by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
          · have hrc := hr
            rw [hany off, hcut off] at hrc
            obtain ⟨p₀, p₁, ho⟩ := capRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab
              CO (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr CRB[p, hpos, TP, ss, rd]
                hcoupon hJk hrc
            have hoE : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []) = [.inr (phiOf
              PHI[p, S] qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1), p₀),
                .inr (phiOf PHI[p, S] qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf
                  PHI[p, S] qc.1), p₁)] := by
              rw [hlook off, hcut off]
              have ho' : ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] =
                  [.inr (qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                    p₀),
                    .inr (qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                      p₁)] := by
                rw [len_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw]
                exact ho
              rw [ho']
              rfl
            refine (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans ?_
            exact segWord_capMidKeys_merged_pair _ _ _ (routeRail X) _ off (phiOf PHI[p, S] qc.1, qc.2) p₀ p₁ hrailD
              hoE (hpureE off) hr
          · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
            have hfc := hr'
            rw [hany off, hcut off] at hfc
            have hrwq : railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p)) qc) = false := by
              have e : portWordAt ((routeDeco X p).words (respellState p)) qc =
                  portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
                    qc.2) := by
                show portWordAt (eraseDecorated ((routeDeco X p).prog (respellState p))) (qc.1, qc.2) = _
                exact (portWordAt_compactProg_lt _ hi qc.2).symm.trans hpw.symm
              rw [e]
              simpa using hrw
            exact (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans
              ((segWord_capMidKeys_merged_free _ _ _ (routeRail X) _ off hr').trans
                ((capMidSpell_free (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL
                  TT)
                  LO TS (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP hss hrd joinSels
                  refs_joinSels (CutReads.buildJoins_joinSels _) hcoupon hJk hrwq hfc).trans hpw.symm))
        exact hsg
      · simp only [CExpr.mapAddr, CExpr.cap.injEq] at hq
        subst hq
        have hrw : ¬ railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
          PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2)) = true := by simp [hrq]
        have hsg : segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capMidKeys (compactProg CRB[p, hpos, TP,
          ss, rd] PCW[p, S]).len (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p,
            hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
            hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2) := by
          by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
          · have hrc := hr
            rw [hany off, hcut off] at hrc
            obtain ⟨p₀, p₁, ho⟩ := capRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab
              CO (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr CRB[p, hpos, TP, ss, rd]
                hcoupon hJk hrc
            have hoE : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []) = [.inr (phiOf
              PHI[p, S] qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1), p₀),
                .inr (phiOf PHI[p, S] qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf
                  PHI[p, S] qc.1), p₁)] := by
              rw [hlook off, hcut off]
              have ho' : ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] =
                  [.inr (qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                    p₀),
                    .inr (qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                      p₁)] := by
                rw [len_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw]
                exact ho
              rw [ho']
              rfl
            refine (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans ?_
            exact segWord_capMidKeys_merged_pair _ _ _ (routeRail X) _ off (phiOf PHI[p, S] qc.1, qc.2) p₀ p₁ hrailD
              hoE (hpureE off) hr
          · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
            have hfc := hr'
            rw [hany off, hcut off] at hfc
            have hrwq : railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p)) qc) = false := by
              have e : portWordAt ((routeDeco X p).words (respellState p)) qc =
                  portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
                    qc.2) := by
                show portWordAt (eraseDecorated ((routeDeco X p).prog (respellState p))) (qc.1, qc.2) = _
                exact (portWordAt_compactProg_lt _ hi qc.2).symm.trans hpw.symm
              rw [e]
              simpa using hrw
            exact (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans
              ((segWord_capMidKeys_merged_free _ _ _ (routeRail X) _ off hr').trans
                ((capMidSpell_free (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL
                  TT)
                  LO TS (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP hss hrd joinSels
                  refs_joinSels (CutReads.buildJoins_joinSels _) hcoupon hJk hrwq hfc).trans hpw.symm))
        replace hl := hl.trans (readLetters_wordCapAt_read _ _ _ (by simpa using hrw))
        have hmid : MidAligned (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p, hpos, TP, ss, rd]
            PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
              off).getD (.lit [])) := by
          refine midAligned_of_capSeg (lo := (routeEx X).letterOf) hpath ?_
          rw [hsg, hl]
          simp only [List.length_map, List.length_append, length_dualWord]
          omega
        exact decoSelLetters_capNorm_eq (routeDatumAt X (routeTyping X)).lo_dual_datum hpath hmid _ hl
  | comp _ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | tensor _ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | occ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | read _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | select _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id

end Route

end SymPlGH.Record.Direct
