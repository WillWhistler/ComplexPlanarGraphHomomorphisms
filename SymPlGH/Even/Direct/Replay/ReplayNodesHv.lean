module

public import SymPlGH.Even.Direct.OwnerStrandFacts
public import SymPlGH.Even.Direct.StripPositions

/-!
# Every node of a compiled decorated replay has its strands in order at the lifts

Lemma 14.34, read in the labelled frame of Lemma 14.24.

At a well-formed drawing with opposite ends whose ribbons have their words in the program of a decorated replay, the
caps compiled at the cuts of the replay: a coupon node, an occurrence of empty input on the words of its row, has its
strands in order (`nodeStrandFactsL_coupon`); an owner with the facts of a route owner has them
(`nodeStrandFactsL_owner`). So every node of the drawing does (`replayNodes_hv`), the premise `hv` of
`anchoredCL_replay`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Hv

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} {d : ℕ}
  (X : CompressedExpansion R₀.signature)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K)
  (NT : NodeTables R₀.signature) {K' : Type} [Field K'] [StarRing K'] (TR : ReplayTable K')
  (Dd : ReplayDeco) (P : MacroState)
  (tabV : MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm))
  (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)
  (lab : MacroVertex → ℕ → List LabelSeg)

/-- **The facts of a route owner for its strands at the lifts** (Lemma 14.34): the facts its starts use, at
the words, addresses, cuts and segments of the decorated replay, with the members of the replay, the ports read at the
segments of their ribbons, the target typed by those segments, the turn slots of its coupons on their output letters
off the rails or read by the text, its cups and read caps on words off the rails, the strands from the free inputs of
its tables other than the current arguments of transports reaching its target or an end read by a variable, the cuts
of its circles cuts of its caps at distinct letters, its target off the rails, a port or no turn slot, and its tables
satisfying their links at every lift. -/
structure OwnerHvFacts (v : MacroVertex) (r : Recipe) : Prop where
  start : OwnerStartFacts NT (Dd.words P) (Dd.raOf P) (Dd.cutsAt P) (Dd.segsAt P)
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf P v)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf P v) (Dd.prog P) X letterCup carries
    tabOrig tabSteps (tabV v) rail TableOK P.1.1 NT.listOne transportLabel coreOf chartL (lab v) r
  rib : ∀ q ∈ v.2, segDecoWord (Dd.prog P) (Dd.segsAt P (Dd.addrOf P q.1)) = (Dd.prog P).word (Dd.addrOf P q.1)
  tgt : (r.segTgt (Dd.segsAt P) (Dd.raOf P)).map segKey =
    (v.2.flatMap (portSegsAt (Dd.segsAt P) (Dd.addrOf P))).map segKey
  dead : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ j < (P.1.1.word c.2.1).length,
    Expr.joinPartner P.1.1 NT.listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) = none →
    rail (Expr.letterOf P.1.1 (c.2.1, j)) = false → ¬ (c.1 = transportLabel ∧ j + 1 = (P.1.1.word c.2.1).length) →
    ∃ g, Expr.joinPartner P.1.1 NT.listOne (letterSrcAt transportLabel coreOf) r g = none ∧
      Expr.EndLinked P.1.1 NT.listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) g ∧
      (g ∈ Expr.tgtEnds P.1.1 r ∨ ∃ c' ∈ recipeTriples r, ReaderEnd NT rail P.1.1 transportLabel c' g.1 g.2)
  cutAll : ∀ y ∈ Expr.circleCutsOf P.1.1 NT.listOne (letterSrcAt transportLabel coreOf) rail r,
    ∃ c ∈ Dd.cutsAt P y.1, c.1 = y.2
  cutNodup : ∀ w ∈ Expr.capAddrs r, ((Dd.cutsAt P w).map Prod.fst).Nodup
  tableTurns : ∀ c ∈ recipeTriples r, TableTurnsAt NT (Dd.words P) (Dd.raOf P) (Dd.cutsAt P) (Dd.segsAt P) X letterCup
    carries tabOrig tabSteps P.1.1 (fun x => x ∈ Expr.positions P.1.1 r ∧ rail (Expr.letterOf P.1.1 x) = false) c
  cupOff : ∀ w ∈ Expr.cupAddrs r, ∀ j < (P.1.1.word w).length, rail (Expr.letterOf P.1.1 (w, j)) = false
  capRead : ∀ w ∈ Expr.capAddrs r, nTurns X (Dd.words P) letterCup (.cap (Dd.raOf P w, false)) = 0 ∨
    (nTurns X (Dd.words P) letterCup (.cap (Dd.raOf P w, false)) =
        ((Dd.words P).word (Dd.raOf P w)).length + ((Dd.words P).word (Dd.raOf P w)).length ∧
      ∀ j < (P.1.1.word w).length, rail (Expr.letterOf P.1.1 (w, j)) = false)
  tgtOff : ∀ (k : ℕ) (x : ℕ × ℕ) (b : Bool), (Expr.tgtPos P.1.1 r)[k]? = some (x, b) →
    rail (Expr.letterOf P.1.1 x) = false
  ports : nTurns X (Dd.words P) letterCup (recipeC NT (Dd.words P) (Dd.raOf P) (Dd.cutsAt P) r) = 0 ∨ v.2 ≠ []
  tables : LiftedLetters.TablesOKL X (Dd.words P) letterCup tabC tabF tabOrig tabSteps
    (recipeC NT (Dd.words P) (Dd.raOf P) (Dd.cutsAt P) r)

/-- **Every node of a compiled decorated replay has its strands in order at the lifts** (Lemma 14.34): at a well-formed
drawing with opposite ends whose ribbons have their words in the program, the caps compiled at the cuts of the replay,
whose coupon nodes are occurrences of empty input on the words of their rows and whose owners have the facts of route
owners. -/
theorem replayNodes_hv (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hws : ∀ a, ((Dd.prog P).word a).map Prod.fst = (Dd.words P).word a)
    (well : P.1.WellFormed)
    (hprog : ∀ e ∈ P.1.ribbonNames, Dd.addrOf P e < (Dd.progOf P).length ∧
      (eraseDecorated (Dd.progOf P)).word (Dd.addrOf P e) = macroWord P.1 e)
    (hcoupon : ∀ v ∈ P.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false ∧
      ∃ k, NT.occNode l (rowWord (Dd.words P) (Dd.addrOf P) v.2) = some k ∧ R₀.signature.input k = [] ∧
        R₀.signature.output k = (rowWord (Dd.words P) (Dd.addrOf P) v.2).map X.letterOf)
    (hown : ∀ v ∈ P.1.2.2, ∀ r, v.1 = .inr r →
      OwnerHvFacts X letterCup carries tabC tabF tabOrig tabSteps NT Dd P tabV rail TableOK transportLabel coreOf
        chartL lab v r) :
    ∀ v ∈ P.1.2.2, NodeStrandFactsL X (Dd.words P) (Dd.addrOf P) letterCup carries tabC tabF tabOrig tabSteps Tab
        NT.listOne (letterSrcAt transportLabel coreOf) P
        (nodeExprReadsC X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) P)
        (nodeExprC NT TR P.1.1 (Dd.words P) (Dd.addrOf P) (Dd.raOf P) (decoCapOf NT Dd P) v) v := by
  intro v hv
  set ws := Dd.words P with hwsdef
  have hst : ∀ s ∈ labelStarts P, Dd.addrOf P s.1 < (Dd.progOf P).length := fun s hs =>
    (hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).1
  have inWord : ∀ s ∈ labelStarts P, s.2 < ((eraseDecorated (Dd.progOf P)).word (Dd.addrOf P s.1)).length :=
    fun s hs => by
      rw [(hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).2]
      exact (mem_drawingStarts.mp (labelStarts_mem hs)).2
  have hword : ∀ e ∈ P.1.ribbonNames, ws.word (Dd.addrOf P e) = macroWord P.1 e :=
    fun e he => by rw [hwsdef, compressWords_word Dd.progOf Dd.addrOf P hst (hprog e he).1, (hprog e he).2]
  have he0 : portWordAt ws ((Dd.progOf P).length, false) = [] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    exact compressWords_empty Dd.progOf Dd.addrOf P hst
  have hlenv : ∀ q ∈ v.2, (macroWord P.1 q.1).length = (portWordAt ws (portAt (Dd.addrOf P) q)).length := by
    intro q hq
    have hr' := well.ports v hv q hq
    unfold portAt portWordAt
    split_ifs <;> simp [length_dualWord, hword q.1 hr']
  have hpieces : ∀ st ∈ startPieces Dd.progOf Dd.addrOf P,
      readPort (readEnd (compressDeco Dd.progOf Dd.addrOf P)) st ∈ v.2 →
      ReadCut X ws (Dd.addrOf P) (fun q => X.letterOf ((portWordAt ws q).headD (0, false)))
        (readEnd (compressDeco Dd.progOf Dd.addrOf P)) st := by
    intro st hst' _
    obtain ⟨x, hx, hw⟩ := startPieces_words Dd.progOf Dd.addrOf P hst inWord st hst'
    exact readCutAt_of_cut X ws st.2 _ x hx hw _
  rcases hvk : v.1 with l | r
  · obtain ⟨hl1, k, hk, hin, hout⟩ := hcoupon v hv l hvk
    have hc : nodeExprC NT TR P.1.1 ws (Dd.addrOf P) (Dd.raOf P) (decoCapOf NT Dd P) v = occExpr k := by
      simp [nodeExprC, nodeExpr, hvk, hl1, hk]
    rw [hc]
    exact nodeStrandFactsL_coupon X ws (Dd.addrOf P) letterCup carries tabC tabF tabOrig tabSteps Tab NT.listOne
      (letterSrcAt transportLabel coreOf) P (nodeExprReadsC X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) P)
      v k hin hout _ _ _ he0 _ hpieces hlenv (by rw [nodeExprReadsC, hc])
  · obtain F := hown v hv r hvk
    have hc : nodeExprC NT TR P.1.1 ws (Dd.addrOf P) (Dd.raOf P) (decoCapOf NT Dd P) v =
        recipeC NT ws (Dd.raOf P) (Dd.cutsAt P) r := by
      simp only [nodeExprC, hvk]
      rfl
    rw [hc]
    exact nodeStrandFactsL_owner NT ws (Dd.raOf P) (Dd.cutsAt P) (Dd.segsAt P) _ _ (Dd.prog P) X (Dd.addrOf P)
      letterCup carries tabC tabF tabOrig tabSteps (tabV v) rail TableOK NT.listOne transportLabel coreOf chartL
      (lab v) Tab P (nodeExprReadsC X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) P) hws hvk F.start hrl
      F.rib F.tgt F.dead F.cutAll F.cutNodup F.tableTurns F.cupOff F.capRead F.tgtOff F.ports F.tables _ _ _ he0 _
      hpieces (by rw [nodeExprReadsC, hc])

end Hv

end SymPlGH.Record.Direct
