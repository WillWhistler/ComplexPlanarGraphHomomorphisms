module

public import SymPlGH.Paper.Section14PlusC1CupDataRotP
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyMarked
public import SymPlGH.Paper.Section14RecordOutcomeWordsBelow

/-!
# The data programs of the rows of the cups are right at every marked node (Lemma 14.36)

With the table of the symbolic parts of the family with the seams right at the marked nodes
(`discTableCorrectS`), at a run with the invariants of the run and of the target shape, every marked node has its data
programs right (`CupData`): the construction, the traces and the choice read from the table with the seams
(`keyEnvS`), the offsets from the expansion of the root, the path of a map of a rotated form from the symbolic data
with the seams, the leaves of the ports from the tokens of the table, the string of a cup from the lengths of the
words of the expansion, and the cuts of a closing from the items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Record.Direct.CompileProg (PB)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (cands : Bool → List Letter) (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (W : Program I WordProgram eI programBits) (lens gapP : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P))

open Classical in
/-- **The data programs of the rows of the cups are right at every marked node**, with the table with the seams. -/
theorem cupData_marked
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    {Good : SDiscCtx → ℕ → ENode → Prop} (ht : discTableCorrectS Cat K cands legOf Good tp)
    (x : I) (hi : RunInv K (recP.run x)) (hs : ExprsTgtShape (recP.run x).exprs)
    (hn : ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup)
    (hw : W.run x = Cat.plusProgram (recP.run x).program)
    (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
    (hL : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)
    (hgood : ∀ j e, (recP.run x).exprs[j]? = some e → Good ((keyCtxP recP lens gapP legsP).run x) j e)
    (hstd : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x))
        (Record.runStarts Cat K (recP.run x)) i j o a)
    (hr : ((recP.run x).plusAt Cat (Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x))
      (Record.runStarts Cat K (recP.run x))) K (recP.run x).rootNode).isSome) :
    ∀ i, i < (recP.run x).exprs.length → keyMark (recP.run x) i = true →
      CupData Cat K (legOf (recP.run x)) cands recP (offAtP CP KP (toTokensP legR) recP (K.arity + 1) 5)
        (keyBodyAtP (keyTabInputP recP lens gapP legsP tp))
        (keyTracesAtP CP recP W lens gapP legsP (keyTabInputP recP lens gapP legsP tp))
        (keyChoiceAtP CP recP W lens legsP (keyTabInputP recP lens gapP legsP tp))
        (keyRotItemsP recP legsP)
        (rotPathP CP cands isWire legP legOf hleg recP lens gapP legsP)
        (portLeafP lens (keyTabInputP recP lens gapP legsP tp))
        (placePortP CP recP lens legsP (keyTabInputP recP lens gapP legsP tp))
        (cupLenP CP recP lens) (cupCloseP recP legsP) i x ((recP.run x).exprs.getD i (.cup 0)) := by
  intro i hin hm
  have he : (recP.run x).exprs[i]? = some ((recP.run x).exprs.getD i (.cup 0)) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
  simp only [keyMark, decide_eq_true_eq] at hm
  have hR : KeyRefsS Cat K (recP.run x) (legOf (recP.run x)) cands ((keyTabInputP recP lens gapP legsP tp).run x) i
      ((recP.run x).exprs.getD i (.cup 0)) :=
    keyEnvS ht ((keyCtxP recP lens gapP legsP).run x) hi hn hl hgood (funext hL) hg hm he
  have ho : ∀ p : List Step, p.length ≤ 5 →
      KOffOK Cat K (offAtP CP KP (toTokensP legR) recP (K.arity + 1) 5) (recP.run x) x i p := by
    intro p hp
    have hs' := plusAt_of_marked (recP.run x) _ hi hr hm
    exact offAtP_xAt CP KP (toTokensP legR) recP 5 x hi hn
      (keyLegTokens_run Cat K legR (recP.run x) hstd) hm hs' p hp
  have hW : ∀ p, p < (recP.run x).program.length →
      (cupLenP CP recP lens).run (x, p) = (Cat.flatW ((recP.run x).program.word p)).length :=
    fun p hp => cupLenP_run CP recP lens x p hl hp
  generalize hEq : (recP.run x).exprs.getD i (.cup 0) = E at he hR
  cases E with
  | cup p =>
      exact hW p (hi.wordsBelow i p (Or.inl he))
  | juxt a b =>
      exact ⟨keyBodyAtP_runS recP _ _ cands x i hR a (by simp [ENode.refs]), ho _ (by decide), ho _ (by decide)⟩
  | mtensor a b =>
      exact ⟨keyBodyAtP_runS recP _ _ cands x i hR a (by simp [ENode.refs]),
        portLeafP_run recP lens _ _ cands x i hl hR a (by simp [ENode.refs]), ho _ (by decide), ho _ (by decide)⟩
  | placeCup p a n =>
      exact ⟨keyTracesAtP_runS CP recP W lens gapP legsP _ _ cands x i hw hl hL he hg hR,
        placePortP_run CP recP lens legsP _ _ cands x i he hl hL hR,
        hW p (hi.wordsBelow i p (Or.inr (Or.inl ⟨a, n, he⟩))), ho _ (by decide), ho _ (by decide)⟩
  | rotate a k => exact ⟨keyRotItemsP_run recP legsP x i he (hL _), ho _ (by decide)⟩
  | close a n p => exact ⟨cupCloseP_run recP legsP x i he (hL a), ho _ (by decide)⟩
  | apply m a => exact ⟨ho _ (by decide), ho _ (by decide)⟩
  | scalar c a => exact ho _ (by decide)
  | mcomp a b =>
      exact ⟨keyChoiceAtP_runS CP recP W lens legsP _ _ cands x i hw hl hL he hR, ho _ (by decide), ho _ (by decide)⟩
  | rotMap tR tL j k =>
      exact ⟨rotPathP_run CP cands isWire legP legOf hleg recP lens gapP legsP hwire x i he hL hi.typed hi.exprLinear hs,
        ho _ (by decide)⟩
  | _ => trivial

end SymPlGH.Paper.Section14Composite
