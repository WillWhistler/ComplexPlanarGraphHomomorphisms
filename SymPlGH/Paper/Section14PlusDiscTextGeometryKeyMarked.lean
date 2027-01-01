module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyRules
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyCounter
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeySuccess

/-! Discharging every data requirement of a marked node of the key fold. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)

open SymPlGH.Record.Direct.CompileProg (PB)
variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (W : Program I WordProgram eI programBits) (lens gapP : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P))


/-- The input to the symbolic table on the original input type. -/
def keyCtxP : Program I SDiscCtx eI sctxBits :=
  recP.fanout (legsP.fanout (gapP.fanout lens))

def keyTabInputP : Program I (List (TokParts P)) eI (LTB P) :=
  tp.comp (keyCtxP recP lens gapP legsP)

def keyMark (r : Record) (i : ℕ) : Bool := decide (i ∈ marks r.nodeRefs r.exprs.length r.rootNode)

theorem keyMark_child (r : Record) (hi : RunInv K r) :
    ∀ i a, i < r.exprs.length → keyMark r i = true → a ∈ (r.exprs.getD i (.cup 0)).refs →
      keyMark r a = true := by
  intro i a hin hm ha
  simp only [keyMark, decide_eq_true_eq] at hm ⊢
  apply Record.marked_ref r hi hm hin
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin, Option.getD_some] using ha

open Classical in
/-- The root expansion supplies every offset used by the rules at marked nodes.
Use the disc program `legP` at the table and the rotated map. The expansion uses the run program
`legR`, since the maps of rotated forms have their own disc starts. -/
theorem keyData_marked
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    {Good : SDiscCtx → ℕ → ENode → Prop} (ht : discTableCorrect Cat K legOf Good tp)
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
      KData Cat K (legOf (recP.run x)) recP (offAtP CP KP (toTokensP legR) recP (K.arity + 1) 5)
        (keyBodyAtP (keyTabInputP recP lens gapP legsP tp))
        (keyTracesAtP CP recP W lens gapP legsP (keyTabInputP recP lens gapP legsP tp))
        (keyRotItemsP recP legsP)
        (keyChoiceAtP CP recP W lens legsP (keyTabInputP recP lens gapP legsP tp))
        (keyDetSrcP CP KP recP) (keyRotMapP CP isWire legP legOf hleg recP legsP) i x
        ((recP.run x).exprs.getD i (.cup 0)) := by
  intro i hin hm
  have he : (recP.run x).exprs[i]? = some ((recP.run x).exprs.getD i (.cup 0)) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
  simp only [keyMark, decide_eq_true_eq] at hm
  apply keyData_of_refs CP recP W lens gapP legsP _ KP isWire legP legOf hleg _ hwire x i he hi hs hw hl hg hL
  · intro a ha
    exact keyEnv ht ((keyCtxP recP lens gapP legsP).run x) hi hn hl hgood (funext hL) hg hm he ha
  · intro p hp
    have hs' := plusAt_of_marked (recP.run x) _ hi hr hm
    exact offAtP_xAt CP KP (toTokensP legR) recP 5 x hi hn
      (keyLegTokens_run Cat K legR (recP.run x) hstd) hm hs' p hp


end SymPlGH.Paper.Section14Composite
