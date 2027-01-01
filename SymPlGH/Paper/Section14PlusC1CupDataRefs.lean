module

public import SymPlGH.Paper.Section14PlusC1CupData
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyPlane
public import SymPlGH.Paper.Section14PlusDiscFamilySeamRoot

/-!
# The entries of the table of the family with the seams at the children of a node (Lemma 14.36)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData}

/-- **Correct entries of the table with the seams at the children of a node**: every child `a` of the node `i` has an
entry spelling its parts with the seams as the node `i` reads them. -/
def KeyRefsS (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter) (tab : List (TokParts P)) (i : ℕ)
    (e : ENode) : Prop :=
  ∀ a ∈ e.refs, ∃ sa, tab.getD a tokNone = SNodeParts.toks Cat r.program sa ∧
    NPRel Cat r.program sa (Record.envParts' Cat leg cands K r i a)

/-- **The table with the seams is right at the children of a marked node.** -/
theorem keyEnvS {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter}
    {legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {Good : SDiscCtx → ℕ → ENode → Prop}
    {tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P)}
    (ht : discTableCorrectS Cat K cands legOf Good tp) (c : SDiscCtx) (hi : RunInv K c.1)
    (hn : (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup) (hs : c.Sound Cat)
    (hg : ∀ i e, c.1.exprs[i]? = some e → Good c i e)
    (hl : c.legs = c.1.exprLegs K) (hp : c.2.2.1 = Record.gapPlan Cat K c.1)
    {i : ℕ} {E : ENode} (hm : i ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode)
    (he : c.1.exprs[i]? = some E) : KeyRefsS Cat K c.1 (legOf c.1) cands (tp.run c) i E := by
  intro a ha
  obtain ⟨hin, hE⟩ := List.getElem?_eq_some_iff.mp he
  have href : a ∈ c.1.exprs[i].refs := by rw [hE]; exact ha
  have ham := Record.marked_ref c.1 hi hm hin href
  refine ⟨_, ht c hi hn hs hg a ham, ?_⟩
  rw [hl, hp, Record.envParts', ite_eq_left (hi.exprBackward i hin a href)]
  exact npRel_getD (sPartsFrom_relWith (sNodePartsS_spells Cat c.1.program (legOf c.1) cands K (c.1.exprLegs K)
    (Record.gapPlan Cat K c.1)) 0 [] [] c.1.exprs List.Forall₂.nil) a

section Runs

variable {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit}
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (W : Program I WordProgram eI programBits) (lens gapP : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (tabP : Program I (List (TokParts P)) eI (LTB P))
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter) (x : I) (i : ℕ)

/-- **The number of items of the construction of a child, with the seams.** -/
theorem keyBodyAtP_runS {E : ENode} (hr : KeyRefsS Cat K (recP.run x) leg cands (tabP.run x) i E)
    (a : ℕ) (ha : a ∈ E.refs) :
    ((keyBodyAtP tabP).run (x, i, a)).length =
      ((Record.envParts' Cat leg cands K (recP.run x) i a).body.map fun bd => bd.items.length).getD 0 := by
  obtain ⟨sa, hs, hsa⟩ := hr a ha
  unfold keyBodyAtP
  refine keyBodyP_run _ _ Cat _ sa _ ?_ hsa
  rw [getDP_run]
  exact hs

variable (hw : W.run x = Cat.plusProgram (recP.run x).program)
    (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hL : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)

include hw hl hL in
/-- **The traces of the insertions of the cups at a placed cup, with the seams.** -/
theorem keyTracesAtP_runS {p a n : ℕ} (he : (recP.run x).exprs[i]? = some (.placeCup p a n))
    (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
    (hr : KeyRefsS Cat K (recP.run x) leg cands (tabP.run x) i (.placeCup p a n)) :
    (keyTracesAtP CP recP W lens gapP legsP tabP).run (x, i) =
      Record.placeData' Cat K (recP.run x) leg cands i p a n := by
  obtain ⟨sa, ha, hra⟩ := hr a (by simp [ENode.refs])
  rw [keyTracesAtP, keyPlaceP_run _ _ _ _ _ _ _ _ _ (x, i) sa (Record.envParts' Cat leg cands K (recP.run x) i a)]
  · rw [keyLegAtP_run _ _ _ _ he 1 hL, numP_run, numP_run, keyNodeAtP_run _ _ _ he]
    simp only [Program.comp_run, projectFirst_run, programP_run, hg, Record.placeData', ENode.fields,
      List.getD_cons_succ, List.getD_cons_zero]
    rfl
  · exact hw
  · simpa only [Program.comp_run, projectFirst_run, hw] using hl
  · rw [keyRefAtP_run _ _ _ _ he]; exact ha
  · exact hra

include hw hl hL in
/-- **The choice of the disc of the first map of a composite, with the seams.** -/
theorem keyChoiceAtP_runS {a b : ℕ} (he : (recP.run x).exprs[i]? = some (.mcomp a b))
    (hr : KeyRefsS Cat K (recP.run x) leg cands (tabP.run x) i (.mcomp a b)) :
    (keyChoiceAtP CP recP W lens legsP tabP).run (x, i) = Record.mcompData' Cat K (recP.run x) leg cands i a b := by
  obtain ⟨sa, ha, hra⟩ := hr a (by simp [ENode.refs])
  obtain ⟨sb, hb, hrb⟩ := hr b (by simp [ENode.refs])
  rw [keyChoiceAtP, keyMcompP_run _ _ _ _ _ _ _ (x, i) sa sb
    (Record.envParts' Cat leg cands K (recP.run x) i a) (Record.envParts' Cat leg cands K (recP.run x) i b)]
  · rw [keyLegAtP_run _ _ _ _ he 1 hL]; rfl
  · exact hw
  · simpa only [Program.comp_run, projectFirst_run, hw] using hl
  · rw [keyRefAtP_run _ _ _ _ he]; exact ha
  · rw [keyRefAtP_run _ _ _ _ he]; exact hb
  · exact hra
  · exact hrb

end Runs

end SymPlGH.Paper.Section14Composite
