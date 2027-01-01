module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyData
public import SymPlGH.Paper.Section14PlusDiscFamilyTableProgram
public import SymPlGH.Paper.Section14PlusWrapLeafTableRun

/-!
# Symbolic table lookup for a child of a marked node

Every reference of a marked node is marked and points strictly backwards.
Its table entry therefore spells the corresponding parts in the environment
used by the rule for that node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

theorem keyEnv {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
    {legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {Good : SDiscCtx → ℕ → ENode → Prop}
    {tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P)}
    (ht : discTableCorrect Cat K legOf Good tp) (c : SDiscCtx) (hi : RunInv K c.1)
    (hn : (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup) (hs : c.Sound Cat)
    (hg : ∀ i e, c.1.exprs[i]? = some e → Good c i e)
    (hl : c.legs = c.1.exprLegs K) (hp : c.2.2.1 = Record.gapPlan Cat K c.1)
    {i a : ℕ} {E : ENode} (hm : i ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode)
    (he : c.1.exprs[i]? = some E) (ha : a ∈ E.refs) :
    ∃ sa : SNodeParts P, (tp.run c).getD a tokNone = sa.toks Cat c.1.program ∧
      NPRel Cat c.1.program sa (Record.envParts Cat K c.1 (legOf c.1) i a) := by
  obtain ⟨hin, hE⟩ := List.getElem?_eq_some_iff.mp he
  have href : a ∈ c.1.exprs[i].refs := by rw [hE]; exact ha
  have ham := Record.marked_ref c.1 hi hm hin href
  refine ⟨_, ht c hi hn hs hg a ham, ?_⟩
  rw [hl, hp, Record.envParts, ite_eq_left (hi.exprBackward i hin a href)]
  exact npRel_getD (sPartsFrom_rel (sNodeParts_spells _ _ _ _) 0 [] [] c.1.exprs
    (fun _ _ => trivial) List.Forall₂.nil) a

end SymPlGH.Paper.Section14Composite
