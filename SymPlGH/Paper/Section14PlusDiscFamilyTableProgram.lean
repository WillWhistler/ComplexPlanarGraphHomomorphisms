module

public import SymPlGH.Paper.Section14PlusDiscFamilyFoldOn
public import SymPlGH.Paper.Section14PlusDiscFamilyRowsCode
public import SymPlGH.Paper.Section14PlusDiscFamilyAgree

/-! A capped table of marked symbolic parts and lookup of the root disc (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P))
    (Good : SDiscCtx → ℕ → ENode → Prop)
    (expansion : Program Record WordProgram recordData programBits)
    (tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P))

/-- Compute the table by folding over the enumerated nodes with their marks. -/
def discMarkedTableP (C d : ℕ) : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P) :=
  (discFoldP stepP C d).comp discMarkedRowsP

/-- Agreement with the full symbolic table at every marked address. -/
def discTableCorrect : Prop :=
  ∀ c : SDiscCtx, RunInv K c.1 →
    (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup → c.Sound Cat →
    (∀ i e, c.1.exprs[i]? = some e → Good c i e) →
    ∀ j ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode,
      (tp.run c).getD j tokNone =
        ((sPartsFrom (sNodeParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1)
          0 [] c.1.exprs).getD j sNone).toks Cat c.1.program

theorem discMarkedTableP_exists
    (hstep : ∀ e, StepProgSpecOn Cat legOf (sNodeParts Cat K) Good stepP e)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hcount : ∀ e, StepCountSpec Cat legOf (sNodeParts Cat K)
      (discOwn Cat legOf (sNodeParts Cat K)) e) :
    ∃ C d, discTableCorrect Cat K legOf Good (discMarkedTableP stepP C d) := by
  obtain ⟨C, d, h⟩ := discFoldP_exists_cap_on Cat legOf (sNodeParts Cat K) stepP Good expansion
    hstep hW hcount
  refine ⟨C, d, ?_⟩
  intro c hinv hn hc hg j hj
  have he := discMarkedRows_lookup c.1
  have hrun := h c hc (discMarkedRows c.1) (discMarkedRows_nodup hinv hn) he
    (fun x hx hm => hg _ _ (he x hx hm))
  rw [discMarkedTableP, Program.comp_run, discMarkedRowsP_run, hrun,
    ← sFoldM_marked Cat K legOf c hinv j hj]
  exact List.getD_map _ sNone (SNodeParts.toks Cat c.1.program)

/-- Read the disc component at the root of the record. -/
def discMarkedRootP : Program SDiscCtx (Option (List (DTok P))) sctxBits
    (optionBitEncoding (dtoksBits P)) :=
  let r : Program SDiscCtx Record sctxBits recordData := projectFirst _ _
  (projectFirst _ _).comp (getDP (rRoot.comp r) tp tokNone)

theorem discMarkedRootP_run (ht : discTableCorrect Cat K legOf Good tp)
    (c : SDiscCtx) (hinv : RunInv K c.1)
    (hn : (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup)
    (hc : c.Sound Cat) (hg : ∀ i e, c.1.exprs[i]? = some e → Good c i e) :
    (discMarkedRootP tp).run c =
      (sDiscAt (sNodeParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1) c.1 c.1.rootNode).map
        (Disc.stoks Cat c.1.program) := by
  simp only [discMarkedRootP, Program.comp_run, projectFirst_run, getDP_run, rRoot_run]
  rw [ht c hinv hn hc hg _ (root_mem_marks _ _ _)]
  rfl


end SymPlGH.Paper.Section14Record
