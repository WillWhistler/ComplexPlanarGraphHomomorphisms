module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetEval
public import SymPlGH.Paper.Section14PlusDiscFamilyDetStep

/-!
# The disc of the tree of a detached node, as a program on the input of a node (Lemma 14.36)

At a detached node the program of the disc of a subtree (`detEvalP`) reads the events of the tree of the node read
backwards, the program of the record, the lengths of the words of the program of the expansion, the gaps of the
context, the address of the node and the side of the first letter of its source (`detTreeP`). On a sound context with a
backward word program it gives the disc of the tree with its front and its counter (`detTreeP_run`), the statement the
step of a detached node takes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CoreProg (revProgram revProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)

/-- The gaps of the context. -/
abbrev sxGaps : Program (SIn P) (List ℕ) (sinBits P) LNB :=
  (projectFirst LNB LNB).comp ((projectSecond LAccB _).comp ((projectSecond recordData _).comp (projectSecond _ sctxBits)))

/-- **The disc of the tree of a detached node, with its front and its counter**, as a program. -/
def detTreeP : Program (SIn P) (Option (TD P × ℕ)) (sinBits P) (detEvalB P) :=
  detEvalP CP sxWs sxPLens sxGaps sxI (CP.side.comp (sxDetWire KP)) sxR legP legOf hleg
    (revProgram (treeEvsP sxDetTree))

theorem detTreeP_run (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) (hc : c.Sound Cat)
    (hb : Backward c.1.program) (m : Letter) (hm : (K.detached t c.1.program w).src = [m]) :
    (detTreeP CP KP legP legOf hleg).run (((i, .detached t w), ts), c) =
      (sDetTree Cat c.1.program (legOf c.1) i (Cat.side m) t 2 c.2.2.1).map
        fun v => (tdOf Cat c.1.program v.1, v.2) := by
  have hw : (sxDetWire KP).run (((i, .detached t w), ts), c) = m := by
    rw [sxDetWire, getDP_run, sxDetSrc_run, natProgram_run, hm]
    rfl
  have hws : (sxWs (P := P)).run (((i, .detached t w), ts), c) = c.1.program := by simp [sxWs, sxR, programP_run]
  have hL : (revProgram (treeEvsP (sxDetTree (P := P)))).run (((i, .detached t w), ts), c) = rEvs t := by
    rw [revProgram_run, treeEvsP_run, rEvs_eq]
    simp [sxDetTree, sxE, ENode.fields]
  have h := detEvalP_run CP sxWs sxPLens sxGaps sxI (CP.side.comp (sxDetWire KP)) sxR legP legOf hleg
    (revProgram (treeEvsP sxDetTree)) (((i, .detached t w), ts), c) (by rw [hws]; exact hc)
    (by rw [hws]; exact hb) t hL
  rw [detTreeP, h]
  simp only [hws, Program.comp_run, CP.side_run, hw]
  rfl

end SymPlGH.Paper.Section14Record
