module

public import SymPlGH.Paper.Section14PlusDiscFamilyRows
public import SymPlGH.Paper.Section14PlusDiscFamilyFold
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain

/-! Marked entries of the symbolic disc fold (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run enumProgram enumProgram_run)

/-- Compute the marks once, then attach the flag and retained context to each
node in its original position. -/
def discMarkedRowsP : Program SDiscCtx (List SElem) sctxBits (listBitEncoding selemBits) :=
  let r : Program SDiscCtx Record sctxBits recordData := projectFirst _ _
  let ctx := projectSecond LNB sctxBits
  let node := entProgram (eI := prodBitEncoding LNB sctxBits) (prodBitEncoding NB enodeBits)
  let flag := memP ((projectFirst NB enodeBits).comp node) (inProgram (projectFirst LNB sctxBits))
  (mapWithProgram (enumProgram (exprsP (r.comp ctx)))
    ((flag.fanout node).fanout (inProgram ctx))).comp
      ((rMarks.comp r).fanout (Program.identity sctxBits))

theorem discMarkedRowsP_run (c : SDiscCtx) :
    discMarkedRowsP.run c = (discMarkedRows c.1).map fun x => (x, c) := by
  simp only [discMarkedRowsP, Program.comp_run, Program.fanout_run, Program.identity_run,
    mapWithProgram_run, enumProgram_run, exprsP_run, projectFirst_run, projectSecond_run,
    memP_run, inProgram_run, entProgram_run, rMarks_run, discMarkedRows]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.length_map, List.length_range] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]


end SymPlGH.Paper.Section14Record
