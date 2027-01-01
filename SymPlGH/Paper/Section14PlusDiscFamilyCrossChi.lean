module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapAsm

/-! Token programs for the colour crossings and the port of a detached branch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}
    (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (s : Program I Bool eI BB)
    (q : Program I (ℕ × Bool) eI PB)

/-- Cross a single symbolic port past the dual colour, branch and loop. -/
def sChiTermTP : Program I (List (DTok P)) eI (dtoksBits P) :=
  let dual := sLetP CP ws (sColourLetterP (Cat := Cat) s true)
  let colour := sLetP CP ws (sColourLetterP (Cat := Cat) s false)
  let cross := atomToksP (crossPieceP CP ws q s false)
  let dualCross := atomToksP (crossPieceP CP ws q s true)
  compToksP
    (tensToksP (identToksP (consP dual (singleProgram colour))) cross)
    (compToksP
      (tensToksP (identToksP (singleProgram dual)) (tensToksP cross (identToksP (singleProgram colour))))
      (tensToksP dualCross (identToksP (consP colour (singleProgram colour)))))

theorem sChiTermTP_run (x : I) :
    (sChiTermTP CP ws s q).run x = Term.stoks (sChiTerm Cat (ws.run x) (s.run x) [q.run x]) := by
  simp [sChiTermTP, sChiTerm, stoks_comp, stoks_tensor, crossPieceP_false, crossPieceP_true, sLets]

/-- Translate the three letters of the detached port to their symbolic addresses. -/
def sDetPortP : Program I (List SItem) eI swBits :=
  sLetsP CP ws (ifProgram s (constant eI WB (detPort Cat true)) (constant eI WB (detPort Cat false)))

theorem sDetPortP_run (x : I) :
    (sDetPortP CP ws s).run x = sDetPort Cat (ws.run x) (s.run x) := by
  cases h : s.run x <;> simp [sDetPortP, ifProgram_run, constant_run, h, sDetPort]


end SymPlGH.Paper.Section14Record
