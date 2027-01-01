module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupFold
public import SymPlGH.Paper.Section14PlusDiscFamilyScanRun

/-! Single cup insertion as a bounded program on the prefix encoding of a disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (Cat : PlusCatalogue P) (ws : WordProgram)
    (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (ts : Program I (List (DTok P)) eI (dtoksBits P)) (n : Program I ℕ eI NB)
    (X : Program I (List SItem) eI swBits)

/-- Run a bounded descent and project the output tokens from the final scan. -/
def sInsertCupP : Program I (List (DTok P)) eI (dtoksBits P) :=
  let fixed := W.fanout (lens.fanout X)
  let initial := (constant eI (dtoksBits P) []).fanout (ts.fanout n)
  let last := cupFoldP.comp ((fixed.fanout initial).fanout ts)
  (projectFirst (dtoksBits P) _).comp ((projectSecond cupFixedB (cupScanB P)).comp last)

theorem sInsertCupP_run_of (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d)
    (hscan : (cupTick Cat ws (X.run x))^[(Disc.stoks Cat ws d).length] ([], Disc.stoks Cat ws d, n.run x) =
      (Disc.stoks Cat ws (sInsertCup Cat ws d (n.run x) (X.run x)), [], 0)) :
    (sInsertCupP W lens ts n X).run x = Disc.stoks Cat ws (sInsertCup Cat ws d (n.run x) (X.run x)) := by
  simp only [sInsertCupP, Program.comp_run, projectFirst_run, projectSecond_run, Program.fanout_run,
    constant_run, hw, hl, ht]
  change (cupFoldP.run ((cupFixed Cat ws (X.run x), [], Disc.stoks Cat ws d, n.run x),
    Disc.stoks Cat ws d)).2.1 = _
  rw [cupFoldP_run Cat ws (X.run x) d (n.run x) hscan]

/-- The program realizes symbolic cup insertion on the tokens of any input disc. -/
theorem sInsertCupP_run (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d) :
    (sInsertCupP W lens ts n X).run x = Disc.stoks Cat ws (sInsertCup Cat ws d (n.run x) (X.run x)) :=
  sInsertCupP_run_of Cat ws W lens ts n X x d hw hl ht (cupTick_inserts Cat ws d (n.run x) (X.run x))


end SymPlGH.Paper.Section14Record
