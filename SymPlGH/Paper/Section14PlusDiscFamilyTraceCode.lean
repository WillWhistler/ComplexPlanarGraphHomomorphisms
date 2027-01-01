module

public import SymPlGH.Paper.Section14PlusDiscFamilyTrackFold
public import SymPlGH.Paper.Section14PlusDiscFamilyTrackRun

/-! A bounded program for the position trace of a single insertion. -/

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

/-- Project the path and terminal action from the final tracked state. -/
def sInsTraceP : Program I CupTrace eI cupTraceB :=
  let scan := (constant eI (dtoksBits P) []).fanout (ts.fanout n)
  let initial := scan.fanout (constant eI cupTraceB ([], 0))
  let last := trackFoldP.comp (((W.fanout lens).fanout initial).fanout ts)
  (projectSecond (cupScanB P) cupTraceB).comp ((projectSecond trackFixedB (trackedScanB P)).comp last)

theorem sInsTraceP_run_iter (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d) :
    (sInsTraceP W lens ts n).run x =
      ((trackedTick Cat ws)^[(Disc.stoks Cat ws d).length] (([], Disc.stoks Cat ws d, n.run x), [], 0)).2 := by
  simp only [sInsTraceP, Program.comp_run, projectSecond_run, Program.fanout_run, constant_run, hw, hl, ht]
  change (trackFoldP.run ((trackFixed Cat ws, trackStart (Disc.stoks Cat ws d) (n.run x)),
    Disc.stoks Cat ws d)).2.2 = _
  rw [trackFoldP_run Cat ws d (n.run x)]
  rfl

/-- The bounded path program agrees with the symbolic trace for every input disc. -/
theorem sInsTraceP_run (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d) :
    (sInsTraceP W lens ts n).run x = sInsTrace Cat ws d (n.run x) :=
  (sInsTraceP_run_iter Cat ws W lens ts n x d hw hl ht).trans (trackedTick_inserts Cat ws d (n.run x))


end SymPlGH.Paper.Section14Record
