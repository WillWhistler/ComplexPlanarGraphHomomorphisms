module

public import SymPlGH.Paper.Section14PlusDiscFamilyGapFold
public import SymPlGH.Paper.Section14PlusDiscFamilyGapRun

/-! A bounded program testing placeability of a single insertion. -/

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

/-- Project the placeability bit from the final scan. -/
def sPlaceableP : Program I Bool eI BB :=
  let scan := (constant eI (dtoksBits P) []).fanout (ts.fanout n)
  let initial := scan.fanout (constant eI BB true)
  let last := gapFoldP.comp (((W.fanout lens).fanout initial).fanout ts)
  (projectSecond (cupScanB P) BB).comp ((projectSecond gapFixedB (gapScanB P)).comp last)

theorem sPlaceableP_run_iter (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d) :
    (sPlaceableP W lens ts n).run x =
      ((gapTick Cat ws)^[(Disc.stoks Cat ws d).length] (([], Disc.stoks Cat ws d, n.run x), true)).2 := by
  simp only [sPlaceableP, Program.comp_run, projectSecond_run, Program.fanout_run, constant_run, hw, hl, ht]
  change (gapFoldP.run ((gapFixed Cat ws, gapStart (Disc.stoks Cat ws d) (n.run x)),
    Disc.stoks Cat ws d)).2.2 = _
  rw [gapFoldP_run Cat ws d (n.run x)]
  rfl

/-- The bounded test agrees with symbolic placeability for every input disc. -/
theorem sPlaceableP_run (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d) :
    (sPlaceableP W lens ts n).run x = sPlaceable Cat ws d (n.run x) :=
  (sPlaceableP_run_iter Cat ws W lens ts n x d hw hl ht).trans (gapTick_placeable Cat ws d (n.run x))


end SymPlGH.Paper.Section14Record
