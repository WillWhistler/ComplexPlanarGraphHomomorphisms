module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceOutputs

/-! The symbolic node program for placing a cup (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run entProgram entProgram_run
  wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)
  {I : Type} {eI : BitEncoding I}


variable (ws W : Program I WordProgram eI programBits)
  (lens G : Program I (List ℕ) eI LNB) (p n : Program I ℕ eI NB)
  (leg : Program I (Option (List Item × List Item)) eI OLegsB)
  (parts : Program I (TokParts P) eI (tokPartsBits P))

/-- Cut on the original word, before measuring the expansion of its prefix. -/
def placeItemsP : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram leg ([], []) (splitP (inProgram (wordLensProgram.comp ws)) (inProgram n) tgtE)

theorem placeItemsP_run (x : I) :
    (placeItemsP ws n leg).run x = (leg.run x).bind fun la => splitItems (ws.run x) (n.run x) la.2 := by
  simp only [placeItemsP, obindProgram_run, splitP_run, inProgram_run, Program.comp_run,
    wordLensProgram_run, splitItems_eq, tgtE, projectSecond_run, entProgram_run]

/-- Test the item cut. On success spell its prefix only as a length. -/
def placeItemsPartsP : Program I (TokParts P) eI (tokPartsBits P) :=
  let j := sWLenP (inProgram lens) (portsP CP (inProgram ws) srcE)
  optCase (placeItemsP ws n leg) ([], [])
    (cupPlaceAtP CP (inProgram W) (inProgram lens) j (inProgram ws)
      (inProgram G) (inProgram p) (inProgram parts)) (constant _ _ tokNone)

theorem placeItemsPartsP_run (x : I) (s : SNodeParts P) (hw : W.run x = Cat.plusProgram (ws.run x))
    (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x)))
    (ht : parts.run x = s.toks Cat (ws.run x)) :
    (placeItemsPartsP CP ws W lens G p n leg parts).run x =
      (sPlaceCupParts Cat (ws.run x) (fun _ => leg.run x) (G.run x) (fun _ => s)
        (p.run x) 0 (n.run x)).toks Cat (ws.run x) := by
  rw [placeItemsPartsP, optCase_run, placeItemsP_run, sPlaceCupParts]
  cases h : (leg.run x).bind (fun la => splitItems (ws.run x) (n.run x) la.2) with
  | none => rfl
  | some c =>
    dsimp only
    rw [cupPlaceAtP_run CP _ _ _ _ _ _ _ _ s (by simp only [inProgram_run, hw])
      (by simp only [inProgram_run, hl]) (by simp only [inProgram_run, ht])]
    rw [sWLenP_run (Cat := Cat) (ws.run x) _ _ _ (by rw [inProgram_run, hl]), portsProgram_run]
    simp only [inProgram_run, srcE, Program.comp_run, entProgram_run, projectFirst_run,
      cupPlaceAt, Option.map_map, Function.comp_def]


end SymPlGH.Paper.Section14Record
