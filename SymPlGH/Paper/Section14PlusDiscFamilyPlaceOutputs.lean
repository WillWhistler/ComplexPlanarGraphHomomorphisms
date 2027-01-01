module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupsCode
public import SymPlGH.Paper.Section14PlusDiscFamilyBlockCode
public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceBounds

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


variable (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (ts : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)))
  (j : Program I ℕ eI NB) (Xs : Program I (List (List SItem)) eI (listBitEncoding swBits))
  (X : Program I (List SItem) eI swBits)

/-- Insert into a disc if it is present. -/
def cupPlaceDiscP : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)) :=
  obindProgram ts [] ((optionSome _).comp
    (sInsertCupsP (inProgram W) (inProgram lens) (entProgram (dtoksBits P)) (inProgram j) (inProgram Xs)))

theorem cupPlaceDiscP_run (x : I) (ws : WordProgram) (d : Option (SDisc P))
    (hw : W.run x = Cat.plusProgram ws) (hl : lens.run x = wordLens (Cat.plusProgram ws))
    (ht : ts.run x = d.map (Disc.stoks Cat ws)) :
    (cupPlaceDiscP W lens ts j Xs).run x =
      (d.map fun a => sInsertCups Cat ws a (j.run x) (Xs.run x)).map (Disc.stoks Cat ws) := by
  rw [cupPlaceDiscP, obindProgram_run, ht]
  cases d with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some, Program.comp_run, optionSome_run]
    rw [sInsertCupsP_run Cat ws _ _ _ _ _ _ a (by rw [inProgram_run, hw])
      (by rw [inProgram_run, hl]) (by rw [entProgram_run]), inProgram_run, inProgram_run]

/-- The body accompanying a single disc. -/
def cupPlaceBodyP : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)) :=
  obindProgram ts [] ((optionSome _).comp (bodyOneP (entProgram (dtoksBits P))))

theorem cupPlaceBodyP_run (x : I) (ws : WordProgram) (d : Option (SDisc P))
    (ht : ts.run x = d.map (Disc.stoks Cat ws)) :
    (cupPlaceBodyP ts).run x = (d.map fun a => Body.disc a .nil).map (Body.stoks Cat ws) := by
  rw [cupPlaceBodyP, obindProgram_run, ht]
  cases d with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some, Program.comp_run, optionSome_run]
    rw [bodyOneP_run (Cat := Cat) ws _ _ a (by rw [entProgram_run])]

def cupPlacePortP : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)) :=
  obindProgram ts [] (sPortCupP (inProgram W) (inProgram lens) (entProgram (dtoksBits P))
    (inProgram j) (inProgram X))

theorem cupPlacePortP_run (x : I) (ws : WordProgram) (l : Option (STerm P))
    (hw : W.run x = Cat.plusProgram ws) (hl : lens.run x = wordLens (Cat.plusProgram ws))
    (ht : ts.run x = l.map (Term.stoks (P := P))) :
    (cupPlacePortP W lens ts j X).run x =
      (l.bind fun a => sPortCup Cat ws a (j.run x) (X.run x)).map (Term.stoks (P := P)) := by
  rw [cupPlacePortP, obindProgram_run, ht]
  cases l with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some]
    rw [sPortCupP_run Cat ws _ _ _ _ _ _ a (by rw [inProgram_run, hw])
      (by rw [inProgram_run, hl]) (by rw [entProgram_run]), inProgram_run, inProgram_run]

variable (ws : Program I WordProgram eI programBits) (G : Program I (List ℕ) eI LNB)
  (p : Program I ℕ eI NB) (parts : Program I (TokParts P) eI (tokPartsBits P))

def cupPlaceAt (Cat : PlusCatalogue P) (ws : WordProgram) (G : List ℕ) (p : ℕ) (s : SNodeParts P)
    (n : ℕ) : SNodeParts P :=
  let d := s.disc.map fun a => sInsertCups Cat ws a n (sCupBlocks Cat ws p G)
  ⟨d, d.map fun a => .disc a .nil, s.port.bind fun t => sPortCup Cat ws t n (sNodeW Cat ws p)⟩

def cupPlaceAtP : Program I (TokParts P) eI (tokPartsBits P) :=
  let disc := (projectFirst _ _).comp parts
  let port := (projectSecond _ _).comp ((projectSecond _ _).comp parts)
  let d := cupPlaceDiscP W lens disc j (sCupBlocksP CP ws lens p G)
  d.fanout ((cupPlaceBodyP d).fanout (cupPlacePortP W lens port j (sNodeWP CP ws p)))

theorem cupPlaceAtP_run (x : I) (s : SNodeParts P) (hw : W.run x = Cat.plusProgram (ws.run x))
    (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x)))
    (ht : parts.run x = s.toks Cat (ws.run x)) :
    (cupPlaceAtP CP W lens j ws G p parts).run x =
      (cupPlaceAt Cat (ws.run x) (G.run x) (p.run x) s (j.run x)).toks Cat (ws.run x) := by
  let disc := (projectFirst _ _).comp parts
  let port := (projectSecond _ _).comp ((projectSecond _ _).comp parts)
  have hd := cupPlaceDiscP_run W lens disc j (sCupBlocksP CP ws lens p G) x _ s.disc hw hl
    (by simp only [disc, Program.comp_run, ht, projectFirst_run, SNodeParts.toks])
  rw [sCupBlocksP_run CP ws lens p G x hl] at hd
  have hb := cupPlaceBodyP_run _ x _ _ hd
  have hp := cupPlacePortP_run W lens port j (sNodeWP CP ws p) x _ s.port hw hl
    (by simp only [port, Program.comp_run, ht, projectSecond_run, SNodeParts.toks])
  rw [sNodeWP_run] at hp
  simp only [cupPlaceAtP, Program.fanout_run, cupPlaceAt, SNodeParts.toks]
  exact Prod.ext hd (Prod.ext hb hp)


end SymPlGH.Paper.Section14Record
