module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14PlusWrapGaps

/-!
# Programs for symbolic ports and the blocks of a placed cup

The node lookup respects the empty address outside the program. The cup
blocks are read directly from the cut references and the length table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (PB RB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run lengthProgram lengthProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (ltP ltP_run singleProgram singleProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
  (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (p : Program I ℕ eI NB) (b : Program I Bool eI BB) (G : Program I (List ℕ) eI LNB)

/-- Look up a port with its orientation, using the empty port past the end. -/
def sNodePortP : Program I SItem eI PB :=
  ifProgram (ltP p (lengthProgram ws)) ((flatAddrP CP ws p).fanout b)
    ((emptyAddrP CP ws).fanout (constant eI BB false))

theorem sNodePortP_run (x : I) :
    (sNodePortP CP ws p b).run x = sNodePort Cat (ws.run x) (p.run x) (b.run x) := by
  simp only [sNodePortP, ifProgram_run, ltP_run, lengthProgram_run, decide_eq_true_eq,
    Program.fanout_run, flatAddrP_run, emptyAddrP_run, constant_run, sNodePort]

/-- The symbolic string of a node is its forward port. -/
def sNodeWP : Program I (List SItem) eI RB :=
  singleProgram (sNodePortP CP ws p (constant eI BB false))

theorem sNodeWP_run (x : I) : (sNodeWP CP ws p).run x = sNodeW Cat (ws.run x) (p.run x) := by
  rw [sNodeWP, singleProgram_run, sNodePortP_run, constant_run]
  rfl

/-- Convert the directed references of the cup subdivision to symbolic strings. -/
def sCupBlocksP : Program I (List (List SItem)) eI (listBitEncoding RB) :=
  mapWithProgram (cupBlockRefsP CP ws lens p G)
    (singleProgram (sNodePortP CP (inProgram ws)
      ((projectFirst NB BB).comp (entProgram PB)) ((projectSecond NB BB).comp (entProgram PB))))

theorem sCupBlocksP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (sCupBlocksP CP ws lens p G).run x = sCupBlocks Cat (ws.run x) (p.run x) (G.run x) := by
  simp only [sCupBlocksP, mapWithProgram_run, cupBlockRefsP_run CP ws lens p G x hl,
    singleProgram_run, sNodePortP_run, inProgram_run, Program.comp_run, entProgram_run,
    projectFirst_run, projectSecond_run, sCupBlocks]

/-- Spelling the computed symbolic blocks gives the original cup blocks in order. -/
theorem sCupBlocksP_spell (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    ((sCupBlocksP CP ws lens p G).run x).map (spellW Cat (ws.run x)) =
      cupBlocks Cat (ws.run x) (p.run x) (G.run x) := by
  rw [sCupBlocksP_run CP ws lens p G x hl, sCupBlocks_spell]

end SymPlGH.Paper.Section14Record
