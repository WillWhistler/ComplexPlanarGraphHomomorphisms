module

public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs
public import SymPlGH.Evaluation.Odd.Record.LabelSegments
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# The program of the definitions before the nodes

Lemma 12.9 (the leaves of the support fold read the fibres of their readings),
with the quotient lemma (Lemma 12.4).

The definitions before the nodes of the fold are the fibres of the readings of the labels, followed by further
definitions (`preDefsProgram`): the fibres as a program of the readings (`fibreDefsProgram`, `fibreDefsProgram_run`), and the facts of
the fold on the whole list from those of the further definitions after the fibres, on a preserved domain where the
labels of the readings are label congruences (`preFacts_preDefs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef foldDefsBits foldDefBits fibreRefBits frameDefBits
  FoldRel)
open SymPlGH.Record.Direct.CompileProg (NB)
open EvenProg (consP consP_run appP appP_run)

section Program

variable {I : Type} {eI : BitEncoding I} {r : ℕ}

/-- The fibre of a value of a reading, the label of the reading retained. -/
def fibreDefProgram : Program (Fin r × ℕ) (FoldDef r) (prodBitEncoding (finBitEncoding r) NB) (foldDefBits r) :=
  (constant _ frameDefBits []).fanout ((optionSome (fibreRefBits r)).comp
    ((constant _ NB 0).fanout ((projectSecond _ _).fanout (projectFirst _ _))))

/-- The fibres of the values of a reading. -/
def readingFibresProgram :
    Program (ℕ × List (Fin r)) (FoldDefs r) (prodBitEncoding NB (listBitEncoding (finBitEncoding r)))
      (foldDefsBits r) :=
  (mapFramedList fibreDefProgram).comp ((attachRetainedToFramedList (finBitEncoding r) NB).comp
    ((projectSecond _ _).fanout (projectFirst _ _)))

/-- **The definitions of the fibres of the readings as a program**: the domain, the empty union and the fibres of the
values of the readings read off the input. -/
def fibreDefsProgram (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) :
    Program I (FoldDefs r) eI (foldDefsBits r) :=
  consP (constant _ (foldDefBits r) ([([], [])], none)) (consP (constant _ (foldDefBits r) ([], none))
    ((flattenFramedList (foldDefBits r)).comp ((mapFramedList readingFibresProgram).comp rdsProgram)))

/-- Running `fibreDefsProgram` gives the fibre definitions of the readings. -/
theorem fibreDefsProgram_run (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r)) (i : I) :
    (fibreDefsProgram rdsProgram).run i = fibreDefs id (rdsProgram.run i) := by
  simp only [fibreDefsProgram, consP_run, constant_run, Program.comp_run, mapFramedList_run, flattenFramedList_run,
    fibreDefs, List.flatMap_def]
  congr 2
  refine congrArg List.flatten (List.map_congr_left fun lv _ => ?_)
  simp only [readingFibresProgram, fibreDefProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectFirst_run, projectSecond_run, List.map_map]
  rfl

/-- **The definitions before the nodes as a program**: the fibres of the readings, then the further definitions. -/
def preDefsProgram (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r))
    (restP : Program I (FoldDefs r) eI (foldDefsBits r)) : Program I (FoldDefs r) eI (foldDefsBits r) :=
  appP (fibreDefsProgram rdsProgram) restP

/-- Running `preDefsProgram` gives the fibre definitions followed by the remaining definitions. -/
theorem preDefsProgram_run (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsBits r))
    (restP : Program I (FoldDefs r) eI (foldDefsBits r)) (i : I) :
    (preDefsProgram rdsProgram restP).run i = fibreDefs id (rdsProgram.run i) ++ restP.run i := by
  rw [preDefsProgram, appP_run, fibreDefsProgram_run]

end Program

section Facts

variable {n q r : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin n → Fin q) → Prop}
  {lab : ℕ → (Fin n → Fin q) → Fin r}

/-- **The definitions before the nodes have the facts of the fold** (Section 12): the fibres of the readings on a
preserved domain where the labels of the readings are label congruences, and the further definitions with the facts of
the fold after the fibres. -/
theorem preFacts_preDefs (rds : List (ℕ × List (Fin r))) (rest : FoldDefs r) (hdom : PreservesRelation op dom)
    (hcong : ∀ lv ∈ rds, LabelCongruence op dom (lab lv.1))
    (hrest : PreFacts op dom lab (fibreDefs id rds ++ rest) (fibreDefs id rds).length rest) :
    PreFacts op dom lab (fibreDefs id rds ++ rest) 0 (fibreDefs id rds ++ rest) :=
  PreFacts.append (preFacts_fibreDefs rds rest hdom hcong) (by rw [Nat.zero_add]; exact hrest)

end Facts

end SymPlGH.Evaluation.Odd.Record
