module

public import SymPlGH.Paper.Section14PlusWrapSplitProgram
public import SymPlGH.Paper.Section14CompositeNodes

/-! Item gap positions from the table of expanded port lengths. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CompileProg (PB optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run takeP takeP_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (l : Program I (List Item) eI ItemsB)

/-- Sum lengths over the ports. The default for an out-of-range port is zero. -/
def discLettersLenP : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram (portsP CP ws l)
    (getDP ((projectFirst NB BB).comp (entProgram PB)) (inProgram lens) 0))

theorem discLettersLenP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (discLettersLenP CP ws lens l).run x = (discLetters Cat (ws.run x) (l.run x)).length := by
  simp only [discLettersLenP, Program.comp_run, naturalListSum_run, mapWithProgram_run,
    portsProgram_run, getDP_run, inProgram_run, entProgram_run, projectFirst_run, hl,
    discLetters, PlusCatalogue.pws, List.length_flatMap, length_portWordAt_lens]

/-- All prefix lengths of the target, including the empty and full prefixes. -/
def itemPrefixGapsP : Program I (List ℕ) eI LNB :=
  mapWithProgram ((framedRangeSucc itemBits).comp l)
    (discLettersLenP CP (inProgram ws) (inProgram lens) (takeP (entProgram NB) (inProgram l)))

theorem itemPrefixGapsP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (itemPrefixGapsP CP ws lens l).run x =
      (List.range ((l.run x).length + 1)).map fun n =>
        (discLetters Cat (ws.run x) ((l.run x).take n)).length := by
  rw [itemPrefixGapsP, mapWithProgram_run, Program.comp_run, framedRangeSucc_run]
  apply List.map_congr_left
  intro n _
  rw [discLettersLenP_run CP _ _ _ _ (by simp only [inProgram_run, hl])]
  simp only [takeP_run, entProgram_run, inProgram_run]

variable (legs : Program I (List (Option (List Item × List Item))) eI LAccB) (j : Program I ℕ eI NB)

/-- A missing target supplies no gaps. A present empty target supplies the gap zero. -/
def itemGapsP : Program I (List ℕ) eI LNB :=
  optCase (getDP j legs none) ([], [])
    (itemPrefixGapsP CP (inProgram ws) (inProgram lens) ((projectSecond ItemsB ItemsB).comp (entProgram LegsB)))
    (constant _ LNB [])

theorem itemGapsP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (itemGapsP CP ws lens legs j).run x =
      match (legs.run x).getD (j.run x) none with
      | some (_, T) => (List.range (T.length + 1)).map fun n => (discLetters Cat (ws.run x) (T.take n)).length
      | none => [] := by
  rw [itemGapsP, optCase_run, getDP_run]
  cases (legs.run x).getD (j.run x) none with
  | none => exact constant_run _ _ _ _
  | some p =>
    obtain ⟨S, T⟩ := p
    dsimp only
    rw [itemPrefixGapsP_run CP _ _ _ _ (by simp only [inProgram_run, hl])]
    simp only [Program.comp_run, entProgram_run, projectSecond_run, inProgram_run]

theorem itemGapsP_run_record (x : I) (K : RecordKit) (r : Record) (hw : ws.run x = r.program)
    (hl : lens.run x = wordLens (Cat.plusProgram r.program))
    (ht : legs.run x = legsFrom K r.program [] r.exprs) :
    (itemGapsP CP ws lens legs j).run x = Record.itemGaps Cat K r (j.run x) := by
  rw [itemGapsP_run CP ws lens legs j x (by rw [hw, hl]), hw, ht]
  rfl

end SymPlGH.Paper.Section14Composite
