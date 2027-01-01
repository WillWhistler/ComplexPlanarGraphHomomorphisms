module

public import SymPlGH.Paper.Section14PlusWrapGapBase
public import SymPlGH.Paper.Section14PlusWrapItemGaps

/-! The positions kept open in all fronts, from the legs and the word length table. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run inProgram inProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run addP addP_run subP subP_run)

variable {I : Type} {eI : BitEncoding I}

/-- Append each gap shifted by each nonnegative difference, keeping multiplicities. -/
def shiftedGapsP (l : Program I (List ℕ) eI LNB) : Program I (List ℕ) eI LNB :=
  appP l (flatMapWithProgram l (flatMapWithProgram (inProgram l)
    (mapWithProgram (inProgram (inProgram l))
      (addP (inProgram (inProgram (entProgram NB)))
        (subP (inProgram (entProgram NB)) (entProgram NB))))))

theorem shiftedGapsP_run (l : Program I (List ℕ) eI LNB) (x : I) :
    (shiftedGapsP l).run x = l.run x ++ (l.run x).flatMap fun a => (l.run x).flatMap fun b =>
      (l.run x).map fun c => a + (b - c) := by
  simp only [shiftedGapsP, appP_run, flatMapWithProgram_run, mapWithProgram_run,
    addP_run, subP_run, entProgram_run, inProgram_run]

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)
    (r : Program I Record eI recordData)
    (legs : Program I (List (Option (List Item × List Item))) eI LAccB)
    (lens : Program I (List ℕ) eI LNB)

def recordGapBaseP : Program I (List ℕ) eI LNB :=
  gapBaseP (exprsP r)
    (itemGapsP CP (inProgram (programP r)) (inProgram lens) (inProgram legs) (entProgram NB))

def gapPlanP : Program I (List ℕ) eI LNB := shiftedGapsP (recordGapBaseP CP r legs lens)

variable (x : I) (K : RecordKit)
  (ht : legs.run x = legsFrom K (r.run x).program [] (r.run x).exprs)
  (hl : lens.run x = wordLens (Cat.plusProgram (r.run x).program))

include ht hl

theorem recordGapBaseP_run :
    (recordGapBaseP CP r legs lens).run x = Record.gapBase Cat K (r.run x) := by
  unfold recordGapBaseP
  rw [gapBaseP_run, exprsP_run, Record.gapBase]
  congr 1
  funext i
  cases (r.run x).exprs[i]? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    have hj (j : ℕ) :
        (itemGapsP CP (inProgram (programP r)) (inProgram lens) (inProgram legs) (entProgram NB)).run
          (j,x) = Record.itemGaps Cat K (r.run x) j :=
      itemGapsP_run_record CP (inProgram (programP r)) (inProgram lens) (inProgram legs)
        (entProgram NB) (j,x) K (r.run x) rfl hl ht
    simp only [hj]

theorem gapPlanP_run :
    (gapPlanP CP r legs lens).run x = Record.gapPlan Cat K (r.run x) := by
  rw [gapPlanP, shiftedGapsP_run, recordGapBaseP_run CP r legs lens x K ht hl]
  rfl

end SymPlGH.Paper.Section14Composite
