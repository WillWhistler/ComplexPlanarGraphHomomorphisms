module

public import SymPlGH.Paper.Section14PlusWrapSplitFold

/-! Computing the addressed and unaddressed block lists at the lengths of the expansion. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run natProgram natProgram_run takeP takeP_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run addP addP_run)

abbrev cutPathB : BitEncoding Occ := prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB
abbrev cutBandB : BitEncoding ((ℕ × Bool) × Occ) := prodBitEncoding (prodBitEncoding NB BB) cutPathB
abbrev cutBandsB := listBitEncoding cutBandB
abbrev cutRefsB := listBitEncoding (prodBitEncoding NB BB)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (f i : Program I ℕ eI NB) (b : Program I Bool eI BB)
    (a : Program I Occ eI cutPathB) (cuts : Program I (List ℕ) eI LNB)

def cutBandP : Program CutJob ((ℕ × Bool) × Occ) cutJobB cutBandB :=
  (projectFirst _ _).fanout ((projectFirst cutPathB LNB).comp
    (projectSecond (prodBitEncoding NB BB) (prodBitEncoding cutPathB LNB)))

private theorem cutBandP_run (z : CutJob) : cutBandP.run z = cutBand z := by
  simp only [cutBandP, cutBand, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run]

/-- A bounded prefix of original nodes supplies the clock. The database is
formed once from the compressed program and the table of expansion lengths. -/
def refsAtP : Program I (List ((ℕ × Bool) × Occ)) eI cutBandsB :=
  let db := (cutDBP Cat CP).comp (ws.fanout lens)
  let tasks := singleProgram ((i.fanout b).fanout (a.fanout cuts))
  let copies := mapWithProgram (takeP f ws) (inProgram db)
  let jobs := cutFoldP.comp (tasks.fanout copies)
  mapWithProgram jobs (cutBandP.comp (entProgram cutJobB))

theorem refsAtP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x)))
    (hf : f.run x ≤ i.run x + 1) :
    (refsAtP CP ws lens f i b a cuts).run x =
      refsAt Cat (ws.run x) (f.run x) (i.run x) (b.run x) (a.run x) (cuts.run x) := by
  simp only [refsAtP, mapWithProgram_run, Program.comp_run, Program.fanout_run,
    singleProgram_run, takeP_run, entProgram_run, inProgram_run, hl, cutDBP_run, cutBandP_run]
  rw [List.map_const', cutFoldP_run, cutLayer_bands, refsAt_take Cat _ _ _ _ _ _ hf]

/-- The original block list, with the standard fuel of the node. -/
def refsCutP : Program I (List (ℕ × Bool)) eI cutRefsB :=
  let l := refsAtP CP ws lens (addP i (natProgram 1)) i b (constant eI cutPathB ([],0)) cuts
  mapWithProgram l ((projectFirst (prodBitEncoding NB BB) cutPathB).comp (entProgram cutBandB))

theorem refsCutP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (refsCutP CP ws lens i b cuts).run x =
      refsCut Cat (ws.run x) (i.run x + 1) (i.run x) (b.run x) (cuts.run x) := by
  have hf : (addP i (natProgram 1)).run x ≤ i.run x + 1 := by
    simp only [addP_run, natProgram_run, le_refl]
  simp only [refsCutP, mapWithProgram_run, refsAtP_run CP ws lens _ _ _ _ _ x hl hf,
    Program.comp_run, entProgram_run, projectFirst_run, addP_run, natProgram_run, refsAt_map]

variable (o : Program I ℕ eI NB)

/-- Subdivide the cup at the original leaf, carrying its occurrence to each block. -/
def wrapRefsP : Program I (List ((ℕ × Bool) × Occ)) eI cutBandsB :=
  let a := (projectSecond NB cutPathB).comp (bendOwnP.comp (o.fanout (i.fanout b)))
  refsAtP CP ws lens (addP i (natProgram 1)) i b a cuts

theorem wrapRefsP_run_at (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (wrapRefsP CP ws lens i b cuts o).run x =
      refsAt Cat (ws.run x) (i.run x + 1) (i.run x) (b.run x)
        ([], encB ⟨o.run x, 0, 0, b.run x⟩) (cuts.run x) := by
  have hf : (addP i (natProgram 1)).run x ≤ i.run x + 1 := by
    simp only [addP_run, natProgram_run, le_refl]
  unfold wrapRefsP
  rw [refsAtP_run CP ws lens _ _ _ _ _ x hl hf]
  simp only [addP_run, natProgram_run, Program.comp_run, Program.fanout_run,
    bendOwnP_run, projectSecond_run]

theorem wrapRefsP_run (x : I) (r : Record) (hw : ws.run x = r.program)
    (hl : lens.run x = wordLens (Cat.plusProgram r.program)) :
    (wrapRefsP CP ws lens i b cuts o).run x =
      wrapRefs Cat r (o.run x) (i.run x) (b.run x) (cuts.run x) := by
  rw [wrapRefsP_run_at CP ws lens _ _ _ _ x (by rw [hw, hl]), hw]
  rfl

end SymPlGH.Paper.Section14Composite
