module

public import SymPlGH.Paper.Section14PlusWrapKeys

/-! Reading the occurrence keys of all blocks of a cut crossing, without expanding the blocks. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run idxsProgram idxsProgram_run takeP takeP_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (o i : Program I ℕ eI NB) (b : Program I Bool eI BB) (cuts : Program I (List ℕ) eI LNB)

/-- Take one band of the addressed list and replace its node by the flattened address. -/
def wrapBandKeyP (bands : Program I (List ((ℕ × Bool) × Occ)) eI cutBandsB)
    (j : Program I ℕ eI NB) : Program I OccKey eI wrapKeyBits :=
  let z := getDP j bands ((0, false), ([], 0))
  let n := (projectFirst NB BB).comp ((projectFirst _ cutPathB).comp z)
  (flatAddrP CP ws n).fanout ((projectSecond _ cutPathB).comp z)

theorem wrapBandKeyP_run (bands : Program I (List ((ℕ × Bool) × Occ)) eI cutBandsB)
    (j : Program I ℕ eI NB) (x : I) :
    (wrapBandKeyP CP ws bands j).run x =
      let z := (bands.run x).getD (j.run x) ((0, false), ([], 0))
      (Cat.flatAddr (ws.run x) z.1.1, z.2) := by
  simp only [wrapBandKeyP, Program.fanout_run, flatAddrP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, getDP_run]

/-- The key at any block index, with the same default as `wrapBlockKey`. -/
def wrapBlockKeyP (j : Program I ℕ eI NB) : Program I OccKey eI wrapKeyBits :=
  wrapBandKeyP CP ws (wrapRefsP CP ws lens i b cuts o) j

theorem wrapBlockKeyP_run (j : Program I ℕ eI NB) (x : I) (r : Record) (hw : ws.run x = r.program)
    (hl : lens.run x = wordLens (Cat.plusProgram r.program)) :
    (wrapBlockKeyP CP ws lens o i b cuts j).run x =
      wrapBlockKey Cat r (o.run x) (i.run x) (b.run x) (cuts.run x) (j.run x) := by
  rw [wrapBlockKeyP, wrapBandKeyP_run, wrapRefsP_run CP ws lens i b cuts o x r hw hl, hw]
  rfl

/-- Enumerate depths using the block list. Both lists are supplied once, outside the map. -/
def crossKeysFromListsP : Program (WordProgram × List (ℕ × Bool) × List ((ℕ × Bool) × Occ))
    (List (List Step × OccKey)) (prodBitEncoding programBits (prodBitEncoding cutRefsB cutBandsB)) geomKeysBits :=
  let w := projectFirst programBits (prodBitEncoding cutRefsB cutBandsB)
  let lists := projectSecond programBits (prodBitEncoding cutRefsB cutBandsB)
  let refs := (projectFirst cutRefsB cutBandsB).comp lists
  let bands := (projectSecond cutRefsB cutBandsB).comp lists
  mapWithProgram ((idxsProgram (prodBitEncoding NB BB)).comp refs)
    ((p36WrapStepsP (takeP (entProgram NB) (inProgram refs))).fanout
      (wrapBandKeyP CP (inProgram w) (inProgram bands) (entProgram NB)))

/-- The positions and occurrence keys, in the order of the wraps of the crossing. -/
def crossWrapsKeysP : Program I (List (List Step × OccKey)) eI geomKeysBits :=
  (crossKeysFromListsP CP).comp
    (ws.fanout ((refsCutP CP ws lens i b cuts).fanout (wrapRefsP CP ws lens i b cuts o)))

theorem crossWrapsKeysP_run (x : I) (r : Record) (hw : ws.run x = r.program)
    (hl : lens.run x = wordLens (Cat.plusProgram r.program)) :
    (crossWrapsKeysP CP ws lens o i b cuts).run x =
      geomKeys (crossWrapsE Cat r (o.run x) (i.run x) (b.run x) (cuts.run x)) := by
  have hl' : lens.run x = wordLens (Cat.plusProgram (ws.run x)) := by rw [hw, hl]
  rw [crossWrapsKeysP, Program.comp_run, Program.fanout_run, Program.fanout_run,
    refsCutP_run CP ws lens i b cuts x hl', wrapRefsP_run CP ws lens i b cuts o x r hw hl, hw]
  simp only [crossKeysFromListsP, mapWithProgram_run, Program.comp_run, idxsProgram_run,
    projectFirst_run, projectSecond_run, geomKeys, crossWrapsE, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [Program.fanout_run, p36WrapStepsP_run, takeP_run, entProgram_run, inProgram_run,
    Program.comp_run, projectFirst_run, projectSecond_run, List.length_take,
    min_eq_left (List.mem_range.mp hj).le, wrapBandKeyP_run, Function.comp_apply, wrapBlockKey]

end SymPlGH.Paper.Section14Composite
