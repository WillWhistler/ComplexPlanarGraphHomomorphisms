module

public import SymPlGH.Paper.Section14PlusWrapShiftProgram
public import SymPlGH.Paper.Section14PlusWrapSplitProgram

/-! Programs for the positions of wraps in the key lists of the composite. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

variable {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}
    (markers : Program I (List A) eI (listBitEncoding eA))

/-- Four steps per outer wrap, one copy per marker. -/
def p36WrapStepsP : Program I (List Step) eI stepsBits :=
  flatMapWithProgram markers (constant _ stepsBits [.compR, .compR, .tens_r, .tens_l])

theorem p36WrapStepsP_run (x : I) :
    (p36WrapStepsP markers).run x = p36WrapSteps (markers.run x).length := by
  rw [p36WrapStepsP, flatMapWithProgram_run]
  induction markers.run x with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, p36WrapSteps, List.flatMap_cons, constant_run, ih]

/-- One right move per preceding item. -/
def tensRsP : Program I (List Step) eI stepsBits :=
  mapWithProgram markers (constant _ stepBits .tens_r)

theorem tensRsP_run (x : I) : (tensRsP markers).run x = tensRs (markers.run x).length := by
  rw [tensRsP, mapWithProgram_run]
  induction markers.run x with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, tensRs, List.map_cons, constant_run, ih]

/-- Add a common prefix to all positions of a key list. -/
def prefKeysP (p : Program I (List Step) eI stepsBits)
    (ks : Program I (List (List Step × OccKey)) eI geomKeysBits) :
    Program I (List (List Step × OccKey)) eI geomKeysBits :=
  let key := entProgram (prodBitEncoding stepsBits wrapKeyBits)
  mapWithProgram ks ((appP (inProgram p) ((projectFirst stepsBits wrapKeyBits).comp key)).fanout
    ((projectSecond stepsBits wrapKeyBits).comp key))

theorem prefKeysP_run (p : Program I (List Step) eI stepsBits)
    (ks : Program I (List (List Step × OccKey)) eI geomKeysBits) (x : I) :
    (prefKeysP p ks).run x = (ks.run x).map fun k => (p.run x ++ k.1, k.2) := by
  simp only [prefKeysP, mapWithProgram_run, Program.fanout_run, appP_run, inProgram_run,
    Program.comp_run, entProgram_run, projectFirst_run, projectSecond_run]

theorem prefKeysP_run_geom (p : Program I (List Step) eI stepsBits)
    (ks : Program I (List (List Step × OccKey)) eI geomKeysBits) (x : I)
    (es : List GeomEntry) (hk : ks.run x = geomKeys es) :
    (prefKeysP p ks).run x = geomKeys (prefE (p.run x) es) := by
  rw [prefKeysP_run, hk]
  simp only [geomKeys, prefE, List.map_map]
  rfl

end SymPlGH.Paper.Section14Composite
