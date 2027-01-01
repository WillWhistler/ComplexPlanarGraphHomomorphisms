module

public import SymPlGH.Paper.Section14PlusWrapShift
public import SymPlGH.Paper.Section14PlusDiscFamilyProgram
public import SymPlGH.Even.Direct.Route.RouteStatePrograms

/-! Translating the positions and keys of a child using only its projected entries. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Record (NB stepsBits wrapKeyBits)
open SymPlGH.Record.Direct (unpairProgram unpairProgram_run)
open SymPlGH.Record.Direct.CoreProg (natPairP natPairP_run mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

/-- Retain the position and key without expanding the associated word. -/
def geomKeys (es : List GeomEntry) : List (List Step × OccKey) :=
  es.map fun e => (e.1, e.2.2)

abbrev geomKeysBits : BitEncoding (List (List Step × OccKey)) :=
  listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)

theorem geomKeys_shiftWrapEntries (u : ℕ) (es : List GeomEntry) :
    geomKeys (shiftWrapEntries u es) =
      (geomKeys es).map fun e => (e.1, shiftWrapKey u e.2) := by
  simp only [geomKeys, shiftWrapEntries, List.map_map]
  rfl

/-- Unpair the occurrence code and change just the leaf coordinate. -/
def shiftWrapKeyP : Program (ℕ × OccKey) OccKey (prodBitEncoding NB wrapKeyBits) wrapKeyBits :=
  let u := projectFirst NB wrapKeyBits
  let k := projectSecond NB wrapKeyBits
  let path := (projectSecond NB _).comp k
  let p := unpairProgram.comp ((projectSecond _ NB).comp path)
  let o := addP u ((projectFirst NB NB).comp p)
  let code := natPairP o ((projectSecond NB NB).comp p)
  ((projectFirst NB _).comp k).fanout (((projectFirst _ NB).comp path).fanout code)

theorem shiftWrapKeyP_run (u : ℕ) (k : OccKey) :
    shiftWrapKeyP.run (u, k) = shiftWrapKey u k := by
  simp only [shiftWrapKeyP, shiftWrapKey, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, unpairProgram_run, addP_run, natPairP_run]

/-- Move a list of child keys to its leaf offset in the full expression. -/
def shiftWrapKeysP : Program (ℕ × List (List Step × OccKey)) (List (List Step × OccKey))
    (prodBitEncoding NB geomKeysBits) geomKeysBits :=
  let u := projectFirst NB geomKeysBits
  let ks := projectSecond NB geomKeysBits
  mapWithProgram ks (((projectFirst stepsBits wrapKeyBits).comp (entProgram _)).fanout
    (shiftWrapKeyP.comp ((inProgram u).fanout ((projectSecond stepsBits wrapKeyBits).comp (entProgram _)))))

theorem shiftWrapKeysP_run (u : ℕ) (ks : List (List Step × OccKey)) :
    shiftWrapKeysP.run (u, ks) = ks.map fun e => (e.1, shiftWrapKey u e.2) := by
  simp only [shiftWrapKeysP, mapWithProgram_run, Program.fanout_run, Program.comp_run,
    entProgram_run, inProgram_run, projectFirst_run, projectSecond_run, shiftWrapKeyP_run]

theorem shiftWrapKeysP_run_geom (u : ℕ) (es : List GeomEntry) :
    shiftWrapKeysP.run (u, geomKeys es) = geomKeys (shiftWrapEntries u es) := by
  rw [shiftWrapKeysP_run, geomKeys_shiftWrapEntries]

end SymPlGH.Paper.Section14Composite
