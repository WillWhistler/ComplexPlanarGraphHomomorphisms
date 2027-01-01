module

public import SymPlGH.Paper.Section14PlusDiscFamilyROff

/-! Station lists in family order, using the right offsets of the retained entries (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run
  mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {E I H Ω : Type} [Group H] [Fintype H] [Fintype Ω] {eI : BitEncoding I} {eE : BitEncoding E}
    (ep : Program I (List E) eI (listBitEncoding eE))
    (op : Program I (List H) eI (listBitEncoding (finTypeBits H)))
    (st : H → List Ω)

/-- Enumerate the entries, look up each offset at the same index, and emit
the stations of that offset paired with the entry. -/
def rOffStationsP : Program I (List (E × Ω)) eI (listBitEncoding (prodBitEncoding eE (finTypeBits Ω))) :=
  let row := entProgram (eI := eI) (prodBitEncoding NB eE)
  let j := (projectFirst NB eE).comp row
  let entry := (projectSecond NB eE).comp row
  let offset := getDP j (inProgram op) 1
  let stations := (ofFiniteDomain (finTypeBits H) (listBitEncoding (finTypeBits Ω)) st).comp offset
  flatMapWithProgram (enumProgram ep)
    (mapWithProgram stations ((inProgram entry).fanout (entProgram (finTypeBits Ω))))

theorem rOffStationsP_run (x : I) {L : Type} (l : List L) (e : L → E) (o : L → H)
    (he : ep.run x = l.map e) (ho : op.run x = l.map o) :
    (rOffStationsP ep op st).run x =
      l.flatMap fun a => (st (o a)).map fun ω => (e a, ω) := by
  simp only [rOffStationsP, flatMapWithProgram_run, enumProgram_run, mapWithProgram_run,
    Program.comp_run, Program.fanout_run, getDP_run, inProgram_run, entProgram_run,
    projectFirst_run, projectSecond_run, ofFiniteDomain_run, he, ho, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro j _ h
    have hj : j < (l.map o).length := by simpa using h
    simp only [List.getElem_map, List.getElem_mapIdx, List.getD_eq_getElem _ _ hj]


end SymPlGH.Paper.Section14Record
