module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceableCode
public import SymPlGH.Paper.Section14PlusDiscFamilyRegroup
public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg
public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-! Testing cup placement at every prefix of the item list (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run takeP takeP_run wordLens)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (ts : Program I (List (DTok P)) eI (dtoksBits P)) (T : Program I (List Item) eI ItemsB)

/-- Include both the empty prefix and the full list. Only lengths of expanded ports are used. -/
def sGapsOKP : Program I Bool eI BB :=
  let pre := takeP (entProgram NB) (inProgram T)
  let gap := sWLenP (inProgram lens) (portsP CP (inProgram ws) pre)
  allBoolFramedListProgram.comp (mapWithProgram ((framedRangeSucc itemBits).comp T)
    (sPlaceableP (inProgram W) (inProgram lens) (inProgram ts) gap))

theorem sGapsOKP_run (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram (ws.run x))
    (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) (ht : ts.run x = Disc.stoks Cat (ws.run x) d) :
    (sGapsOKP CP ws W lens ts T).run x = sGapsOK Cat (ws.run x) d (T.run x) := by
  rw [sGapsOKP, Bool.eq_iff_iff, Program.comp_run, allBoolFramedListProgram_eq_true_iff,
    mapWithProgram_run, Program.comp_run, framedRangeSucc_run, List.forall_mem_map, sGapsOK, List.all_eq_true]
  apply forall_congr'
  intro k
  rw [sPlaceableP_run Cat (ws.run x) _ _ _ _ (k, x) d (by rw [inProgram_run, hw])
    (by rw [inProgram_run, hl]) (by rw [inProgram_run, ht])]
  rw [sWLenP_run (Cat := Cat) (ws.run x) _ _ _ (by rw [inProgram_run, hl]), portsProgram_run]
  simp only [takeP_run, inProgram_run, entProgram_run]


end SymPlGH.Paper.Section14Record
