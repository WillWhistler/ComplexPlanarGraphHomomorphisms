module

public import SymPlGH.Paper.Section14PlusDiscFamilyROff

/-! Prepare the tokens for the right offset calculation, in the order in which the stack reads them. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run revProgram revProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run notP notP_run isNatProgram isNatProgram_run)

section Leaf

variable {J : Type} {eJ : BitEncoding J}
  (tf td : Program J (List Bool) eJ (listBitEncoding BB)) (w : Program J (List SItem) eJ swBits)

/-- Test the paired string using the forward or dual table at each item. -/
def rOffLeafP : Program J Bool eJ BB :=
  let q := entProgram (eI := eJ) sitemBits
  let idx := (projectFirst NB BB).comp q
  let look := ifProgram ((projectSecond NB BB).comp q)
    (getDP idx (inProgram td) true) (getDP idx (inProgram tf) true)
  notP (allBoolFramedListProgram.comp (mapWithProgram w look))

theorem rOffLeafP_run (x : J) :
    (rOffLeafP tf td w).run x = leafOfT (tf.run x) (td.run x) (w.run x) := by
  simp only [rOffLeafP, leafOfT, notP_run, Program.comp_run, allBoolFramedListProgram_run,
    mapWithProgram_run, ifProgram_run, projectSecond_run, projectFirst_run, entProgram_run,
    getDP_run, inProgram_run, foldl_and_true, List.all_map, Function.comp_def, id_eq]

end Leaf

/-- Read the two needed permutations and the leaf test, then reverse the list. -/
def rOffMapP {H : Type} [Group H] [Fintype H] {P : PlusData} {I : Type} {eI : BitEncoding I}
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (wsExp : Program I WordProgram eI programBits)
  (qP : Program Letter Bool PB BB)
  (pm dm : Program (WordProgram × List SItem) H (prodBitEncoding programBits (listBitEncoding PB)) (finTypeBits H)) :
    Program I (List (ROffTok H)) eI (listBitEncoding (rOffTokBits H)) :=
  let t := entProgram (eI := eI) (dtokBits P)
  let tag := (projectFirst NB _).comp t
  let words := (projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp t)
  let word := fun k => getDP (natProgram k) words []
  let leaf := rOffLeafP (inProgram (tfP wsExp qP)) (inProgram (tdP wsExp qP)) (word 2)
  let ws := inProgram (eA := dtokBits P) wsExp
  let a := pm.comp (ws.fanout (ifProgram (isNatProgram tag 8) (word 0) (word 1)))
  let b := ifProgram (isNatProgram tag 4) (pm.comp (ws.fanout (word 3))) (dm.comp (ws.fanout (word 1)))
  revProgram (mapWithProgram toksP (tag.fanout (leaf.fanout (a.fanout b))))

variable {H : Type} [Group H] [Fintype H] {P : PlusData} {I : Type} {eI : BitEncoding I}
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (wsExp : Program I WordProgram eI programBits)
  (qP : Program Letter Bool PB BB)
  (pm dm : Program (WordProgram × List SItem) H (prodBitEncoding programBits (listBitEncoding PB)) (finTypeBits H))

theorem rOffMapP_run (x : I) :
    (rOffMapP toksP wsExp qP pm dm).run x =
      ((toksP.run x).map (rOffTok (fun w => pm.run (wsExp.run x, w)) (fun w => dm.run (wsExp.run x, w))
        (leafOfT ((tfP wsExp qP).run x) ((tdP wsExp qP).run x)))).reverse := by
  simp only [rOffMapP, revProgram_run, mapWithProgram_run, Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, rOffLeafP_run, inProgram_run, ifProgram_run,
    isNatProgram_run, getDP_run, natProgram_run]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro t _
  by_cases h₈ : t.1 = 8 <;> by_cases h₄ : t.1 = 4 <;> simp [rOffTok, h₈, h₄]


end SymPlGH.Paper.Section14Record
