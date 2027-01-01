module

public import SymPlGH.Paper.Section14RecordProgramClearFaces
public import SymPlGH.Paper.Section14RecordProgramLeafOpParts

/-!
# The clearing of the tree of a vertex by a machine (proof of Theorem 14.10, `Clearing`; proof of Lemma 14.11)

`clearVertexP` computes `Record.clearVertex` on every record of the shape of the run (`clearVertexP_run`): the chains,
gaps and program of the clearing (`clearData_eq`); the leading chains without corner leaf end the stretch on the edge
of the black corner (`appendStretchP`) and the others are collapsed into the tree of the vertex (`collapseP`); the
entries, the cups, the expressions and the forms come from the fold of the cups (`clearFoldP_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run dropP dropP_run eqP eqP_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run ltP ltP_run)

/-! ## Lists -/

theorem takeWhile_eq_take {α : Type} (p : α → Bool) : ∀ l : List α, l.takeWhile p = l.take (l.findIdx fun a => !p a)
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [List.takeWhile_cons, List.findIdx_cons, h, takeWhile_eq_take p l]

theorem dropWhile_eq_drop {α : Type} (p : α → Bool) : ∀ l : List α, l.dropWhile p = l.drop (l.findIdx fun a => !p a)
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [List.dropWhile_cons, List.findIdx_cons, h, dropWhile_eq_drop p l]

theorem modify_eq_mapIdx {α : Type} (l : List α) (i : ℕ) (f : α → α) :
    l.modify i f = l.mapIdx fun k a => if k = i then f a else a := by
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_modify, List.getElem_mapIdx]
  split_ifs <;> simp_all

theorem cv_map_mapIdx_pair {α β : Type} (l : List α) (g : ℕ × α → β) :
    (l.mapIdx fun k a => (k, a)).map g = l.mapIdx fun k a => g (k, a) := by
  apply List.ext_getElem (by simp); intro n h₁ h₂; simp

section Machines

variable {J : Type} {eJ : BitEncoding J}

/-- **The collapse of a list of trees** (`RTree.collapse`). -/
def collapseP (l : Program J (List RTree) eJ (listBitEncoding rtreeBits)) : Program J RTree eJ rtreeBits :=
  rtreeP (ifProgram (isNatProgram (lengthProgram l) 0) (numsP [natProgram 0, natProgram 0])
      (ifProgram (isNatProgram (lengthProgram l) 1) (rtreeCodeP (getDP (natProgram 0) l (.corner 0)))
        (appP (numsP [natProgram 0, lengthProgram l]) (flatMapWithProgram l (rtreeCodeP (entProgram rtreeBits))))))
    (fun j => RTree.collapse (l.run j)) fun j => by
      rw [collapse_code]
      simp only [ifProgram_run, isNatProgram_run, lengthProgram_run, numsP_run, natProgram_run, rtreeCodeP_run, getDP_run, appP_run,
        flatMapWithProgram_run, entProgram_run, List.map_cons, List.map_nil, List.flatMap_def]
      split_ifs <;> simp_all

@[simp] theorem collapseP_run (l : Program J (List RTree) eJ (listBitEncoding rtreeBits)) (j : J) :
    (collapseP l).run j = RTree.collapse (l.run j) := rfl

/-- The place of the first stretch on the edge of a dart. -/
def stretchIdxP (ss : Program J (List (ℕ × List (Bool × RTree))) eJ (listBitEncoding stretchBits))
    (i : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  idxOfProgram (natProgram 1) (mapWithProgram ss
    (ifProgram (eqP ((projectFirst NB (listBitEncoding hangBits)).comp (entProgram stretchBits)) (inProgram i)) (natProgram 1) (natProgram 0)))

theorem stretchIdxP_run (ss : Program J (List (ℕ × List (Bool × RTree))) eJ (listBitEncoding stretchBits))
    (i : Program J ℕ eJ NB) (j : J) :
    (stretchIdxP ss i).run j = (ss.run j).findIdx fun s => s.1 == i.run j := by
  rw [findIdx_eq_idxOf_ones]
  simp only [stretchIdxP, idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, eqP_run, Program.comp_run,
    Function.comp_apply, projectFirst_run, entProgram_run, inProgram_run]
  congr 1

/-- **The stretch on the edge of a dart with more hanging trees at its end** (`appendStretch`). -/
def appendStretchP (ss : Program J (List (ℕ × List (Bool × RTree))) eJ (listBitEncoding stretchBits))
    (i : Program J ℕ eJ NB) (more : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) :
    Program J (List (ℕ × List (Bool × RTree))) eJ (listBitEncoding stretchBits) :=
  let e : Program ((ℕ × (ℕ × List (Bool × RTree))) × J) (ℕ × List (Bool × RTree))
    (prodBitEncoding (prodBitEncoding NB stretchBits) eJ) stretchBits := (projectSecond NB stretchBits).comp (entProgram _)
  ifProgram (ltP (stretchIdxP ss i) (lengthProgram ss))
    (mapWithProgram (enumProgram ss) (ifProgram (eqP ((projectFirst NB stretchBits).comp (entProgram _)) (inProgram (stretchIdxP ss i)))
      (((projectFirst NB (listBitEncoding hangBits)).comp e).fanout
        (appP ((projectSecond NB (listBitEncoding hangBits)).comp e) (inProgram more))) e))
    (ifProgram (isNatProgram (lengthProgram more) 0) ss (appP ss (singleProgram (i.fanout more))))

theorem appendStretchP_run (ss : Program J (List (ℕ × List (Bool × RTree))) eJ (listBitEncoding stretchBits))
    (i : Program J ℕ eJ NB) (more : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (j : J) :
    (appendStretchP ss i more).run j = appendStretch (ss.run j) (i.run j) (more.run j) := by
  unfold appendStretch
  simp only [appendStretchP, ifProgram_run, ltP_run, stretchIdxP_run, lengthProgram_run, isNatProgram_run]
  by_cases h1 : (ss.run j).findIdx (fun s => s.1 == i.run j) < (ss.run j).length
  · simp only [h1, decide_true, if_true]
    rw [modify_eq_mapIdx]
    simp only [mapWithProgram_run, enumProgram_run, cv_map_mapIdx_pair]
    congr 1; funext k s
    simp only [ifProgram_run, eqP_run, Program.comp_run, Function.comp_apply, projectFirst_run, entProgram_run, inProgram_run,
      stretchIdxP_run, Program.fanout_run, projectSecond_run, appP_run]
    by_cases hk : k = (ss.run j).findIdx (fun s => s.1 == i.run j) <;> simp [hk]
  · simp only [h1, decide_false, Bool.false_eq_true, if_false]
    by_cases h2 : more.run j = []
    · simp [h2]
    · have : (more.run j).length ≠ 0 := by simpa using h2
      simp [h2, this]

end Machines

/-! ## The clearing -/

section Clear

variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (x : Program J ℕ eJ NB)

/-- The sectors of the cleared tree. -/
def clearSecsP : Program J (List (List CTok)) eJ (listBitEncoding (listBitEncoding cTokBits)) :=
  secsP (chainToksP (clearChainsP r x) (clearGapsP r x))

theorem clearSecsP_run (j : J) :
    (clearSecsP r x).run j = splitCorners (chainToks ((clearChainsP r x).run j) ((clearGapsP r x).run j)) := by
  simp only [clearSecsP, secsP_run, chainToksP_run]

/-- The number of leading chains without corner leaf. -/
def leadCountP : Program J ℕ eJ NB :=
  idxOfProgram (natProgram 1) (mapWithProgram (clearChainsP r x)
    (ifProgram (isNatProgram (lengthProgram (cornerNamesP.comp (entProgram rtreeBits))) 0) (natProgram 0) (natProgram 1)))

theorem leadCountP_run (j : J) :
    (leadCountP r x).run j = ((clearChainsP r x).run j).findIdx fun t => !t.cornerNames.isEmpty := by
  rw [findIdx_eq_idxOf_ones]
  simp only [leadCountP, idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run,
    Function.comp_apply, cornerNamesP_run, entProgram_run]
  congr 1
  apply List.map_congr_left; intro t _
  by_cases h : t.cornerNames = [] <;> simp [h]

/-- **The record after the clearing of the vertex of `x`**, when a vertex holds `x`. -/
def clearedP : Program J Record eJ recordData :=
  let fold := clearFoldP r x (clearSecsP r x) (clearWsP r x)
  recordP (graphP r)
    (setAtP (vertexTreesP r) (hubIndexP r x) (x.fanout (collapseP (dropP (leadCountP r x) (clearChainsP r x)))))
    (appendStretchP (stretchesP r) (RP (graphP r) x)
      (mapWithProgram (takeP (leadCountP r x) (clearChainsP r x)) ((inProgram (shoreAtP r x)).fanout (entProgram rtreeBits))))
    (facesP fold) (clearWsP r x) (exprsP fold) (formsP fold) (qP r)

/-- **The clearing of the tree of the vertex of `x`** (`Record.clearVertex`), by a machine. -/
def clearVertexP : Program J Record eJ recordData := ifProgram (hubOkP r x) (clearedP r x) r

/-- **The machine computes the clearing** on every record of the shape of the run. -/
theorem clearVertexP_run (j : J) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (clearVertexP r x).run j = (r.run j).clearVertex (x.run j) := by
  unfold Record.clearVertex
  rw [clearData_eq r x j h]
  by_cases hok : (hubOkP r x).run j = true
  · simp only [clearVertexP, ifProgram_run, hok, if_true]
    obtain ⟨f1, f2, f3⟩ := clearFoldP_spec r x (clearSecsP r x) (clearWsP r x) j h
    rw [clearSecsP_run] at f1 f2 f3
    simp only [clearedP, recordP_run, graphP_run, setAtP_run, vertexTreesP_run, hubIndexP_run r x j h,
      Program.fanout_run, collapseP_run, dropP_run, leadCountP_run, appendStretchP_run, stretchesP_run, RP_run,
      mapWithProgram_run, takeP_run, inProgram_run, shoreAtP_run, entProgram_run, f1, f2, f3, qProgram_run, takeWhile_eq_take,
      dropWhile_eq_drop]
    congr 1
  · simp only [clearVertexP, ifProgram_run, hok, Bool.false_eq_true, if_false]

end Clear

end SymPlGH.Paper.Section14Record
