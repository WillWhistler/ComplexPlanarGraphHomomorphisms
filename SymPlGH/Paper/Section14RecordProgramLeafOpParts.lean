module

public import SymPlGH.Paper.Section14RecordProgramLeafFace
public import SymPlGH.Paper.Section14RecordProgramUbCode

/-!
# The parts of the record after the shaded doubled leaf by machines (proof of Lemma 14.23)

Machines for the remaining parts of `shadedLeafOp`: the removed crossings of the steps of the normal forms
(`NormStep.stubs`), the items after the re-rooting of the two ends (`RItem.reroot`), the items after the steps
(`NormStep.applyAll`), the faces renumbered by rank (`renumberFace`), and the vertex trees and stretches after the
move. All compute their operations on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run)

theorem applyAll_eq_fuseSteps' : ∀ (steps : List NormStep) (l : List RItem),
    NormStep.applyAll steps l = fuseSteps steps l
  | [], _ => rfl
  | x :: steps, l => by
    have e : x.applyItems l = x.fuse l := by cases x <;> rfl
    show NormStep.applyAll steps (x.applyItems l) = fuseSteps steps (x.fuse l)
    rw [e]
    exact applyAll_eq_fuseSteps' steps _

/-! ## The removed crossings -/

theorem stubs_eq_flatMap (steps : List NormStep) : NormStep.stubs steps =
    steps.flatMap fun x => if x.fields.1 = 0 then
      [(x.fields.2.getD 0 0, x.fields.2.getD 1 0, decide (x.fields.2.getD 2 0 = 1))] else [] := by
  induction steps with
  | nil => rfl
  | cons x steps ih =>
    rw [NormStep.stubs, List.filterMap_cons, List.flatMap_cons, ← ih]
    cases x with
    | stub key p inv => cases inv <;> rfl
    | merge => rfl
    | absorb => rfl

section Stubs

variable {J : Type} {eJ : BitEncoding J}

/-- **The removed crossings of a list of steps.** -/
def stubsP (steps : Program J (List NormStep) eJ (listBitEncoding normStepBits)) : Program J (List (ℕ × ℕ × Bool)) eJ
    chainBits :=
  let fl : Program (NormStep × J) (ℕ × List ℕ) (prodBitEncoding normStepBits eJ) (prodBitEncoding NB LNB) :=
    (injOutP _ NormStep.fields NormStep.fields_injective).comp (entProgram normStepBits)
  let num (k : ℕ) : Program (NormStep × J) ℕ (prodBitEncoding normStepBits eJ) NB :=
    getDP (natProgram k) ((projectSecond NB LNB).comp fl) 0
  flatMapWithProgram steps (ifProgram (eqP ((projectFirst NB LNB).comp fl) (natProgram 0))
    (singleProgram ((num 0).fanout ((num 1).fanout (eqP (num 2) (natProgram 1))))) (constant _ chainBits []))

theorem stubsP_run (steps : Program J (List NormStep) eJ (listBitEncoding normStepBits)) (j : J) :
    (stubsP steps).run j = NormStep.stubs (steps.run j) := by
  rw [stubs_eq_flatMap]
  simp only [stubsP, flatMapWithProgram_run, ifProgram_run, eqP_run, Program.comp_run, Function.comp_apply, entProgram_run,
    projectFirst_run, projectSecond_run, natProgram_run, singleProgram_run, Program.fanout_run, getDP_run, constant_run]
  congr 1
  funext x
  have hx : ((injOutP (prodBitEncoding NB LNB) NormStep.fields NormStep.fields_injective).comp
      (entProgram (eI := eJ) normStepBits)).run (x, j) = x.fields := rfl
  simp only [hx]
  by_cases h : x.fields.1 = 0 <;> simp [h]

end Stubs

/-! ## Items -/

section Items

variable {J : Type} {eJ : BitEncoding J}

/-- **An item after the re-rooting at a path of keys** (`RItem.reroot`). -/
def rerootItemP (b : Program J ℕ eJ NB) (keys : Program J (List ℕ) eJ LNB) (it : Program J RItem eJ ritemBits) :
    Program J RItem eJ ritemBits :=
  let side := itSideP it
  ifProgram (memP (itKeyP it) keys)
    (ifProgram ((optionIsSome BB).comp side)
      (ritemP (addP b (itKeyP it)) ((optionSome BB).comp (notP ((optionGetD BB false).comp side))) (itNodeP it)) it)
    it

@[simp] theorem rerootItemP_run (b : Program J ℕ eJ NB) (keys : Program J (List ℕ) eJ LNB)
    (it : Program J RItem eJ ritemBits) (j : J) :
    (rerootItemP b keys it).run j = (it.run j).reroot (b.run j) (keys.run j) := by
  simp only [rerootItemP, ifProgram_run, memP_run, itKeyP_run, Program.comp_run, Function.comp_apply, optionIsSome_run,
    itSideP_run, ritemP_run, addP_run, optionSome_run, notP_run, optionGetD_run, itNodeP_run, RItem.reroot,
    decide_eq_true_eq]
  by_cases h : (it.run j).key ∈ keys.run j
  · simp only [h, if_true]
    rcases (it.run j).side with _ | s <;> rfl
  · simp [h]

/-- **The items of an entry after the move**: re-rooted at the two ends, then after the steps. -/
def entryAfterP (b : Program J ℕ eJ NB) (ky kx : Program J (List ℕ) eJ LNB)
    (steps : Program J (List NormStep) eJ (listBitEncoding normStepBits))
    (e : Program J (List RItem) eJ (listBitEncoding ritemBits)) : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  fuseItemsP steps (mapWithProgram e (rerootItemP (inProgram b) (inProgram kx) (rerootItemP (inProgram b) (inProgram ky) (entProgram ritemBits))))

theorem entryAfterP_run (b : Program J ℕ eJ NB) (ky kx : Program J (List ℕ) eJ LNB)
    (steps : Program J (List NormStep) eJ (listBitEncoding normStepBits))
    (e : Program J (List RItem) eJ (listBitEncoding ritemBits)) (j : J) :
    (entryAfterP b ky kx steps e).run j = NormStep.applyAll (steps.run j)
      ((e.run j).map fun it => (it.reroot (b.run j) (ky.run j)).reroot (b.run j) (kx.run j)) := by
  rw [applyAll_eq_fuseSteps']
  simp [entryAfterP, fuseItemsP_run]

end Items

/-! ## Renumbering -/

section Renumber

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-- **A face with its darts renumbered by rank** among the survivors of the bigon at `d` (`renumberFace`). -/
def renumberFaceP (f : Program I (List ℕ × List (List RItem) × ℕ) eI faceBits) :
    Program I (List ℕ × List (List RItem) × ℕ) eI faceBits :=
  (mapWithProgram (faceDartsP f) (ubRankP (inProgram r) (inProgram d) (entProgram NB))).fanout ((faceEntriesP f).fanout (faceContentP f))

@[simp] theorem renumberFaceP_run (f : Program I (List ℕ × List (List RItem) × ℕ) eI faceBits) (i : I) :
    (renumberFaceP r d f).run i = renumberFace (ubKeep (r.run i).graph (d.run i)) (f.run i) := by
  simp [renumberFaceP, renumberFace]

/-- **The stretches after the move**: those of the survivors, renumbered. -/
def stretchesAfterP : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits) :=
  mapWithProgram (filterWithProgram (stretchesP r) (ubKeepP (inProgram r) (inProgram d) ((projectFirst NB _).comp (entProgram stretchBits))))
    ((ubRankP (inProgram r) (inProgram d) ((projectFirst NB _).comp (entProgram stretchBits))).fanout
      ((projectSecond NB _).comp (entProgram stretchBits)))

theorem stretchesAfterP_run (i : I) : (stretchesAfterP r d).run i =
    ((r.run i).stretches.filter fun s => ubKeep (r.run i).graph (d.run i) s.1).map
      fun s => (rankBelow (ubKeep (r.run i).graph (d.run i)) s.1, s.2) := by
  simp [stretchesAfterP]

theorem set_eq_mapIdx {α : Type} (l : List α) (n : ℕ) (a : α) :
    l.set n a = l.mapIdx fun k x => if k = n then a else x := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [List.getElem_set, List.getElem_mapIdx]
  rcases eq_or_ne k n with h | h
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- A list with one entry replaced. -/
def setAtP {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA)) (n : Program I ℕ eI NB)
    (a : Program I A eI eA) : Program I (List A) eI (listBitEncoding eA) :=
  mapWithProgram (enumProgram l) (ifProgram (eqP ((projectFirst NB eA).comp (entProgram _)) (inProgram n)) (inProgram a)
    ((projectSecond NB eA).comp (entProgram _)))

theorem setAtP_run {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA))
    (n : Program I ℕ eI NB) (a : Program I A eI eA) (i : I) :
    (setAtP l n a).run i = (l.run i).set (n.run i) (a.run i) := by
  rw [set_eq_mapIdx, mapIdx_eq_map_enum' (fun k x => if k = n.run i then a.run i else x)]
  simp only [setAtP, mapWithProgram_run, enumProgram_run]
  apply List.map_congr_left
  intro x _
  by_cases h : x.1 = n.run i <;> simp [h]

/-- A list with one entry taken out. -/
def eraseAtP {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA)) (n : Program I ℕ eI NB) :
    Program I (List A) eI (listBitEncoding eA) :=
  appP (takeP n l) (dropP (addP n (natProgram 1)) l)

@[simp] theorem eraseAtP_run {A : Type} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA))
    (n : Program I ℕ eI NB) (i : I) : (eraseAtP l n).run i = (l.run i).eraseIdx (n.run i) := by
  simp [eraseAtP, List.eraseIdx_eq_take_drop_succ]

/-- **The vertex trees after the move**: the tree of the hub replaced, the tree of the leaf taken out, renumbered. -/
def vertexTreesAfterP (ih iu : Program I ℕ eI NB) (vh : Program I (ℕ × RTree) eI vtreeBits) :
    Program I (List (ℕ × RTree)) eI (listBitEncoding vtreeBits) :=
  mapWithProgram (eraseAtP (setAtP (vertexTreesP r) ih vh) iu)
    ((ubRankP (inProgram r) (inProgram d) ((projectFirst NB rtreeBits).comp (entProgram vtreeBits))).fanout
      ((projectSecond NB rtreeBits).comp (entProgram vtreeBits)))

theorem vertexTreesAfterP_run (ih iu : Program I ℕ eI NB) (vh : Program I (ℕ × RTree) eI vtreeBits) (i : I) :
    (vertexTreesAfterP r d ih iu vh).run i =
      (((r.run i).vertexTrees.set (ih.run i) (vh.run i)).eraseIdx (iu.run i)).map
        fun v => (rankBelow (ubKeep (r.run i).graph (d.run i)) v.1, v.2) := by
  simp [vertexTreesAfterP, setAtP_run]

end Renumber

end SymPlGH.Paper.Section14Record
