module

public import SymPlGH.Paper.Section14RecordProgramEntranceSectors

/-!
# The record of the entrance in polynomial time (Lemma 14.21)

The faces and the expressions of the record of the entrance, written face after face, are given in closed form
(`tFacesFrom_closed`): the content of the `i`-th face stands at the address after the contents of the faces before it,
and the first face carries the fixed scalars of the entrance. Machines write them from the tables (`tFacesP`,
`tExprsP`, `tFormsP`), and with the other fields the whole record of the tables (`tEntranceP`, `tEntranceP_run`).
Read through the tables of the input, this is the record of the entrance of an instance (`entranceProgram`,
`entranceProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run takeP
  takeP_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  addP addP_run subP subP_run)

/-! ## The faces in closed form -/

section Closed

variable (C : EntranceCodes) (w : Bool → List ℕ → ℕ → ℕ) (b : BoardIn)

/-- **The faces and the expressions in closed form**, with the content `Tr i d` for the `i`-th first dart `d`: the
content of the `i`-th face written at the address after the contents of the faces before it. -/
def facesCF (Tr : ℕ → ℕ → ETree) (base : ℕ) (ds : List ℕ) :
    List (List ℕ × List (List RItem) × ℕ) × List ENode :=
  ((List.range ds.length).map fun i =>
      (tWalk b (ds.getD i 0), (tWalk b (ds.getD i 0)).map (tItems b),
        ((Tr i (ds.getD i 0)).emit (base + ((List.range i).map fun j => (Tr j (ds.getD j 0)).size).sum)).2),
    ((List.range ds.length).map fun i =>
      ((Tr i (ds.getD i 0)).emit (base + ((List.range i).map fun j => (Tr j (ds.getD j 0)).size).sum)).1).flatten)

theorem facesCF_cons (Tr : ℕ → ℕ → ETree) (base d : ℕ) (ds : List ℕ) :
    facesCF b Tr base (d :: ds) =
      ((tWalk b d, (tWalk b d).map (tItems b), ((Tr 0 d).emit base).2) ::
          (facesCF b (fun i => Tr (i + 1)) (base + (Tr 0 d).size) ds).1,
        ((Tr 0 d).emit base).1 ++ (facesCF b (fun i => Tr (i + 1)) (base + (Tr 0 d).size) ds).2) := by
  simp only [facesCF, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons,
    List.getD_cons_zero, List.getD_cons_succ, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero,
    List.sum_cons, Function.comp_def, Nat.add_assoc]

theorem tFacesFrom_nil : ∀ (base : ℕ) (ds : List ℕ),
    tFacesFrom C w b base ds [] = facesCF b (fun _ d => tFaceTree C w b d) base ds
  | _, [] => rfl
  | base, d :: ds => by
      rw [facesCF_cons, ← tFacesFrom_nil (base + (tFaceTree C w b d).size) ds, tFacesFrom]
      simp only [List.headD_nil, ETree.length_emit]

/-- The content of the `i`-th face: the first face carries the fixed scalars of the entrance. -/
def faceContent (i d : ℕ) : ETree :=
  if i = 0 then withScalars (tFaceTree C w b d) (tScalars C w b) else tFaceTree C w b d

/-- **The faces and the expressions of the record of the tables, in closed form.** -/
theorem tFacesFrom_closed (ds : List ℕ) :
    tFacesFrom C w b 0 ds ((ds.take 1).map fun d => withScalars (tFaceTree C w b d) (tScalars C w b)) =
      facesCF b (faceContent C w b) 0 ds := by
  cases ds with
  | nil => rfl
  | cons d ds =>
      have hT : (fun i => faceContent C w b (i + 1)) = fun _ d => tFaceTree C w b d := by
        funext i d; simp [faceContent]
      rw [facesCF_cons, hT, ← tFacesFrom_nil]
      simp only [faceContent, ite_true, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        tFacesFrom, List.headD_cons, ETree.length_emit]

theorem faceContent_size (i d : ℕ) :
    (faceContent C w b i d).size = (tFaceTree C w b d).size + if i = 0 then (tScalars C w b).length else 0 := by
  unfold faceContent
  split_ifs <;> simp [size_withScalars]

end Closed

/-! ## The machines of the faces -/

theorem map_mapIdx_prod {α β : Type} (l : List α) (f : ℕ → α → β) :
    (l.mapIdx fun k a => (k, a)).map (fun p => f p.1 p.2) = l.mapIdx f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

section Faces

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} (M : EntranceMachines C w)

/-- The first darts of the unshaded faces. -/
def startsP : Program BoardIn (List ℕ) boardInBits LNB := filterWithProgram tDartsP isStartP

@[simp] theorem startsP_run (b : BoardIn) : startsP.run b = tStarts b := by
  simp [startsP, filterWithProgram_run, isStartP_run, tStarts]

/-- The tables, read with the position of a face. -/
abbrev posB : Program (ℕ × BoardIn) BoardIn siteInBits boardInBits := projectSecond NB boardInBits
/-- The position of a face. -/
abbrev posI : Program (ℕ × BoardIn) ℕ siteInBits NB := projectFirst NB boardInBits

/-- The first dart of the face at a position. -/
def startAtP : Program (ℕ × BoardIn) ℕ siteInBits NB := getDP posI (startsP.comp posB) 0

@[simp] theorem startAtP_run (i : ℕ) (b : BoardIn) : startAtP.run (i, b) = (tStarts b).getD i 0 := by
  simp [startAtP]

/-- The number of nodes of the content of the face at a position, without the scalars. -/
def faceSizeP : Program (ℕ × BoardIn) ℕ siteInBits NB :=
  lengthProgram ((projectFirst (listBitEncoding enodeBits) NB).comp ((faceEmitP M).comp
    ((startAtP.fanout posB).fanout (natProgram 0))))

theorem faceSizeP_run (i : ℕ) (b : BoardIn) :
    (faceSizeP M).run (i, b) = (tFaceTree C w b ((tStarts b).getD i 0)).size := by
  simp [faceSizeP, faceEmitP_run, ETree.length_emit]

/-- The number of nodes of the content of the face at a position. -/
def contentSizeP : Program (ℕ × BoardIn) ℕ siteInBits NB :=
  addP (faceSizeP M) (ifProgram (isNatProgram posI 0) (lengthProgram ((tScalarsP M).comp posB)) (natProgram 0))

theorem contentSizeP_run (i : ℕ) (b : BoardIn) :
    (contentSizeP M).run (i, b) = (faceContent C w b i ((tStarts b).getD i 0)).size := by
  rw [faceContent_size]
  simp only [contentSizeP, addP_run, faceSizeP_run, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run,
    Function.comp_apply, tScalarsP_run, natProgram_run, projectFirst_run, projectSecond_run]
  by_cases h : i = 0 <;> simp [h]

/-- The address of the content of the face at a position. -/
def faceBaseP : Program (ℕ × BoardIn) ℕ siteInBits NB :=
  sumP (mapWithProgram (takeP posI (indicesP (startsP.comp posB)))
    ((contentSizeP M).comp ((projectFirst NB siteInBits).fanout (posB.comp (projectSecond NB siteInBits)))))

theorem faceBaseP_run (i : ℕ) (b : BoardIn) (hi : i < (tStarts b).length) :
    (faceBaseP M).run (i, b) =
      ((List.range i).map fun j => (faceContent C w b j ((tStarts b).getD j 0)).size).sum := by
  simp only [faceBaseP, sumP_run, mapWithProgram_run, takeP_run, indicesP_run, Program.comp_run, Function.comp_apply,
    startsP_run, projectSecond_run, projectFirst_run, Program.fanout_run, contentSizeP_run, List.take_range]
  rw [Nat.min_eq_left hi.le]

/-- The content of the face at a position without the scalars, written at its address. -/
def faceAtEmitP : Program (ℕ × BoardIn) (List ENode × ℕ) siteInBits PTree.outBits :=
  (faceEmitP M).comp ((startAtP.fanout posB).fanout (faceBaseP M))

/-- The nodes of the content of the face at a position. -/
def faceNodesP : Program (ℕ × BoardIn) (List ENode) siteInBits (listBitEncoding enodeBits) :=
  let eE := prodBitEncoding (prodBitEncoding NB NB) siteInBits
  let k : Program _ ℕ eE NB := (projectFirst NB NB).comp (projectFirst _ siteInBits)
  let c : Program _ ℕ eE NB := (projectSecond NB NB).comp (projectFirst _ siteInBits)
  let base : Program _ ℕ eE NB := (faceBaseP M).comp (projectSecond _ siteInBits)
  let sz : Program _ ℕ eE NB := (faceSizeP M).comp (projectSecond _ siteInBits)
  appP ((projectFirst _ NB).comp (faceAtEmitP M))
    (ifProgram (isNatProgram posI 0)
      (mapWithProgram (enumProgram ((tScalarsP M).comp posB)) (scalarP c (addP (subP (addP base sz) (natProgram 1)) k)))
      (constant _ _ []))

theorem faceNodesP_run (i : ℕ) (b : BoardIn) (hi : i < (tStarts b).length) :
    (faceNodesP M).run (i, b) = ((faceContent C w b i ((tStarts b).getD i 0)).emit
      (((List.range i).map fun j => (faceContent C w b j ((tStarts b).getD j 0)).size).sum)).1 := by
  have hB := faceBaseP_run M i b hi
  simp only [faceNodesP, faceAtEmitP, appP_run, Program.comp_run, Function.comp_apply, Program.fanout_run,
    faceEmitP_run, startAtP_run, projectFirst_run, projectSecond_run, hB, ifProgram_run, isNatProgram_run, mapWithProgram_run,
    enumProgram_run, tScalarsP_run, scalarP_run, addP_run, subP_run, natProgram_run, faceSizeP_run, constant_run]
  unfold faceContent
  by_cases h : i = 0
  · subst h
    simp only [ite_true, decide_true, withScalars_emit]
    rw [map_mapIdx_prod (tScalars C w b) fun k c => ENode.scalar c (_ + _ - 1 + k)]
  · simp [h]

/-- The root of the content of the face at a position. -/
def faceRootP : Program (ℕ × BoardIn) ℕ siteInBits NB := subP (addP (faceBaseP M) (contentSizeP M)) (natProgram 1)

/-- **The face at a position**: its walk, its reading and the node of its content. -/
def faceAtP : Program (ℕ × BoardIn) (List ℕ × List (List RItem) × ℕ) siteInBits faceBits :=
  let walk : Program (ℕ × BoardIn) (List ℕ) siteInBits LNB := walkP.comp (startAtP.fanout posB)
  walk.fanout ((mapWithProgram walk (itemsP.comp ((projectFirst NB siteInBits).fanout
    (posB.comp (projectSecond NB siteInBits))))).fanout (faceRootP M))

theorem faceAtP_run (i : ℕ) (b : BoardIn) (hi : i < (tStarts b).length) :
    (faceAtP M).run (i, b) = (tWalk b ((tStarts b).getD i 0), (tWalk b ((tStarts b).getD i 0)).map (tItems b),
      ((faceContent C w b i ((tStarts b).getD i 0)).emit
        (((List.range i).map fun j => (faceContent C w b j ((tStarts b).getD j 0)).size).sum)).2) := by
  simp only [faceAtP, faceRootP, Program.fanout_run, Program.comp_run, Function.comp_apply, walkP_run,
    startAtP_run, projectSecond_run, mapWithProgram_run, itemsP_run, projectFirst_run, subP_run, addP_run,
    faceBaseP_run M i b hi, contentSizeP_run, natProgram_run, ETree.emit_root]

/-- **The faces of the record of the tables.** -/
def tFacesP : Program BoardIn (List (List ℕ × List (List RItem) × ℕ)) boardInBits (listBitEncoding faceBits) :=
  mapWithProgram (indicesP startsP) (faceAtP M)

/-- **The expressions of the record of the tables.** -/
def tExprsP : Program BoardIn (List ENode) boardInBits (listBitEncoding enodeBits) :=
  flatMapWithProgram (indicesP startsP) (faceNodesP M)

theorem tFacesP_run (b : BoardIn) :
    (tFacesP M).run b = (tFacesFrom C w b 0 (tStarts b) (tOuter C w b)).1 := by
  rw [tOuter, tFacesFrom_closed, facesCF]
  simp only [tFacesP, mapWithProgram_run, indicesP_run, startsP_run, Nat.zero_add]
  exact List.map_congr_left fun i hi => faceAtP_run M i b (List.mem_range.1 hi)

theorem tExprsP_run (b : BoardIn) :
    (tExprsP M).run b = (tFacesFrom C w b 0 (tStarts b) (tOuter C w b)).2 := by
  rw [tOuter, tFacesFrom_closed, facesCF]
  simp only [tExprsP, flatMapWithProgram_run, indicesP_run, startsP_run, Nat.zero_add, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun i hi => faceNodesP_run M i b (List.mem_range.1 hi)

/-- The form of a face: the node of its content, no banks, the content as its own map. -/
def faceFormP : Program ((List ℕ × List (List RItem) × ℕ) × BoardIn) BVForm (prodBitEncoding faceBits boardInBits)
    bvformBits :=
  let r : Program ((List ℕ × List (List RItem) × ℕ) × BoardIn) ℕ (prodBitEncoding faceBits boardInBits) NB :=
    (projectSecond _ NB).comp ((projectSecond LNB _).comp (projectFirst faceBits boardInBits))
  castP bvformBits (r.fanout ((constant _ (optionBitEncoding NB) none).fanout
      ((constant _ (optionBitEncoding NB) none).fanout r)))
    (fun f => ⟨f.1.2.2, none, none, f.1.2.2⟩) fun _ => rfl

/-- **The forms of the record of the tables.** -/
def tFormsP : Program BoardIn (List BVForm) boardInBits (listBitEncoding bvformBits) :=
  mapWithProgram (tFacesP M) faceFormP

theorem tFormsP_run (b : BoardIn) : (tFormsP M).run b =
    (tFacesFrom C w b 0 (tStarts b) (tOuter C w b)).1.map fun f => ⟨f.2.2, none, none, f.2.2⟩ := by
  simp only [tFormsP, mapWithProgram_run, tFacesP_run]
  rfl

/-! ## The record -/

/-- **The machine of the record of the tables.** -/
def tEntranceP : Program BoardIn Record boardInBits recordData :=
  recordP tGraphP (tTreesP M) (constant _ _ []) (tFacesP M) (tProgramP M) (tExprsP M) (tFormsP M) tQP

/-- **The machine writes the record of the tables.** -/
theorem tEntranceP_run (b : BoardIn) : (tEntranceP M).run b = tEntrance C w b := by
  simp only [tEntranceP, recordP_run, tGraphP_run, tTreesP_run, constant_run, tFacesP_run, tProgramP_run,
    tExprsP_run, tFormsP_run, tQP_run, tEntrance]

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The machine of the entrance** (Lemma 14.21): the record of the tables of the input. -/
def entranceProgram : Program (Input D) Record (InputBits D) recordData :=
  (tEntranceP M).comp seedInputProgram

/-- **The machine of the entrance writes the record of the entrance** (Lemma 14.21). -/
theorem entranceProgram_run (x : Input D) : (entranceProgram M).run x = entrance C x w := by
  rw [entranceProgram, Program.comp_run, seedInputProgram_run_tables, tEntranceP_run,
    tEntrance_seed]

end Faces

end SymPlGH.Paper.Section14Record
