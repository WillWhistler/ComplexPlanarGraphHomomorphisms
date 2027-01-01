module

public import SymPlGH.Paper.Section14RecordProgramClearCups

/-!
# The faces of the clearing, by machines (proof of Theorem 14.10, `Clearing`)

The darts of a face with the dart before each and their entries (`faceSlotsP`); the new entries (`clearEntriesP`);
the cups of a face in its reading (`clearFaceCupsP`, by `runCups_eq`); the cups of all faces with their places
(`clearEventsProgram`); and the faces, expressions and forms after the cups, by the fold of the cups on the record with the
new entries (`clearFoldP`, by `clearFaces_fold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run zipP zipP_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  subP subP_run)

/-- A dart of a face with the dart before it, and its entry. -/
abbrev ClearSlot := (ℕ × ℕ) × List RItem
abbrev slotBits : BitEncoding ClearSlot := prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding ritemBits)

section Slots

variable {J : Type} {eJ : BitEncoding J}

/-- **The slots of a face** (`faceSlots`). -/
def faceSlotsP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) :
    Program J (List ClearSlot) eJ (listBitEncoding slotBits) :=
  zipP [] (zipP 0 (faceDartsP f) (rotateListP (faceDartsP f) (subP (lengthProgram (faceDartsP f)) (natProgram 1))))
    (faceEntriesP f)

@[simp] theorem faceSlotsP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J) :
    (faceSlotsP f).run j = faceSlots (f.run j) := by
  simp [faceSlotsP, faceSlots]

/-- The parts of a slot. -/
def slotAP (s : Program J ClearSlot eJ slotBits) : Program J ℕ eJ NB :=
  (projectFirst NB NB).comp ((projectFirst (prodBitEncoding NB NB) _).comp s)
def slotA'P (s : Program J ClearSlot eJ slotBits) : Program J ℕ eJ NB :=
  (projectSecond NB NB).comp ((projectFirst (prodBitEncoding NB NB) _).comp s)
def slotEnP (s : Program J ClearSlot eJ slotBits) : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  (projectSecond (prodBitEncoding NB NB) _).comp s

@[simp] theorem slotAP_run (s : Program J ClearSlot eJ slotBits) (j : J) : (slotAP s).run j = (s.run j).1.1 := rfl
@[simp] theorem slotA'P_run (s : Program J ClearSlot eJ slotBits) (j : J) : (slotA'P s).run j = (s.run j).1.2 := rfl
@[simp] theorem slotEnP_run (s : Program J ClearSlot eJ slotBits) (j : J) : (slotEnP s).run j = (s.run j).2 := rfl

end Slots

section Faces

variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (x : Program J ℕ eJ NB)
  (secs : Program J (List (List CTok)) eJ (listBitEncoding (listBitEncoding cTokBits)))

/-- The entry of a slot after the clearing. -/
def slotEntryP {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (x : Program K ℕ eK NB)
    (secs : Program K (List (List CTok)) eK (listBitEncoding (listBitEncoding cTokBits))) (s : Program K ClearSlot eK slotBits) :
    Program K (List RItem) eK (listBitEncoding ritemBits) :=
  clearEntryP r x secs (slotAP s) (slotA'P s) (slotEnP s)

/-- **The new entries of a face** (`clearEntries`). -/
def clearEntriesP {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (x : Program K ℕ eK NB)
    (secs : Program K (List (List CTok)) eK (listBitEncoding (listBitEncoding cTokBits)))
    (f : Program K (List ℕ × List (List RItem) × ℕ) eK faceBits) :
    Program K (List (List RItem)) eK (listBitEncoding (listBitEncoding ritemBits)) :=
  mapWithProgram (faceSlotsP f) (slotEntryP (inProgram r) (inProgram x) (inProgram secs) (entProgram slotBits))

theorem clearEntriesP_run {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (x : Program K ℕ eK NB)
    (secs : Program K (List (List CTok)) eK (listBitEncoding (listBitEncoding cTokBits)))
    (f : Program K (List ℕ × List (List RItem) × ℕ) eK faceBits) (k : K)
    (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (clearEntriesP r x secs f).run k = clearEntries (r.run k) (x.run k) (secs.run k) (f.run k) := by
  simp only [clearEntriesP, mapWithProgram_run, faceSlotsP_run, clearEntries]
  apply List.map_congr_left; intro p _
  rw [slotEntryP, clearEntryP_run _ _ _ _ _ _ (p, k) (by simpa using h)]
  simp

/-- **The cups of a face in its reading** (`clearFaceCups`). -/
def clearFaceCupsP {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (x : Program K ℕ eK NB)
    (secs : Program K (List (List CTok)) eK (listBitEncoding (listBitEncoding cTokBits)))
    (ws : Program K WordProgram eK programBits) (f : Program K (List ℕ × List (List RItem) × ℕ) eK faceBits) :
    Program K (List (ℕ × ℕ)) eK (listBitEncoding (prodBitEncoding NB NB)) :=
  let Q := revProgram (faceSlotsP f)
  let e : Program ((ℕ × ClearSlot) × K) (ℕ × ClearSlot) (prodBitEncoding (prodBitEncoding NB slotBits) eK)
    (prodBitEncoding NB slotBits) := entProgram _
  let s := (projectSecond NB slotBits).comp e
  let k := (projectFirst NB slotBits).comp e
  let off : Program ((ℕ × ClearSlot) × K) ℕ _ NB := naturalListSum.comp (mapWithProgram (takeP k (inProgram Q))
    (itemsLenP (inProgram (inProgram ws)) (slotEntryP (inProgram (inProgram r)) (inProgram (inProgram x)) (inProgram (inProgram secs)) (entProgram slotBits))))
  flatMapWithProgram (enumProgram Q) (mapWithProgram (clearEntryCupsP (inProgram r) (inProgram x) (inProgram secs) (slotAP s) (slotA'P s) (slotEnP s) (inProgram ws))
    ((addP (inProgram off) ((projectFirst NB NB).comp (entProgram _))).fanout ((projectSecond NB NB).comp (entProgram _))))

theorem clearFaceCupsP_run {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (x : Program K ℕ eK NB)
    (secs : Program K (List (List CTok)) eK (listBitEncoding (listBitEncoding cTokBits)))
    (ws : Program K WordProgram eK programBits) (f : Program K (List ℕ × List (List RItem) × ℕ) eK faceBits) (k : K)
    (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (clearFaceCupsP r x secs ws f).run k =
      clearFaceCups (r.run k) (ws.run k) (x.run k) (secs.run k) (f.run k) := by
  rw [clearFaceCups, runCups_eq]
  simp only [clearFaceCupsP, flatMapWithProgram_run, enumProgram_run, revProgram_run, faceSlotsP_run]
  congr 1; funext p
  rw [mapWithProgram_run, clearEntryCupsP_run _ _ _ _ _ _ _ (p, k) (by simpa using h)]
  simp only [inProgram_run, slotAP_run, slotA'P_run, slotEnP_run, Program.comp_run, Function.comp_apply,
    projectSecond_run, projectFirst_run, entProgram_run]
  refine List.map_congr_left fun c _ => ?_
  simp only [Program.fanout_run, addP_run, inProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run,
    projectSecond_run, entProgram_run, naturalListSum_run, mapWithProgram_run, takeP_run, revProgram_run, faceSlotsP_run]
  congr 2
  refine congrArg (fun l : List ℕ => l.sum) (List.map_congr_left fun q _ => ?_)
  rw [itemsLenP_run, slotEntryP, clearEntryP_run _ _ _ _ _ _ (q, (p, k)) (by simpa using h)]
  simp [itemsLetters_eq_sbItemsLen]

end Faces

/-! ## The fold of all cups -/

section Fold

variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (x : Program J ℕ eJ NB)
  (secs : Program J (List (List CTok)) eJ (listBitEncoding (listBitEncoding cTokBits)))
  (ws : Program J WordProgram eJ programBits)

/-- **The cups of all faces, with the places of their faces** (`clearEvents`). -/
def clearEventsProgram : Program J (List (ℕ × (ℕ × ℕ))) eJ (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  let e : Program ((ℕ × (List ℕ × List (List RItem) × ℕ)) × J) (ℕ × (List ℕ × List (List RItem) × ℕ))
    (prodBitEncoding (prodBitEncoding NB faceBits) eJ) (prodBitEncoding NB faceBits) := entProgram _
  flatMapWithProgram (enumProgram (facesP r)) (mapWithProgram (clearFaceCupsP (inProgram r) (inProgram x) (inProgram secs) (inProgram ws)
      ((projectSecond NB faceBits).comp e))
    ((inProgram ((projectFirst NB faceBits).comp e)).fanout (entProgram _)))

theorem clearEventsProgram_run (j : J) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (clearEventsProgram r x secs ws).run j =
      clearEvents (r.run j) (ws.run j) (x.run j) (secs.run j) (r.run j).faces 0 := by
  simp only [clearEventsProgram, clearEvents, flatMapWithProgram_run, enumProgram_run, facesP_run, Nat.zero_add]
  congr 1; funext p
  rw [mapWithProgram_run, clearFaceCupsP_run _ _ _ _ _ (p, j) (by simpa using h)]
  simp

/-- **The record with the new entries and the old contents**, before the cups. -/
def clearStartP : Program J Record eJ recordData :=
  let e : Program ((List ℕ × List (List RItem) × ℕ) × J) (List ℕ × List (List RItem) × ℕ)
    (prodBitEncoding faceBits eJ) faceBits := entProgram _
  recordP (graphP r) (vertexTreesP r) (stretchesP r)
    (mapWithProgram (facesP r) ((faceDartsP e).fanout ((clearEntriesP (inProgram r) (inProgram x) (inProgram secs) e).fanout (faceContentP e))))
    (programP r) (exprsP r) (formsP r) (qP r)

theorem clearStartP_run (j : J) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (clearStartP r x secs).run j = { r.run j with faces := (r.run j).faces.map (clearFaceStart (r.run j) (x.run j) (secs.run j)) } := by
  simp only [clearStartP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, mapWithProgram_run, facesP_run,
    programP_run, exprsP_run, formsP_run, qProgram_run]
  congr 1
  apply List.map_congr_left; intro f _
  simp only [Program.fanout_run, faceDartsP_run, faceContentP_run, entProgram_run, clearFaceStart]
  rw [clearEntriesP_run _ _ _ _ (f, j) (by simpa using h)]
  rfl

/-- **The faces, expressions and forms after the cups**, by the fold of the cups. -/
def clearFoldP : Program J Record eJ recordData :=
  (recordFoldP clearCupStepP emptyRecord faceFoldCap 2).comp ((clearStartP r x secs).fanout (clearEventsProgram r x secs ws))

/-- **The machine gives the faces, the expressions and the forms of the clearing.** -/
theorem clearFoldP_spec (j : J) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    ((clearFoldP r x secs ws).run j).faces =
        (clearFaces (r.run j) (ws.run j) (x.run j) (secs.run j) (r.run j).faces ((r.run j).exprs, (r.run j).forms)).1 ∧
      ((clearFoldP r x secs ws).run j).exprs =
        (clearFaces (r.run j) (ws.run j) (x.run j) (secs.run j) (r.run j).faces ((r.run j).exprs, (r.run j).forms)).2.1 ∧
      ((clearFoldP r x secs ws).run j).forms =
        (clearFaces (r.run j) (ws.run j) (x.run j) (secs.run j) (r.run j).faces ((r.run j).exprs, (r.run j).forms)).2.2 := by
  have e : (clearFoldP r x secs ws).run j = (clearEvents (r.run j) (ws.run j) (x.run j) (secs.run j) (r.run j).faces
      ([] : List (List ℕ × List (List RItem) × ℕ)).length).foldl (fun s e => s.clearCup e.1 e.2)
        { r.run j with faces := (r.run j).faces.map (clearFaceStart (r.run j) (x.run j) (secs.run j)) } := by
    simp only [clearFoldP, Program.comp_run, Function.comp_apply, Program.fanout_run, clearCupsP_run,
      clearStartP_run r x secs j h, clearEventsProgram_run r x secs ws j h, List.length_nil]
  have := clearFaces_fold (r.run j) (ws.run j) (x.run j) (secs.run j) (r.run j).faces []
    { r.run j with faces := (r.run j).faces.map (clearFaceStart (r.run j) (x.run j) (secs.run j)) } (by simp)
  rw [e]
  simpa using this

end Fold

end SymPlGH.Paper.Section14Record
