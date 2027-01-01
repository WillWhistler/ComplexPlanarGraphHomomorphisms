module

public import SymPlGH.Paper.Section14RecordProgramClearSecsP

/-!
# The entries and the cups of a face after the clearing, by machines (proof of Theorem 14.10, `Clearing`)

The sectors of the contour are read off the tagged tokens (`secsP`). The entry of a dart reads the items of the
stretch on its edge and the items of its sector (`clearEntryP`), and its cups lie at their letters in it
(`clearEntryCupsP`). The cups of a run of darts are those of each dart shifted by the letters of the entries before
it (`runCups_eq`, `clearFaceCupsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run filterWithProgram filterWithProgram_run
  zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  subP subP_run isNatProgram isNatProgram_run ltP ltP_run)

/-! ## The sectors -/

section Secs

variable {J : Type} {eJ : BitEncoding J}

/-- **The sectors of a contour.** -/
def secsP (l : Program J (List CTok) eJ (listBitEncoding cTokBits)) :
    Program J (List (List CTok)) eJ (listBitEncoding (listBitEncoding cTokBits)) :=
  mapWithProgram (indicesP (appP (filterWithProgram l (isCornerP (entProgram cTokBits))) (constant _ _ [CTok.gap none])))
    (secOfP (inProgram (secTagsP l)) (entProgram NB))

theorem secsP_run (l : Program J (List CTok) eJ (listBitEncoding cTokBits)) (j : J) :
    (secsP l).run j = splitCorners (l.run j) := by
  apply List.ext_getElem
  · simp [secsP, splitCorners_length]
  · intro n h₁ h₂
    have e := splitCorners_getD (l.run j) n
    rw [List.getD_eq_getElem _ _ h₂] at e
    rw [e]
    simp [secsP, secOfP_run, secTagsP_run]

end Secs

/-! ## The entry of a dart -/

section Entry

variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (x : Program J ℕ eJ NB)
  (secs : Program J (List (List CTok)) eJ (listBitEncoding (listBitEncoding cTokBits))) (a a' : Program J ℕ eJ NB)
  (en : Program J (List RItem) eJ (listBitEncoding ritemBits))

/-- The sector of the white corner of a dart. -/
def entrySecP : Program J (Option ℕ) eJ optNB := sectorOfP r x secs (RP (graphP r) a')

/-- The items of the stretch on the edge of a dart, at the front of its entry. -/
def entryFrontP : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  takeP (lengthProgram (leafStretchItemsP r (RP (graphP r) a))) en

/-- The tokens of the sector of the white corner of a dart. -/
def entrySecToksP : Program J (List CTok) eJ (listBitEncoding cTokBits) :=
  getDP ((optionGetD NB 0).comp (entrySecP r x secs a')) secs []

/-- **The entry of a dart after the clearing** (`clearEntry`). -/
def clearEntryP : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  ifProgram ((optionIsSome NB).comp (entrySecP r x secs a')) (appP (entryFrontP r a en) (secItemsP (entrySecToksP r x secs a')))
    en

/-- **The cups of the entry of a dart after the clearing** (`clearEntryCups`), for the program `ws` of the clearing. -/
def clearEntryCupsP (ws : Program J WordProgram eJ programBits) :
    Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB)) :=
  ifProgram ((optionIsSome NB).comp (entrySecP r x secs a'))
    (secCupsP ws (entrySecToksP r x secs a') (itemsLenP ws (entryFrontP r a en)))
    (constant _ _ [])

theorem itemsLetters_eq_sbItemsLen (ws : WordProgram) (l : List RItem) : itemsLetters ws l = sbItemsLen ws l := rfl

theorem entrySecP_run (j : J) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (entrySecP r x secs a').run j =
      (r.run j).graph.sectorOf (x.run j) (secs.run j).length ((r.run j).graph.R (a'.run j)) := by
  simp only [entrySecP, sectorOfP_run r x secs _ j h, RP_run, graphP_run]

theorem clearEntryP_run (j : J) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (clearEntryP r x secs a a' en).run j =
      clearEntry (r.run j) (x.run j) (secs.run j) (a.run j) (a'.run j) (en.run j) := by
  simp only [clearEntryP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, entrySecP_run r x secs a' j h,
    clearEntry]
  rcases e : (r.run j).graph.sectorOf (x.run j) (secs.run j).length ((r.run j).graph.R (a'.run j)) with _ | k
  · rfl
  · simp only [Option.isSome_some, if_true, appP_run, entryFrontP, takeP_run, lengthProgram_run, leafStretchItemsP_run,
      RP_run, graphP_run, secItemsP_run, entrySecToksP, getDP_run, Program.comp_run, Function.comp_apply,
      optionGetD_run, entrySecP_run r x secs a' j h, e, Option.getD_some]
    rfl

theorem clearEntryCupsP_run (ws : Program J WordProgram eJ programBits) (j : J)
    (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (clearEntryCupsP r x secs a a' en ws).run j =
      clearEntryCups (r.run j) (ws.run j) (x.run j) (secs.run j) (a.run j) (a'.run j) (en.run j) := by
  simp only [clearEntryCupsP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run,
    entrySecP_run r x secs a' j h, clearEntryCups]
  rcases e : (r.run j).graph.sectorOf (x.run j) (secs.run j).length ((r.run j).graph.R (a'.run j)) with _ | k
  · rfl
  · simp only [Option.isSome_some, if_true, secCupsP_run, entrySecToksP, getDP_run, Program.comp_run,
      Function.comp_apply, optionGetD_run, entrySecP_run r x secs a' j h, e, Option.getD_some, itemsLenP_run,
      entryFrontP, takeP_run, lengthProgram_run, leafStretchItemsP_run, RP_run, graphP_run, itemsLetters_eq_sbItemsLen]
    rfl

end Entry

/-! ## The cups of a run of darts -/

/-- **The cups of a run of darts in closed form**: those of each dart, shifted by the letters of the entries before
it. -/
theorem runCups_eq (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ Q : List ((ℕ × ℕ) × List RItem), runCups r ws x secs Q = (Q.mapIdx fun k q => (k, q)).flatMap fun p =>
      (clearEntryCups r ws x secs p.2.1.1 p.2.1.2 p.2.2).map fun c =>
        (((Q.take p.1).map fun q => itemsLetters ws (clearEntry r x secs q.1.1 q.1.2 q.2)).sum + c.1, c.2)
  | [] => rfl
  | q :: qs => by
    rw [runCups, runCups_eq r ws x secs qs, mapIdx_flatMap_cons]
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.take_succ_cons, List.map_cons,
      List.sum_cons, List.map_flatMap, List.map_map]
    congr 1
    · simp
    · congr 1; funext p; congr 1; funext c; simp [Nat.add_assoc]

end SymPlGH.Paper.Section14Record
