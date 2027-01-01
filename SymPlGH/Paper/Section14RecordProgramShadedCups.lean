module

public import SymPlGH.Paper.Section14RecordProgramShadedFaceFolds

/-!
# The cups and the closings of the merged content by machines (proof of Lemma 14.23)

The nested cups of the pieces of a string (`Record.sbCupsP`) are a fold of cups at the letters of the pieces before each,
read on the program of the start (`sbCupsP_eq_foldl`); the closings of the removed crossings in the merged content
(`Record.sbCloses`) are a fold of closings at the letters of the reading without the earlier keys
(`sbCloses_eq_foldl`). Both folds are computed by machines on every input (`sbCupsPP_run`, `sbClosesP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run takeP takeP_run enumProgram enumProgram_run idxOfProgram idxOfProgram_run wordLensProgram
  wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  notP notP_run)

/-! ## The cups -/

/-- **The steps of the nested cups**: each piece, the face and the letter after the earlier pieces. -/
def cupEntries (fi : ℕ) (ws : WordProgram) (l : List ℕ) (pos : ℕ) : List (ℕ × ℕ × ℕ) :=
  l.mapIdx fun j x => (x, fi, pos + ((l.take j).map fun y => (ws.word y).length).sum)

theorem cupEntries_cons (fi : ℕ) (ws : WordProgram) (x : ℕ) (l : List ℕ) (pos : ℕ) :
    cupEntries fi ws (x :: l) pos = (x, fi, pos) :: cupEntries fi ws l (pos + (ws.word x).length) := by
  simp only [cupEntries, List.mapIdx_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
    List.take_succ_cons, List.map_cons, List.sum_cons]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_mapIdx]
  congr 2
  omega

/-- **The nested cups as a fold of cups.** -/
theorem sbCupsP_eq_foldl (fi : ℕ) (ws : WordProgram) : ∀ (l : List ℕ) (pos : ℕ) (s : Record),
    Record.sbCupsP fi ws l pos s = (cupEntries fi ws l pos).foldl (fun r x => r.cupFace x.1 x.2.1 x.2.2) s
  | [], _, _ => rfl
  | x :: l, pos, s => by
    rw [Record.sbCupsP, cupEntries_cons, List.foldl_cons, sbCupsP_eq_foldl fi ws l]

section Machines

variable {J : Type} {eJ : BitEncoding J}

/-- **The letters of the strings of a list of nodes**, by a machine. -/
def nodesLettersP (ws : Program J WordProgram eJ programBits) (l : Program J (List ℕ) eJ LNB) :
    Program J ℕ eJ NB :=
  sumP (mapWithProgram l (getDP (entProgram NB) (inProgram (wordLensProgram.comp ws)) 0))

theorem nodesLettersP_run (ws : Program J WordProgram eJ programBits) (l : Program J (List ℕ) eJ LNB) (j : J) :
    (nodesLettersP ws l).run j = ((l.run j).map fun y => ((ws.run j).word y).length).sum := by
  simp only [nodesLettersP, sumP_run, mapWithProgram_run, getDP_run, entProgram_run, inProgram_run, Program.comp_run,
    Function.comp_apply, wordLensProgram_run]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [word_length]

/-- **The steps of the nested cups**, by a machine. -/
def cupEntriesP (fi pos : Program J ℕ eJ NB) (ws : Program J WordProgram eJ programBits)
    (l : Program J (List ℕ) eJ LNB) :
    Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  let k : Program ((ℕ × ℕ) × J) ℕ (prodBitEncoding (prodBitEncoding NB NB) eJ) NB :=
    (projectFirst NB NB).comp (entProgram _)
  let x : Program ((ℕ × ℕ) × J) ℕ (prodBitEncoding (prodBitEncoding NB NB) eJ) NB :=
    (projectSecond NB NB).comp (entProgram _)
  mapWithProgram (enumProgram l) (x.fanout ((inProgram fi).fanout (addP (inProgram pos) (nodesLettersP (inProgram ws) (takeP k (inProgram l))))))

theorem cupEntriesP_run (fi pos : Program J ℕ eJ NB) (ws : Program J WordProgram eJ programBits)
    (l : Program J (List ℕ) eJ LNB) (j : J) :
    (cupEntriesP fi pos ws l).run j = cupEntries (fi.run j) (ws.run j) (l.run j) (pos.run j) := by
  rw [cupEntries, mapIdx_eq_map_enum']
  simp only [cupEntriesP, mapWithProgram_run, enumProgram_run]
  apply List.map_congr_left
  rintro ⟨k, x⟩ _
  simp only [Program.fanout_run, inProgram_run, Program.comp_run, Function.comp_apply, entProgram_run,
    projectSecond_run, projectFirst_run, addP_run, nodesLettersP_run, takeP_run]

end Machines

theorem add_lt_two_pow_sizes (a b : ℕ) : a + b < 2 ^ (Nat.size a + Nat.size b + 1) := by
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

/-- **The machine of the nested cups.** -/
def sbCupsPP {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (fi pos : Program J ℕ eJ NB)
    (ws : Program J WordProgram eJ programBits) (l : Program J (List ℕ) eJ LNB) :
    Program J Record eJ recordData :=
  (recordFoldP cupStepProgram emptyRecord faceFoldCap 2).comp (r.fanout (cupEntriesP fi pos ws l))

theorem sbCupsPP_run {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (fi pos : Program J ℕ eJ NB)
    (ws : Program J WordProgram eJ programBits) (l : Program J (List ℕ) eJ LNB) (j : J) :
    (sbCupsPP r fi pos ws l).run j = Record.sbCupsP (fi.run j) (ws.run j) (l.run j) (pos.run j) (r.run j) := by
  rw [sbCupsP_eq_foldl]
  simp only [sbCupsPP, Program.comp_run, Function.comp_apply, Program.fanout_run, cupEntriesP_run]
  rw [faceFoldP_run cupStepProgram (fun x => x.1 + x.2.2) ?_ ?_]
  · congr 1; funext s x; exact cupStepProgram_run s x.1 x.2.1 x.2.2
  · intro x
    have := add_lt_two_pow_sizes x.1 x.2.2
    have e : (prodBitEncoding NB (prodBitEncoding NB NB)).size x =
        2 * NB.size x.1 + 1 + (2 * NB.size x.2.1 + 1 + NB.size x.2.2) := by
      simp only [prodBitEncoding_size]
    rw [e]
    simp only [natBitEncoding_size_eq_natSize] at this ⊢
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro Y s x hY h
    rw [cupStepProgram_run]
    obtain ⟨hw, ht⟩ := cupFace_bounds hY s x.1 x.2.1 x.2.2 h
    exact ⟨le_trans hw (by omega), ht.mono (by omega)⟩

/-! ## The closings -/

/-- **The steps of the closings of the removed crossings**: the face, the letter in the reading without the earlier
keys, the node and whether its dual is written. -/
def closeEntries (ws : WordProgram) (fi : ℕ) (Z : List (ℕ × ℕ × Bool)) (its : List RItem) :
    List (ℕ × ℕ × ℕ × Bool) :=
  Z.mapIdx fun j z => (fi, sbItemsLen ws ((closeItems its Z j).takeWhile fun it => decide (it.key ≠ z.1)), z.2.1, !z.2.2)

/-- **The closings of the removed crossings as a fold of closings.** -/
theorem sbCloses_eq_foldl (ws : WordProgram) (fi : ℕ) : ∀ (Z : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record),
    Record.sbCloses ws fi Z its s =
      (closeEntries ws fi Z its).foldl (fun r x => r.sbClose x.1 x.2.1 x.2.2.1 x.2.2.2) s
  | [], _, _ => rfl
  | (key, p, inv) :: Z, its, s => by
    rw [Record.sbCloses, sbCloses_eq_foldl ws fi Z]
    simp only [closeEntries, List.mapIdx_cons, List.foldl_cons]
    have h0 : closeItems its ((key, p, inv) :: Z) 0 = its := by simp [closeItems]
    rw [h0]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp only [List.getElem_mapIdx]
    rw [← closeItems_succ its (key, p, inv) Z j]

section CloseMachines

variable {J : Type} {eJ : BitEncoding J}

/-- **The steps of the closings**, by a machine. -/
def closeEntriesP (ws : Program J WordProgram eJ programBits) (fi : Program J ℕ eJ NB)
    (Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits) (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) :
    Program J (List (ℕ × ℕ × ℕ × Bool)) eJ (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB)))) :=
  let ci := closeItemsP (inProgram Z) chPosP (inProgram its)
  let tw := takeP (idxOfProgram (chFstP chEntP) (mapWithProgram ci (itKeyP (entProgram ritemBits)))) ci
  mapWithProgram (enumProgram Z) ((inProgram fi).fanout ((itemsLenP (inProgram ws) tw).fanout ((chNodeP chEntP).fanout
    (notP (chInvP chEntP)))))

theorem closeEntriesP_run (ws : Program J WordProgram eJ programBits) (fi : Program J ℕ eJ NB)
    (Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits) (its : Program J (List RItem) eJ (listBitEncoding ritemBits))
    (j : J) : (closeEntriesP ws fi Z its).run j = closeEntries (ws.run j) (fi.run j) (Z.run j) (its.run j) := by
  rw [closeEntries, mapIdx_eq_map_enum']
  simp only [closeEntriesP, mapWithProgram_run, enumProgram_run]
  apply List.map_congr_left
  rintro ⟨k, z⟩ _
  simp only [Program.fanout_run, inProgram_run, itemsLenP_run, takeP_run, idxOfProgram_run, chFstP_run, chEntP_run,
    mapWithProgram_run, closeItemsP_run, chPosP_run, itKeyP_run, entProgram_run, chNodeP_run, notP_run, chInvP_run,
    takeWhile_key_ne]

/-- **The machine of the closings of the removed crossings.** -/
def sbClosesP (r : Program J Record eJ recordData) (ws : Program J WordProgram eJ programBits) (fi : Program J ℕ eJ NB)
    (Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits) (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) :
    Program J Record eJ recordData :=
  (recordFoldP closeStepFP emptyRecord faceFoldCap 2).comp (r.fanout (closeEntriesP ws fi Z its))

theorem sbClosesP_run (r : Program J Record eJ recordData) (ws : Program J WordProgram eJ programBits)
    (fi : Program J ℕ eJ NB) (Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits)
    (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) (j : J) :
    (sbClosesP r ws fi Z its).run j = Record.sbCloses (ws.run j) (fi.run j) (Z.run j) (its.run j) (r.run j) := by
  rw [sbCloses_eq_foldl]
  simp only [sbClosesP, Program.comp_run, Function.comp_apply, Program.fanout_run, closeEntriesP_run]
  rw [faceFoldP_run closeStepFP (fun x => x.2.2.1 + x.2.1) ?_ ?_]
  · congr 1; funext s x; exact closeStepFP_run s x.1 x.2.1 x.2.2.1 x.2.2.2
  · intro x
    have := add_lt_two_pow_sizes x.2.2.1 x.2.1
    have e : (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))).size x =
        2 * NB.size x.1 + 1 + (2 * NB.size x.2.1 + 1 + (2 * NB.size x.2.2.1 + 1 + BB.size x.2.2.2)) := by
      simp only [prodBitEncoding_size]
    rw [e]
    simp only [natBitEncoding_size_eq_natSize] at this ⊢
    exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro Y s x hY h
    rw [closeStepFP_run]
    obtain ⟨hw, ht⟩ := sbClose_bounds hY s x.1 x.2.1 x.2.2.1 x.2.2.2 h
    exact ⟨hw, ht.mono (by omega)⟩

end CloseMachines

end SymPlGH.Paper.Section14Record
