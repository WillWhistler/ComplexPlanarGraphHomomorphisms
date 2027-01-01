module

public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-! Earlier-row guards for the (C1) candidate table in Lemma 14.36.

A candidate list contains a slot for every block, even though the disc list
has entries only for reached stations. At a positive index, retain the slots
and use an earlier row as padding. At index zero there is no earlier row to read.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (ltP ltP_run isNatProgram isNatProgram_run)

/-- Guard the dependencies of the code table. The indices for the direction
relations of the pieces are checked separately. -/
def safeC1Row (t : ℕ) (cand : List ℕ) : List ℕ :=
  if t = 0 then [] else cand.map (fun p => if p < t then p else 0)

theorem safeC1Row_lt {t p : ℕ} {cand : List ℕ} (h : p ∈ safeC1Row t cand) : p < t := by
  unfold safeC1Row at h
  split at h
  · contradiction
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    split <;> omega

theorem safeC1Row_length_le (t : ℕ) (cand : List ℕ) : (safeC1Row t cand).length ≤ cand.length := by
  unfold safeC1Row
  split <;> simp

/-- Every actual earlier row survives at its original slot. -/
theorem safeC1Row_get {t p j : ℕ} {cand : List ℕ} (hj : cand[j]? = some p) (hp : p < t) :
    (safeC1Row t cand)[j]? = some p := by
  rw [safeC1Row, ite_eq_right (show t ≠ 0 by omega), List.getElem?_map, hj]
  simp [hp]

theorem safeC1Row_code {α : Type} {t p j : ℕ} {cand : List ℕ}
    (hj : cand[j]? = some p) (hp : p < t) (code : ℕ → α) (dflt : α) :
    ((safeC1Row t cand).map code).getD j dflt = code p := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, safeC1Row_get hj hp]
  rfl

/-- No condition on the choice index is needed for the fold's row bound. -/
theorem safeC1Rows_hrow (t : ℕ) (rows : List (List ℕ)) (v : ℕ) :
    ∀ p ∈ (rows.map (safeC1Row t)).getD v [], p < t := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rows[v]? with
  | none => simp
  | some cand => exact fun _ h => safeC1Row_lt (cand := cand) h

theorem safeC1Rows_replicate {r v : ℕ} (t : ℕ) (cand : List ℕ) (hv : v < r) :
    ((List.replicate r cand).map (safeC1Row t)).getD v [] = safeC1Row t cand := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hv)]
  simp

variable {I : Type} {eI : BitEncoding I} (tp : Program I ℕ eI NB)

/-- Run a C1 candidate program once, then guard each index. -/
def safeC1RowP (cand : Program I (List ℕ) eI (listBitEncoding NB)) : Program I (List ℕ) eI (listBitEncoding NB) :=
  ifProgram (isNatProgram tp 0) (constant eI (listBitEncoding NB) [])
    (mapWithProgram cand (ifProgram (ltP (entProgram NB) (inProgram tp)) (entProgram NB) (natProgram 0)))

theorem safeC1RowP_run (cand : Program I (List ℕ) eI (listBitEncoding NB)) (x : I) :
    (safeC1RowP tp cand).run x = safeC1Row (tp.run x) (cand.run x) := by
  simp only [safeC1RowP, ifProgram_run, isNatProgram_run, constant_run, mapWithProgram_run,
    ltP_run, entProgram_run, inProgram_run, natProgram_run, decide_eq_true_eq, safeC1Row]
  split
  · rfl
  · apply List.map_congr_left
    intro j _
    by_cases h : j < tp.run x <;> simp [h]

variable (rowsP : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)))

/-- Guard the row-list component of a given C1 entry. -/
def safeC1RowsP : Program I (List (List ℕ)) eI (listBitEncoding (listBitEncoding NB)) :=
  mapWithProgram rowsP (safeC1RowP (inProgram tp) (entProgram (listBitEncoding NB)))

theorem safeC1RowsP_run (x : I) :
    (safeC1RowsP tp rowsP).run x = (rowsP.run x).map (safeC1Row (tp.run x)) := by
  simp only [safeC1RowsP, mapWithProgram_run, safeC1RowP_run, entProgram_run, inProgram_run]

theorem safeC1RowsP_hrow (x : I) (v : ℕ) :
    ∀ p ∈ ((safeC1RowsP tp rowsP).run x).getD v [], p < tp.run x := by
  rw [safeC1RowsP_run]
  exact safeC1Rows_hrow _ _ _


end SymPlGH.Paper.Section14Record
