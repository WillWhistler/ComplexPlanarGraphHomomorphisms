module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleOriginTrace

/-!
# Pairing in the original checkerboard addresses

At a cut the discarded word is closed under the input edge pairing.
Restriction of that pairing and composition of the survivor crosswalk
therefore preserve every original mate. Recorded edge identifiers are
the least darts of the literal original pairs.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericCheckerboardScheduleMateTrace.readNumber (row : List ℕ) (i : ℕ) := row[i]?.getD 0
open NumericCheckerboardScheduleMateTrace

private theorem read_successor {n : ℕ} (step : Fin n → Fin n) (i : Fin n) :
    readNumber (numericSuccessorTable step) i.val = (step i).val := numericSuccessorTable_getD step i

private theorem read_at {row : List ℕ} {i : ℕ} (fits : i < row.length) : readNumber row i = row[i] := by
  change row[i]?.getD 0 = row[i]
  rw [List.getElem?_eq_getElem fits]
  rfl

private theorem read_map {row : List ℕ} {i : ℕ} (fits : i < row.length) (f : ℕ → ℕ) :
    readNumber (row.map f) i = f (readNumber row i) := by
  rw [read_at (by simpa only [List.length_map] using fits),List.getElem_map,read_at fits]

/-- The local cut pairing reads the original pairing in cut positions. -/
theorem numericCheckerboardLocalCut_pairing (map : NumericCheckerboardMap) (root : ℕ)
    (address : NumericCheckerboardMoveAddress) :
    let cut := numericCheckerboardLocalCut map root address
    cut.2.1.2 = cut.1.map (fun dart => cut.1.idxOf (readNumber map.2 dart)) := by
  unfold numericCheckerboardLocalCut
  split <;> rfl

private theorem retained_pairing_mem (code : MapCode) (well : code.WellFormed) (root : ℕ)
    (kind : Fin 3) (dart : Fin code.dartCount) (i : ℕ)
    (kept : i ∈ (numericCheckerboardLocalCut (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)
        root (kind,dart.val)).1) :
    readNumber (numericSuccessorTable code.pairing) i ∈
      (numericCheckerboardLocalCut (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)
        root (kind,dart.val)).1 := by
  rw [numericCheckerboardLocalCut_origins,numericSuccessorTable_length,mem_dartCrosswalk] at kept ⊢
  let point : Fin code.dartCount := ⟨i,kept.1⟩
  have read : readNumber (numericSuccessorTable code.pairing) i = (code.pairing point).val :=
    read_successor code.pairing point
  rw [read]
  refine ⟨(code.pairing point).isLt,fun retired => kept.2 ?_⟩
  rw [numericCheckerboardErased_mapCode] at retired ⊢
  let next := if kind = 1 then code.faceRotation dart else code.rotation dart
  change (code.pairing point).val ∈ [dart.val,next.val,(code.pairing dart).val,(code.pairing next).val] at retired
  change point.val ∈ [dart.val,next.val,(code.pairing dart).val,(code.pairing next).val]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.val_inj] at retired ⊢
  have reverse (x : Fin code.dartCount) (eq : code.pairing point = x) : point = code.pairing x := by
    rw [← eq,well.2.1]
  rcases retired with first | second | firstMate | secondMate
  · exact Or.inr (Or.inr (Or.inl (reverse _ first)))
  · exact Or.inr (Or.inr (Or.inr (reverse _ second)))
  · exact Or.inl ((reverse _ firstMate).trans (well.2.1 dart))
  · exact Or.inr (Or.inl ((reverse _ secondMate).trans (well.2.1 next)))

/-- The current pairing, looked up through the composed crosswalk,
is restriction of the original pairing to the retained addresses. -/
def NumericCheckerboardOriginalPairing (source : List ℕ) (state : NumericCheckerboardScheduleState) : Prop :=
  ∀ i < state.1.2.1.1.length,
    readNumber state.1.1 (readNumber state.1.2.1.2 i) = readNumber source (readNumber state.1.1 i)

/-- The initial schedule state records the original pairing. -/
theorem numericCheckerboardScheduleInitial_originalPairing (code : MapCode) (root : ℕ) :
    NumericCheckerboardOriginalPairing (numericSuccessorTable code.pairing)
      (numericCheckerboardScheduleInitial (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)
        root) := by
  intro i within
  have count : (numericSuccessorTable code.rotation).length = code.dartCount := numericSuccessorTable_length _
  change i < (numericSuccessorTable code.rotation).length at within
  let dart : Fin code.dartCount := ⟨i,count ▸ within⟩
  change readNumber (List.range (numericSuccessorTable code.rotation).length)
      (readNumber (numericSuccessorTable code.pairing) dart.val) =
    readNumber (numericSuccessorTable code.pairing) (readNumber (List.range (numericSuccessorTable code.rotation).length) dart.val)
  rw [count,read_successor]
  have read (flag : Fin code.dartCount) : readNumber (List.range code.dartCount) flag.val = flag.val := by
    rw [read_at (by rw [List.length_range]; exact flag.isLt),List.getElem_range]
  rw [read,read,read_successor]

/-- Advancing the schedule keeps the original pairing record. -/
theorem numericCheckerboardScheduleAdvance_originalPairing
    (source : List ℕ) (state : NumericCheckerboardScheduleState)
    (old : NumericCheckerboardOriginalPairing source state) (code : MapCode) (well : code.WellFormed)
    (rows : state.1.2.1 = (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing))
    (kind : Fin 3) (dart : Fin code.dartCount) :
    NumericCheckerboardOriginalPairing source (numericCheckerboardScheduleAdvance state (kind,dart.val)) := by
  let cut := numericCheckerboardLocalCut state.1.2.1 state.1.2.2 (kind,dart.val)
  intro j fits
  change j < cut.2.1.1.length at fits
  have shape := numericCheckerboardLocalCut_shape state.1.2.1 state.1.2.2 (kind,dart.val)
  have kept : j < cut.1.length := shape.rotationLength ▸ fits
  let i := readNumber cut.1 j
  have mem : i ∈ cut.1 := by rw [show i = cut.1[j] from read_at kept]; exact List.getElem_mem kept
  let mate := readNumber state.1.2.1.2 i
  have mateKept : mate ∈ cut.1 := by
    dsimp only [mate,cut] at mem ⊢
    rw [rows] at mem ⊢
    exact retained_pairing_mem code well state.1.2.2 kind dart i mem
  have oldFits : i < state.1.2.1.1.length := by
    rw [show cut.1 = _ from numericCheckerboardLocalCut_origins _ _ _] at mem
    exact (mem_dartCrosswalk.mp mem).1
  have pairRead : readNumber cut.2.1.2 j = cut.1.idxOf mate := by
    rw [show cut.2.1.2 = _ from numericCheckerboardLocalCut_pairing _ _ _]
    exact read_map kept _
  have mateIndex : cut.1.idxOf mate < cut.1.length := List.idxOf_lt_length_of_mem mateKept
  have readMate : readNumber cut.1 (cut.1.idxOf mate) = mate :=
    (read_at mateIndex).trans (List.getElem_idxOf mateIndex)
  change readNumber (cut.1.map (readNumber state.1.1)) (readNumber cut.2.1.2 j) =
    readNumber source (readNumber (cut.1.map (readNumber state.1.1)) j)
  rw [pairRead,read_map mateIndex,readMate,read_map kept]
  exact old i oldFits

/-- Both pairs in a printed edit are literal source pairs, in the
selected order. Taking the minimum names the original edge. -/
theorem numericCheckerboardRetiredOriginalDarts_originalPairing
    (source : List ℕ) (state : NumericCheckerboardScheduleState)
    (old : NumericCheckerboardOriginalPairing source state) (code : MapCode)
    (rows : state.1.2.1 = (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing))
    (kind : Fin 3) (dart : Fin code.dartCount) :
    let next := if kind = 1 then code.faceRotation dart else code.rotation dart
    let first := readNumber state.1.1 dart.val
    let second := readNumber state.1.1 next.val
    numericCheckerboardRetiredOriginalDarts state (kind,dart.val) =
      [first,second,readNumber source first,readNumber source second] := by
  let next := if kind = 1 then code.faceRotation dart else code.rotation dart
  have paired (d : Fin code.dartCount) :
      readNumber state.1.1 (code.pairing d).val = readNumber source (readNumber state.1.1 d.val) := by
    have inside : d.val < state.1.2.1.1.length := by rw [rows,numericSuccessorTable_length]; exact d.isLt
    have read := old d.val inside
    rw [rows] at read
    change readNumber state.1.1 (readNumber (numericSuccessorTable code.pairing) d.val) = _ at read
    rw [read_successor] at read
    exact read
  unfold numericCheckerboardRetiredOriginalDarts
  rw [rows,numericCheckerboardErased_mapCode]
  simp only [List.map_cons,List.map_nil]
  change [readNumber state.1.1 dart.val,readNumber state.1.1 next.val,
    readNumber state.1.1 (code.pairing dart).val,readNumber state.1.1 (code.pairing next).val] = _
  rw [paired dart,paired next]

/-- The relation to the original edge pairing holds at every physical
prefix reached by the selector. -/
theorem numericCheckerboardSchedulePrefix_originalPairing
    {Valid : NumericCheckerboardMap × ℕ → Prop}
    (wellRows : ∀ rooted, Valid rooted → rooted.1.1 ≠ [] → ∃ code : MapCode,
      code.WellFormed ∧ rooted.1 = (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing))
    (move : ∀ rooted, Valid rooted → rooted.1.1 ≠ [] →
      ∃ address, numericCheckerboardMoveSelectorProgram.run rooted = some address ∧
        Valid (numericCheckerboardLocalCut rooted.1 rooted.2 address).2 ∧
        (numericCheckerboardLocalCut rooted.1 rooted.2 address).2.1.1.length + 4 = rooted.1.1.length)
    (source : List ℕ) (state : NumericCheckerboardScheduleState) (valid : Valid state.1.2)
    (pairing : NumericCheckerboardOriginalPairing source state) (clock : List Unit) :
    NumericCheckerboardOriginalPairing source (stateAfter numericCheckerboardScheduleTickProgram.run state clock) := by
  induction clock generalizing state with
  | nil => exact pairing
  | cons tick clock ih =>
    change NumericCheckerboardOriginalPairing source (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state,tick)) clock)
    by_cases empty : state.1.2.1.1 = []
    · rw [numericCheckerboardScheduleTickProgram_empty state empty tick]
      exact ih state valid pairing
    · obtain ⟨address,selected,nextLegal,_⟩ := move _ valid empty
      obtain ⟨code,well,rows⟩ := wellRows _ valid empty
      have bound := (numericCheckerboardMoveSelectorProgram_some state.1.2.1 state.1.2.2 selected).1
      have fits : address.2 < code.dartCount := by simpa only [rows,numericSuccessorTable_length] using bound
      have after := numericCheckerboardScheduleAdvance_originalPairing source state pairing code well rows
        address.1 ⟨address.2,fits⟩
      rw [numericCheckerboardScheduleTickProgram_run,selected]
      exact ih _ nextLegal after

end SymPlGH.Source
