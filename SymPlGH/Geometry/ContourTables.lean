module

public import SymPlGH.Geometry.ContourForest

/-!
# The contour code computed on number tables

See Section 17.

The contour code of the scanned spanning forest written as a function of the two input tables
alone, on lists of numbers (`contourCodeOfTables`): the tables are first read as maps on the
darts `0, …, n − 1` (`normRow`), the scan runs on a flag list and a label list
(`forestStepL`), the contour table is formed (`contourTableL`) and the code is written by
`contourCodeFrom`. On the tables of a well-formed planar map this is the code of
`contourCorrect_forest`, hence correct (`contourCorrect_ofTables`). The programs compute
exactly these list functions.
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian

/-- A table row read as a map on `0, …, n − 1`, an entry out of range fixing its dart. -/
def normRow (n : ℕ) (row : List ℕ) : List ℕ :=
  (List.range n).map fun d => if row.getD d 0 < n then row.getD d 0 else d

/-- The normalized rotation row is the successor table of the rotation. -/
theorem normRow_rotation (t : List ℕ × List ℕ) :
    normRow t.1.length t.1 = numericSuccessorTable (mapOfTables t).rotation := by
  apply List.ext_getElem (by simp [normRow, numericSuccessorTable, mapOfTables])
  intro i h1 h2
  simp only [normRow, List.getElem_map, List.getElem_range, numericSuccessorTable,
    List.getElem_ofFn, mapOfTables, List.getD_eq_getElem?_getD]
  split_ifs <;> simp

/-- The normalized pairing row is the successor table of the pairing. -/
theorem normRow_pairing (t : List ℕ × List ℕ) :
    normRow t.1.length t.2 = numericSuccessorTable (mapOfTables t).pairing := by
  apply List.ext_getElem (by simp [normRow, numericSuccessorTable, mapOfTables])
  intro i h1 h2
  simp only [normRow, List.getElem_map, List.getElem_range, numericSuccessorTable,
    List.getElem_ofFn, mapOfTables, List.getD_eq_getElem?_getD]
  split_ifs <;> simp

/-- One step of the label scan on lists, at a dart `e.1` with mate `e.2`. -/
def forestStepL (s : List Bool × List ℕ) (e : ℕ × ℕ) : List Bool × List ℕ :=
  if s.2.getD e.1 0 = s.2.getD e.2 0 then s
  else (((s.1.set e.1 true).set e.2 true),
    s.2.map fun v => if v = s.2.getD e.2 0 then s.2.getD e.1 0 else v)

/-- The list forest step agrees with the forest step. -/
theorem forestStepL_ofFn (M : MapCode) (a : Fin M.dartCount → Bool) (l : Fin M.dartCount → ℕ)
    (d : Fin M.dartCount) :
    forestStepL (List.ofFn a, List.ofFn l) (d.val, (M.pairing d).val) =
      (List.ofFn (forestStep M (a, l) d).1, List.ofFn (forestStep M (a, l) d).2) := by
  have hl : ∀ x : Fin M.dartCount, (List.ofFn l).getD x.val 0 = l x := fun x => by
    simp [List.getD_eq_getElem?_getD]
  simp only [forestStepL, forestStep, hl]
  by_cases h : l d = l (M.pairing d)
  · simp [h]
  · simp only [h, ↓reduceIte]
    refine Prod.ext ?_ ?_
    · apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_set, List.getElem_ofFn]
      have hi : i < M.dartCount := by simpa using h2
      by_cases hp : (M.pairing d).val = i
      · simp [hp, Fin.ext_iff]
      · by_cases hd : d.val = i
        · simp [hp, hd, Fin.ext_iff]
        · simp only [hp, hd, ↓reduceIte]
          simp [Fin.ext_iff, Ne.symm hd, Ne.symm hp]
    · simp [List.map_ofFn, Function.comp_def]

/-- The label scan on lists. -/
noncomputable def forestScanL (rotN pairN : List ℕ) : List Bool × List ℕ :=
  (pairN.mapIdx fun d p => (d, p)).foldl forestStepL
    (rotN.map fun _ => false, numericVertexAllIdentifiers.run rotN)

/-- Folding list forest steps agrees with folding forest steps. -/
theorem foldl_forestStepL (M : MapCode) : ∀ (L : List (Fin M.dartCount))
    (st : (Fin M.dartCount → Bool) × (Fin M.dartCount → ℕ)),
    (L.map fun d => (d.val, (M.pairing d).val)).foldl forestStepL (List.ofFn st.1, List.ofFn st.2) =
      (List.ofFn (L.foldl (forestStep M) st).1, List.ofFn (L.foldl (forestStep M) st).2)
  | [], st => rfl
  | d :: L, st => by
    simp only [List.map_cons, List.foldl_cons]
    rw [show forestStepL (List.ofFn st.1, List.ofFn st.2) (d.val, (M.pairing d).val) =
      (List.ofFn (forestStep M st d).1, List.ofFn (forestStep M st d).2) from
      forestStepL_ofFn M st.1 st.2 d]
    exact foldl_forestStepL M L _

/-- The list forest scan of the numeric tables of a map code is the list form of its forest scan. -/
theorem forestScanL_eq (M : MapCode) :
    forestScanL (numericSuccessorTable M.rotation) (numericSuccessorTable M.pairing) =
      (List.ofFn (forestScan M).1, List.ofFn (forestScan M).2) := by
  have hent : (numericSuccessorTable M.pairing).mapIdx (fun d p => (d, p)) =
      (List.finRange M.dartCount).map fun d => (d.val, (M.pairing d).val) := by
    apply List.ext_getElem (by simp [numericSuccessorTable])
    intro i h1 h2
    simp [numericSuccessorTable]
  have hinit : ((numericSuccessorTable M.rotation).map fun _ => false,
      numericVertexAllIdentifiers.run (numericSuccessorTable M.rotation)) =
      (List.ofFn (forestInit M).1, List.ofFn (forestInit M).2) := by
    rw [numericVertexAllIdentifiers_mapCode]
    simp [numericSuccessorTable, forestInit, List.map_ofFn, Function.comp_def]
  rw [forestScanL, hent, hinit, foldl_forestStepL]
  rfl

/-- The contour table on lists. -/
def contourTableL (flags : List Bool) (rotN pairN : List ℕ) : List ℕ :=
  (List.range rotN.length).map fun d =>
    if flags.getD d false then rotN.getD (pairN.getD d d) d else rotN.getD d d

/-- The list contour table built from the numeric tables of a map code is the successor table of
    its contour step. -/
theorem contourTableL_eq (M : MapCode) (f : Fin M.dartCount → Bool) :
    contourTableL (List.ofFn f) (numericSuccessorTable M.rotation)
      (numericSuccessorTable M.pairing) = numericSuccessorTable (contourStep M f) := by
  apply List.ext_getElem (by simp [contourTableL, numericSuccessorTable])
  intro i h1 h2
  have hi : i < M.dartCount := by simpa [numericSuccessorTable] using h2
  simp only [contourTableL, List.getElem_map, List.getElem_range, numericSuccessorTable,
    List.getElem_ofFn, contourStep, List.getD_eq_getElem?_getD]
  by_cases h : f ⟨i, hi⟩ = true
  · simp [h, hi]
  · simp [h, hi]

/-- **The contour code of the tables**, on lists of numbers. -/
noncomputable def contourCodeOfTables (t : List ℕ × List ℕ) : ContourCode :=
  let rotN := normRow t.1.length t.1
  let pairN := normRow t.1.length t.2
  let s := forestScanL rotN pairN
  contourCodeFrom s.1 (contourTableL s.1 rotN pairN) pairN

/-- **The contour code of the tables of a well-formed planar map is correct.** -/
theorem contourCorrect_ofTables (t : List ℕ × List ℕ) (ht : PlanarTables t) :
    ContourCorrect (mapOfTables t) (contourCodeOfTables t) := by
  have h := contourCorrect_forest ht.2.1 ht.2.2
  simp only [contourCodeOfTables]
  rw [normRow_rotation, normRow_pairing, forestScanL_eq]
  simp only
  rw [contourTableL_eq]
  exact h

end SymPlGH.Geometry
