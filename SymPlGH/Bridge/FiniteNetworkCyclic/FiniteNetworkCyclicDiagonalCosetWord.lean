module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDiagonalCoset

/-!
# Printed diagonal cyclic coset

An `n`-coordinate diagonal solution set is printed with one offset
vector and `n` one-coordinate generators. All residues and vector
widths satisfy the public Smith coset contract.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- One printed vector supported at a single diagonal coordinate. -/
def diagonalGeneratorWord
    (modulus count : ℕ)
    (generators : Fin count → Fin modulus)
    (selected : Fin count) : List ℕ :=
  List.ofFn fun coordinate : Fin count =>
    if coordinate = selected then (generators selected).val else 0

/-- The public bounded coset word formed from scalar lookup outputs. -/
def diagonalCosetWord
    (modulus count : ℕ)
    (offsets generators : Fin count → Fin modulus) : CosetWord :=
  (count,
    (List.ofFn fun coordinate : Fin count => (offsets coordinate).val,
      List.ofFn fun selected : Fin count =>
        diagonalGeneratorWord modulus count generators selected))

/-- Every printed vector is canonical and there is exactly one
generator per declared coordinate. -/
theorem diagonalCosetWord_valid
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (offsets generators : Fin count → Fin modulus) :
    CosetValid modulus
      (diagonalCosetWord modulus count offsets generators) := by
  unfold CosetValid diagonalCosetWord
  refine ⟨hpositive, by simp, ?_, by simp, ?_⟩
  · intro value hvalue
    obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (offsets coordinate).isLt
  · intro generator hgenerator
    obtain ⟨selected, rfl⟩ := List.mem_ofFn.mp hgenerator
    constructor
    · simp [diagonalGeneratorWord]
    · intro value hvalue
      obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hvalue
      simp only [diagonalGeneratorWord] at *
      split_ifs
      · exact (generators selected).isLt
      · exact hpositive

private theorem diagonalGeneratorWord_getD
    (modulus count : ℕ)
    (generators : Fin count → Fin modulus)
    (selected coordinate : Fin count) :
    (diagonalGeneratorWord modulus count generators selected)[coordinate.val]?.getD 0 =
      if coordinate = selected then (generators selected).val else 0 := by
  simp [diagonalGeneratorWord, coordinate.isLt]

private theorem diagonalCosetWord_generator_getD
    (modulus count : ℕ)
    (offsets generators : Fin count → Fin modulus)
    (selected coordinate : Fin count) :
    (((diagonalCosetWord modulus count offsets generators).2.2[selected.val]?.getD
      [])[coordinate.val]?.getD 0) =
        (if coordinate = selected then
          (generators selected).val else 0) := by
  simp [diagonalCosetWord,
    selected.isLt, diagonalGeneratorWord_getD]

private theorem sum_range_oneHot
    (count : ℕ) (coordinate : Fin count)
    (term : ℕ → ℕ) :
    ((List.range count).map fun index =>
      if index = coordinate.val then term index else 0).sum =
        term coordinate.val := by
  classical
  rw [← List.sum_toFinset
    (fun index => if index = coordinate.val then term index else 0)
    (List.nodup_range)]
  rw [List.toFinset_range]
  simp [Finset.mem_range,
    coordinate.isLt]

private theorem diagonalCosetWord_offset_getD
    (modulus count : ℕ)
    (offsets generators : Fin count → Fin modulus)
    (coordinate : Fin count) :
    (diagonalCosetWord modulus count offsets generators).2.1[coordinate.val]?.getD 0 =
      (offsets coordinate).val := by
  simp [diagonalCosetWord, coordinate.isLt]

private theorem diagonalCosetWord_generatorSum
    (modulus count : ℕ)
    (offsets generators : Fin count → Fin modulus)
    (coefficients : List ℕ) (coordinate : Fin count) :
    ((List.range count).map fun index =>
      (coefficients[index]?.getD 0) *
        (((diagonalCosetWord modulus count offsets generators).2.2[index]?.getD
          [])[coordinate.val]?.getD 0)).sum =
      (coefficients[coordinate.val]?.getD 0) *
        (generators coordinate).val := by
  have hmap :
      ((List.range count).map fun index =>
        (coefficients[index]?.getD 0) *
          (((diagonalCosetWord modulus count offsets generators).2.2[index]?.getD
            [])[coordinate.val]?.getD 0)) =
        ((List.range count).map fun index =>
          if index = coordinate.val then
            (coefficients[index]?.getD 0) *
              (generators coordinate).val else 0) := by
    apply List.map_congr_left
    intro index hindex
    have hlt : index < count := List.mem_range.mp hindex
    have hentry := diagonalCosetWord_generator_getD
      modulus count offsets generators ⟨index, hlt⟩ coordinate
    have hindexEntry :
        (((diagonalCosetWord modulus count offsets generators).2.2[index]?.getD
          [])[coordinate.val]?.getD 0) =
            if coordinate = (⟨index, hlt⟩ : Fin count) then
              (generators ⟨index, hlt⟩).val else 0 :=
      hentry
    rw [hindexEntry]
    by_cases heq : index = coordinate.val
    · have hfin : (⟨index, hlt⟩ : Fin count) = coordinate :=
        Fin.ext heq
      simp [heq]
    · have hfin : coordinate ≠ (⟨index, hlt⟩ : Fin count) := by
        intro h
        exact heq (congrArg Fin.val h).symm
      simp [heq, hfin]
  rw [hmap]
  exact sum_range_oneHot count coordinate
    (fun index => (coefficients[index]?.getD 0) *
      (generators coordinate).val)

private theorem diagonalCosetWord_coordinate
    (modulus count : ℕ)
    (offsets generators values : Fin count → Fin modulus)
    (coefficients : List ℕ) (coordinate : Fin count) :
    (List.ofFn fun index : Fin count => (values index).val)[coordinate.val]?.getD 0 =
        ((diagonalCosetWord modulus count offsets generators).2.1[coordinate.val]?.getD 0 +
          ((List.range
            (diagonalCosetWord modulus count offsets generators).2.2.length).map
            fun index =>
              (coefficients[index]?.getD 0) *
                (((diagonalCosetWord modulus count offsets generators).2.2[index]?.getD
                  [])[coordinate.val]?.getD 0)).sum) % modulus ↔
      (values coordinate).val =
        ((offsets coordinate).val +
          (coefficients[coordinate.val]?.getD 0) *
            (generators coordinate).val) % modulus := by
  rw [show (diagonalCosetWord modulus count offsets generators).2.2.length =
    count by simp [diagonalCosetWord]]
  rw [diagonalCosetWord_offset_getD,
    diagonalCosetWord_generatorSum]
  simp [coordinate.isLt]

/-- The printed public coset predicate is exactly the independent
coordinate affine product. -/
theorem diagonalCosetWord_contains_iff
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (offsets generators values : Fin count → Fin modulus) :
    CosetContains modulus
        (diagonalCosetWord modulus count offsets generators)
        (List.ofFn fun coordinate : Fin count =>
          (values coordinate).val) ↔
      DiagonalCosetContains modulus count offsets generators values := by
  constructor
  · intro hcontains
    obtain ⟨_, _, _, coefficients, hlength, hbounds,
      hcoordinates⟩ := hcontains
    let multipliers : Fin count → Fin modulus := fun coordinate =>
      ⟨coefficients[coordinate.val]?.getD 0, by
        have hindex : coordinate.val < coefficients.length := by
          rw [hlength]
          simp [diagonalCosetWord]
        rw [List.getElem?_eq_getElem hindex]
        exact hbounds _ (List.getElem_mem hindex)⟩
    refine ⟨multipliers, ?_⟩
    intro coordinate
    have hcoordinate :=
      (diagonalCosetWord_coordinate modulus count offsets
        generators values coefficients coordinate).1
        (hcoordinates coordinate)
    exact hcoordinate
  · rintro ⟨multipliers, hcoordinates⟩
    let coefficients : List ℕ :=
      List.ofFn fun coordinate : Fin count =>
        (multipliers coordinate).val
    refine ⟨diagonalCosetWord_valid modulus count hpositive
      offsets generators, by simp [diagonalCosetWord], ?_,
      coefficients, by simp [coefficients, diagonalCosetWord],
      ?_, ?_⟩
    · intro value hvalue
      obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hvalue
      exact (values coordinate).isLt
    · intro value hvalue
      obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hvalue
      exact (multipliers coordinate).isLt
    · intro coordinate
      change Fin count at coordinate
      apply (diagonalCosetWord_coordinate modulus count offsets
        generators values coefficients coordinate).2
      have hcoeff :
          coefficients[coordinate.val]?.getD 0 =
            (multipliers coordinate).val := by
        simp [coefficients, coordinate.isLt]
      rw [hcoeff]
      exact hcoordinates coordinate

/-- A successful scalar lookup at every coordinate produces a valid
public coset word containing exactly the canonical diagonal solutions. -/
theorem diagonalCosetWord_exact
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients targets offsets generators values :
      Fin count → Fin modulus)
    (hlookups : ∀ coordinate : Fin count,
      scalarEquationCoset modulus hpositive
        (coefficients coordinate) (targets coordinate) =
          some (offsets coordinate, generators coordinate)) :
    CosetContains modulus
        (diagonalCosetWord modulus count offsets generators)
        (List.ofFn fun coordinate : Fin count =>
          (values coordinate).val) ↔
      DiagonalSolution modulus count coefficients targets values :=
  (diagonalCosetWord_contains_iff modulus count hpositive
      offsets generators values).trans
    (diagonalCosetContains_iff_solution modulus count hpositive
      coefficients targets offsets generators values hlookups)

/-- The same exactness theorem for an arbitrary canonical printed
label list of the declared width. -/
theorem diagonalCosetWord_exact_labels
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients targets offsets generators :
      Fin count → Fin modulus)
    (hlookups : ∀ coordinate : Fin count,
      scalarEquationCoset modulus hpositive
        (coefficients coordinate) (targets coordinate) =
          some (offsets coordinate, generators coordinate))
    (labels : List ℕ) (hwidth : labels.length = count)
    (hcanonical : ∀ value ∈ labels, value < modulus) :
    CosetContains modulus
        (diagonalCosetWord modulus count offsets generators)
        labels ↔
      DiagonalSolution modulus count coefficients targets
        (fun coordinate =>
          ⟨labels[coordinate.val]?.getD 0, by
            have hindex : coordinate.val < labels.length := by
              simp [hwidth]
            rw [List.getElem?_eq_getElem hindex]
            exact hcanonical _ (List.getElem_mem hindex)⟩) := by
  let values : Fin count → Fin modulus := fun coordinate =>
    ⟨labels[coordinate.val]?.getD 0, by
      have hindex : coordinate.val < labels.length := by
        simp [hwidth]
      rw [List.getElem?_eq_getElem hindex]
      exact hcanonical _ (List.getElem_mem hindex)⟩
  have hprinted :
      (List.ofFn fun coordinate : Fin count =>
        (values coordinate).val) = labels := by
    change (List.ofFn fun coordinate : Fin count =>
      labels[coordinate.val]?.getD 0) = labels
    have hget : (List.ofFn fun coordinate : Fin count =>
        labels[coordinate.val]?.getD 0) =
          List.ofFn fun coordinate : Fin labels.length =>
            labels[coordinate.val] := by
      apply List.ext_getElem
      · simp [hwidth]
      · intro index hleft hright
        simp [hwidth]
    rw [hget, List.ofFn_getElem]
  change CosetContains modulus
      (diagonalCosetWord modulus count offsets generators) labels ↔
        DiagonalSolution modulus count coefficients targets values
  rw [← hprinted]
  exact diagonalCosetWord_exact modulus count hpositive
    coefficients targets offsets generators values hlookups

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
