module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerGramSourceSymmetry
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSymmetryDeletion
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurSymmetryEntry
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticStep

/-!
# Symmetry preservation by paid prime-power Gram writers

The exact physical matrix writers are reexpressed as finite square
tables with the same row and column positions erased. The Schur
entry identities make those tables symmetric, and the finite index
deletion lemmas preserve symmetry. This closes the numeric symmetry
invariant for each valid homogeneous cyclic or pair step.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Encoding.IndexRemoval

/-- The physical cyclic matrix writer is the finite indexed Schur
table with the pivot position erased in both directions. -/
theorem primePowerSchurMatrixProgram_ofFn
    (p a width pivot : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord (p ^ a) width rows)
    (hpivot : pivot < width) :
    (primePowerSchurMatrixProgram p a hp ha).run
        (pivot, rows) =
      (List.ofFn fun i : Fin width =>
        (List.ofFn fun j : Fin width =>
          primePowerSchurEntryValue p a hp ha
            (primePowerGramRead rows pivot pivot)
            (primePowerGramRead rows i.val pivot)
            (primePowerGramRead rows pivot j.val)
            (primePowerGramRead rows i.val j.val)).eraseIdx pivot).eraseIdx pivot := by
  rw [primePowerSchurMatrixProgram_canonical
    p a hp ha width pivot rows hrows hpivot]
  congr 1
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn,
    Function.comp_def]
  rw [← hrows.1]
  apply List.ofFn_inj.mpr
  funext i
  have hrowLength := (hrows.2 rows[i.val]
    (List.getElem_mem i.isLt)).1
  rw [← hrows.1] at hrowLength
  apply congrArg (fun l : List ℕ => l.eraseIdx pivot)
  apply List.ext_getElem
  · simp [hrowLength]
  · intro j hjLeft hjRight
    simp only [List.getElem_ofFn]
    have hj : j < rows[i.val].length := by
      simpa using hjLeft
    simp [primePowerGramRead, List.get_eq_getElem,
      List.getElem?_eq_getElem hj]

/-- The paid cyclic Gram writer preserves physical symmetry of a
canonical square input. -/
theorem primePowerSchurMatrixProgram_symmetric
    (p a width pivot : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord (p ^ a) width rows)
    (hsymmetric : PrimePowerSymmetricGramWord rows)
    (hpivot : pivot < width) :
    PrimePowerSymmetricGramWord
      ((primePowerSchurMatrixProgram p a hp ha).run
        (pivot, rows)) := by
  rw [primePowerSchurMatrixProgram_ofFn
    p a width pivot hp ha rows hrows hpivot]
  exact symmetricGramWord_eraseOne_ofFn width
    (fun i j => primePowerSchurEntryValue p a hp ha
      (primePowerGramRead rows pivot pivot)
      (primePowerGramRead rows i.val pivot)
      (primePowerGramRead rows pivot j.val)
      (primePowerGramRead rows i.val j.val))
    (by intro i j
        exact primePowerSchurEntryValue_symmetric
          p a hp ha rows hsymmetric pivot i.val j.val)
    ⟨pivot, hpivot⟩

/-- The physical pair matrix writer is the finite indexed Schur
table with both pivot positions erased in both directions. -/
theorem primePowerPairSchurMatrixProgram_ofFn
    (p a width first second : ℕ)
    (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord (p ^ a) width rows)
    (hfirst : first < width) (hsecond : second < width) :
    (primePowerPairSchurMatrixProgram p a hp ha).run
        ((first, second), rows) =
      eraseTwo
        (List.ofFn fun i : Fin width =>
          eraseTwo
            (List.ofFn fun j : Fin width =>
              primePowerPairSchurEntryValue p a hp ha
                (primePowerGramRead rows first first)
                (primePowerGramRead rows first second)
                (primePowerGramRead rows second second)
                (primePowerGramRead rows i.val first)
                (primePowerGramRead rows i.val second)
                (primePowerGramRead rows first j.val)
                (primePowerGramRead rows second j.val)
                (primePowerGramRead rows i.val j.val))
            first second)
        first second := by
  rw [primePowerPairSchurMatrixProgram_canonical
    p a hp ha width first second rows hrows hfirst hsecond]
  congr 1
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn,
    Function.comp_def]
  rw [← hrows.1]
  apply List.ofFn_inj.mpr
  funext i
  have hrowLength := (hrows.2 rows[i.val]
    (List.getElem_mem i.isLt)).1
  rw [← hrows.1] at hrowLength
  apply congrArg (fun l : List ℕ =>
    eraseTwo l first second)
  apply List.ext_getElem
  · simp [hrowLength]
  · intro j hjLeft hjRight
    simp only [List.getElem_ofFn]
    have hj : j < rows[i.val].length := by
      simpa using hjLeft
    simp [primePowerGramRead, List.get_eq_getElem,
      List.getElem?_eq_getElem hj]

/-- The paid pair Gram writer preserves physical symmetry after
deleting any two distinct in-bounds pivot coordinates. -/
theorem primePowerPairSchurMatrixProgram_symmetric
    (p a width first second : ℕ)
    (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord (p ^ a) width rows)
    (hsymmetric : PrimePowerSymmetricGramWord rows)
    (hfirst : first < width) (hsecond : second < width)
    (hdistinct : first ≠ second) :
    PrimePowerSymmetricGramWord
      ((primePowerPairSchurMatrixProgram p a hp ha).run
        ((first, second), rows)) := by
  rw [primePowerPairSchurMatrixProgram_ofFn
    p a width first second hp ha rows hrows hfirst hsecond]
  exact symmetricGramWord_eraseTwo_ofFn width
    (fun i j => primePowerPairSchurEntryValue p a hp ha
      (primePowerGramRead rows first first)
      (primePowerGramRead rows first second)
      (primePowerGramRead rows second second)
      (primePowerGramRead rows i.val first)
      (primePowerGramRead rows i.val second)
      (primePowerGramRead rows first j.val)
      (primePowerGramRead rows second j.val)
      (primePowerGramRead rows i.val j.val))
    (by intro i j
        exact primePowerPairSchurEntryValue_symmetric
          p a hp ha rows hsymmetric
            first second i.val j.val)
    ⟨first, hfirst⟩ ⟨second, hsecond⟩
    (by intro hsame
        exact hdistinct (congrArg Fin.val hsame))

end SymPlGH.Bridge.FiniteNetworkCyclicSmith

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith

end SymPlGH.Statement
