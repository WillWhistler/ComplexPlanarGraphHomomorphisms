module

public import SymPlGH.Bridge.Palette.PaletteLabelTableProgram
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeNesting
public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Complexity.TM2.OutputSize
public import SymPlGH.Bridge.Palette.PaletteExtension

/-!
# Literal suffix inclusion of a finite palette

Every signature of a fixed palette can be appended after an unrelated
prefix palette. The physical label table is the finite offset list
`prefix length + source index` on each shore. This gives a concrete
arbitrary-position inclusion certificate for the costed translator.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- The table lookup at an in-range source index reads the offset entry. -/
theorem numericImage_suffixTable
    (prefixLength sourceLength : ℕ)
    (i : Fin sourceLength) :
    numericImage
      (List.ofFn (fun j : Fin sourceLength => prefixLength + j.val))
      i.val = prefixLength + i.val := by
  simp [numericImage, i.isLt]

/-- An arbitrary fixed prefix admits the source palette as a suffix,
with explicit two-shore numeric index tables. -/
noncomputable def PaletteLabelTable.suffix
    {K : Type} {d : ℕ}
    (base source : Palette K d) :
    PaletteLabelTable source
      (base.extend source.left source.right) where
  leftImages := List.ofFn
    (fun i : Fin source.left.length => base.left.length + i.val)
  rightImages := List.ofFn
    (fun i : Fin source.right.length => base.right.length + i.val)
  leftCorrect := by
    intro i
    rw [numericImage_suffixTable]
    have h : base.left.length + i.val <
        (base.extend source.left source.right).left.length := by
      simp [Palette.extend]
    refine ⟨h, ?_⟩
    change (base.left ++ source.left).get
      ⟨base.left.length + i.val, h⟩ = source.left.get i
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_right (by omega)]
    simp
  rightCorrect := by
    intro i
    rw [numericImage_suffixTable]
    have h : base.right.length + i.val <
        (base.extend source.left source.right).right.length := by
      simp [Palette.extend]
    refine ⟨h, ?_⟩
    change (base.right ++ source.right).get
      ⟨base.right.length + i.val, h⟩ = source.right.get i
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_right (by omega)]
    simp

end SymPlGH.Statement
