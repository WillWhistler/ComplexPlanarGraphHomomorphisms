module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPolarNumericRowsProgram

/-!
# Field meaning of an accepted numeric polarization square

The guarded fixed-root lookup never substitutes a default zero in an
accepted row. Every accepted numeric entry is an exponent of the
corresponding printed field polarization, even when the root is not
known to be primitive.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]

/-- A successful complete-table check means that every physical tag
is present and the numeric output is exactly the list of its values. -/
theorem quadraticAcceptPolarRootRowsProgram_some_tags
    (m : ℕ) (tags : List (List (Option (Fin m))))
    (numeric : List (List ℕ))
    (haccept : (quadraticAcceptPolarRootRowsProgram m).run
      tags = some numeric) :
    numeric = (tags.map fun row =>
      row.map fun tag => tag.elim 0 Fin.val) ∧
      ∀ row ∈ tags, ∀ tag ∈ row, tag.isSome = true := by
  rw [quadraticAcceptPolarRootRowsProgram_run] at haccept
  split_ifs at haccept with hgood
  · constructor
    · exact (Option.some.inj haccept).symm
    · intro row hrow tag htag
      have hrowFlag :
          allBoolFramedListProgram.run
            (row.map Option.isSome) = true := by
        exact (allBoolFramedListProgram_eq_true_iff _).mp
          hgood _ (List.mem_map.mpr ⟨row, hrow, rfl⟩)
      exact (allBoolFramedListProgram_eq_true_iff _).mp
        hrowFlag _ (List.mem_map.mpr ⟨tag, htag, rfl⟩)

/-- Every accepted numeric exponent denotes its original field
polarization at the same physical row and column position. -/
theorem Presentation.quadraticPolarRootRows_accept_some_entry
    (m : ℕ) (root : P.K)
    (field : List (List P.K))
    (numeric : List (List ℕ))
    (haccept : (quadraticAcceptPolarRootRowsProgram m).run
      ((P.quadraticPolarRootRowsProgram m root).run field) =
        some numeric)
    (row column : ℕ)
    (hrow : row < field.length)
    (hcolumn : column < field[row].length) :
    root ^ ((numeric[row]?.getD [])[column]?.getD 0) =
      ((field[row]?.getD [])[column]?.getD 0) := by
  let tags := (P.quadraticPolarRootRowsProgram m root).run field
  obtain ⟨hnumeric, hpresent⟩ :=
    quadraticAcceptPolarRootRowsProgram_some_tags
      m tags numeric haccept
  subst numeric
  let outputs := tags.map fun source =>
    source.map fun tag => tag.elim 0 Fin.val
  have hrowTags : row < tags.length := by
    simpa [tags, P.quadraticPolarRootRowsProgram_run]
      using hrow
  have hcolumnTags : column < tags[row].length := by
    simpa [tags, P.quadraticPolarRootRowsProgram_run]
      using hcolumn
  have hcell : tags[row][column] =
      (P.quadraticPolarRootIndexProgram m root).run
        field[row][column] := by
    simp [tags]
  have hsome := hpresent tags[row]
    (List.getElem_mem hrowTags) tags[row][column]
    (List.getElem_mem hcolumnTags)
  cases hlookup : (P.quadraticPolarRootIndexProgram m root).run
      field[row][column] with
  | none =>
      rw [hlookup] at hcell
      rw [hcell] at hsome
      simp at hsome
  | some index =>
      have htagSome : tags[row][column] = some index :=
        hcell.trans hlookup
      have hnumericCell :
          ((outputs[row]?.getD [])[column]?.getD 0) =
            index.val := by
        simp [outputs, hrowTags,
          hcolumnTags, htagSome]
      change root ^ ((outputs[row]?.getD [])[column]?.getD 0) =
        ((field[row]?.getD [])[column]?.getD 0)
      rw [hnumericCell]
      rw [List.getElem?_eq_getElem hrow,
        Option.getD_some,
        List.getElem?_eq_getElem hcolumn,
        Option.getD_some]
      exact P.quadraticPolarRootIndexProgram_some_correct
        m root field[row][column] index hlookup

/-- An accepted physical field square transfers a separately proved
complex interpretation of each field entry to the same numeric
root-power entry. -/
theorem Presentation.quadraticPolarRootRows_accept_semantic_entry
    (m width : ℕ) (root : P.K)
    (embedding : P.K →+* ℂ)
    (field : List (List P.K))
    (numeric : List (List ℕ))
    (semantic : Fin width → Fin width → ℂ)
    (hshape : field.length = width ∧
      ∀ row ∈ field, row.length = width)
    (hsemantic : ∀ first second : Fin width,
      embedding
        ((field[first.val]?.getD [])[second.val]?.getD 0) =
        semantic first second)
    (haccept : (quadraticAcceptPolarRootRowsProgram m).run
      ((P.quadraticPolarRootRowsProgram m root).run field) =
        some numeric)
    (first second : Fin width) :
    semantic first second =
      (embedding root) ^
        ((numeric[first.val]?.getD [])[second.val]?.getD 0) := by
  have hfirst : first.val < field.length := by
    rw [hshape.1]
    exact first.isLt
  have hsecond : second.val < field[first.val].length := by
    rw [hshape.2 field[first.val]
      (List.getElem_mem hfirst)]
    exact second.isLt
  have hcell := P.quadraticPolarRootRows_accept_some_entry
    m root field numeric haccept
    first.val second.val hfirst hsecond
  apply congrArg embedding at hcell
  rw [map_pow] at hcell
  rw [hsemantic first second] at hcell
  exact hcell.symm

end SymPlGH.Statement
