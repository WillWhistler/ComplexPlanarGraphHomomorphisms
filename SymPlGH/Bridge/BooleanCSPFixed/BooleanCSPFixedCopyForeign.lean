module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyHost

/-!
# Foreign labels in the temporary Boolean copy extension

The only labels beyond the fixed palette are the temporary direct
copies, one per numbered source variable. This identifies the variable
and arity at any foreign vertex of a valid temporary host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]
    (problem : WeightedInstance K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette K 2)

/-- A valid label that is foreign to the fixed palette names exactly
one temporary left copy signature. -/
theorem booleanTemporaryForeignLabel_variable
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (palette.extend (booleanDirectCopySignatures problem numbering) [])
      arity label)
    (hforeign : IsForeignLabel palette label) :
    ∃ v : problem.Variable,
      label = (false,
        (booleanTemporaryCopyLabel problem numbering palette v).val) ∧
      arity = booleanLeftArity problem v := by
  rcases label with ⟨side, number⟩
  cases side with
  | true =>
      obtain ⟨index, hnumber, _⟩ := hvalid
      have hbound := index.isLt
      change palette.right.length ≤ number at hforeign
      change index.val = number at hnumber
      simp [Palette.extend, paletteSide] at hbound
      omega
  | false =>
      obtain ⟨index, hnumber, harity⟩ := hvalid
      have hbound := index.isLt
      have hnumberBound : number <
          palette.left.length + Fintype.card problem.Variable := by
        rw [hnumber] at hbound
        simpa [Palette.extend, paletteSide,
          booleanDirectCopySignatures_length] using
          hbound
      have hbase : palette.left.length ≤ number := by
        simpa [IsForeignLabel, paletteSide] using hforeign
      let row : Fin (Fintype.card problem.Variable) :=
        ⟨number - palette.left.length, by omega⟩
      let v := numbering.variableIndex.symm row
      have hrow : numbering.variableIndex v = row :=
        numbering.variableIndex.apply_symm_apply row
      have hlabel :
          (booleanTemporaryCopyLabel problem numbering palette v).val =
            number := by
        simp [booleanTemporaryCopyLabel, hrow, row]
        omega
      have hindex : index =
          booleanTemporaryCopyLabel problem numbering palette v :=
        Fin.ext (hnumber.trans hlabel.symm)
      have hsig := boolean_temporary_copy_signature problem numbering palette v
      have hcopyArity : arity = booleanLeftArity problem v := by
        have ha := congrArg Statement.Signature.arity hsig
        rw [← hindex] at ha
        exact harity.symm.trans ha
      exact ⟨v, by simp [hlabel], hcopyArity⟩

end SymPlGH.Bridge
