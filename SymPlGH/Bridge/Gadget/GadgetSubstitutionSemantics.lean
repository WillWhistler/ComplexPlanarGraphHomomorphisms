module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionLocal
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryEvaluation
public import SymPlGH.Diagram.CodeLabelledOrientedInsertionDependentContraction

/-!
# Exact semantics of a locally substituted palette gadget

The source and extended palette decoders agree at every old valid label.
This is the coefficient-level bridge needed before applying the generic
oriented-insertion contraction theorem to one adjoined signature.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- Appending signatures does not change the tensor of a valid old label,
including its ordered physical port reversal. -/
theorem closedPaletteSignature_extend_of_valid
    {K : Type} [Zero K] {d arity : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (label : Bool × ℕ)
    (hvalid : PaletteLabelValid palette arity label) :
    closedPaletteSignature
      (palette.extend newLeft newRight) arity label =
        closedPaletteSignature palette arity label := by
  obtain ⟨index, hindex, harity⟩ := hvalid
  rcases label with ⟨side, number⟩
  cases side with
  | false =>
      change Fin palette.left.length at index
      change index.val = number at hindex
      subst number
      funext assignment
      have happend : index.val < (palette.left ++ newLeft).length := by
        simp
        omega
      dsimp [closedPaletteSignature, Palette.extend]
      rw [dite_eq_left happend, dite_eq_left index.isLt]
      have hget :
          (palette.left ++ newLeft)[index.val]'happend =
            palette.left[index.val] :=
        List.getElem_append_left index.isLt
      let value (sig : Statement.Signature K d) : K :=
        if harity : arity = sig.arity then
          sig.table (fun port =>
            assignment (Fin.rev (Fin.cast harity.symm port)))
        else 0
      simpa only [value] using congrArg value hget
  | true =>
      change Fin palette.right.length at index
      change index.val = number at hindex
      subst number
      funext assignment
      have happend : index.val < (palette.right ++ newRight).length := by
        simp
        omega
      dsimp [closedPaletteSignature, Palette.extend]
      rw [dite_eq_left happend, dite_eq_left index.isLt]
      have hget :
          (palette.right ++ newRight)[index.val]'happend =
            palette.right[index.val] :=
        List.getElem_append_left index.isLt
      let value (sig : Statement.Signature K d) : K :=
        if harity : arity = sig.arity then
          sig.table (fun port =>
            assignment (Fin.rev (Fin.cast harity.symm port)))
        else 0
      simpa only [value] using congrArg value hget

/-- A source-supported labelled code has exactly the same denotation
under the source and appended-palette decoders. -/
theorem PaletteSupported.denote_extend
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hsupported : PaletteSupported palette code) :
    code.denote hwell
        (closedPaletteSignature
          (palette.extend newLeft newRight)) =
      code.denote hwell (closedPaletteSignature palette) := by
  change code.shape.denote hwell
      (fun vertex =>
        closedPaletteSignature
          (palette.extend newLeft newRight)
          (code.shape.arity vertex)
          (code.signatureCode vertex)) =
    code.shape.denote hwell
      (fun vertex =>
        closedPaletteSignature palette
          (code.shape.arity vertex)
          (code.signatureCode vertex))
  congr 1
  funext vertex
  exact closedPaletteSignature_extend_of_valid
    palette newLeft newRight _ (hsupported vertex)

end SymPlGH.Bridge
