module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyForeign
public import SymPlGH.Bridge.ReversedPortPaletteDecoder

/-!
# Decoder of a temporary direct Boolean copy label

The closed labelled shape reads each physical row in reversed port
order. Boolean equality is invariant under that reversal, so every
temporary direct copy label decodes to its unreversed public copy
signature. This gives the exact table premise for a scalar-one spider
replacement.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem closedPaletteSignature_of_exact_left
    {K : Type} [Field K] {d : ℕ}
    (palette : Palette K d) (label : Fin palette.left.length)
    (sig : Statement.Signature K d)
    (hget : palette.left.get label = sig)
    (ports : Fin sig.arity → Fin d) :
    closedPaletteSignature palette sig.arity (false, label.val) ports =
      sig.table (ports ∘ Fin.revPerm) := by
  cases hget
  simpa [Fin.revPerm] using
    closedPaletteSignature_valid_left palette label ports

variable {K : Type} [Field K]
    (problem : WeightedInstance K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette K 2)

/-- The temporary left label's closed-shape tensor is the public
direct copy signature, despite the shape's port reversal. -/
theorem boolean_temporary_copy_decoder (v : problem.Variable)
    (ports : Fin (booleanLeftArity problem v) → Fin 2) :
    closedPaletteSignature
      (palette.extend (booleanDirectCopySignatures problem numbering) [])
      (booleanLeftArity problem v)
      (false,
        (booleanTemporaryCopyLabel problem numbering palette v).val)
      ports =
        booleanLeftSignature problem
          (numbering.copyPortOrder problem) v ports := by
  let sig : Statement.Signature K 2 :=
    { arity := booleanLeftArity problem v
      table := booleanLeftSignature problem
        (numbering.copyPortOrder problem) v }
  have hget :
      ((palette.extend
        (booleanDirectCopySignatures problem numbering) []).left.get
          (booleanTemporaryCopyLabel problem numbering palette v)) = sig :=
    boolean_temporary_copy_signature problem numbering palette v
  calc
    _ = sig.table (ports ∘ Fin.revPerm) :=
      closedPaletteSignature_of_exact_left _ _ sig hget ports
    _ = booleanLeftSignature problem
          (numbering.copyPortOrder problem) v ports := by
      exact booleanLeftSignature_reverse problem numbering v ports

end SymPlGH.Bridge
