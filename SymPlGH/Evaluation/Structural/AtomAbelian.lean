module

public import SymPlGH.Evaluation.Structural.AtomLibrary
public import SymPlGH.Evaluation.Structural.OpenedAbelian

/-!
# The unit of the code of the atoms is in the library

Lemma 17.15 with Lemma 17.6: the unit of the code of the atoms is
`vec I / √d`, a multiple of the cup, so it is in the library of point-conditioned tensors (`atom_unit_mem`). This is the
library input of the abelian law (`openedAbelian_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped Matrix

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C) (coef : EndRailCoefficients D C)
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (ft : Frames.DiagonalFiniteType (codeSelfR D C))
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))

/-- **The unit of the code of the atoms is in the library.** -/
theorem atom_unit_mem (frt : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range
      ((codeAlphabet D (codePK C)).read' (X := X) (Y := Y))).Finite) :
    (atomCodeLibrary D C braidRight braidLeft rays coef transpose ft copy_mem frt).mem
      (unitRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)) := by
  apply libraryMap_of_actual
  change (codeAlphabet D (codePK C)).Actual (X := .empty) (Y := .tensor strand strand)
    (Structural.basisUnit (Structural.codeIso C))
  have e := Structural.basisUnit_eq C
  have h := (atom_actual_cup D C).smul (((Real.sqrt C.d : ℂ))⁻¹)
  exact e ▸ h

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
