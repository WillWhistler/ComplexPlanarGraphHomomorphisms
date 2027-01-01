module

public import SymPlGH.Evaluation.Structural.CodeDiagonal

/-!
# The pointed code of the atoms: the closed form

See Section 17. `CodeOpeningInput`
for the code of the atoms on the structural alphabet with `P_K`, from: the atoms of the code with
`Dᵗ = D`; a unitary with two anchors at the end-rail factor of Lemma 17.6; the braid relation; and the finite type of
the actual compressions used by the transport of ranges and by the diagonal lemma
(Lemma 17.6).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C)

include braidRight braidLeft rays

/-- The self-passage of the pair commutes with `P_K ⊗ P_K` (naturality of the passage for the
generated `P_K` in both variables). -/
theorem atom_selfCross_comm :
    selfCross D (codePK C) * (codePK C ⊗ₖ codePK C) = (codePK C ⊗ₖ codePK C) * selfCross D (codePK C) := by
  set T := atomPassage D C braidRight braidLeft rays
  have hr : selfCross D (codePK C) * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ codePK C) =
      (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * selfCross D (codePK C) :=
    T.natural_right pair (code_mem D (codePK C))
  have hl : selfCross D (codePK C) * (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) =
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ codePK C) * selfCross D (codePK C) :=
    T.natural_left (code_mem D (codePK C)) pair
  have split : codePK C ⊗ₖ codePK C =
      (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ codePK C) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have split' : codePK C ⊗ₖ codePK C =
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ codePK C) *
        (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [split, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr, ← Matrix.mul_assoc, ← split', ← split]

/-- **The pointed code of the atoms as the input of the first opening** (for Lemma 17.6). -/
def atomCodeOpeningInput (coef : EndRailCoefficients D C) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    (ft : DiagonalFiniteType (codeSelfR D C)) :
    CodeOpeningInput (atomPassage D C braidRight braidLeft rays) :=
  have := atoms_neZero C
  atomOpeningInput D C braidRight braidLeft rays coef transpose
    (code_comul D C (atom_selfCross_comm D C braidRight braidLeft rays)
      (selfCross_vac_left_all (atom_reader_natural D C braidRight braidLeft rays)) ft)

end SymPlGH.Evaluation.Structural
