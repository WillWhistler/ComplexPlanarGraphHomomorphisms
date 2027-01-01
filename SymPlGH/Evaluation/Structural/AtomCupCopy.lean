module

public import SymPlGH.Evaluation.Structural.AtomFusionReadings
public import SymPlGH.Evaluation.Structural.OpenedCupTable

/-!
# The cup of the atoms is COPY after the unit vector

Lemma 17.15: for the code of the atoms the native
cup of the strand is `Δ η` (`atom_cupCopyReading`), from `coevM = COPY · u`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C)
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (unit_mem : (fun (_ : Fin ((codeAlphabet D (codePK C)).dim ())) (_ : Unit) => (1 : ℂ)) ∈
      (codeAlphabet D (codePK C)).homSpan .empty (.letter ()))

/-- **The native cup of the atoms is COPY after the unit vector.** -/
theorem atom_cupCopyReading :
    CupCopyReading (Φ := atomFamily D C braidRight braidLeft rays) unit_mem copy_mem := by
  unfold CupCopyReading
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp]
  simp only [TypedFamily.rread]
  have h1 : Obj.read (strandCup (atomFamily D C braidRight braidLeft rays)).hom.f =
      coevM (Equiv.refl (Fin n)) := rfl
  have h2 : Obj.read (strandCopy (atomFamily D C braidRight braidLeft rays) copy_mem).hom.f =
      Frames.copyMatrix (Fin n) := rfl
  have h3 : Obj.read (strandUnit (atomFamily D C braidRight braidLeft rays) unit_mem).hom.f =
      unitMatrix (n := n) := rfl
  rw [h1, h2, h3]
  exact coev_eq (n := n)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
