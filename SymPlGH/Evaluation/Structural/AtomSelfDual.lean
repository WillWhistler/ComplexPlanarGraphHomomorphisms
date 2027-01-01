module

public import SymPlGH.Evaluation.Structural.AtomVacuum
public import SymPlGH.Evaluation.Structural.OpenedClosures

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader of the atoms is the bend of its adjoint

Theorem 13.16: the Frobenius form `η_K† μ_K` of the code pairs the
basis `e_a` orthonormally, and `ρ†(v) = Σ_a e_a ⊗ ρ(e_a ⊗ v)`, so bending `ρ†` by the form returns
`ρ` (`atom_capReading`). The closure of the reader is `√d` times the counit of the code
(`atom_closureReading`, Lemma 17.15: `Tr P_a = d`).
-/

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
    (rays : CodeTransportRays D C) (coef : EndRailCoefficients D C)
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (ft : Frames.DiagonalFiniteType (codeSelfR D C))

/-- The code of the atoms has the cap reading. -/
theorem atom_capReading :
    CapReading (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) := by
  unfold CapReading
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerLeft, TypedFamily.rread_associator_inv, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_comp, TypedFamily.rread_adjoint, TypedFamily.rread_adjoint,
    TypedFamily.rread_leftUnitor_hom]
  have h1 : Obj.read (readerRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h2 : Obj.read (mulRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisMul (Structural.codeIso C) := rfl
  have h3 : Obj.read (unitRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisUnit (Structural.codeIso C) := rfl
  have h4 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p = codePK C := rfl
  have h5 : Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p = 1 := rfl
  simp only [TypedFamily.rread, Obj.read_comp, Obj.read_associator_inv, Obj.read_leftUnitor_hom]
  have h6 : Obj.read (𝟙_ (atomFamily D C braidRight braidLeft rays).Ranges ⊗
      (atomFamily D C braidRight braidLeft rays).strandRange).obj.p = 1 := by
    change (1 : Matrix Unit Unit ℂ) ⊗ₖ Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p = 1
    rw [h5, Matrix.one_kronecker_one]
  have h7 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ⊗
        codeRange (atomFamily D C braidRight braidLeft rays)
          (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ⊗
        (atomFamily D C braidRight braidLeft rays).strandRange).obj.p =
      codePK C ⊗ₖ (codePK C ⊗ₖ 1) := by
    change Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p ⊗ₖ
        (Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
          (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p ⊗ₖ
        Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p) = _
    rw [h4, h5]
    rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  erw [Matrix.mul_one]
  exact codeReader_cap C

/-- The code of the atoms has the closure reading. -/
theorem atom_closureReading :
    codeRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ◁
        strandCup (atomFamily D C braidRight braidLeft rays) ≫
      (α_ _ _ _).inv ≫
      readerRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ▷ _ ≫
      (atomFamily D C braidRight braidLeft rays).rangeDagger.adjoint
        (strandCup (atomFamily D C braidRight braidLeft rays)) =
      ((Real.sqrt C.d : ℝ) : ℂ) • ((atomFamily D C braidRight braidLeft rays).rangeDagger.adjoint
        (unitRange (atomFamily D C braidRight braidLeft rays)
          (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)) ▷ _ ≫ (λ_ _).hom) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerLeft, TypedFamily.rread_associator_inv, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_adjoint, TypedFamily.rread_smul, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerRight, TypedFamily.rread_adjoint, TypedFamily.rread_leftUnitor_hom]
  simp only [TypedFamily.rread, Obj.read_comp, Obj.read_associator_inv, Obj.read_leftUnitor_hom]
  have h1 : Obj.read (readerRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h2 : Obj.read (strandCup (atomFamily D C braidRight braidLeft rays)).hom.f =
      coevM (Equiv.refl (Fin n)) := rfl
  have h3 : Obj.read (unitRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisUnit (Structural.codeIso C) := rfl
  have h4 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p = codePK C := rfl
  have h5 : Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p = 1 := rfl
  have h6 : Obj.read (𝟙_ (atomFamily D C braidRight braidLeft rays).Ranges).obj.p = 1 := rfl
  have h7 : Obj.read (𝟙_ (atomFamily D C braidRight braidLeft rays).Ranges ⊗
      𝟙_ (atomFamily D C braidRight braidLeft rays).Ranges).obj.p = 1 := by
    change (1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ) = 1
    rw [Matrix.one_kronecker_one]
  have h8 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ⊗
        (atomFamily D C braidRight braidLeft rays).strandRange ⊗
        (atomFamily D C braidRight braidLeft rays).strandRange).obj.p =
      codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
    change codePK C ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [Matrix.one_kronecker_one]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact codeReader_closure' C

/-- For a flat input with the copy in the span, the code of the atoms has the exposed reading. -/
theorem atom_exposedReading (h : C.FlatInput)
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    codeRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ◁
        strandCopy (atomFamily D C braidRight braidLeft rays) copy_mem ≫
      (α_ _ _ _).inv ≫
      readerRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ▷ _ ≫
      (atomFamily D C braidRight braidLeft rays).rangeDagger.adjoint
        (strandCopy (atomFamily D C braidRight braidLeft rays) copy_mem) =
      (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹) •
        ((atomFamily D C braidRight braidLeft rays).rangeDagger.adjoint
        (unitRange (atomFamily D C braidRight braidLeft rays)
          (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)) ▷ _ ≫ (λ_ _).hom) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerLeft, TypedFamily.rread_associator_inv, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_adjoint, TypedFamily.rread_smul, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerRight, TypedFamily.rread_adjoint, TypedFamily.rread_leftUnitor_hom]
  simp only [TypedFamily.rread, Obj.read_comp, Obj.read_associator_inv, Obj.read_leftUnitor_hom]
  have h1 : Obj.read (readerRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h2 : Obj.read (strandCopy (atomFamily D C braidRight braidLeft rays) copy_mem).hom.f =
      Frames.copyMatrix (Fin n) := rfl
  have h3 : Obj.read (unitRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisUnit (Structural.codeIso C) := rfl
  have h4 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p = codePK C := rfl
  have h5 : Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p = 1 := rfl
  have h7 : Obj.read (𝟙_ (atomFamily D C braidRight braidLeft rays).Ranges ⊗
      (atomFamily D C braidRight braidLeft rays).strandRange).obj.p = 1 := by
    change (1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [Matrix.one_kronecker_one]
  have h8 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ⊗
        (atomFamily D C braidRight braidLeft rays).strandRange ⊗
        (atomFamily D C braidRight braidLeft rays).strandRange).obj.p =
      codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
    change codePK C ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [Matrix.one_kronecker_one]
  rw [h1, h2, h3, h4, h5, h7, h8]
  exact codeReader_exposed C h

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
