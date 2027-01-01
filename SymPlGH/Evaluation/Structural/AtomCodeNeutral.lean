module

public import SymPlGH.Evaluation.Structural.AtomFusionReadings
public import SymPlGH.Evaluation.Structural.OpenedCodeNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code of the atoms is the bend of its reader

Theorem 17.5: for the code of the atoms the
inclusion of the code range is the bend of the reader `ρ(vec X ⊗ v) = X v` by the cup
(`atom_codeBendReading`), since `Σ_i ρ(k ⊗ e_i) ⊗ e_i = k` for `k` in the code.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity OrderedCoordinateMatrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C) (coef : EndRailCoefficients D C)
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (ft : Frames.DiagonalFiniteType (codeSelfR D C))

/-- The bend of the reader of a projection on the pair is the projection. -/
theorem bend_matrix (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hP : P * P = P) :
    P = (((readerFull : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ) *
        (P ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) *
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm *
        (P ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))))) *
      (P ⊗ₖ (coevM (Equiv.refl (Fin n)) : Matrix (Fin n × Fin n) Unit ℂ)) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit).symm * P) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  set k := P *ᵥ Pi.single j 1 with hk
  have hPk : P *ᵥ k = k := by rw [hk, Matrix.mulVec_mulVec, hP]
  have hRF (y : Fin n) : (readerFull : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ) *ᵥ
      tensorVec k (Pi.single y 1) = fun i => k (i, y) := by
    funext i
    simp only [readerFull, Matrix.mulVec, dotProduct, Matrix.of_apply, tensorVec,
      Fintype.sum_prod_type, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp
  simp only [← Matrix.mulVec_mulVec]
  rw [← hk, prodUnique_symm_mulVec, kron_mulVec_tensorVec', hPk, coevM_refl_col,
    kron_mulVec_tensorVec', hPk, Matrix.one_kronecker_one, Matrix.one_mulVec, tensorVec_sum_right,
    Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [assoc_inv_mulVec_tensorVec, kron_mulVec_tensorVec', ← Matrix.mulVec_mulVec,
    Matrix.one_mulVec, hPk, hRF]
  funext ⟨i, l⟩
  simp only [Finset.sum_apply, tensorVec, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **The code of the atoms is the bend of its reader by the cup.** -/
theorem atom_codeInclRange_bend :
    codeInclRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) =
      (ρ_ _).inv ≫ (_ ◁ strandCup (atomFamily D C braidRight braidLeft rays)) ≫ (α_ _ _ _).inv ≫
        (readerRange (atomFamily D C braidRight braidLeft rays)
          (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ▷ _) := by
  apply TypedFamily.rread_injective
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_associator_inv, rread_rightUnitor_inv]
  simp only [TypedFamily.rread, Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one,
    Obj.read_associator_inv, Obj.read_rightUnitor_inv]
  have h1 : Obj.read (strandCup (atomFamily D C braidRight braidLeft rays)).hom.f =
      coevM (Equiv.refl (Fin n)) := rfl
  have h2 : Obj.read (readerRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f = codeReader C := rfl
  have h3 : Obj.read (codeInclRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f = codePK C := rfl
  have h4 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p = codePK C := rfl
  rw [h1, h2, h3, h4]
  exact bend_matrix (codePK C)
    (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft).code_idem

/-- **The code of the atoms is the bend of its reader** (`CodeBendReading`). -/
theorem atom_codeBendReading :
    CodeBendReading (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) :=
  codeBendReading_of (atom_codeInclRange_bend D C braidRight braidLeft rays coef transpose ft)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
