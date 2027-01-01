module

public import SymPlGH.Evaluation.Structural.OpenedProducts
public import SymPlGH.Evaluation.Structural.CodeInput
public import SymPlGH.Evaluation.Structural.ReaderLaws
public import SymPlGH.Evaluation.Structural.RangeRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum reading of the code of the atoms

See Lemma 17.6: `√d ρ(e₀ ⊗ η) = η` for the code of the atoms, as an
identity of maps of ranges (`atom_vacuumReading`).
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

/-- The typed family of the code alphabet of the atoms. -/
def atomFamily : TypedFamily (codeAlphabet D (codePK C)) :=
  ⟨atomPassage D C braidRight braidLeft rays, codeDuals D (codePK C)⟩

/-- The code reader at the vacuum basis point sends the all-ones vector to itself divided by `√d`. -/
theorem atom_vac_matrix :
    codeReader C * (basisPoint (Structural.codeIso C) C.vac ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd (Fin n) Unit).symm * (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ℂ)) =
      (((Real.sqrt C.d : ℝ) : ℂ))⁻¹ • Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ℂ) := by
  have norm : ∑ c, vacVec C c * star (vacVec C c) = 1 := by
    have := congrFun (congrFun (codeIso_isometry C) C.vac) C.vac
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun c _ => by simp [vacVec, mul_comm]
  have col : (basisPoint (Structural.codeIso C) C.vac ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd (Fin n) Unit).symm * (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ℂ)) =
      Matrix.of fun (p : (Fin n × Fin n) × Fin n) (_ : Unit) => vacVec C p.1 := by
    rw [Matrix.mul_one, Matrix.mul_assoc, OrderedCoordinateMatrix.ofEquiv_mul]
    ext ⟨c, w⟩ u
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
      Matrix.of_apply, Fintype.sum_prod_type, basisPoint_apply, Matrix.one_apply, mul_one]
    simp
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _), col]
  ext x u
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  have := fun c => codeReader_eta C x c
  calc ∑ c, ∑ w, codeReader C x (c, w) * vacVec C c
      = ∑ c, vacVec C c * ∑ w, codeReader C x (c, w) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = (((Real.sqrt C.d : ℝ) : ℂ))⁻¹ := by
        simp_rw [this, mul_div_assoc', ← Finset.sum_div, norm, one_div]

/-- With the unit in the span, the code of the atoms has the vacuum reading. -/
theorem atom_vacuumReading
    (unit_mem : (fun (_ : Fin ((codeAlphabet D (codePK C)).dim ())) (_ : Unit) => (1 : ℂ)) ∈
      (codeAlphabet D (codePK C)).homSpan .empty (.letter ())) :
    VacuumReading (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) unit_mem C.d := by
  unfold VacuumReading
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_smul,
    TypedFamily.rread_whiskerRight, TypedFamily.rread_leftUnitor_inv]
  simp only [TypedFamily.rread, Obj.read_leftUnitor_inv]
  have h1 : Obj.read (readerRange (Φ := atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h2 : Obj.read (pointRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisPoint (Structural.codeIso C) C.vac := rfl
  have h3 : Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p = 1 := rfl
  have h4 : Obj.read (strandUnit (atomFamily D C braidRight braidLeft rays) unit_mem).hom.f =
      Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ℂ) := rfl
  rw [h1, h2, h3, h4]
  exact atom_vac_matrix C

/-- The code reader at the basis unit is the left unitor divided by `√d`. -/
theorem atom_unit_matrix :
    codeReader C * (basisUnit (Structural.codeIso C) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (((Real.sqrt C.d : ℝ) : ℂ))⁻¹ • OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd (Fin n) Unit) := by
  have hd := sqrt_d_ne_zero C
  ext x ⟨u, v⟩
  have h := congrFun (readerHat_unit C (Pi.single v 1)) x
  simp only [readerHat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h
  have e : (codeReader C * (basisUnit (Structural.codeIso C) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) x (u, v) =
      (codeReader C *ᵥ Frames.tensorVec (Structural.codeIso C *ᵥ fun _ => (1 : ℂ)) (Pi.single v 1)) x := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Frames.tensorVec, Matrix.one_apply, basisUnit, Matrix.of_apply, Fintype.sum_prod_type,
      Pi.single_apply]
  rw [e, Matrix.smul_apply, OrderedCoordinateMatrix.ofEquiv_apply, smul_eq_mul,
    eq_inv_mul_iff_mul_eq₀ hd, h]
  simp [Pi.single_apply, Equiv.uniqueProd]

/-- The code reader at the basis unit, followed by the inverse left unitor, is the identity divided
    by `√d`. -/
theorem atom_unit_inv_matrix :
    codeReader C * (basisUnit (Structural.codeIso C) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (OrderedCoordinateMatrix.ofEquiv (Equiv.uniqueProd (Fin n) Unit).symm *
        (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (((Real.sqrt C.d : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Matrix.mul_one, atom_unit_matrix, Matrix.smul_mul, OrderedCoordinateMatrix.ofEquiv_trans,
    Equiv.symm_trans_self, OrderedCoordinateMatrix.ofEquiv_refl]

/-- The code of the atoms has the unit reading. -/
theorem atom_unitReadingKin :
    UnitReadingKin (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) C.d := by
  have key : (λ_ (atomFamily D C braidRight braidLeft rays).strandRange).inv ≫
      unitRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ▷
          (atomFamily D C braidRight braidLeft rays).strandRange ≫
        readerRange (Φ := atomFamily D C braidRight braidLeft rays)
          (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) =
      (((Real.sqrt C.d : ℝ) : ℂ))⁻¹ • 𝟙 _ := by
    apply TypedFamily.rread_injective
    rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_whiskerRight,
      TypedFamily.rread_smul, TypedFamily.rread_leftUnitor_inv, TypedFamily.rread_id]
    simp only [TypedFamily.rread, Obj.read_leftUnitor_inv]
    have h1 : Obj.read (readerRange (Φ := atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
        codeReader C := rfl
    have h2 : Obj.read (unitRange (atomFamily D C braidRight braidLeft rays)
        (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
        basisUnit (Structural.codeIso C) := rfl
    have h3 : Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p = 1 := rfl
    rw [h1, h2, h3]
    exact atom_unit_inv_matrix C
  unfold UnitReadingKin
  have := congrArg (fun f => (λ_ (atomFamily D C braidRight braidLeft rays).strandRange).hom ≫ f) key
  simpa only [Iso.hom_inv_id_assoc, Linear.comp_smul, Category.comp_id] using this

/-- The code of the atoms has the reader action. -/
theorem atom_readerActionKin :
    ReaderActionKin (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) C.d := by
  unfold ReaderActionKin
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_smul, TypedFamily.rread_comp, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerRight, TypedFamily.rread_whiskerLeft, TypedFamily.rread_associator_hom,
    Obj.read_comp, Obj.read_associator_hom]
  have h1 : Obj.read (readerRange (Φ := atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      codeReader C := rfl
  have h2 : Obj.read (mulRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).hom.f =
      basisMul (Structural.codeIso C) := rfl
  have h3 : Obj.read (atomFamily D C braidRight braidLeft rays).strandRange.obj.p = 1 := rfl
  have h4 : Obj.read (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)).obj.p = codePK C := rfl
  simp only [TypedFamily.rread]
  rw [h1, h2, h3, h4]
  exact codeReader_action C

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
