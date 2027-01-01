module

public import SymPlGH.Evaluation.Structural.AtomFusionOff
public import SymPlGH.Evaluation.Structural.AtomAbelian
public import SymPlGH.Evaluation.Structural.AtomCodeNeutral
public import SymPlGH.Evaluation.Structural.AtomCupCopy
public import SymPlGH.Evaluation.Structural.OpenedMonodromy
public import SymPlGH.Evaluation.Ordinary.ZeroGradeMatrixBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bend of the double crossing of the atoms lies in `K K`

See Section 17.
The bend of `M` by two cups has the entries `M(q, r; p, s)` at `(p, q; r, s)` (`bendExpr_eq`); its
column at fixed `(r, s)` is the vector of the transpose of the first-rail coefficient of `M`, and its
column at fixed `(p, q)` the vector of a second-rail coefficient, so with the rails in the code and
`Dᵗ = D` it is fixed by `P_K ⊗ P_K` (`codePK_kron_bendVec`). This is the bend reading of the atoms
(`atom_monodromyBendReading`), and the double crossing is a scalar on the opened grades of a unit
component of the code of the atoms (`atom_exists_openedMonodromy`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.Evaluation.Frames Matrix
open scoped Kronecker

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The bend of a map of the pair by two cups, as a vector of four strands. -/
def bendVec (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    Matrix ((Fin n × Fin n) × (Fin n × Fin n)) Unit ℂ :=
  Matrix.of fun x _ => M (x.1.2, x.2.1) (x.1.1, x.2.2)

/-- **The bend of the double crossing lies in `K K`** (for Lemma 17.16): its two-rail coefficients
lie in the code and the code is closed under transposition. -/
theorem codePK_kron_bendVec (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (one : ∀ u v, CodeAtoms.railOne M u v ∈ C.code) (two : ∀ x y, CodeAtoms.railTwo M x y ∈ C.code) :
    (codePK C ⊗ₖ codePK C) * bendVec M = bendVec M := by
  ext ⟨⟨p, q⟩, ⟨r, s⟩⟩ u
  have h2 : ∀ p' q' : Fin n, ∑ y : Fin n × Fin n, codePK C (r, s) y * M (q', y.1) (p', y.2) =
      M (q', r) (p', s) := fun p' q' =>
    congrFun (Ordinary.codePK_vec_mem C (two q' p')) (r, s)
  have h1 : ∑ x : Fin n × Fin n, codePK C (p, q) x * M (x.2, r) (x.1, s) = M (q, r) (p, s) :=
    congrFun (Ordinary.codePK_vec_mem C (Ordinary.code_transpose_mem C transpose (one r s))) (p, q)
  simp only [bendVec, Matrix.mul_apply, of_apply, kroneckerMap_apply, Fintype.sum_prod_type] at h1 h2 ⊢
  rw [← h1]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [← h2 p' q']
  simp only [Finset.mul_sum, mul_assoc]

omit C in
/-- The bend of a matrix on pairs. -/
theorem bendExpr_eq (R : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (R ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
      (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ coevM (Equiv.refl (Fin n))) *
        (coevM (Equiv.refl (Fin n)) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      (ofEquiv (Equiv.uniqueProd Unit Unit).symm * (1 : Matrix Unit Unit ℂ)) = bendVec R := by
  ext ⟨⟨p, q⟩, ⟨r, s⟩⟩ u
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, mul_ofEquiv, ofEquiv_mul]
  simp [bendVec, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, coevM, Fintype.sum_prod_type, ofEquiv_apply]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
  simp


end SymPlGH.Evaluation.Structural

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
    (rays : CodeTransportRays D C)

set_option maxHeartbeats 1000000 in
/-- The matrix of the bend of a map of the pair by two cups, for the strand of the atoms. -/
theorem atom_rread_pairBend
    (N : (atomFamily D C braidRight braidLeft rays).strandRange ⊗
        (atomFamily D C braidRight braidLeft rays).strandRange ⟶
      (atomFamily D C braidRight braidLeft rays).strandRange ⊗
        (atomFamily D C braidRight braidLeft rays).strandRange) :
    (atomFamily D C braidRight braidLeft rays).rread
        (@pairBend _ _ _ _ (strandPairing (Φ := atomFamily D C braidRight braidLeft rays)) N) =
      bendVec ((atomFamily D C braidRight braidLeft rays).rread N) := by
  simp only [pairBend, midMap, MonoidalCategory.tensorHom_def, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight, TypedFamily.rread_associator_inv,
    TypedFamily.rread_associator_hom, TypedFamily.rread_leftUnitor_inv, Obj.read_comp, read_p_tensor,
    strand_read_one, unit_read_one, Obj.read_associator_inv, Obj.read_associator_hom,
    Obj.read_leftUnitor_inv, Matrix.one_kronecker_one]
  exact bendExpr_eq _

variable (coef : EndRailCoefficients D C) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    (ft : Frames.DiagonalFiniteType (codeSelfR D C))

set_option maxHeartbeats 1000000 in
/-- **The bend reading of the atoms** (Lemma 17.16), from the two-rail coefficients of `R²` in the code. -/
theorem atom_monodromyBendReading
    (one : ∀ u v, CodeAtoms.railOne (fourCycle D * fourCycle D) u v ∈ C.code)
    (two : ∀ x y, CodeAtoms.railTwo (fourCycle D * fourCycle D) x y ∈ C.code) :
    MonodromyBendReading (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) := by
  apply monodromyBendReading_of
  apply TypedFamily.rread_injective
  have hP : (atomFamily D C braidRight braidLeft rays).rread
      (codeProjRange (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) ⊗ₘ
        codeProjRange (Kin := atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft)) =
      codePK C ⊗ₖ codePK C := by
    simp only [MonoidalCategory.tensorHom_def, TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft,
      TypedFamily.rread_whiskerRight, read_p_tensor, strand_read_one, Matrix.one_kronecker_one]
    change ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ codePK C) *
      (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hR : (atomFamily D C braidRight braidLeft rays).rread
      ((β_ (atomFamily D C braidRight braidLeft rays).strandRange
        (atomFamily D C braidRight braidLeft rays).strandRange).hom ≫ (β_ _ _).hom) =
      fourCycle D * fourCycle D := by
    rw [TypedFamily.rread_comp]
    change (fourCycle D * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
      (fourCycle D * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) = _
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
  rw [TypedFamily.rread_comp, hP, atom_rread_pairBend, hR]
  exact codePK_kron_bendVec C transpose _ one two

end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Tensor.Opening SymPlGH.CompactOpening
open scoped Matrix

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}
    {braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four)}
    {braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ())}
    {rays : CodeTransportRays D C} {coef : EndRailCoefficients D C}
    {transpose : ∀ a, (C.P a)ᵀ ∈ C.code} {ft : Frames.DiagonalFiniteType (codeSelfR D C)}
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (unit_mem : (fun (_ : Fin ((codeAlphabet D (codePK C)).dim ())) (_ : Unit) => (1 : ℂ)) ∈
      (codeAlphabet D (codePK C)).homSpan .empty (.letter ()))
    (K : CodeOpeningData (atomFamily D C braidRight braidLeft rays)
      (atomKin D C braidRight braidLeft rays coef transpose ft))

/-- The monoidal structure on `K.Opened₁`. -/
local instance amInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance amInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance amInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance amInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

include unit_mem in
/-- **The double crossing is a scalar on the opened grades of a unit component of the code of the
atoms** (Lemma 17.16), under the group law of
the fusion table, with the two-rail coefficients of `R²` in the code (Theorem 17.5). -/
theorem atom_exists_openedMonodromy [Group K.Point] (h : C.FlatInput)
    (frt : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range
      ((codeAlphabet D (codePK C)).read' (X := X) (Y := Y))).Finite)
    (off : ∀ a b c, c ≠ a * b →
      K.projC χ C.d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ C.d a ⊗ₘ K.projC χ C.d b)) = 0)
    (hvac : K.vac = 1)
    (one : ∀ u v, CodeAtoms.railOne (fourCycle D * fourCycle D) u v ∈ C.code)
    (two : ∀ x y, CodeAtoms.railTwo (fourCycle D * fourCycle D) x y ∈ C.code) :
    ∃ z, K.OpenedMonodromy χ C.d z :=
  K.exists_openedMonodromy χ (atomCodeLibrary D C braidRight braidLeft rays coef transpose ft copy_mem frt)
    (atom_capReading D C braidRight braidLeft rays coef transpose ft) C.d C.d_pos
    (atom_readerActionKin D C braidRight braidLeft rays coef transpose ft)
    (unitReading_of K C.d (atom_unitReadingKin D C braidRight braidLeft rays coef transpose ft))
    (openedClosure_of K χ C.d ((Real.sqrt C.d : ℝ) : ℂ) (sqrt_mul_sqrt C.d)
      (atom_closureReading D C braidRight braidLeft rays coef transpose ft))
    (atom_cupVacuumReading D C braidRight braidLeft rays coef transpose ft h) unit_mem
    (K.openedVacuum χ unit_mem C.d C.d_pos
      (atom_vacuumReading D C braidRight braidLeft rays coef transpose ft unit_mem))
    (atom_cupCopyReading D C braidRight braidLeft rays copy_mem unit_mem) off hvac
    (atom_codeBendReading D C braidRight braidLeft rays coef transpose ft)
    (atom_monodromyBendReading D C braidRight braidLeft rays coef transpose ft one two)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
