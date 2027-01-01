module

public import SymPlGH.Paper.Section17GradingGroupGradeZero
public import SymPlGH.Paper.Section17GradingGroupCupGrades
public import SymPlGH.Evaluation.Structural.AtomCodeNeutral
public import SymPlGH.Evaluation.Structural.AtomCupCopy
public import SymPlGH.Evaluation.Structural.AtomSelfDual

/-!
# Lemma 17.15(a), eq. (17.grade-zero), for the code of the atoms and on a lift

For the code of the atoms `P_δ` (the grade projections of Theorem 17.5) on the strand of `n` coordinates:

* the quarter turn of a map of two strands reindexes its matrix, `quarterTurn(F)((x₁, x₂), (y₁, y₂)) = F((x₂, y₂), (x₁, y₁))`
  (`rread_quarterTurn`);
* `𝓔 = d · quarterTurn(P_K)` (`gradeZeroRange`) is the map of ranges with matrix `Σ_δ P_δᵀ ⊗ P_δ` (`rread_gradeZeroRange`);
  this matrix is an orthogonal projection whose fixed vectors are the `vec(X)` of the matrices `X` of the commutant
  of the code (`gradeZeroMatrix_idem`, `gradeZeroMatrix_hermitian`, `gradeZeroMatrix_fixed_iff`);
* on every unit component of a realized code of the atoms with opened grades labelled by all the points, the
  projection of total grade zero of two strands is `1 ⊗ 𝓔` (`atom_gradeZero`).

`gradingGroup_grade_zero`: eq. (17.grade-zero) on every unit component of the first opening of an ordinary sheet,
with the displays (17.cup-grades), for the grades of Lemma 17.15.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.GradeZero

open Matrix SymPlGH.OrderedCoordinateMatrix SymPlGH.Decision.Spaces
open scoped Kronecker

section Matrices

variable {n : ℕ}

local notation "I1" => (1 : Matrix (Fin n) (Fin n) ℂ)

theorem quarterTurn_right_matrix :
    (I1 ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm * (I1 ⊗ₖ (I1 ⊗ₖ I1)))) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ (I1 ⊗ₖ I1))) *
      (coevM (Equiv.refl (Fin n)) ⊗ₖ (I1 ⊗ₖ I1)) *
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit).symm * (I1 ⊗ₖ I1)) =
    Matrix.of fun (u : Fin n × (Fin n × Fin n) × Fin n) (y : Fin n × Fin n) =>
      if u.2.1.1 = u.1 ∧ u.2.1.2 = y.1 ∧ u.2.2 = y.2 then (1 : ℂ) else 0 := by
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, mul_ofEquiv]
  ext ⟨a, ⟨b, c⟩, e⟩ ⟨y₁, y₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, coevM, Matrix.of_apply, Equiv.refl_apply, id, ofEquiv_apply]
  simp [Equiv.prodAssoc, Equiv.uniqueProd, Prod.ext_iff]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, eq_comm]
  split_ifs <;> simp_all

theorem quarterTurn_left_matrix :
    ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * ((I1 ⊗ₖ I1) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      ((I1 ⊗ₖ I1) ⊗ₖ evM (Equiv.refl (Fin n))) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm * (I1 ⊗ₖ (I1 ⊗ₖ (I1 ⊗ₖ I1)))) *
      (I1 ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ I1))) =
    Matrix.of fun (x : Fin n × Fin n) (u : Fin n × (Fin n × Fin n) × Fin n) =>
      if x.1 = u.1 ∧ x.2 = u.2.1.1 ∧ u.2.1.2 = u.2.2 then (1 : ℂ) else 0 := by
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, mul_ofEquiv]
  ext ⟨x₁, x₂⟩ ⟨a, ⟨b, c⟩, e⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, evM, Matrix.of_apply, Equiv.refl_apply, id, ofEquiv_apply]
  simp [Equiv.prodAssoc, Equiv.prodUnique, Prod.ext_iff]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, eq_comm]

theorem quarterTurn_matrix (F : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * ((I1 ⊗ₖ I1) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      ((I1 ⊗ₖ I1) ⊗ₖ evM (Equiv.refl (Fin n))) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm * (I1 ⊗ₖ (I1 ⊗ₖ (I1 ⊗ₖ I1)))) *
      (I1 ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ I1))) *
      (I1 ⊗ₖ (F ⊗ₖ I1)) *
      (I1 ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm * (I1 ⊗ₖ (I1 ⊗ₖ I1)))) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ (I1 ⊗ₖ I1))) *
      (coevM (Equiv.refl (Fin n)) ⊗ₖ (I1 ⊗ₖ I1)) *
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit).symm * (I1 ⊗ₖ I1)) =
    Matrix.of fun (x : Fin n × Fin n) (y : Fin n × Fin n) => F (x.2, y.2) (x.1, y.1) := by
  have e : ∀ (A : Matrix (Fin n × Fin n) (Fin n × (Fin n × Fin n) × Fin n) ℂ)
      (B : Matrix (Fin n × (Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n) × Fin n) ℂ)
      (R₁ : Matrix (Fin n × (Fin n × Fin n) × Fin n) (Fin n × Fin n × Fin n × Fin n) ℂ)
      (R₂ : Matrix (Fin n × Fin n × Fin n × Fin n) ((Fin n × Fin n) × Fin n × Fin n) ℂ)
      (R₃ : Matrix ((Fin n × Fin n) × Fin n × Fin n) (Unit × Fin n × Fin n) ℂ)
      (R₄ : Matrix (Unit × Fin n × Fin n) (Fin n × Fin n) ℂ),
      A * B * R₁ * R₂ * R₃ * R₄ = A * B * (R₁ * R₂ * R₃ * R₄) := by
    intro A B R₁ R₂ R₃ R₄
    simp only [Matrix.mul_assoc]
  rw [e, quarterTurn_right_matrix, quarterTurn_left_matrix]
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, eq_comm]

end Matrices

section Projection

open SymPlGH.Evaluation.Structural

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The matrix `𝓔 = Σ_δ P_δᵀ ⊗ P_δ` of the atoms. -/
def gradeZeroMatrix : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := ∑ a, (C.P a)ᵀ ⊗ₖ C.P a

/-- A matrix read as a vector of two wires, `vec(X) = (X ⊗ 1) cp 1`. -/
def vecM (X : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ := fun p => X p.1 p.2

theorem vecM_injective : Function.Injective (vecM (n := n)) := fun X Y h => by
  ext i j
  exact congrFun h (i, j)

theorem gradeZeroMatrix_idem : gradeZeroMatrix C * gradeZeroMatrix C = gradeZeroMatrix C := by
  unfold gradeZeroMatrix
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, C.idem]
  · intro b _ hb
    rw [← Matrix.mul_kronecker_mul, C.orth (Ne.symm hb), Matrix.kronecker_zero]
  · simp

theorem gradeZeroMatrix_hermitian : (gradeZeroMatrix C)ᴴ = gradeZeroMatrix C := by
  unfold gradeZeroMatrix
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (C.P a)ᵀᴴ = (C.P a)ᴴᵀ := by
    ext i j
    simp
  rw [Matrix.conjTranspose_kronecker, h1, C.herm]

theorem gradeZeroMatrix_mulVec (X : Matrix (Fin n) (Fin n) ℂ) :
    gradeZeroMatrix C *ᵥ vecM X = vecM (∑ a, (C.P a)ᵀ * X * (C.P a)ᵀ) := by
  funext ⟨x₁, x₂⟩
  simp only [gradeZeroMatrix, vecM, Matrix.sum_mulVec, Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, vecM]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₁ _ => ?_
  ring

/-- **`𝓔` is the projection onto `vec` of the commutant of the code**: `𝓔 vec(X) = vec(X)` exactly when `X`
commutes with the code. -/
theorem gradeZeroMatrix_fixed_iff (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (X : Matrix (Fin n) (Fin n) ℂ) :
    gradeZeroMatrix C *ᵥ vecM X = vecM X ↔ ∀ Y ∈ C.code, X * Y = Y * X := by
  rw [gradeZeroMatrix_mulVec]
  have hQ : ∀ a b, (C.P a)ᵀ * (C.P b)ᵀ = if a = b then (C.P a)ᵀ else 0 := fun a b => by
    rw [← Matrix.transpose_mul, C.atom_mul]
    by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  have hsum : ∑ a, (C.P a)ᵀ = 1 := by rw [← Matrix.transpose_sum, C.total, Matrix.transpose_one]
  constructor
  · intro h
    have hX := vecM_injective h
    -- `X` commutes with every transposed atom
    have hc : ∀ b, X * (C.P b)ᵀ = (C.P b)ᵀ * X := fun b => by
      have l : (C.P b)ᵀ * X = (C.P b)ᵀ * X * (C.P b)ᵀ := by
        conv_lhs => rw [← hX]
        rw [Finset.mul_sum, Finset.sum_eq_single b]
        · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ]; simp
        · intro a _ hab
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ]; simp [Ne.symm hab]
        · simp
      have r : X * (C.P b)ᵀ = (C.P b)ᵀ * X * (C.P b)ᵀ := by
        conv_lhs => rw [← hX]
        rw [Finset.sum_mul, Finset.sum_eq_single b]
        · rw [Matrix.mul_assoc, hQ]; simp
        · intro a _ hab
          rw [Matrix.mul_assoc, hQ]; simp [hab]
        · simp
      rw [l, r]
    -- every atom lies in the span of the transposed atoms
    have hspan : ∀ c, C.P c ∈ Submodule.span ℂ (Set.range fun a => (C.P a)ᵀ) := fun c => by
      have h := transpose c
      have hmap : (C.P c)ᵀᵀ ∈ (C.code).map (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap :=
        Submodule.mem_map_of_mem h
      rw [Matrix.transpose_transpose] at hmap
      unfold CodeAtoms.code at hmap
      rw [Submodule.map_span, ← Set.range_comp] at hmap
      exact hmap
    intro Y hY
    have hY' : Y ∈ Submodule.span ℂ (Set.range fun a => (C.P a)ᵀ) := by
      refine (Submodule.span_le.mpr ?_) hY
      rintro _ ⟨c, rfl⟩
      exact hspan c
    clear hY
    induction hY' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact hc b
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
    | smul r x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  · intro h
    congr 1
    have e : ∀ a, (C.P a)ᵀ * X * (C.P a)ᵀ = X * (C.P a)ᵀ := fun a => by
      rw [← h _ (transpose a), Matrix.mul_assoc, hQ]; simp
    simp only [e]
    rw [← Matrix.mul_sum, hsum, Matrix.mul_one]

end Projection

section Atoms

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Symmetric.CodeOpeningData

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C)

/-- **The quarter turn reindexes the matrix**: `quarterTurn(F)((x₁, x₂), (y₁, y₂)) = F((x₂, y₂), (x₁, y₁))`. -/
theorem rread_quarterTurn (F : (atomFamily D C braidRight braidLeft rays).strandRange ⊗
      (atomFamily D C braidRight braidLeft rays).strandRange ⟶
      (atomFamily D C braidRight braidLeft rays).strandRange ⊗ (atomFamily D C braidRight braidLeft rays).strandRange) :
    (atomFamily D C braidRight braidLeft rays).rread (quarterTurn (strandCup _) (strandCap _) F) =
      Matrix.of fun (x : Fin n × Fin n) (y : Fin n × Fin n) =>
        (atomFamily D C braidRight braidLeft rays).rread F (x.2, y.2) (x.1, y.1) := by
  unfold quarterTurn
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_associator_inv, TypedFamily.rread_associator_hom, TypedFamily.rread_leftUnitor_inv,
    rread_rightUnitor_hom]
  simp only [TypedFamily.rread, Obj.read_comp, read_p_tensor, strand_read_one, unit_read_one,
    Obj.read_associator_inv, Obj.read_associator_hom, Obj.read_rightUnitor_hom, Obj.read_leftUnitor_inv]
  have h1 : Obj.read (strandCup (atomFamily D C braidRight braidLeft rays)).hom.f =
      coevM (Equiv.refl (Fin n)) := rfl
  have h2 : Obj.read (strandCap (atomFamily D C braidRight braidLeft rays)).hom.f =
      evM (Equiv.refl (Fin n)) := rfl
  rw [h1, h2]
  exact quarterTurn_matrix (Obj.read F.hom.f)

/-- The adjoint of the native cup of the strand is its native cap. -/
theorem atom_strandCup_adjoint :
    (atomFamily D C braidRight braidLeft rays).rangeDagger.adjoint (strandCup _) = strandCap _ := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_adjoint]
  change (coevM (Equiv.refl (Fin n)))ᴴ = evM (Equiv.refl (Fin n))
  ext u p
  simp only [coevM, evM, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.refl_apply]
  split_ifs <;> simp_all

variable (coef : EndRailCoefficients D C) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
  (ft : Frames.DiagonalFiniteType (codeSelfR D C))

/-- **The map `𝓔` of Lemma 17.15(a)**: `d` times the quarter turn of the code projection of the pair. -/
def gradeZeroRange : (atomFamily D C braidRight braidLeft rays).strandRange ⊗
      (atomFamily D C braidRight braidLeft rays).strandRange ⟶
      (atomFamily D C braidRight braidLeft rays).strandRange ⊗ (atomFamily D C braidRight braidLeft rays).strandRange :=
  (C.d : ℂ) • quarterTurn (strandCup _) (strandCap _)
    (fromWord _ (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomKin D C braidRight braidLeft rays coef transpose ft)) ≫
     toWord _ (codeRange (atomFamily D C braidRight braidLeft rays)
      (atomKin D C braidRight braidLeft rays coef transpose ft)))

/-- **The matrix of `𝓔` is `Σ_δ P_δᵀ ⊗ P_δ`.** -/
theorem rread_gradeZeroRange :
    (atomFamily D C braidRight braidLeft rays).rread (gradeZeroRange D C braidRight braidLeft rays coef transpose ft) =
      ∑ a, (C.P a)ᵀ ⊗ₖ C.P a := by
  unfold gradeZeroRange
  rw [TypedFamily.rread_smul, rread_quarterTurn]
  change (C.d : ℂ) • Matrix.of (fun (x : Fin n × Fin n) (y : Fin n × Fin n) => (codePK C * codePK C) (x.2, y.2) (x.1, y.1)) = _
  rw [(codePK_proj C).idempotent]
  have hd : ((Real.sqrt C.d : ℝ) : ℂ) * ((Real.sqrt C.d : ℝ) : ℂ) = (C.d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hd0 : (C.d : ℂ) ≠ 0 := C.d_ne_zero
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.smul_apply, Matrix.of_apply, codePK, Structural.codeIso, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs := congrFun (congrFun (C.herm a) y₁) x₁
  rw [Matrix.conjTranspose_apply] at hs
  rw [star_div₀, hs]
  have hsq : star (((Real.sqrt C.d : ℝ) : ℂ)) = ((Real.sqrt C.d : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hsq]
  have hsq' : ((Real.sqrt C.d : ℝ) : ℂ) ^ 2 = (C.d : ℂ) := by rw [sq, hd]
  field_simp
  rw [hsq']
  field_simp

section Realized

variable {k : ℕ} {x₀ : Fin k}
  (R : CodeRealization (atomFamily D C braidRight braidLeft rays)
    (atomKin D C braidRight braidLeft rays coef transpose ft) k x₀)

local instance gzlInst1 : MonoidalCategory R.toData.Opened₁ := R.toData.openedMonoidal
local instance gzlInst2 : MonoidalPreadditive R.toData.Opened₁ :=
  CompactOpening.monoidal_opened_preadditive R.toData.J R.toData.fib
local instance gzlInst3 : MonoidalLinear ℂ R.toData.Opened₁ :=
  CompactOpening.monoidal_opened_linear R.toData.J R.toData.fib
local instance gzlInst4 : BraidedCategory R.toData.Opened₁ := R.toData.openedBraided

variable (χ : R.toData.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **Eq. (17.grade-zero) for the code of the atoms**: on a unit component with opened grades labelled by all the
points, as many as the atoms, the projection of total grade zero of two strands is `1 ⊗ 𝓔`, the map of ranges `𝓔`
with matrix `Σ_δ P_δᵀ ⊗ P_δ` read on the component. -/
theorem atom_gradeZero (G : R.toData.OpenedGrades χ) (hlab : Function.Bijective G.label)
    (hcard : Fintype.card R.toData.Point = C.s) :
    (G.grades.projection 1).app (R.toData.strandC χ ⊗ R.toData.strandC χ) =
      R.toData.inComponent χ (gradeZeroRange D C braidRight braidLeft rays coef transpose ft) := by
  have hc := atom_capReading D C braidRight braidLeft rays coef transpose ft
  have hbend := atom_codeBendReading D C braidRight braidLeft rays coef transpose ft
  have hcap := atom_strandCup_adjoint D C braidRight braidLeft rays
  rw [gradeZero_eq_quarterTurn R.toData χ hc hbend hcap G hlab]
  have hΓ : Fintype.card G.Γ = C.s := (Fintype.card_of_bijective hlab).trans hcard
  have hm := OpenedGrades.card_mul_d G
  have hn : ((codeAlphabet D (codePK C)).dim () : ℂ) = (C.s : ℂ) * (C.d : ℂ) := by
    have h := C.dim
    rw [Fintype.card_fin] at h
    exact_mod_cast h.symm
  rw [hΓ, hn] at hm
  have hs : (C.s : ℂ) ≠ 0 := by
    have : 0 < C.s := Fintype.card_pos_iff.mpr ⟨C.vac⟩
    exact_mod_cast this.ne'
  have hd : (G.d : ℂ) = (C.d : ℂ) := mul_left_cancel₀ hs hm
  rw [hd]
  unfold gradeZeroRange
  rw [inComponent_smul]
  rfl

end Realized

end Atoms

end SymPlGH.Paper.GradeZero

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open scoped Kronecker Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal
  componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The map `𝓔` of Lemma 17.15(a) on an ordinary sheet**: `d` times the quarter turn of the code projection of the
pair, a map of ranges of two colour wires; its matrix is `Σ_δ P_δᵀ ⊗ P_δ` for the grade projections `P_δ`. -/
def liftGradeZeroRange : (liftTypedFamily L hdiag scale frt).strandRange ⊗
      (liftTypedFamily L hdiag scale frt).strandRange ⟶
      (liftTypedFamily L hdiag scale frt).strandRange ⊗ (liftTypedFamily L hdiag scale frt).strandRange :=
  GradeZero.gradeZeroRange (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
    (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
    (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
    (transpose_mem_code (liftCodeModel L frt))
    (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt))

set_option maxHeartbeats 1000000 in
/-- **Lemma 17.15(a), eqs. (17.cup-grades) and (17.grade-zero)**, on every unit component `χ`, for opened grades of
Lemma 17.15 labelled by all the points: for every number `η` and the vector `cp 1` of two colour wires,
`(P̂_γ ⊗ P̂_γ')(η cp 1) = 0` unless `γ γ' = 1`, and `(P̂_γ ⊗ 1)(η cp 1) = (1 ⊗ P̂_{γ⁻¹})(η cp 1)`; the part of total
grade zero of two colour wires is `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹}`, and it is `1 ⊗ 𝓔` for the map of ranges `𝓔` of two colour
wires whose matrix is `Σ_δ P_δᵀ ⊗ P_δ`, the grade projections `P_δ` being the atoms of the code. -/
theorem gradingGroup_grade_zero {x₀ : Fin (copyCoordinates (liftKin L hdiag scale frt)).k}
    (Dr : PhysicalRule (liftKin L hdiag scale frt) _ x₀) (χ : Dr.realization.toData.ComponentDatum) :
    ∃ G : Dr.realization.toData.OpenedGrades χ, Function.Surjective G.label ∧
    (∀ (η : 𝟙_ (Dr.realization.toData.Component χ) ⟶ 𝟙_ _) (a b : G.Γ), a * b ≠ 1 →
      (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
          Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
        ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ⊗ₘ
          (G.grades.projection b).app ((toComponent χ).obj Dr.realization.toData.openedStrand)) = 0) ∧
    (∀ (η : 𝟙_ (Dr.realization.toData.Component χ) ⟶ 𝟙_ _) (a : G.Γ),
      (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
          Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
        ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ▷
          (toComponent χ).obj Dr.realization.toData.openedStrand) =
      (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
          Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
        ((toComponent χ).obj Dr.realization.toData.openedStrand ◁
          (G.grades.projection a⁻¹).app ((toComponent χ).obj Dr.realization.toData.openedStrand))) ∧
    ∑ a : G.Γ, ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ⊗ₘ
        (G.grades.projection a⁻¹).app ((toComponent χ).obj Dr.realization.toData.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Dr.realization.toData.openedStrand ⊗
        (toComponent χ).obj Dr.realization.toData.openedStrand) ∧
    (G.grades.projection 1).app ((toComponent χ).obj Dr.realization.toData.openedStrand ⊗
        (toComponent χ).obj Dr.realization.toData.openedStrand) =
      Dr.realization.toData.inComponent χ (liftGradeZeroRange L hdiag scale frt) ∧
    (liftTypedFamily L hdiag scale frt).rread (liftGradeZeroRange L hdiag scale frt) =
      ∑ a, ((codeAtomsOf (liftCodeModel L frt)).P a)ᵀ ⊗ₖ (codeAtomsOf (liftCodeModel L frt)).P a ∧
    GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) *
        GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) =
      GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) ∧
    (GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)))ᴴ =
      GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) ∧
    ∀ X : Matrix (Fin L.order) (Fin L.order) ℂ,
      GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) *ᵥ GradeZero.vecM X = GradeZero.vecM X ↔
        ∀ Y ∈ (codeAtomsOf (liftCodeModel L frt)).code, X * Y = Y * X := by
  obtain ⟨G, hG⟩ := lift_exists_openedGrades_label L hdiag scale frt Dr χ
  obtain ⟨c₁, c₂, c₃⟩ := gradingGroup_cup_grades L hdiag scale frt Dr χ G
  refine ⟨G, hG, c₁, c₂, c₃, ?_, ?_, GradeZero.gradeZeroMatrix_idem _, GradeZero.gradeZeroMatrix_hermitian _,
    GradeZero.gradeZeroMatrix_fixed_iff _ (transpose_mem_code (liftCodeModel L frt))⟩
  · unfold liftGradeZeroRange
    exact GradeZero.atom_gradeZero (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
      (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
      (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
      (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
      (transpose_mem_code (liftCodeModel L frt))
      (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt)) Dr.realization χ G
      ⟨G.label_injective, hG⟩ ((Fintype.card_fin _).trans (lift_copyCoordinates_k L hdiag scale frt))
  · exact GradeZero.rread_gradeZeroRange (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
      (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
      (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
      (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
      (transpose_mem_code (liftCodeModel L frt))
      (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt))

end SymPlGH.Paper.Section17
