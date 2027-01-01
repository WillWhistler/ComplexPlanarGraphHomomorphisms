module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
public import SymPlGH.Evaluation.Odd.Codes.BlockReading
public import SymPlGH.Evaluation.Odd.Fine.PointBlock
public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Core.Matrix.MatrixColumnTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code read at one point of the reference (Section 15)

Section 15
(the reading at the last pair of slots: the composites, the adjoints and the tensor rules of Lemma 13.25),
Lemma 15.17 (the code `Z` of the centre: the product multiplied by `d_B^(1/2)`, the unit divided
by it).

`PointCodeReads x₀ Y` collects matrices on `K ⊗ Y` read at the last two slots: a projection `E`, a product `M` and a
unit `U` before scaling, and the passage `T` of the reference past `Y`, with the laws of a range passage in the form
the tensor rules give them (`ltensorMat T h * rtensorMat g Z` for `g ⊗ h`), the projection vanishing off the columns
over the point `x₀` and fixed by the right action of the point indicator. Their blocks over `x₀` form a code of
Section 13 (`PointCodeReads.code`): the projection `P = E_{x₀}`, the product `a • M_{x₀}` and the unit `b • U_{x₀}` for
scalars with `a b = 1` and `s |a|² = 1`, `s` the scalar of the special law.

The passage enters the blocks of the tensor rules only through `uᴴ u`, `u` its block at `(x₀, x₀)`
(`Fine.pointBlock_ltensorMat`), and the right action of the point indicator gives `uᴴ u P = P` (`pass_block`), so the
blocks of the tensor rules are the Kronecker products of the blocks (`block_tensor`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Frames.CodeFamily.Carrier (leftUnitorMat rightUnitorMat)
open scoped Kronecker

/-! ### Matrix identities -/

section Identities

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The reassociation of the carriers is the adjoint of the reassociation of the index sets. -/
theorem carrierAssocMat_eq (A B E : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] :
    Frames.CodeFamily.Carrier.assocMat A B E = (assocMat A B E)ᴴ := by
  ext ⟨⟨a, b⟩, e⟩ ⟨a', b', e'⟩
  simp only [Frames.CodeFamily.Carrier.assocMat, assocMat, Matrix.conjTranspose_apply, Matrix.of_apply,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : e = e' <;> simp [h1, h2, h3]

/-- Inserting a left unit is `η ⊗ₖ 1` after the adjoint left unitor. -/
theorem insertLeftUnit_eq (η : Matrix Y Unit ℂ) :
    insertLeftUnit η = (η ⊗ₖ (1 : Matrix Y Y ℂ)) * (leftUnitorMat Y)ᴴ := by
  rw [kron_mul_unitCol η (leftUnitorMat Y) rfl]
  congr 1
  ext y u
  simp [Matrix.mul_apply]

/-- Inserting a right unit is `1 ⊗ₖ η` after the adjoint right unitor. -/
theorem insertRightUnit_eq (η : Matrix Y Unit ℂ) :
    insertRightUnit η = ((1 : Matrix Y Y ℂ) ⊗ₖ η) * (rightUnitorMat Y)ᴴ := by
  rw [unitCol_kron_mul η (rightUnitorMat Y) rfl]
  congr 1
  ext y u
  simp [Matrix.mul_apply]

/-- Multiplying the first pair commutes with scalars. -/
theorem multiplyFirstPair_smul (c : ℂ) (m : Matrix Y (Y × Y) ℂ) :
    multiplyFirstPair (c • m) = c • multiplyFirstPair m := by
  rw [multiplyFirstPair_eq, multiplyFirstPair_eq, Matrix.smul_kronecker, Matrix.smul_mul]

end Identities

/-! ### The reads at a point -/

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The reads of a code on a range at a point of the reference** (Section 15 and Lemma 15.17): a projection `E`,
a product `M` and a unit `U` before scaling on `K ⊗ Y`, and the passage `T` of the reference past `Y`, with the laws of
a range passage read through the tensor rules: idempotent and self-adjoint, vanishing off the columns over `x₀` and
fixed by the right action of the point indicator through the passage, the product and the unit landing in the range,
the product reading its inputs in the range, associative, unital, special with the scalar `s`, and Frobenius. -/
structure PointCodeReads (x₀ : X) (Y : Type) [Fintype Y] [DecidableEq Y] where
  E : Matrix (X × Y) (X × Y) ℂ
  M : Matrix (X × Y) (X × (Y × Y)) ℂ
  U : Matrix (X × Y) (X × Unit) ℂ
  T : Matrix (Y × X) (X × Y) ℂ
  s : ℂ
  E_idem : E * E = E
  E_adj : Eᴴ = E
  E_supp : RSupp x₀ E
  U_supp : RSupp x₀ U
  E_pass : pointBlock x₀ E * ((passageBlock T x₀ x₀)ᴴ * passageBlock T x₀ x₀) = pointBlock x₀ E
  mul_proj : E * M = M
  tensor_mul : M * (ltensorMat T E * rtensorMat E Y) = M
  unit_proj : E * U = U
  mul_assoc : M * (ltensorMat T E * rtensorMat M Y) =
    M * (ltensorMat T M * rtensorMat E (Y × Y)) *
      ((1 : Matrix X X ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat Y Y Y)ᴴ)
  unit_mul : M * (ltensorMat T E * rtensorMat U Y) * ((1 : Matrix X X ℂ) ⊗ₖ leftUnitorMat Y)ᴴ = E
  mul_unit : M * (ltensorMat T U * rtensorMat E Unit) * ((1 : Matrix X X ℂ) ⊗ₖ rightUnitorMat Y)ᴴ = E
  special : M * Mᴴ = s • E
  frobenius : (ltensorMat T E * rtensorMat M Y) *
    ((1 : Matrix X X ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat Y Y Y)ᴴ)ᴴ * (ltensorMat T Mᴴ * rtensorMat E Y) =
      Mᴴ * M

namespace PointCodeReads

variable {x₀ : X} {Y : Type} [Fintype Y] [DecidableEq Y] (R : PointCodeReads x₀ Y)

/-! #### Supports -/

/-- The projection matrix is left-supported at the point. -/
theorem E_lsupp : LSupp x₀ R.E := by
  have h := R.E_supp.conjTranspose
  rwa [R.E_adj] at h

/-- The multiplication matrix is left-supported at the point. -/
theorem M_lsupp : LSupp x₀ R.M := by
  rw [← R.mul_proj]
  exact R.E_lsupp.mul_right _

/-- The multiplication matrix is right-supported at the point. -/
theorem M_rsupp : RSupp x₀ R.M := by
  rw [← R.tensor_mul]
  exact RSupp.mul_left _ (RSupp.mul_left _ (RSupp.rtensorMat R.E_supp))

/-- The unit matrix is left-supported at the point. -/
theorem U_lsupp : LSupp x₀ R.U := by
  rw [← R.unit_proj]
  exact R.E_lsupp.mul_right _

/-! #### The blocks -/

/-- The projection read at the point. -/
abbrev P : Matrix Y Y ℂ := pointBlock x₀ R.E

/-- The product before scaling read at the point. -/
abbrev m : Matrix Y (Y × Y) ℂ := pointBlock x₀ R.M

/-- The unit before scaling read at the point. -/
abbrev u : Matrix Y Unit ℂ := pointBlock x₀ R.U

/-- The square of the block of the passage at the point. -/
abbrev pass₀ : Matrix Y Y ℂ := (passageBlock R.T x₀ x₀)ᴴ * passageBlock R.T x₀ x₀

/-- The projection of the point code is idempotent. -/
theorem P_idem : R.P * R.P = R.P := by
  rw [← pointBlock_mul_of_rowCut R.E_supp.row_cut, R.E_idem]

/-- The projection of the point code is self-adjoint. -/
theorem P_adj : R.Pᴴ = R.P := by
  rw [← pointBlock_conjTranspose, R.E_adj]

/-- The projection of the point code fixes its multiplication. -/
theorem P_m : R.P * R.m = R.m := by
  rw [← pointBlock_mul_of_rowCut R.E_supp.row_cut, R.mul_proj]

/-- The projection of the point code fixes its unit. -/
theorem P_u : R.P * R.u = R.u := by
  rw [← pointBlock_mul_of_rowCut R.E_supp.row_cut, R.unit_proj]

/-- **The passage fixes the projection at the point**: `P (uᴴ u) = P`, from the right action of the point indicator. -/
theorem P_pass : R.P * R.pass₀ = R.P := R.E_pass

/-- The point passage fixes the point projection. -/
theorem pass_P : R.pass₀ * R.P = R.P := by
  have h := congrArg Matrix.conjTranspose R.P_pass
  rwa [Matrix.conjTranspose_mul, R.P_adj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h

/-- **The block of a tensor rule** `ltensorMat T h * rtensorMat g Z` for `g` landing in the range of `E`: the
Kronecker product of the blocks. -/
theorem block_tensor {A B' Z : Type} [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B'] [Fintype Z]
    [DecidableEq Z] {g : Matrix (X × Y) (X × A) ℂ} {h : Matrix (X × B') (X × Z) ℂ} (hg : R.E * g = g)
    (hl : LSupp x₀ h) (hr : RSupp x₀ h) :
    pointBlock x₀ (ltensorMat R.T h * rtensorMat g Z) = pointBlock x₀ g ⊗ₖ pointBlock x₀ h := by
  have hgl : LSupp x₀ g := by
    rw [← hg]
    exact R.E_lsupp.mul_right _
  have hPg : R.P * pointBlock x₀ g = pointBlock x₀ g := by
    rw [← pointBlock_mul_of_rowCut R.E_supp.row_cut, hg]
  rw [pointBlock_mul_of_colCut _ (LSupp.rtensorMat hgl).colCut, pointBlock_ltensorMat R.T hl hr,
    pointBlock_rtensorMat, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hPg, ← Matrix.mul_assoc, R.pass_P]

/-! #### The laws of the blocks -/

/-- The point multiplication absorbs the projections on both factors. -/
theorem m_PP : R.m * (R.P ⊗ₖ R.P) = R.m := by
  have e := congrArg (pointBlock x₀) R.tensor_mul
  rw [pointBlock_mul_of_rowCut R.M_rsupp.row_cut, R.block_tensor R.E_idem R.E_lsupp R.E_supp] at e
  exact e

/-- The point multiplication absorbs the projection on the first factor. -/
theorem m_P1 : R.m * (R.P ⊗ₖ (1 : Matrix Y Y ℂ)) = R.m := by
  calc R.m * (R.P ⊗ₖ (1 : Matrix Y Y ℂ)) = R.m * (R.P ⊗ₖ R.P) * (R.P ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [R.m_PP]
    _ = R.m := by rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, R.P_idem, Matrix.mul_one, R.m_PP]

/-- The point multiplication absorbs the projection on the second factor. -/
theorem m_1P : R.m * ((1 : Matrix Y Y ℂ) ⊗ₖ R.P) = R.m := by
  calc R.m * ((1 : Matrix Y Y ℂ) ⊗ₖ R.P) = R.m * (R.P ⊗ₖ R.P) * ((1 : Matrix Y Y ℂ) ⊗ₖ R.P) := by rw [R.m_PP]
    _ = R.m := by rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, R.P_idem, Matrix.mul_one, R.m_PP]

/-- The multiplication of the point code is associative. -/
theorem m_assoc : R.m * (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) = R.m * ((1 : Matrix Y Y ℂ) ⊗ₖ R.m) * assocMat Y Y Y := by
  have e := congrArg (pointBlock x₀) R.mul_assoc
  rw [pointBlock_mul_of_rowCut R.M_rsupp.row_cut, R.block_tensor R.mul_proj R.E_lsupp R.E_supp,
    pointBlock_mul_one_kron, pointBlock_mul_of_rowCut R.M_rsupp.row_cut,
    R.block_tensor R.E_idem R.M_lsupp R.M_rsupp, carrierAssocMat_eq, Matrix.conjTranspose_conjTranspose] at e
  have h1 : R.m * (R.m ⊗ₖ R.P) = R.m * (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    calc R.m * (R.m ⊗ₖ R.P) = R.m * (((1 : Matrix Y Y ℂ) ⊗ₖ R.P) * (R.m ⊗ₖ (1 : Matrix Y Y ℂ))) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = R.m * (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [← Matrix.mul_assoc, R.m_1P]
  have h2 : R.m * (R.P ⊗ₖ R.m) = R.m * ((1 : Matrix Y Y ℂ) ⊗ₖ R.m) := by
    calc R.m * (R.P ⊗ₖ R.m) = R.m * ((R.P ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ R.m)) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = R.m * ((1 : Matrix Y Y ℂ) ⊗ₖ R.m) := by rw [← Matrix.mul_assoc, R.m_P1]
  rw [h1, h2] at e
  exact e

/-- The unit of the point code is a left unit on its support. -/
theorem m_unitLeft : R.m * insertLeftUnit R.u = R.P := by
  have e := congrArg (pointBlock x₀) R.unit_mul
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pointBlock_mul_one_kron,
    pointBlock_mul_of_rowCut R.M_rsupp.row_cut, R.block_tensor R.unit_proj R.E_lsupp R.E_supp] at e
  change R.m * (R.u ⊗ₖ R.P) * (leftUnitorMat Y)ᴴ = R.P at e
  rw [insertLeftUnit_eq, ← Matrix.mul_assoc]
  calc R.m * (R.u ⊗ₖ (1 : Matrix Y Y ℂ)) * (leftUnitorMat Y)ᴴ
      = R.m * ((1 : Matrix Y Y ℂ) ⊗ₖ R.P) * (R.u ⊗ₖ (1 : Matrix Y Y ℂ)) * (leftUnitorMat Y)ᴴ := by
        rw [R.m_1P]
    _ = R.m * (R.u ⊗ₖ R.P) * (leftUnitorMat Y)ᴴ := by
        rw [Matrix.mul_assoc R.m, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = R.P := e

/-- The unit of the point code is a right unit on its support. -/
theorem m_unitRight : R.m * insertRightUnit R.u = R.P := by
  have e := congrArg (pointBlock x₀) R.mul_unit
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pointBlock_mul_one_kron,
    pointBlock_mul_of_rowCut R.M_rsupp.row_cut, R.block_tensor R.E_idem R.U_lsupp R.U_supp] at e
  change R.m * (R.P ⊗ₖ R.u) * (rightUnitorMat Y)ᴴ = R.P at e
  rw [insertRightUnit_eq, ← Matrix.mul_assoc]
  calc R.m * ((1 : Matrix Y Y ℂ) ⊗ₖ R.u) * (rightUnitorMat Y)ᴴ
      = R.m * (R.P ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ R.u) * (rightUnitorMat Y)ᴴ := by
        rw [R.m_P1]
    _ = R.m * (R.P ⊗ₖ R.u) * (rightUnitorMat Y)ᴴ := by
        rw [Matrix.mul_assoc R.m, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = R.P := e

/-- The point code is special up to the scalar `s`. -/
theorem m_special : R.m * R.mᴴ = R.s • R.P := by
  have e := congrArg (pointBlock x₀) R.special
  rwa [pointBlock_mul_of_rowCut R.M_rsupp.row_cut, pointBlock_conjTranspose, pointBlock_smul] at e

/-- The point code satisfies the Frobenius law. -/
theorem m_frobenius :
    R.mᴴ * R.m = (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) * (assocMat Y Y Y)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R.mᴴ) := by
  have hMa : LSupp x₀ R.Mᴴ := R.M_rsupp.conjTranspose
  have hMb : RSupp x₀ R.Mᴴ := R.M_lsupp.conjTranspose
  have hX : RSupp x₀ (ltensorMat R.T R.E * rtensorMat R.M Y) :=
    RSupp.mul_left _ (RSupp.rtensorMat R.M_rsupp)
  have e := congrArg (pointBlock x₀) R.frobenius
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    pointBlock_mul_of_rowCut (hX.mul_one_kron _).row_cut, pointBlock_mul_one_kron,
    R.block_tensor R.mul_proj R.E_lsupp R.E_supp, R.block_tensor R.E_idem hMa hMb,
    pointBlock_mul_of_rowCut hMb.row_cut, pointBlock_conjTranspose, carrierAssocMat_eq] at e
  rw [← e]
  -- remove the projections on the passive legs
  have hmP : R.mᴴ = ((1 : Matrix Y Y ℂ) ⊗ₖ R.P) * R.mᴴ := by
    rw [← R.P_adj, ← Matrix.conjTranspose_one, ← Matrix.conjTranspose_kronecker, ← Matrix.conjTranspose_mul,
      R.m_1P]
  have k1 := kron_assocMat (1 : Matrix Y Y ℂ) (1 : Matrix Y Y ℂ) R.P
  have k2 := kron_assocMat R.P (1 : Matrix Y Y ℂ) (1 : Matrix Y Y ℂ)
  rw [Matrix.one_kronecker_one] at k1 k2
  have k1' := congrArg Matrix.conjTranspose k1
  have k2' := congrArg Matrix.conjTranspose k2
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, R.P_adj] at k1' k2'
  calc (R.m ⊗ₖ R.P) * (assocMat Y Y Y)ᴴ * (R.P ⊗ₖ R.mᴴ)
      = (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix (Y × Y) (Y × Y) ℂ) ⊗ₖ R.P) * (assocMat Y Y Y)ᴴ) *
          (R.P ⊗ₖ R.mᴴ) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) * (assocMat Y Y Y)ᴴ *
          (((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ R.P)) * (R.P ⊗ₖ R.mᴴ)) := by
        rw [← k1']
        simp only [Matrix.mul_assoc]
    _ = (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) * (assocMat Y Y Y)ᴴ * ((R.P ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ R.mᴴ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hmP, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul]
    _ = (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) * ((assocMat Y Y Y)ᴴ * (R.P ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ))) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ R.mᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (R.m ⊗ₖ (1 : Matrix Y Y ℂ)) * (assocMat Y Y Y)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R.mᴴ) := by
        rw [k2', ← Matrix.mul_assoc (R.m ⊗ₖ (1 : Matrix Y Y ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          R.m_P1]

/-! #### The code -/

variable {a b : ℂ} (hab : a * b = 1) (hs : R.s * ((starRingEnd ℂ) a * a) = 1)

include hab in
/-- The scaled point code is a supported unital product. -/
theorem supp_code : SupportedUnitalProduct R.P (a • R.m) (b • R.u) where
  output := by rw [Matrix.mul_smul, R.P_m]
  left_input := by rw [Matrix.smul_mul, R.m_P1]
  right_input := by rw [Matrix.smul_mul, R.m_1P]
  unitSupport := by rw [Matrix.mul_smul, R.P_u]
  leftUnit := by
    rw [SymPlGH.CopyPartition.insertLeftUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul,
      R.m_unitLeft]
  rightUnit := by
    rw [SymPlGH.CopyPartition.insertRightUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul,
      R.m_unitRight]
  assoc := by
    rw [multiplyFirstPair_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.kronecker_smul, Matrix.smul_mul,
      Matrix.mul_smul, multiplyFirstPair_eq, ← Matrix.mul_assoc, R.m_assoc, Matrix.mul_assoc,
      BlockReading.assocMat_mul_adjoint, Matrix.mul_one]

include hab hs in
/-- The scaled point code is a special dagger Frobenius matrix algebra. -/
theorem frob_code : SpecialDaggerFrobeniusMatrix (a • R.m) (b • R.u) R.P where
  leftUnit := (R.supp_code hab).leftUnit
  rightUnit := (R.supp_code hab).rightUnit
  assoc := (R.supp_code hab).assoc
  special := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, R.m_special, smul_smul]
    rw [show a * star a * R.s = R.s * ((starRingEnd ℂ) a * a) by
      rw [Complex.star_def]; ring, hs, one_smul]
  frobenius := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, R.m_frobenius,
      multiplyFirstPair_smul, multiplyFirstPair_eq, Matrix.kronecker_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- **The code read at the point** (Section 15 and Lemma 15.17): on `Y`, the projection `E_{x₀}`, the product
`a • M_{x₀}` and the unit `b • U_{x₀}`. -/
def code : FrobCode where
  H := Y
  P := R.P
  m := a • R.m
  η := b • R.u
  idem := R.P_idem
  adj := R.P_adj
  supp := R.supp_code hab
  frob := R.frob_code hab hs

/-- The projection of the code at `x₀` is the point block of `E`. -/
theorem code_P : (R.code hab hs).P = pointBlock x₀ R.E := rfl

/-- The unit of the code at `x₀` is the scaled point block of `U`. -/
theorem code_η : (R.code hab hs).η = b • pointBlock x₀ R.U := rfl

end PointCodeReads

end SymPlGH.Evaluation.Odd.Codes
