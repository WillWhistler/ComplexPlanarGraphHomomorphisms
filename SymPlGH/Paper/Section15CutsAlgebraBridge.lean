module

public import SymPlGH.Paper.Section15CutsNumberingAlgebra
public import SymPlGH.Paper.Section15CutsChosenLifts
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChainL
public import SymPlGH.Evaluation.Frames.RegularCentral

/-!
# Lemma 15.72(iii): the numberings of the coarse classes inside the numberings of the family

The algebra `𝒩` of Lemma 15.67 is the algebra of numberings of the family of the coarse classes and the bundles
(`frobRegAlg`); the list algebra `𝒩₀` of the coarse classes (`CodeFamily.Tup`, the product `frameMul`) is the one
on which the lifts of Lemma 15.43 are built. The two have different dimensions. The numberings of the coarse classes
are the corner of `𝒩₀` cut by the central regular projection, and they sit in `𝒩` as a unital subalgebra by the
chain `K` of the old reference (`K^* K = c`, `c ≠ 0`). This file states the composite `coarseBridge : 𝒩₀ → 𝒩`
and what it carries.

* `coarseBridge`, `bridge_unit_col`, `bridge_prod_col`, `bridge_add`, `bridge_smul`, `bridge_eq_iff`: a unital
  multiplicative linear map of `𝒩₀` into `𝒩`, injective on the numberings; `compress_frameProd`: cutting to the
  numberings is multiplicative, the regular projection being central.
* `leftMul_bridge`, `rightMul_bridge`, `star_bridge`: the left and right multiplications by `coarseBridge z`, after
  `K`, are `K` after those of the numbering `ι^* z`; adjoints correspond.
* `frameProd_comm_of_bridge_central`: an element of the numberings whose image is central in `𝒩` is central in
  `𝒩₀`.

Paper: paragraph after Lemma 15.67; Lemma 15.72(iii); step 15.p.9.cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### Matrices determined by their columns -/

theorem mat_eq_of_cols {X Y : Type} [Fintype Y] [DecidableEq Y] {A B : Matrix X Y ℂ}
    (h : ∀ b : Matrix Y Unit ℂ, A * b = B * b) : A = B := by
  ext i j
  have e := congrFun (congrFun (h (Matrix.of fun l _ => if l = j then 1 else 0)) i) ()
  simpa [Matrix.mul_apply] using e

/-- The column of a vector. -/
def colV {X : Type} (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun i _ => v i

theorem colV_mulVec {X Y : Type} [Fintype Y] (A : Matrix X Y ℂ) (v : Y → ℂ) : colV (A *ᵥ v) = A * colV v := by
  ext i u
  simp [colV, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem colV_injective {X : Type} : Function.Injective (colV : (X → ℂ) → Matrix X Unit ℂ) := by
  intro v w h
  funext i
  exact congrFun (congrFun h i) ()

/-- The left multiplication of a product matrix, `x ↦ m(x ⊗ ·)`. -/
def mulLeft {Λ : Type} [Fintype Λ] (m : Matrix Λ (Λ × Λ) ℂ) (x : Λ → ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun i b => ∑ a, m i (a, b) * x a

/-- The right multiplication of a product matrix, `y ↦ m(· ⊗ y)`. -/
def mulRight {Λ : Type} [Fintype Λ] (m : Matrix Λ (Λ × Λ) ℂ) (y : Λ → ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun i a => ∑ b, m i (a, b) * y b

theorem mulLeft_mul_col {Λ : Type} [Fintype Λ] (m : Matrix Λ (Λ × Λ) ℂ) (x : Λ → ℂ) (b : Matrix Λ Unit ℂ) :
    mulLeft m x * b = m * columnTensor (colV x) b := by
  ext i u
  simp only [mulLeft, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, columnTensor_apply, colV,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem mulRight_mul_col {Λ : Type} [Fintype Λ] (m : Matrix Λ (Λ × Λ) ℂ) (y : Λ → ℂ) (a : Matrix Λ Unit ℂ) :
    mulRight m y * a = m * columnTensor a (colV y) := by
  ext i u
  simp only [mulRight, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, columnTensor_apply, colV,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem frobeniusLeftAction_colV {Λ : Type} [Fintype Λ] [DecidableEq Λ] (m : Matrix Λ (Λ × Λ) ℂ) (x : Λ → ℂ) :
    frobeniusLeftAction m (colV x) = mulLeft m x :=
  mat_eq_of_cols fun b => by
    rw [FrameChain.leftAction_mul, mulLeft_mul_col]

/-! ### The chain of the numberings of the coarse classes -/

section Chain

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Ch : Fine.RefChain R m' η')

/-- The product of the numberings of the coarse classes. -/
abbrev oldMul : Matrix (Fin k) (Fin k × Fin k) ℂ := F.compMulOf sort R.ι

/-- **The numberings of the coarse classes in the numberings of the family**: a list `z` of `𝒩₀` is cut to the
numberings, `ι^* z`, and carried by the chain `K`. -/
def coarseBridge (z : F.Tup sort → ℂ) : Fin k' → ℂ := Ch.K *ᵥ (R.ιᴴ *ᵥ z)

theorem colV_bridge (z : F.Tup sort → ℂ) : colV (coarseBridge Ch z) = Ch.K * colV (R.ιᴴ *ᵥ z) := colV_mulVec _ _

/-- The regular projection of the lists. -/
abbrev numRegP (R : F.SlotResolution sort k) : Matrix (F.Tup sort) (F.Tup sort) ℂ := R.ι * R.ιᴴ

theorem regP_eq : numRegP R = F.regularProjectionOn sort := R.range

theorem iota_regP : R.ιᴴ * numRegP R = R.ιᴴ := by
  rw [numRegP, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]

theorem frameMul_regP_both :
    F.frameMul sort * (numRegP R ⊗ₖ numRegP R) = numRegP R * F.frameMul sort := by
  have h1 := R.frameMul_regular_left
  have h2 := R.frameMul_regular_right
  have split : numRegP R ⊗ₖ numRegP R =
      (numRegP R ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) *
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ numRegP R) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hPP : numRegP R * numRegP R = numRegP R := by
    rw [numRegP, Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul]
  rw [split, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hPP]

theorem frameProd_eq (z η : F.Tup sort → ℂ) :
    colV (F.frameProd sort z η) = F.frameMul sort * columnTensor (colV z) (colV η) := by
  ext x u
  simp only [CodeFamily.frameProd, colV, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    columnTensor_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Cutting to the numberings is multiplicative**: the regular projection is central for the list product. -/
theorem compress_frameProd (z η : F.Tup sort → ℂ) :
    R.ιᴴ * colV (F.frameProd sort z η) = oldMul (R := R) * columnTensor (R.ιᴴ * colV z) (R.ιᴴ * colV η) := by
  rw [frameProd_eq, oldMul, ← F.compMul_eq_compMulOf, CodeFamily.compMul, Matrix.mul_assoc _ (R.ι ⊗ₖ R.ι),
    kronecker_mul_columnTensor]
  calc R.ιᴴ * (F.frameMul sort * columnTensor (colV z) (colV η))
      = R.ιᴴ * numRegP R * F.frameMul sort * columnTensor (colV z) (colV η) := by
        rw [iota_regP]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (F.frameMul sort * (numRegP R ⊗ₖ numRegP R)) * columnTensor (colV z) (colV η) := by
        rw [frameMul_regP_both]; simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Matrix.mul_assoc, kronecker_mul_columnTensor, numRegP]

/-- **The bridge is unital.** -/
theorem bridge_unit_col : colV (coarseBridge Ch (F.frameUnit sort)) = η' := by
  rw [colV_bridge, colV_mulVec]
  have e : R.ιᴴ * colV (F.frameUnit sort) = R.unitCol := by
    ext i u
    simp [colV, SlotResolution.unitCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]
  exact Ch.unit

/-- **The bridge is multiplicative**: `coarseBridge (z η) = m'(coarseBridge z ⊗ coarseBridge η)`. -/
theorem bridge_prod_col (z η : F.Tup sort → ℂ) :
    colV (coarseBridge Ch (F.frameProd sort z η)) =
      m' * columnTensor (colV (coarseBridge Ch z)) (colV (coarseBridge Ch η)) := by
  rw [colV_bridge, colV_mulVec, compress_frameProd, ← FrameChain.leftAction_mul, Ch.mul,
    FrameChain.leftAction_mul, colV_bridge, colV_bridge, colV_mulVec, colV_mulVec]

theorem bridge_add (z η : F.Tup sort → ℂ) : coarseBridge Ch (z + η) = coarseBridge Ch z + coarseBridge Ch η := by
  simp [coarseBridge, Matrix.mulVec_add]

theorem bridge_smul (c : ℂ) (z : F.Tup sort → ℂ) : coarseBridge Ch (c • z) = c • coarseBridge Ch z := by
  simp [coarseBridge, Matrix.mulVec_smul]

theorem K_injective {x y : Fin k → ℂ} (h : Ch.K *ᵥ x = Ch.K *ᵥ y) : x = y := by
  have e := congrArg (fun v => (Ch.Kᴴ) *ᵥ v) h
  simp only [Matrix.mulVec_mulVec, Ch.iso, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  exact smul_right_injective _ Ch.c_ne e

/-- **The bridge is injective on the numberings**: two lists have the same image exactly when they have the same
part on the regular lists. -/
theorem bridge_eq_iff (z η : F.Tup sort → ℂ) :
    coarseBridge Ch z = coarseBridge Ch η ↔ F.regularProjectionOn sort *ᵥ z = F.regularProjectionOn sort *ᵥ η := by
  rw [← regP_eq]
  constructor
  · intro h
    have e := K_injective Ch h
    rw [numRegP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · intro h
    have e := congrArg (fun v => R.ιᴴ *ᵥ v) h
    simp only [numRegP, Matrix.mulVec_mulVec] at e
    rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul] at e
    simp only [coarseBridge, e]

/-- **The left multiplication by the image, after `K`, is `K` after the left multiplication by the numbering.** -/
theorem leftMul_bridge (x : Fin k → ℂ) :
    mulLeft m' (Ch.K *ᵥ x) * Ch.K = Ch.K * mulLeft (oldMul (R := R)) x :=
  mat_eq_of_cols fun b => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← frobeniusLeftAction_colV, ← frobeniusLeftAction_colV, colV_mulVec,
      Ch.mul]

/-- **The right multiplication by the image, after `K`, is `K` after the right multiplication by the numbering.** -/
theorem rightMul_bridge (y : Fin k → ℂ) :
    mulRight m' (Ch.K *ᵥ y) * Ch.K = Ch.K * mulRight (oldMul (R := R)) y :=
  mat_eq_of_cols fun a => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mulRight_mul_col, mulRight_mul_col, colV_mulVec,
      ← FrameChain.leftAction_mul, ← FrameChain.leftAction_mul, ← Ch.mul]

/-- **The bridge respects adjoints**: the adjoint at the unit of a numbering goes to the adjoint of its image. -/
theorem star_bridge (x : Fin k → ℂ) :
    Ch.K * ((mulLeft (oldMul (R := R)) x)ᴴ * R.unitCol) = (mulLeft m' (Ch.K *ᵥ x))ᴴ * η' := by
  rw [← frobeniusLeftAction_colV, ← frobeniusLeftAction_colV, colV_mulVec]
  exact Ch.star _

theorem regP_idem : numRegP R * numRegP R = numRegP R := by
  rw [numRegP, Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul]

/-- A product with a regular factor on either side is regular. -/
theorem regP_frameProd_left {z : F.Tup sort → ℂ} (hz : numRegP R * colV z = colV z) (w : F.Tup sort → ℂ) :
    numRegP R * colV (F.frameProd sort z w) = colV (F.frameProd sort z w) := by
  rw [frameProd_eq, ← Matrix.mul_assoc, ← R.frameMul_regular_left, Matrix.mul_assoc, kronecker_mul_columnTensor,
    Matrix.one_mul, hz]

theorem regP_frameProd_right {z : F.Tup sort → ℂ} (hz : numRegP R * colV z = colV z) (w : F.Tup sort → ℂ) :
    numRegP R * colV (F.frameProd sort w z) = colV (F.frameProd sort w z) := by
  rw [frameProd_eq, ← Matrix.mul_assoc, ← R.frameMul_regular_right, Matrix.mul_assoc, kronecker_mul_columnTensor,
    Matrix.one_mul, hz]

theorem eq_of_compress {v w : Matrix (F.Tup sort) Unit ℂ} (hv : numRegP R * v = v) (hw : numRegP R * w = w)
    (h : R.ιᴴ * v = R.ιᴴ * w) : v = w := by
  rw [← hv, ← hw, numRegP, Matrix.mul_assoc, Matrix.mul_assoc, h]

theorem K_mul_injective {a b : Matrix (Fin k) Unit ℂ} (h : Ch.K * a = Ch.K * b) : a = b := by
  have e := congrArg (fun v => Ch.Kᴴ * v) h
  simp only [← Matrix.mul_assoc, Ch.iso, Matrix.smul_mul, Matrix.one_mul] at e
  exact smul_right_injective _ Ch.c_ne e

/-- **An element of the numberings whose image is central in `𝒩` is central in `𝒩₀`.** -/
theorem frameProd_comm_of_bridge_central {z : F.Tup sort → ℂ} (hz : F.regularProjectionOn sort *ᵥ z = z)
    (hc : mulLeft m' (coarseBridge Ch z) = mulRight m' (coarseBridge Ch z)) (η : F.Tup sort → ℂ) :
    F.frameProd sort z η = F.frameProd sort η z := by
  have hz' : numRegP R * colV z = colV z := by
    rw [← colV_mulVec, regP_eq, hz]
  apply colV_injective
  refine eq_of_compress (regP_frameProd_left hz' η) (regP_frameProd_right hz' η) (K_mul_injective Ch ?_)
  rw [compress_frameProd, compress_frameProd, ← colV_mulVec, ← colV_mulVec, ← FrameChain.leftAction_mul,
    ← FrameChain.leftAction_mul, Ch.mul, Ch.mul, ← colV_mulVec, ← colV_mulVec, frobeniusLeftAction_colV,
    frobeniusLeftAction_colV]
  have hc' : mulLeft m' (Ch.K *ᵥ (R.ιᴴ *ᵥ z)) = mulRight m' (Ch.K *ᵥ (R.ιᴴ *ᵥ z)) := hc
  rw [hc', mulRight_mul_col, mulLeft_mul_col]

end Chain

end SymPlGH.Paper.Section15Steps
