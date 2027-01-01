module

public import SymPlGH.Evaluation.Odd.Chains.RefBimodule
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The category of bimodules over the reference

See Section 43 (finite Hilbert bimodules over a fixed finite-dimensional algebra `K`, with
intertwiners as maps), Lemma 13.19 and Lemma 15.16. The objects are the
coordinate bimodules `RefBimodule K`; a map `M → N` is a matrix `ℂ^{ι_M} → ℂ^{ι_N}` commuting
with both actions (`BimHom`). Maps compose by matrix product and form a `ℂ`-linear category
(`BimCat K`); the conjugate transpose of an intertwiner is an intertwiner, since both actions
are `*`-representations (`bimAdjoint`); the trace is a faithful positive functional on every
object (`bimRowState`), and the Hom spaces are finite-dimensional.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite
open scoped Kronecker ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

/-- **A map of bimodules**: a matrix intertwining both actions. -/
@[ext]
structure BimHom (M N : RefBimodule K) where
  mat : Matrix N.ι M.ι ℂ
  left_comm : ∀ a : K, mat * M.left a = N.left a * mat
  right_comm : ∀ b : Kᵐᵒᵖ, mat * M.right b = N.right b * mat

variable (K) in
/-- **The special dagger Frobenius normalization of the reference** (Section 43 and Lemma 13.19): a
faithful trace `τ` and a self-adjoint `τ`-orthonormal basis `b` of `K` with `∑ b_i² = 1`. -/
structure RefFrobenius where
  k : ℕ
  b : Fin k → K
  τ : K →ₗ[ℂ] ℂ
  trace_comm : ∀ x y : K, τ (x * y) = τ (y * x)
  trace_star : ∀ x : K, τ (star x) = star (τ x)
  sa : ∀ i, star (b i) = b i
  orthonormal : ∀ i j, τ (b i * b j) = if i = j then 1 else 0
  expand : ∀ a : K, ∑ i, τ (b i * a) • b i = a
  sum_sq : ∑ i, b i * b i = 1

/-- **The bimodules over the reference**, as objects of the category of intertwiners; the
Frobenius normalization `F` fixes the balanced product and the unit. -/
structure BimCat (F : RefFrobenius K) : Type 1 where
  bim : RefBimodule K

namespace BimCat

variable {F : RefFrobenius K}

/-- The category structure on `BimCat F`. -/
instance bimCategory : Category (BimCat F) where
  Hom M N := BimHom (K := K) M.bim N.bim
  id M := ⟨1, fun _ => by simp, fun _ => by simp⟩
  comp f g := ⟨g.mat * f.mat, fun a => by
      rw [Matrix.mul_assoc, f.left_comm, ← Matrix.mul_assoc, g.left_comm, Matrix.mul_assoc],
    fun b => by
      rw [Matrix.mul_assoc, f.right_comm, ← Matrix.mul_assoc, g.right_comm, Matrix.mul_assoc]⟩
  id_comp f := BimHom.ext (Matrix.mul_one _)
  comp_id f := BimHom.ext (Matrix.one_mul _)
  assoc f g h := BimHom.ext (Matrix.mul_assoc _ _ _).symm

/-- The matrix of a map. -/
abbrev mat {M N : BimCat F} (f : M ⟶ N) : Matrix N.bim.ι M.bim.ι ℂ :=
  BimHom.mat f

/-- A bimodule map is determined by its matrix. -/
theorem mat_injective {M N : BimCat F} : Function.Injective (mat (M := M) (N := N)) :=
  fun _ _ h => BimHom.ext h

/-- The matrix of the identity map is the identity matrix. -/
@[simp] theorem mat_id (M : BimCat F) : mat (𝟙 M) = 1 := rfl

/-- The matrix of a composite is the product of the matrices. -/
@[simp] theorem mat_comp {M N P : BimCat F} (f : M ⟶ N) (g : N ⟶ P) :
    mat (f ≫ g) = mat g * mat f := rfl

/-- A matrix intertwining both actions as a map. -/
def ofMat {M N : BimCat F} (m : Matrix N.bim.ι M.bim.ι ℂ)
    (hl : ∀ a : K, m * M.bim.left a = N.bim.left a * m)
    (hr : ∀ b : Kᵐᵒᵖ, m * M.bim.right b = N.bim.right b * m) : M ⟶ N :=
  ⟨m, hl, hr⟩

/-- The matrix of the map built from an intertwining matrix `m` is `m`. -/
@[simp] theorem mat_ofMat {M N : BimCat F} (m : Matrix N.bim.ι M.bim.ι ℂ)
    (hl : ∀ a : K, m * M.bim.left a = N.bim.left a * m)
    (hr : ∀ b : Kᵐᵒᵖ, m * M.bim.right b = N.bim.right b * m) :
    mat (ofMat m hl hr) = m := rfl

variable (M N : BimCat F)

/-- The zero of `M ⟶ N`. -/
instance bimHomZero : Zero (M ⟶ N) := ⟨⟨0, fun _ => by simp, fun _ => by simp⟩⟩
/-- Addition on `M ⟶ N`. -/
instance bimHomAdd : Add (M ⟶ N) :=
  ⟨fun f g => ⟨f.mat + g.mat, fun a => by rw [Matrix.add_mul, Matrix.mul_add, f.left_comm,
      g.left_comm], fun b => by rw [Matrix.add_mul, Matrix.mul_add, f.right_comm, g.right_comm]⟩⟩
/-- Scalar multiplication by `ℂ` on `M ⟶ N`. -/
instance bimHomSMul : SMul ℂ (M ⟶ N) :=
  ⟨fun c f => ⟨c • f.mat, fun a => by rw [Matrix.smul_mul, Matrix.mul_smul, f.left_comm],
    fun b => by rw [Matrix.smul_mul, Matrix.mul_smul, f.right_comm]⟩⟩
/-- Negation on `M ⟶ N`. -/
instance bimHomNeg : Neg (M ⟶ N) :=
  ⟨fun f => ⟨-f.mat, fun a => by rw [Matrix.neg_mul, Matrix.mul_neg, f.left_comm],
    fun b => by rw [Matrix.neg_mul, Matrix.mul_neg, f.right_comm]⟩⟩
/-- Subtraction on `M ⟶ N`. -/
instance bimHomSub : Sub (M ⟶ N) :=
  ⟨fun f g => ⟨f.mat - g.mat, fun a => by rw [Matrix.sub_mul, Matrix.mul_sub, f.left_comm,
      g.left_comm], fun b => by rw [Matrix.sub_mul, Matrix.mul_sub, f.right_comm, g.right_comm]⟩⟩
/-- Scalar multiplication by `ℕ` on `M ⟶ N`. -/
instance bimHomNSMul : SMul ℕ (M ⟶ N) :=
  ⟨fun n f => ⟨n • f.mat, fun a => by rw [Matrix.smul_mul, Matrix.mul_smul, f.left_comm],
    fun b => by rw [Matrix.smul_mul, Matrix.mul_smul, f.right_comm]⟩⟩
/-- Scalar multiplication by `ℤ` on `M ⟶ N`. -/
instance bimHomZSMul : SMul ℤ (M ⟶ N) :=
  ⟨fun n f => ⟨n • f.mat, fun a => by rw [Matrix.smul_mul, Matrix.mul_smul, f.left_comm],
    fun b => by rw [Matrix.smul_mul, Matrix.mul_smul, f.right_comm]⟩⟩

/-- The additive group structure on `M ⟶ N`. -/
instance bimHomGroup : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (mat (M := M) (N := N)) mat_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The matrix as an additive map. -/
def matAddHom : (M ⟶ N) →+ Matrix N.bim.ι M.bim.ι ℂ where
  toFun := mat
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `ℂ`-module structure on `M ⟶ N`. -/
instance bimHomModule : Module ℂ (M ⟶ N) :=
  Function.Injective.module ℂ (matAddHom M N) mat_injective (fun _ _ => rfl)

/-- The matrix as a linear map. -/
def matLinear : (M ⟶ N) →ₗ[ℂ] Matrix N.bim.ι M.bim.ι ℂ where
  toFun := mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `BimCat F` is a preadditive category. -/
instance bimPreadditive : Preadditive (BimCat F) where
  homGroup M N := bimHomGroup M N
  add_comp _ _ _ f g h := BimHom.ext (Matrix.mul_add h.mat f.mat g.mat)
  comp_add _ _ _ f g h := BimHom.ext (Matrix.add_mul g.mat h.mat f.mat)

/-- `BimCat F` is a `ℂ`-linear category. -/
instance bimLinear : Linear ℂ (BimCat F) where
  homModule M N := bimHomModule M N
  smul_comp _ _ _ r f g := BimHom.ext (Matrix.mul_smul g.mat r f.mat)
  comp_smul _ _ _ f r g := BimHom.ext (Matrix.smul_mul r g.mat f.mat)

/-- The matrix of a sum of maps is the sum of matrices. -/
@[simp] theorem mat_add {M N : BimCat F} (f g : M ⟶ N) : mat (f + g) = mat f + mat g := rfl
/-- The matrix of a scalar multiple of a map is the scalar multiple of its matrix. -/
@[simp] theorem mat_smul {M N : BimCat F} (c : ℂ) (f : M ⟶ N) : mat (c • f) = c • mat f := rfl
/-- The matrix of the zero map is zero. -/
@[simp] theorem mat_zero {M N : BimCat F} : mat (0 : M ⟶ N) = 0 := rfl

/-- The conjugate transpose of an intertwiner. -/
def adj {M N : BimCat F} (f : M ⟶ N) : N ⟶ M :=
  ⟨(mat f)ᴴ, fun a => by
      have h := congrArg conjTranspose (f.left_comm (star a))
      rw [conjTranspose_mul, conjTranspose_mul, ← RefBimodule.left_star, ← RefBimodule.left_star,
        star_star] at h
      exact h.symm,
    fun b => by
      have h := congrArg conjTranspose (f.right_comm (op (star (unop b))))
      rw [conjTranspose_mul, conjTranspose_mul, RefBimodule.right_star, RefBimodule.right_star,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose, op_unop] at h
      exact h.symm⟩

/-- The matrix of the adjoint map is the conjugate transpose. -/
@[simp] theorem mat_adj {M N : BimCat F} (f : M ⟶ N) : mat (adj f) = (mat f)ᴴ := rfl

/-- **The adjoint of the bimodule category.** -/
def bimDagger : SymPlGH.ComplexDagger (BimCat F) where
  adjoint :=
    { toFun := adj
      map_add' := fun f g => BimHom.ext (conjTranspose_add f.mat g.mat)
      map_smul' := fun c f => BimHom.ext (conjTranspose_smul c f.mat) }
  adjoint_adjoint f := BimHom.ext (conjTranspose_conjTranspose f.mat)
  adjoint_comp f g := BimHom.ext (conjTranspose_mul g.mat f.mat)
  adjoint_id _ := BimHom.ext conjTranspose_one

/-- **The trace as a faithful positive functional** on each object. -/
def bimRowState (M : BimCat F) : bimDagger.RowState M where
  functional := Matrix.traceLinearMap M.bim.ι ℂ ℂ ∘ₗ matLinear M M
  hermitian a := by
    change trace (mat (adj a)) = star (trace (mat a))
    rw [mat_adj, trace_conjTranspose]
  positive X f := by
    change 0 ≤ (trace ((mat f)ᴴ * mat f)).re
    exact (Complex.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self (mat f)).trace_nonneg).1
  faithful X f hf := by
    apply mat_injective
    change trace ((mat f)ᴴ * mat f) = 0 at hf
    exact (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).1 hf

/-- The space of maps between two bimodules is finite-dimensional. -/
theorem bim_finiteDimensional (M N : BimCat F) : FiniteDimensional ℂ (M ⟶ N) :=
  FiniteDimensional.of_injective (matLinear M N) mat_injective

end BimCat

end SymPlGH.Evaluation.Odd.Chains
