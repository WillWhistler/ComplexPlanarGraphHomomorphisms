module

public import SymPlGH.Evaluation.Odd.Chains.BimCategory

/-!
# The balanced product of maps of bimodules

See Section 43 and Lemma 15.16. The Frobenius
normalization gives the separability element `∑ b_i ⊗ b_i` (`RefFrobenius.toSeparability`;
centrality is the cyclicity of the trace). The balanced product of two bimodules is the range
of the balancing projection in chosen isometric coordinates `E` (`balancedCoords`), and of two
intertwiners `f, g` the compression `E'^* (f ⊗ g) E` (`BimCat.tensorHom`): `f ⊗ g` commutes
with the balancing projections (`balancing_tensor_comm`), so the compression is an intertwiner
and is functorial (`tensorHom_comp`, `tensorHom_id`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite TensorProduct
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefFrobenius

variable (F : RefFrobenius K)

/-- The product `a * b i` expands in the orthonormal basis. -/
theorem mul_b_expand (a : K) (i : Fin F.k) :
    a * F.b i = ∑ j, F.τ (F.b j * (a * F.b i)) • F.b j := (F.expand _).symm

/-- The product `b i * a` expands in the orthonormal basis. -/
theorem b_mul_expand (a : K) (i : Fin F.k) :
    F.b i * a = ∑ j, F.τ (F.b j * (F.b i * a)) • F.b j := (F.expand _).symm

/-- **The separability element** `∑ b_i ⊗ b_i` of the Frobenius normalization. -/
def toSeparability : Separability K where
  r := F.k
  x := F.b
  y := F.b
  sum_mul := F.sum_sq
  central a := by
    have l : ∑ i, (a * F.b i) ⊗ₜ[ℂ] F.b i =
        ∑ i, ∑ j, F.τ (F.b j * (a * F.b i)) • (F.b j ⊗ₜ[ℂ] F.b i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [F.mul_b_expand a i, TensorProduct.sum_tmul]
      simp only [TensorProduct.smul_tmul']
    have r : ∑ i, F.b i ⊗ₜ[ℂ] (F.b i * a) =
        ∑ i, ∑ j, F.τ (F.b j * (F.b i * a)) • (F.b i ⊗ₜ[ℂ] F.b j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [F.b_mul_expand a i, TensorProduct.tmul_sum]
      simp only [TensorProduct.tmul_smul]
    rw [l, r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [← mul_assoc, F.trace_comm (F.b j * a) (F.b i)]
  star_eq := by simp only [F.sa]

end RefFrobenius

namespace RefBimodule

variable {M M' N N' : RefBimodule K}

/-- **Intertwiners commute with the balancing projections.** -/
theorem balancing_tensor_comm (e : Separability K) (f : BimHom M M') (g : BimHom N N') :
    M'.balancing N' e * (f.mat ⊗ₖ g.mat) = (f.mat ⊗ₖ g.mat) * M.balancing N e := by
  rw [RefBimodule.balancing, RefBimodule.balancing, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, f.right_comm, g.left_comm]

end RefBimodule

section Compress

variable {A A' : Type*} [Fintype A] [Fintype A'] {r r' : ℕ}

/-- Compressions of intertwined matrices are intertwined: if `T` commutes with the projections
`Π = E E^*`, `Π' = E' E'^*`, and `T X = X' T` with `X, X'` commuting with `Π`, then
`(E'^* T E)(E^* X E) = (E'^* X' E')(E'^* T E)`. -/
theorem bim_compress_intertwine {E : Matrix A (Fin r) ℂ} {E' : Matrix A' (Fin r') ℂ}
    {P : Matrix A A ℂ} {P' : Matrix A' A' ℂ} {T : Matrix A' A ℂ} {X : Matrix A A ℂ}
    {X' : Matrix A' A' ℂ} (hE : E * Eᴴ = P) (hE' : E' * E'ᴴ = P') (iE : Eᴴ * E = 1)
    (iE' : E'ᴴ * E' = 1) (hT : P' * T = T * P) (hX : P * X = X * P)
    (hTX : T * X = X' * T) :
    E'ᴴ * T * E * (Eᴴ * X * E) = E'ᴴ * X' * E' * (E'ᴴ * T * E) := by
  have hPE : P * E = E := by rw [← hE, Matrix.mul_assoc, iE, Matrix.mul_one]
  have hEP' : E'ᴴ * P' = E'ᴴ := by rw [← hE', ← Matrix.mul_assoc, iE', Matrix.one_mul]
  calc E'ᴴ * T * E * (Eᴴ * X * E) = E'ᴴ * T * (E * Eᴴ) * X * E := by
        simp only [Matrix.mul_assoc]
    _ = E'ᴴ * (T * X) * (P * E) := by
        rw [hE, Matrix.mul_assoc (E'ᴴ * T) P X, hX]; simp only [Matrix.mul_assoc]
    _ = E'ᴴ * X' * (T * E) := by
        rw [hPE, hTX]; simp only [Matrix.mul_assoc]
    _ = E'ᴴ * X' * ((P' * T) * E) := by rw [hT, Matrix.mul_assoc T P E, hPE]
    _ = _ := by
        rw [← hE']; simp only [Matrix.mul_assoc]

end Compress

namespace BimCat

variable {F : RefFrobenius K}

/-- The chosen isometric coordinates of a balanced product. -/
abbrev bc (M N : BimCat F) : M.bim.BalancedCoords N.bim F.toSeparability :=
  M.bim.balancedCoords N.bim F.toSeparability

/-- **The balanced product of two bimodules.** -/
def tensorObj (M N : BimCat F) : BimCat F := ⟨(bc M N).toBimodule⟩

/-- The balanced product of two matrices: the compression of their Kronecker product. -/
def tmat {M M' N N' : BimCat F} (f : Matrix M'.bim.ι M.bim.ι ℂ) (g : Matrix N'.bim.ι N.bim.ι ℂ) :
    Matrix (Fin (bc M' N').d) (Fin (bc M N).d) ℂ :=
  (bc M' N').Eᴴ * (f ⊗ₖ g) * (bc M N).E

/-- Tensor matrices of maps multiply factorwise. -/
theorem tmat_mul {M M' M'' N N' N'' : BimCat F} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') :
    tmat (mat f') (mat g') * tmat (mat f) (mat g) = tmat (mat f' * mat f) (mat g' * mat g) := by
  unfold tmat
  calc (bc M'' N'').Eᴴ * (mat f' ⊗ₖ mat g') * (bc M' N').E *
        ((bc M' N').Eᴴ * (mat f ⊗ₖ mat g) * (bc M N).E)
      = (bc M'' N'').Eᴴ * (mat f' ⊗ₖ mat g') * (M'.bim.balancing N'.bim F.toSeparability *
          (mat f ⊗ₖ mat g)) * (bc M N).E := by
        rw [← (bc M' N').range]; simp only [Matrix.mul_assoc]
    _ = (bc M'' N'').Eᴴ * (mat f' ⊗ₖ mat g') * (mat f ⊗ₖ mat g) *
          (M.bim.balancing N.bim F.toSeparability * (bc M N).E) := by
        rw [RefBimodule.balancing_tensor_comm F.toSeparability f g]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [(bc M N).balancing_E, Matrix.mul_assoc _ (mat f' ⊗ₖ mat g'), ← mul_kronecker_mul]

/-- The tensor matrix of identities is the identity. -/
theorem tmat_one (M N : BimCat F) :
    tmat (M := M) (M' := M) (N := N) (N' := N) 1 1 = 1 := by
  unfold tmat
  rw [one_kronecker_one, Matrix.mul_one, (bc M N).iso]

/-- Tensor matrices of bimodule maps intertwine the left actions of the balanced products. -/
theorem tmat_left_comm {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') (a : K) :
    tmat (mat f) (mat g) * (bc M N).leftAct a = (bc M' N').leftAct a * tmat (mat f) (mat g) :=
  bim_compress_intertwine (bc M N).range (bc M' N').range (bc M N).iso (bc M' N').iso
    (RefBimodule.balancing_tensor_comm F.toSeparability f g)
    (M.bim.balancing_left_comm N.bim F.toSeparability a)
    (by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, f.left_comm, Matrix.mul_one, Matrix.one_mul])

/-- Tensor matrices of bimodule maps intertwine the right actions of the balanced products. -/
theorem tmat_right_comm {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') (b : Kᵐᵒᵖ) :
    tmat (mat f) (mat g) * (bc M N).rightAct b = (bc M' N').rightAct b * tmat (mat f) (mat g) :=
  bim_compress_intertwine (bc M N).range (bc M' N').range (bc M N).iso (bc M' N').iso
    (RefBimodule.balancing_tensor_comm F.toSeparability f g)
    (M.bim.balancing_right_comm N.bim F.toSeparability (unop b))
    (by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, g.right_comm, Matrix.mul_one,
        Matrix.one_mul])

/-- **The balanced product of two intertwiners.** -/
def tensorHom {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') :
    tensorObj M N ⟶ tensorObj M' N' :=
  ⟨tmat (mat f) (mat g), tmat_left_comm f g, tmat_right_comm f g⟩

/-- The matrix of the balanced product of two maps is the tensor matrix of their matrices. -/
@[simp] theorem mat_tensorHom {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') :
    mat (tensorHom f g) = tmat (mat f) (mat g) := rfl

/-- The balanced product of maps preserves composites. -/
theorem tensorHom_comp {M M' M'' N N' N'' : BimCat F} (f : M ⟶ M') (f' : M' ⟶ M'')
    (g : N ⟶ N') (g' : N' ⟶ N'') :
    tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g' :=
  BimHom.ext (tmat_mul f f' g g').symm

/-- The balanced product of identities is the identity. -/
theorem tensorHom_id (M N : BimCat F) : tensorHom (𝟙 M) (𝟙 N) = 𝟙 (tensorObj M N) :=
  BimHom.ext (tmat_one M N)

end BimCat

end SymPlGH.Evaluation.Odd.Chains
