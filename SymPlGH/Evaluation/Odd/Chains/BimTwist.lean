module

public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra

/-!
# Unitaries twisted by an automorphism of the reference

See Lemma 13.27 and Section 43.

For a star automorphism `a` of the reference `K`:

* `Separability.map`: the image `∑ a(x_i) ⊗ a(y_i)` of a separability element;
  `RefBimodule.balancing_eq`: **the balancing projection does not depend on the separability element**
  (`Π_e Π_e' = Π_e`, since `Π_e` is balanced and `∑ x'_j y'_j = 1`; then take adjoints);
* `RefFrobenius.tau_map`: **the trace of the Frobenius normalization is invariant under `a`**: `τ(x)` is the trace
  of the left multiplication by `x` (`RefFrobenius.trace_leftMat`, from `∑ b_i² = 1`), and the matrix `autMat a`
  of `a` in the orthonormal
  basis conjugates the left multiplication by `x` into that by `a(x)` (`autMat_leftMat`);
* `BimCat.TwistIso a X Y`: **a unitary twisted by `a`**, `U l_X(k) = l_Y(a k) U` and `U r_X(k) = r_Y(a k) U`;
  `U ⊗ V` carries the balancing projection of `X, Y` to that of `X', Y'` (`TwistIso.balancing_comm`), so its
  compression to the chosen balanced coordinates is twisted unitary (`TwistIso.tensor`); on the unit it is
  `autMat a` (`TwistIso.unit`); twisted unitaries keep the number of coordinates (`TwistIso.card_eq`);
* twisted unitaries are natural for the structure of the balanced product: for adjoints (`TwistIso.adj_comm`), for
  balanced products of maps (`TwistIso.tensorHom_comm`), for the comparisons of bracketings
  (`BimTree.Shift.cmp_twist`, hence `TwistIso.associator_comm`) and for the action maps
  (`TwistIso.leftUnitor_comm`, `TwistIso.rightUnitor_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite TensorProduct OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace Separability

/-- **The image of a separability element under a star automorphism**: `∑ a(x_i) ⊗ a(y_i)`. -/
def map (e : Separability K) (a : K ≃⋆ₐ[ℂ] K) : Separability K where
  r := e.r
  x i := a (e.x i)
  y i := a (e.y i)
  sum_mul := by simp only [← map_mul, ← map_sum, e.sum_mul, map_one]
  central b := by
    obtain ⟨c, rfl⟩ : ∃ c, a c = b := ⟨a.symm b, a.apply_symm_apply b⟩
    have h := congrArg (TensorProduct.map a.toAlgEquiv.toLinearMap a.toAlgEquiv.toLinearMap)
      (e.central c)
    simpa only [map_sum, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      StarAlgEquiv.coe_toAlgEquiv, map_mul] using h
  star_eq := by
    have h := congrArg (TensorProduct.map a.toAlgEquiv.toLinearMap a.toAlgEquiv.toLinearMap)
      e.star_eq
    simpa only [map_sum, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      StarAlgEquiv.coe_toAlgEquiv, map_star] using h

end Separability

namespace RefBimodule

variable (M N : RefBimodule K)

/-- Balancing projections for two separability idempotents multiply to the first. -/
theorem balancing_mul_balancing (e e' : Separability K) :
    M.balancing N e * M.balancing N e' = M.balancing N e :=
  M.mul_balancing_of_balanced N e' (M.balancing N e) (M.balancing_right_eq_left N e)

/-- **The balancing projection does not depend on the separability element**: `Π_e Π_e' = Π_e` and
`Π_e' Π_e = Π_e'`, and both are Hermitian. -/
theorem balancing_eq (e e' : Separability K) : M.balancing N e = M.balancing N e' :=
  calc M.balancing N e = (M.balancing N e)ᴴ := (M.balancing_conjTranspose N e).symm
    _ = (M.balancing N e * M.balancing N e')ᴴ := by rw [M.balancing_mul_balancing N e e']
    _ = M.balancing N e' * M.balancing N e := by
        rw [conjTranspose_mul, M.balancing_conjTranspose N e, M.balancing_conjTranspose N e']
    _ = M.balancing N e' := M.balancing_mul_balancing N e' e

end RefBimodule

namespace RefFrobenius

variable (F : RefFrobenius K)

/-- **The matrix of a star automorphism** in the orthonormal basis: `τ(b_i a(b_j))`. -/
def autMat (a : K ≃⋆ₐ[ℂ] K) : Matrix (Fin F.k) (Fin F.k) ℂ :=
  Matrix.of fun i j => F.τ (F.b i * a (F.b j))

/-- The entry of the matrix of a star automorphism `a` at `(i, j)` is `τ (b i * a (b j))`. -/
theorem autMat_apply (a : K ≃⋆ₐ[ℂ] K) (i j : Fin F.k) : F.autMat a i j = F.τ (F.b i * a (F.b j)) := rfl

/-- Expanding `x` in the orthonormal basis inside `y ↦ τ(z a(y))`. -/
theorem sum_coord_aut (a : K ≃⋆ₐ[ℂ] K) (x z : K) :
    ∑ l, F.τ (F.b l * x) * F.τ (z * a (F.b l)) = F.τ (z * a x) := by
  have h := F.sum_coord x (F.τ ∘ₗ LinearMap.mulLeft ℂ z ∘ₗ a.toAlgEquiv.toLinearMap)
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgEquiv.toLinearMap_apply,
    StarAlgEquiv.coe_toAlgEquiv] using h

/-- The product of the automorphism matrices of `a` and `a'` has entries `τ (b i * a (a' (b j)))`. -/
theorem autMat_mul (a a' : K ≃⋆ₐ[ℂ] K) :
    F.autMat a * F.autMat a' = Matrix.of fun i j => F.τ (F.b i * a (a' (F.b j))) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, ← F.sum_coord_aut a (a' (F.b j)) (F.b i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The automorphism matrix of `a` times that of `a⁻¹` is the identity. -/
theorem autMat_mul_symm (a : K ≃⋆ₐ[ℂ] K) : F.autMat a * F.autMat a.symm = 1 := by
  rw [autMat_mul]
  ext i j
  rw [Matrix.of_apply, StarAlgEquiv.apply_symm_apply, F.orthonormal, Matrix.one_apply]

/-- The automorphism matrix of `a⁻¹` times that of `a` is the identity. -/
theorem autMat_symm_mul (a : K ≃⋆ₐ[ℂ] K) : F.autMat a.symm * F.autMat a = 1 := by
  rw [autMat_mul]
  ext i j
  rw [Matrix.of_apply, StarAlgEquiv.symm_apply_apply, F.orthonormal, Matrix.one_apply]

/-- `autMat a` conjugates the left multiplication by `x` into that by `a(x)`. -/
theorem autMat_leftMat (a : K ≃⋆ₐ[ℂ] K) (x : K) :
    F.autMat a * F.leftMat x = F.leftMat (a x) * F.autMat a := by
  ext i j
  have h1 : ∑ l, F.τ (F.b i * a (F.b l)) * F.τ (F.b l * (x * F.b j)) = F.τ (F.b i * a (x * F.b j)) := by
    rw [← F.sum_coord_aut a (x * F.b j) (F.b i)]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : ∑ l, F.τ (F.b i * (a x * F.b l)) * F.τ (F.b l * a (F.b j)) = F.τ (F.b i * a (x * F.b j)) := by
    have h := F.sum_coord (a (F.b j)) (F.τ ∘ₗ LinearMap.mulLeft ℂ (F.b i) ∘ₗ LinearMap.mulLeft ℂ (a x))
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h
    rw [map_mul a x (F.b j), ← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact h1.trans h2.symm

/-- `autMat a` conjugates the right multiplication by `c` into that by `a(c)`. -/
theorem autMat_rightMat (a : K ≃⋆ₐ[ℂ] K) (c : K) :
    F.autMat a * F.rightMat (op c) = F.rightMat (op (a c)) * F.autMat a := by
  ext i j
  have h1 : ∑ l, F.τ (F.b i * a (F.b l)) * F.τ (F.b l * (F.b j * c)) = F.τ (F.b i * a (F.b j * c)) := by
    rw [← F.sum_coord_aut a (F.b j * c) (F.b i)]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 : ∑ l, F.τ (F.b i * (F.b l * a c)) * F.τ (F.b l * a (F.b j)) = F.τ (F.b i * a (F.b j * c)) := by
    have h := F.sum_coord (a (F.b j)) (F.sandwich (F.b i) (a c))
    simp only [sandwich_apply] at h
    rw [map_mul a (F.b j) c, ← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact h1.trans h2.symm

/-- The trace of the left multiplication by an element of the reference is its trace (`∑ b_i² = 1`). -/
theorem trace_leftMat (x : K) : (F.leftMat x).trace = F.τ x := by
  change ∑ i, F.τ (F.b i * (x * F.b i)) = F.τ x
  have e : ∀ i, F.τ (F.b i * (x * F.b i)) = F.τ (x * (F.b i * F.b i)) := fun i => by
    rw [F.trace_comm, mul_assoc]
  rw [Finset.sum_congr rfl (fun i _ => e i), ← map_sum, ← Finset.mul_sum, F.sum_sq, mul_one]

/-- **The trace of the Frobenius normalization is invariant under star automorphisms**: `τ(x)` is the trace of
the left multiplication by `x`, which `autMat a` conjugates into the left multiplication by `a(x)`. -/
theorem tau_map (a : K ≃⋆ₐ[ℂ] K) (x : K) : F.τ (a x) = F.τ x := by
  rw [← F.trace_leftMat (a x), ← F.trace_leftMat x]
  calc (F.leftMat (a x)).trace = (F.leftMat (a x) * F.autMat a * F.autMat a.symm).trace := by
        rw [Matrix.mul_assoc, F.autMat_mul_symm, Matrix.mul_one]
    _ = (F.autMat a * (F.leftMat x * F.autMat a.symm)).trace := by
        rw [← F.autMat_leftMat a x, Matrix.mul_assoc]
    _ = (F.leftMat x * F.autMat a.symm * F.autMat a).trace := Matrix.trace_mul_comm _ _
    _ = (F.leftMat x).trace := by rw [Matrix.mul_assoc, F.autMat_symm_mul, Matrix.mul_one]

/-- The adjoint of the automorphism matrix of `a` is that of `a⁻¹`. -/
theorem autMat_conjTranspose (a : K ≃⋆ₐ[ℂ] K) : (F.autMat a)ᴴ = F.autMat a.symm := by
  ext i j
  rw [Matrix.conjTranspose_apply, autMat_apply, autMat_apply, ← F.trace_star, star_mul, F.sa,
    ← map_star a (F.b i), F.sa, ← F.tau_map a (F.b i * a.symm (F.b j)), map_mul a (F.b i),
    StarAlgEquiv.apply_symm_apply]

end RefFrobenius

section Compress

variable {A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A'] {r r' : ℕ}

/-- The compression of a unitary carrying one range projection to another is an isometry. -/
theorem bim_compress_adj_mul {E : Matrix A (Fin r) ℂ} {E' : Matrix A' (Fin r') ℂ} {P : Matrix A A ℂ}
    {P' : Matrix A' A' ℂ} {T : Matrix A' A ℂ} (hE : E * Eᴴ = P) (hE' : E' * E'ᴴ = P') (iE : Eᴴ * E = 1)
    (hT : P' * T = T * P) (hTT : Tᴴ * T = 1) : (E'ᴴ * T * E)ᴴ * (E'ᴴ * T * E) = 1 := by
  calc (E'ᴴ * T * E)ᴴ * (E'ᴴ * T * E) = Eᴴ * Tᴴ * (E' * E'ᴴ * T) * E := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Eᴴ * (Tᴴ * T) * (E * Eᴴ) * E := by
        rw [hE', hT, ← hE]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hTT, Matrix.mul_one]; simp only [← Matrix.mul_assoc]; rw [iE, Matrix.one_mul, iE]

/-- The compression of a unitary carrying one range projection to another is a coisometry. -/
theorem bim_compress_mul_adj {E : Matrix A (Fin r) ℂ} {E' : Matrix A' (Fin r') ℂ} {P : Matrix A A ℂ}
    {P' : Matrix A' A' ℂ} {T : Matrix A' A ℂ} (hE : E * Eᴴ = P) (hE' : E' * E'ᴴ = P') (iE' : E'ᴴ * E' = 1)
    (hT : P' * T = T * P) (hTT : T * Tᴴ = 1) : (E'ᴴ * T * E) * (E'ᴴ * T * E)ᴴ = 1 := by
  calc (E'ᴴ * T * E) * (E'ᴴ * T * E)ᴴ = E'ᴴ * (T * (E * Eᴴ)) * Tᴴ * E' := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = E'ᴴ * (E' * E'ᴴ) * (T * Tᴴ) * E' := by
        rw [hE, ← hT, ← hE']; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hTT, Matrix.mul_one]; simp only [← Matrix.mul_assoc]; rw [iE', Matrix.one_mul, iE']

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq n]
  [DecidableEq p] [DecidableEq q]

/-- The Kronecker product of two isometries is an isometry. -/
theorem bim_kron_adj_mul {U : Matrix m n ℂ} {V : Matrix p q ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

/-- The Kronecker product of two coisometries is a coisometry. -/
theorem bim_kron_mul_adj {U : Matrix m n ℂ} {V : Matrix p q ℂ} (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

end Compress

namespace BimCat

variable {F : RefFrobenius K}

/-- The balanced product of matrices is multiplicative when the right factor carries the balancing projections. -/
theorem tmat_mul_of_comm {M M' M'' N N' N'' : BimCat F} (A' : Matrix M''.bim.ι M'.bim.ι ℂ)
    (B' : Matrix N''.bim.ι N'.bim.ι ℂ) (A : Matrix M'.bim.ι M.bim.ι ℂ) (B : Matrix N'.bim.ι N.bim.ι ℂ)
    (h : M'.bim.balancing N'.bim F.toSeparability * (A ⊗ₖ B) =
      (A ⊗ₖ B) * M.bim.balancing N.bim F.toSeparability) :
    tmat (N := N') (N' := N'') A' B' * tmat (N := N) (N' := N') A B = tmat (A' * A) (B' * B) := by
  unfold tmat
  calc (bc M'' N'').Eᴴ * (A' ⊗ₖ B') * (bc M' N').E * ((bc M' N').Eᴴ * (A ⊗ₖ B) * (bc M N).E)
      = (bc M'' N'').Eᴴ * (A' ⊗ₖ B') * (M'.bim.balancing N'.bim F.toSeparability * (A ⊗ₖ B)) *
          (bc M N).E := by
        rw [← (bc M' N').range]; simp only [Matrix.mul_assoc]
    _ = (bc M'' N'').Eᴴ * (A' ⊗ₖ B') * (A ⊗ₖ B) *
          (M.bim.balancing N.bim F.toSeparability * (bc M N).E) := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [(bc M N).balancing_E, Matrix.mul_assoc _ (A' ⊗ₖ B'), ← mul_kronecker_mul]

/-- **A unitary twisted by a star automorphism `a` of the reference** (Lemma 13.27): a unitary `U` from the coordinates
of `X` to those of `Y` with `U l_X(k) = l_Y(a k) U` and `U r_X(k) = r_Y(a k) U`. -/
structure TwistIso (a : K ≃⋆ₐ[ℂ] K) (X Y : BimCat F) where
  U : Matrix Y.bim.ι X.bim.ι ℂ
  adj_mul : Uᴴ * U = 1
  mul_adj : U * Uᴴ = 1
  left_comm : ∀ k : K, U * X.bim.left k = Y.bim.left (a k) * U
  right_comm : ∀ k : K, U * X.bim.right (op k) = Y.bim.right (op (a k)) * U

namespace TwistIso

variable {a : K ≃⋆ₐ[ℂ] K} {X X' Y Y' Z Z' W W' : BimCat F}

/-- Twisted unitaries keep the number of coordinates. -/
theorem card_eq (u : TwistIso a X Y) : Fintype.card X.bim.ι = Fintype.card Y.bim.ι := by
  apply le_antisymm
  · calc Fintype.card X.bim.ι = (u.Uᴴ * u.U).rank := by rw [u.adj_mul, Matrix.rank_one]
      _ ≤ u.Uᴴ.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card Y.bim.ι := Matrix.rank_le_card_width _
  · calc Fintype.card Y.bim.ι = (u.U * u.Uᴴ).rank := by rw [u.mul_adj, Matrix.rank_one]
      _ ≤ u.U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card X.bim.ι := Matrix.rank_le_card_width _

/-- **`U ⊗ V` carries the balancing projection** of `X, Y` to that of `X', Y'`: it carries `Π_e` to `Π_{a(e)}`,
and the balancing projection does not depend on the separability element. -/
theorem balancing_comm (u : TwistIso a X X') (v : TwistIso a Y Y') (e : Separability K) :
    (u.U ⊗ₖ v.U) * X.bim.balancing Y.bim e = X'.bim.balancing Y'.bim e * (u.U ⊗ₖ v.U) := by
  have h : (u.U ⊗ₖ v.U) * X.bim.balancing Y.bim e =
      X'.bim.balancing Y'.bim (e.map a) * (u.U ⊗ₖ v.U) := by
    simp only [RefBimodule.balancing, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, u.right_comm, v.left_comm]
    rfl
  rw [h, X'.bim.balancing_eq Y'.bim (e.map a) e]

/-- **The balanced product of twisted unitaries**, in the chosen balanced coordinates of both products:
`E'^* (U ⊗ V) E`. -/
def tensor (u : TwistIso a X X') (v : TwistIso a Y Y') : TwistIso a (tensorObj X Y) (tensorObj X' Y') where
  U := tmat u.U v.U
  adj_mul := bim_compress_adj_mul (bc X Y).range (bc X' Y').range (bc X Y).iso
    (u.balancing_comm v F.toSeparability).symm (bim_kron_adj_mul u.adj_mul v.adj_mul)
  mul_adj := bim_compress_mul_adj (bc X Y).range (bc X' Y').range (bc X' Y').iso
    (u.balancing_comm v F.toSeparability).symm (bim_kron_mul_adj u.mul_adj v.mul_adj)
  left_comm k := bim_compress_intertwine (bc X Y).range (bc X' Y').range (bc X Y).iso (bc X' Y').iso
    (u.balancing_comm v F.toSeparability).symm (X.bim.balancing_left_comm Y.bim F.toSeparability k)
    (by rw [← mul_kronecker_mul, ← mul_kronecker_mul, u.left_comm, Matrix.mul_one, Matrix.one_mul])
  right_comm k := bim_compress_intertwine (bc X Y).range (bc X' Y').range (bc X Y).iso (bc X' Y').iso
    (u.balancing_comm v F.toSeparability).symm (X.bim.balancing_right_comm Y.bim F.toSeparability k)
    (by rw [← mul_kronecker_mul, ← mul_kronecker_mul, v.right_comm, Matrix.mul_one, Matrix.one_mul])

variable (F a) in
/-- **The twisted unitary of the unit**: the matrix of `a` in the orthonormal basis. -/
def unit : TwistIso a (unitObj F) (unitObj F) where
  U := F.autMat a
  adj_mul := by rw [F.autMat_conjTranspose, F.autMat_symm_mul]
  mul_adj := by rw [F.autMat_conjTranspose, F.autMat_mul_symm]
  left_comm k := F.autMat_leftMat a k
  right_comm k := F.autMat_rightMat a k

/-- **Twisted unitaries intertwine adjoints**: `v f = f' u` gives `u f^* = f'^* v`. -/
theorem adj_comm (u : TwistIso a X X') (v : TwistIso a Y Y') {f : Matrix Y.bim.ι X.bim.ι ℂ}
    {f' : Matrix Y'.bim.ι X'.bim.ι ℂ} (h : v.U * f = f' * u.U) : u.U * fᴴ = f'ᴴ * v.U := by
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul] at h'
  calc u.U * fᴴ = u.U * (fᴴ * v.Uᴴ) * v.U := by
        rw [Matrix.mul_assoc u.U, Matrix.mul_assoc fᴴ, v.adj_mul, Matrix.mul_one]
    _ = f'ᴴ * v.U := by rw [h', ← Matrix.mul_assoc u.U, u.mul_adj, Matrix.one_mul]

/-- **Twisted unitaries are natural for balanced products of maps.** -/
theorem tensorHom_comm (u₁ : TwistIso a X X') (v₁ : TwistIso a Y Y') (u₂ : TwistIso a Z Z')
    (v₂ : TwistIso a W W') {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W} {g' : Z' ⟶ W'}
    (hf : v₁.U * mat f = mat f' * u₁.U) (hg : v₂.U * mat g = mat g' * u₂.U) :
    (v₁.tensor v₂).U * mat (tensorHom f g) = mat (tensorHom f' g') * (u₁.tensor u₂).U := by
  change tmat v₁.U v₂.U * tmat (mat f) (mat g) = tmat (mat f') (mat g') * tmat u₁.U u₂.U
  rw [tmat_mul_of_comm _ _ _ _ (RefBimodule.balancing_tensor_comm F.toSeparability f g),
    tmat_mul_of_comm _ _ _ _ (u₁.balancing_comm u₂ F.toSeparability).symm, hf, hg]

/-- The left action map is natural for twisted unitaries: `U Λ_X = Λ_X' (autMat a ⊗ U)`. -/
theorem actL_comm (u : TwistIso a X X') : u.U * actL X = actL X' * (F.autMat a ⊗ₖ u.U) := by
  ext x ⟨i, y⟩
  have lhs : (u.U * actL X) x (i, y) = (u.U * X.bim.left (F.b i)) x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  have rhs : (actL X' * (F.autMat a ⊗ₖ u.U)) x (i, y) = (X'.bim.left (a (F.b i)) * u.U) x y := by
    rw [left_expand X' (a (F.b i)), Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [actL, Matrix.of_apply, kroneckerMap_apply, RefFrobenius.autMat_apply]
    ring
  rw [lhs, rhs, u.left_comm]

/-- The right action map is natural for twisted unitaries: `U P_X = P_X' (U ⊗ autMat a)`. -/
theorem actR_comm (u : TwistIso a X X') : u.U * actR X = actR X' * (u.U ⊗ₖ F.autMat a) := by
  ext x ⟨y, i⟩
  have lhs : (u.U * actR X) x (y, i) = (u.U * X.bim.right (op (F.b i))) x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  have rhs : (actR X' * (u.U ⊗ₖ F.autMat a)) x (y, i) = (X'.bim.right (op (a (F.b i))) * u.U) x y := by
    rw [right_expand X' (a (F.b i)), Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [actR, Matrix.of_apply, kroneckerMap_apply, RefFrobenius.autMat_apply]
    ring
  rw [lhs, rhs, u.right_comm]

/-- **Twisted unitaries are natural for the left unitor.** -/
theorem leftUnitor_comm (u : TwistIso a X X') :
    u.U * mat (λ_ X).hom = mat (λ_ X').hom * ((unit F a).tensor u).U :=
  (bim_act_comp (actL X') (actL X) (bc (unitObj F) X').E (bc (unitObj F) X).E (F.autMat a ⊗ₖ u.U) u.U _ _
    (bc (unitObj F) X').range (bc (unitObj F) X).range (bc (unitObj F) X).iso
    ((unit F a).balancing_comm u F.toSeparability).symm u.actL_comm.symm).symm

/-- **Twisted unitaries are natural for the right unitor.** -/
theorem rightUnitor_comm (u : TwistIso a X X') :
    u.U * mat (ρ_ X).hom = mat (ρ_ X').hom * (u.tensor (unit F a)).U :=
  (bim_act_comp (actR X') (actR X) (bc X' (unitObj F)).E (bc X (unitObj F)).E (u.U ⊗ₖ F.autMat a) u.U _ _
    (bc X' (unitObj F)).range (bc X (unitObj F)).range (bc X (unitObj F)).iso
    (u.balancing_comm (unit F a) F.toSeparability).symm u.actR_comm.symm).symm

end TwistIso

end BimCat

namespace BimTree

open BimCat

variable {F : RefFrobenius K}

/-- **Twisted unitaries of the letters** of two bracketings of the same shape. -/
inductive TwistTree (a : K ≃⋆ₐ[ℂ] K) : BimTree F → BimTree F → Type 1
  | leaf {M M' : BimCat F} (u : TwistIso a M M') : TwistTree a (leaf M) (leaf M')
  | node {u u' v v' : BimTree F} (φ : TwistTree a u u') (ψ : TwistTree a v v') :
      TwistTree a (node u v) (node u' v')

namespace TwistTree

variable {a : K ≃⋆ₐ[ℂ] K}

/-- The balanced product of the letter unitaries. -/
def iso : {w w' : BimTree F} → TwistTree a w w' → TwistIso a (obj w) (obj w')
  | _, _, leaf u => u
  | _, _, node φ ψ => (iso φ).tensor (iso ψ)

/-- The Kronecker product of the letter unitaries. -/
def kmat : {w w' : BimTree F} → TwistTree a w w' → Matrix (Ix w') (Ix w) ℂ
  | _, _, leaf u => u.U
  | _, _, node φ ψ => kmat φ ⊗ₖ kmat ψ

/-- The flat coordinates intertwine the Kronecker product and the balanced product of the letter unitaries. -/
theorem kmat_Q : {w w' : BimTree F} → (φ : TwistTree a w w') → kmat φ * Q w = Q w' * (iso φ).U
  | _, _, leaf u => by simp [kmat, Q, iso]
  | _, _, node (u := u) (u' := u') (v := v) (v' := v') φ ψ =>
    bim_kq_step (kmat φ) (kmat ψ) (Q u) (Q v) (Q u') (Q v') (iso φ).U (iso ψ).U
      (bc (obj u) (obj v)).E (bc (obj u') (obj v')).E _ _ (kmat_Q φ) (kmat_Q ψ)
      (bc (obj u') (obj v')).range (bc (obj u) (obj v)).balancing_E
      ((iso φ).balancing_comm (iso ψ) F.toSeparability).symm

end TwistTree

namespace Shift

variable {a : K ≃⋆ₐ[ℂ] K} {w1 w2 w1' w2' : BimTree F}

/-- **Comparisons of bracketings are natural for twisted unitaries** of the letters whose Kronecker products are
carried along the reindexings. -/
theorem cmp_twist (S : Shift w1 w2) (S' : Shift w1' w2') (φ1 : TwistTree a w1 w1') (φ2 : TwistTree a w2 w2')
    (h : ofEquiv S'.σ * φ1.kmat = φ2.kmat * ofEquiv S.σ) :
    S'.cmp * φ1.iso.U = φ2.iso.U * S.cmp := by
  unfold cmp
  calc (Q w2')ᴴ * ofEquiv S'.σ * Q w1' * φ1.iso.U
      = (Q w2')ᴴ * (ofEquiv S'.σ * φ1.kmat) * Q w1 := by
        rw [Matrix.mul_assoc _ (Q w1'), ← TwistTree.kmat_Q]; simp only [Matrix.mul_assoc]
    _ = (Q w2')ᴴ * φ2.kmat * (P w2 * ofEquiv S.σ) * Q w1 := by
        rw [h, ← S.P_comm]; simp only [Matrix.mul_assoc]; rw [P_Q]
    _ = (Q w2')ᴴ * (φ2.kmat * Q w2) * ((Q w2)ᴴ * ofEquiv S.σ * Q w1) := by
        rw [← Q_range]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [TwistTree.kmat_Q, ← Matrix.mul_assoc (Q w2')ᴴ, Q_iso, Matrix.one_mul]

end Shift

end BimTree

namespace BimCat.TwistIso

variable {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K} {X X' Y Y' Z Z' : BimCat F}

/-- **Twisted unitaries are natural for the associator.** -/
theorem associator_comm (uX : TwistIso a X X') (uY : TwistIso a Y Y') (uZ : TwistIso a Z Z') :
    (uX.tensor (uY.tensor uZ)).U * mat (α_ X Y Z).hom = mat (α_ X' Y' Z').hom * ((uX.tensor uY).tensor uZ).U :=
  (BimTree.Shift.cmp_twist (BimTree.Shift.assoc (.leaf X) (.leaf Y) (.leaf Z))
    (BimTree.Shift.assoc (.leaf X') (.leaf Y') (.leaf Z'))
    (.node (.node (.leaf uX) (.leaf uY)) (.leaf uZ)) (.node (.leaf uX) (.node (.leaf uY) (.leaf uZ)))
    (bim_ofEquiv_assoc_kron uX.U uY.U uZ.U)).symm

end BimCat.TwistIso

end SymPlGH.Evaluation.Odd.Chains
